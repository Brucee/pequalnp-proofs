import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114006__k11
open PEqualNP.MetaComplexity
namespace GateElim

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end GateElim

namespace GateElim.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
end GateElim.PermInputs

namespace Six

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffffeeffa0c000ffffffeeffa0c000ffffffeeffa0c000ffffffeeffa0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (5, 21), (5, 37), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (32, 33), (32, 34), (32, 40), (32, 48), (36, 37), (36, 38), (36, 44), (36, 52)]
def r1sG : List Nat := [1, 2, 3, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 32, 32, 32, 32, 36, 36, 36, 36]
def r2sG : List Nat := [33, 34, 35, 21, 37, 14, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 21, 25, 49, 26, 50, 23, 27, 51, 21, 28, 52, 23, 30, 54, 33, 34, 40, 48, 37, 38, 44, 52]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [39612853858337, 7778371898901, 24344095362594, 24245697521688, 39664394310945, 39629882269986, 24245696995854, 12249365094696, 7744147038754, 21045525882928, 20946774529301, 14448389656104, 14323936202274, 14448590332200, 12151068696846, 14375862153237, 7744146386958, 24236820796706, 39664142652705, 7744196515854, 24344094905648, 24219926143253, 21045712000289]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 179
  | 6 => 1383
  | 7 => 925
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa964dd4
  | 4, 0 => 0xce27bea0a4957adaa379783d8c05831a782d4c0b6a0ee9ba553bc1b73fc29760
  | 5, 0 => 0x5c573ec15c1109395aa037a85a810dbf57bccbeb56dabce75353d59b515079bc4f29cdb14f15b8604d9aced14d260d7b4d07faf24ccce5074c8d8e094b63a1d24abd08af49bfcf9948ea7d8246ca93444436e40f441dee734222db4e3e400e993cae9b063c91ae3c3c5cbf843c3c27ee3ba9029938f2abac389811ca36522a8334e1035c34d957bd33234fe93117db252e80b8b42e34c3e22e0a480b2de673a62b55c4642ad994f12a74a10727d7402123a090f0210111c11fcacef91fc31d6c1f44884e1f139f521d9ce04915e68d4714acb50a12b6d5f210be55450fdbf846086c729b0810bcfb0524cb040435bdc3030086590208b0e301a50b2400da57b7
  | 5, 1 => 0xbfb013f8bf68df0dbe72e73fb9292364b8fc4184b7d063b9b628ed45b551aaeeb2f1ac83b27b09c3b0b68054af500badae15097dac035a76ab732be0a905a175a8e734cca86dd56ea84ab352a4b7634a9e795fdb9d257de49cb17de39a24e1c09934d5f5974a9acd9656ab8995963454957890309563c19e92b94ea09137f3e6902304668fd4c1b48bcc6c4d8b0b42138afc959487df3d2b869a8cae81d4a82a7f6c50057ea048fe7bda0d087b50a2da7b24e8d27aec8c0378d605fa77abfcaf7659f05b74451508735c88e870101ca86b56f85e6b4cd4c76ab7f239654c635d62531cc861ef5f4760d613605fd9e9c25fb595b95e56b7345ddeba6d5ce551e8
  | 5, 2 => 0xff80c455ff3a8b08ff047324fda1c1d6fcbe428af390a8d0f2f2f485f2f2dc26f2b84310f2477bf1ec558534e727e803e5e4154ce3d5d57be333a3dae1528627df1b67afda72e6d9d8c458cbd8b08b39d80b27c4d7ec42ddd7730c95d769ce4bd5531961d319c920d30ed24bd2bad0b0d29ac4acd21ba2d2d156ae94d09553e9d0160c19ce9bf037cc902fabcc242c38c956fb7dc8691cbac66b6b06c50eb80fc48e1d82c45106bcc3158424c28c0b96c223ad73c1e7b20ac1c6d95ec131cca6c0e147c6c0dab4b0c0584e7a
  | 6, 0 => 0xa1f1047095cae8a094735c209447f5108fec1b208df58de08c24c0a0892d6c1088fc13e087600ac084de90c0846951a07e8fdfb07ad452907a27fec0758be92072c6d1f06fc084b06b19df906ac1f1606aa83e806a0f18c060fc5cf05f8968a05d132ca0591e87b04e74cd204acf974045dd3cc045a31c5041ed5b40413f7350413870c040f9ee504031eb703d5803003b633bb038203d603521989033d4fa7032c26c102e750dd02d84a32029909dc0276de4e02620266025e5084021bc7850217aaea01dbd5b801d1a7a201cfc98501a116e3015e878b0143eedf01339fc101050fb400d2cec20083fc0b0081e951007f68e700668cc100581e2000094a57
  | 6, 1 => 0x173201d616d2f6e416c82cb91682720416764e001669472d1642b0ca160dc9d815f978b815ca650815c7d8c5159fa24f1589fe21156585c31501900414b67c2e1456a98c144353ac13d56c2a139bfebd137f94741357029e133c75d612f1aae2128d22c3128c73671257206612529928123aa32011e323be119239ac11821213117c6c9f11647fb010db8f9d1094c6c3108d6dfb107ccc2b1065cf8310583fa8103642c11012bd590f3e842d0f1d4f220e7799c10e62efad0e38b01a0de3c6b80dd920b80dc9ed240d8980780d5989820d4d0ee80d3b0df90d2b58b30d024bcf0ce0e7820cb26ec30c8aade10c1b642b0bed97cd0b7d22290aaa7d3a0a90d655
  | 6, 2 => 0x2332c8b522ed074d22a8c3ab227d76022260cf322251ff68224712a0223159e92226ea7e22094a8b220256a921d9f9f721ad4121218f8b69215bed4a2142ed05213cb14c20f75b5a20ee334f20e90c4420be069f209e212c2028733520232cb22012dee12001fb171ffca32d1ff5872e1ff3d2c91f92d0461f69216d1f5043851f1208151f01a0ae1ef4fbe41eac8e6b1ea40c521e85cffa1d6ac6a41d5b138f1d285a801c62aff41c4a68fd1c378d041c1389a81c0b28a71b24770d1ad222e91ac90d1a1a6cedbe1980755219801457195fc4ba195ba19d1939724f18f7901a18b9d01318a5700017bf4d4c17b577ad17a4fc3a178791461768039c1766b2a6
  | 6, 3 => 0x306914e63058c0653022c05f2f93bd0d2f5ab2ba2f53ef9a2f40bbe82ef30acf2eedf6b22e672da42e61a2d32e5d7cbc2e5ce8c32e4ecb8a2e34c3e22e1e3c662da6a7942d80fbe62d7c113b2d1d0b902d15b2c82d0007422c6fcbe02c1706cb2bdc6d1a2bce28e12ba593ef2b2d316e2affde8e2ae09e972abb43152a278cf72a10d2a929e98c4a29b13d06293ab39028df5ed828b2c6c8289db7bc28752437282ea7d427966615277a71cb2747b56f273d8d5f26e2198d26b7adad266c06c0264d853d262c23dc25be15cd25b8c282259a9d0a25449d5a250324b124c40b7c241148c523c362392392f8542391042423844d182375690e236fe341233463e3
  | 6, 4 => 0x3ae7d0a73a3e870d3a0d2d5f39ff621139e56b5339d94ba63976ffb9396315143919ff2d3918a00e38b6694e3882791f387ed2f33842c449381b1671380a297437f3088337f06d1137d8292037bdf5e537866f113751054e37334e0e372947ae370d76eb36fb740936c989cd36a75b3736a04e4a369cb8c6362eda2e3626a5f935ec184135c9ccf035bdf35535bd6091355c5a49353ea5f8349cce1f345da923344b3f4134477e94343038db33b140363335b1f23334e2be333277b333292e07331d4d4f3314b06032631be532387bf4321213ce31fe0d0531f93b9e31f109a731edca9031e189b73144511730d3dabe30cf848730cbe07c309c702a3093d183
  | 6, 5 => 0x4aef72714ae52d904a9d18b04a3793cc49d4a19249c14387497b2539490a157348dc2ce348d7016f488c79da4871088748554a5847e8a62f47abf32c4768e364476781d1476695b3475fb523472f1f1d46c276fb469a7725466710ac4661748a45846c29455665ca44fc023744bc1bd744a080a44478554b43ce69ec439e8cbd42cf4f9942bb22d842a671fb42a2eb3c4250872e41f6af7241cce2274158260c4147ed98411f391140e243d540afac2a40998d923f72ef1b3f6dc2573f658c073f4d2ac13ecf576d3e5889e93e3495853e2197f13e1787fc3d192f863d0964093d07449d3cee75313cde31853c9b23ae3c998df33b97efe33b819cd73ae911df
  | 6, 6 => 0x544c680f5448f6175439d29a54373690542a1e7a5415a57f53da739953d9e84553d94a1b5346aa805331882d5324fd93530ce41e52f0d9d752e5fe1d52d83cd952c2bfe952aeeac65295d8ff51e7ed3f51d9883e51c8501851b4e80b5170c534515c790d5149c4d65147d57b513014b0511fcf9450f19bae50ef708950d732fa50d2440450a658f4509ce30e502fe9644fc110ab4fa8ae874fa780704f5a5bb44f4d4ca74f4337e44ef52f784ed1996f4e93893b4e7817e84def34be4de7ae424d9404604d6d785c4d5425494d4ed8184d093abf4ce105324ccff76b4cc1e3d64c55b9164be611734b86fea84b6a24814b63a1d24b3cfb964b1d9a554affe19c
  | 6, 7 => 0x5fbd69ea5fb4ab965f83559f5f634dc05f48d9705f459f525ebaf0fb5e4e28745e32b7215e1deb845df0df425dc0b3195d0ada5e5d06d9565c450b3b5c1ce2e75c1890c65b8cab0a5b419de15b0b15e75abdb0d15a9fccc95a73293c5a57b7e9598f40cb5979cd845948ee2a5948d5da5944fcbd593d169a592e0344592bda1e5918e547591381dd58cee9f05890fe335841c127581235c8578abe4257701574576df88e574635625722f9d856bf066156b8adc2569dbf215694a49256934c7f5672e7af561c13c355d024dc55b48776557ba261555596c0550abdec54facecc54d6aa0e54d31b0054b5fefb54a15171549a0f155485cacc546fa0ed5451683c
  | 6, 8 => 0x6a81d0996a7be9356a77798b6a2cb86969e439ed699eb8cf6960d00a695fe4d2695f93d3692d3cc6692ce4c468f336c768d60ea468d3848068719e19684f997568169b1068142456679aee0e674c24b8671e27a76704624e669194e7662d86e865d63a9a65c3b99765acf12965a6801c6584949b6581a161657d22846564cbee654c635d65489c24654896c86518378f64e4416864cf1649649790ec648dba3964678459643b9bd864271f21641b4c3b6403955063a95cdc63767e4c636fae2e6361f6766343286f62de265e62d7517862ab791062697a54615ffae861313ef860fe384b60f263af60dfba3a60bfcbf3605f4d415ff654bb5ff46bb55fce5da4
  | 6, 9 => 0x7730f7cf7713dfa776ed538b76e3448f76dffcb676bfe6e57692163976611b707642941b76178598760d33a87601fb9d75f1962675bb660f755bad64750a9f4875033b5d73f63b11737be103736e90817362fa8572e4e7ad72a45890729c434e7298c597727e8ec5722597be7206a3bd71b691eb71a38c8a715b5fcd71571922713604d370be493a7094df4c70778bd6705b80cb704b95256ffbabf06f8047b06f0136706e6c5dd66e67fb316e3fd4996defeb646dc875d86db828076d4c658e6d07e3fc6cfd091c6cdfbea06c74f7aa6c73f9c46c6352d66be2a0816bda00cd6b748c796b56f85e6b536b336b324e146aed17256ac9ebab6a9ec9ab6a937e0a
  | 6, 10 => 0x83cd53da83cbef1f833ea17782e5648582b5cbb582b1dc988284e8cd8268435b82335e5c81f8d22381f7e2f181e036f7818f83b581831c858115ff0681029ce3808bda1d8082700e802683fb801533007fd69ac67fb6138e7f86d2dd7f33bddd7eff31c87ec66b487ec0d3d37e7923e47e7129a27e5c28fa7e42c1317e26fd0f7dfe098b7de4a6ad7d92c6597d36d36a7d2293997d08a3037c696c817c34eebd7c0c76ca7c0231e97beb928d7bd557067b4643357ae098ff7ad66d417abafbee7a9cfeb77a33a75f7a2ddffc7a0d9b9679fd4a7279dcfad579da817f79baccb27995a45378ed8fab78eaae9c78c457ba788e6d497875334a77d13a4977c9e2ae
  | 6, 11 => 0x8c22ca0a8c0d23dd8bf354c18bcca44d8bbcd1228bbae0788b7d14a98b5515138b0dc3298b0d9f6e8b0b42138af03ffe8a90f3578a71e7b58a579df08a526cba8a271f0189e2b31789dba7e189b7e9ab898adeee89867d52893d390988a54dd5888d19cd8884cad28847cad287bb583487b2772887a82b5187a215718799548b876c3f8387613c02875c9fc48759805b8756ab2f87406f7b8735fe3087085e3a86ee53f286498b4a863c4b938638c832861b183485f987dc85e4d3c685c92b7c85a6dfa285a0a7a9859c4fc985972e5d8587a68e855bc94d85266f5f85164c9d84d4a58184bd147584b43a9184a4658f84941dc1844201ec8427d92283edf393
  | 6, 12 => 0x988e8ab4988bdc3d984d4e579838bfd6980facca9803f15b97eb23e5979dde0e979c8cb3973574c89728d2d0969ade58967d50c8962ced2c9629fe6695f2c4f695aaf9f295a0b5119569885d952d84f894e8850394e29013949861fc945f04c8945ed843938889679387f31393733b599339a2d792e3794a92cfdff092af8b40923b4d4391fee71291e3f23191d02bb99193c3f3918b802a913376dd90dff35d90a504d290539ba69008da1490057e1c8f124cd18ef934e88ef4e0b88ee7445a8ebfe1518e24b6c48e03bf888dfb79fb8de4fae68d827fa68d7d9de38d6ff02a8d1838418d01e21b8ce7b9ed8ccbf44b8c8869a88c6bdf208c6730c38c46f0ff
  | 6, 13 => 0xa6402e78a5e78c65a5c4e61ca5a348c3a5894032a57861d3a55b544aa52d92a2a51cb025a49d2f4ca3e8bc7da3d3b762a34c049aa343322fa2f7c798a2845312a24a1842a22b9cf5a209da88a2035ab6a1c8336ca19e916aa188d53da14033bda12131b6a116c3ada109bfc6a0ebf3a6a0c0e1c5a05598a79fec45a09fc6456d9fa9cfbd9f90bdbe9f5d440c9f550afc9f4c8d889eccec0a9e94d19c9e7a808a9e687bc49de085149d7d37fe9d6a72479d204a039d03f6a79ce8810a9ccb56669c64f7779c3e1d799b947de49b718e509b5960639b349b979b0878569aafbc649a91fdfd9a6137be9a2c86ee9a11fa269970388c996f2f4d9941429c993d5a91
  | 6, 14 => 0xb24e74b2b1acf4cfb19242abb18b9d34b13bb3ffb1072594b08a62bfb07b80feb075012cb0651da6b050c236b04949e8b043c4f8b01037e0afc73476af5121a9aeffabe2aee7049faeaa6201ae064349adde4373add15b64ada9b0a7ada1eb12ad88f4b1ad5e3b4dad0896e6acf202e9ac9ed1a0ac7be725ac3dd80eabf3719aaba6a522aba228a7ab96558dab8cac4fab6263abab32ee62ab0c0567aabbbd70aa9e0b5faa4d5ccaa9f65c2ca9f38682a9e6b78aa9a1f8a8a95b7d2da93f0c6fa8fb1b0aa8860ce2a870f621a84515efa7be9094a7af5e17a791a954a7876473a76714d6a7402b2ea6f02346a6d91a4fa6cf7934a6ba2feda6821a40a67597d1
  | 6, 15 => 0xc075be13c059f9f1c03e0ebdc003e921bfd4ca81bfd040cabf17dff2bef7e71bbe934fb4be4b8b82be4b7f02bdd718cdbd9f0e1dbd9f050dbd5fe011bcbad3a3bc16e74ebc0d4457bbf9cb49bb732f6cbb3aff1fbb1e73e5bb1d02e4baed8d9bbae1668cbaa25242ba9c55cfba670e71ba5e10acba33ad4eba07fc03b9e99bd0b9e5d7d3b9cb3344b9ae9075b91a9c7eb8d98466b8b723fbb8749894b7ed4b8fb7d870d8b773b5b2b74203acb7061930b68f95fbb678cda6b630370ab6043ba0b587f407b56b2277b533010cb5069cafb4f3c0b6b4a5707ab47a33c7b4568036b4124c57b3fbcdbdb3d2d00eb38e569bb32c20e1b2e55436b2d771ebb2b2d4fa
  | 6, 16 => 0xcc679555cc5fb16fcc3a7a0ecbd18687cbd0e412cb6d6a53cb521ba7cb47619ecb269dc3caf4afa6cae4ca38cac03323cabd5f0acaadec29ca4b97b1ca3d6618c9ef455ec9dda500c9d7e03fc983ad6ec90bced1c8f46d55c8d6c0e0c861adecc83ab4abc7f0881dc7af3e81c71c2625c719b06ec709aed7c6f8458ac6e0ea3bc6a71a0ec692d8d1c606effbc5ebaa19c5de68a4c5cbebe2c5938cacc591f4c2c576836fc525c1b0c51487c6c4f8b4ddc4573584c444b9b7c3dcc8edc396df4cc396b020c386462ec34afc7cc300f68ac290f99bc2856a2fc26fd132c26d7433c2442120c19b8437c183ea12c1212a29c10baab8c0edff05c0d30d19c0ba9de2
  | 6, 17 => 0xd775e161d775d268d75d32d1d6e942bbd694bbb3d62dfe99d5c70b38d5becfc7d5abc77fd59a6537d5620d4dd46c1991d40bd0c3d3ca4879d3c3ff33d3988779d3976826d3218eabd3011eefd2ed4bbbd2bb95c3d2b9bc7bd2a19f05d28779c3d25983b7d2534c70d1ee49e4d1d895e8d1926dd6d18fb7f8d18e0e53d17c0583d1729d00d1348cf6d123383dd0fec72ed0c47455d09553e9d069b8bfd046bf35d03fda5cd01750ced0169b68d0147dcfcfd43243cf85801dcf57f0a4cf503e2ecf468f73cf257720cedeba5ccea0ddaece9abd74ce773038cdfd96b0cdbf8c0bcd715336cd4d26edcd1ac15ccd19dcd5cd03c5cbccd6a789ccb36bd2cc9b146a
  | 6, 18 => 0xe190c29ee16d968be148ad8ce12d3c39e1091038e077b685e047c9dbe0315bf9e0055f76e0015e6edfb2d70adf7d60e7df580298df0a453fde857758de4c9931de279771ddb835e9dd7c1569dd3eae64dd2e1100dd0b79b3dcde9eaedcb2ea35dc9f79b2dc8c2deedc711ea0dc68c8a8dc509933dc4707abdc404a56dc331ca6dc078996dbd5f4c0db9a336ddb8c67d2db8b834bdb0cbae0db0ba4e8da85435ada7cb18ada7b5f73da5e0d86da45ffc3d99b76ead9984439d957c808d9392a2ed8f6c28dd8bcdf9bd8af0c8ed8997d34d88dc970d84718c9d833f3e3d8323b7ed801cf71d7f553e4d7ecf578d7b1e63cd7a547b1d794942dd77cb5e5d778a424
  | 6, 19 => 0xee2db70dee086729edfae1cdeddcaf22ed5ee482ed1ce0b4ece57c22ec993de7ec5a18ebec48cb62ec1fc9b0ebf806dfebedbbdfebc34147eb6d7619eb60b92eeb44d4bdeb112028eb0b780feaead4afea58f01aea18acbfea0a409dea04092de9ffccc4e9fbbe01e93baf3fe9240345e8ee5800e8ac5fd4e86fa838e7dc16d3e7d1d014e7ad1222e73f338ae6dc491ce6d02c2ee6ae5d5de6a3e1f4e68f825fe689cb6ce6742d63e65b3ebbe632b7aee5ee5c5be5d8ff68e5c42ea4e59f57d4e598f35be546899ce513c088e50bb6ebe4c5bc9de3337c46e33301d0e3120e08e28233c5e27d7739e25fbd7fe21c3aa4e2044deee1fe0030e1e09a37e1933521
  | 6, 20 => 0xf945d08bf945cee0f8e35ce1f8ce71c0f88a61d5f83ff783f83a78a0f813c818f7e8d76ff794ffadf786a4aaf719df12f6f17fddf6db1cd6f6d32e34f6561caff6447800f633852ff629cceaf61e1f9cf61a6ac5f59df86ff563d9baf55a79e4f5170febf50128d5f496cb4af48d1ed8f428106bf3cf0c1ef38dfe05f38cd58bf38566fef32330cff3009d70f2ef1263f2d60a2cf261284cf22bff2af208b645f16f0b5cf118a607f0fdf4d9f0fbb5f9f0f24b23f0e87b55f0c74a18f0026914efeea7d8efeca372efe91a23efd04255efcc3f19efbc91e9ef9e407fef9b0472ef924ed6ef8cbbaeef492c0bef43da90eee96a41eed60033ee862914ee65d977
  | 6, 21 => 0xffef6679ffe6f25bffbed04cff995fd2ff6cf4caff65938eff63f199ff62afe9febcfa88fe94fe9dfe7c009ffe40c84dfe2fabe5fe1b79eefe08e54afdff2131fdf889b6fdd0f259fdc28486fdb58106fd47ac96fd369144fcf7cf8afce45f59fcd77fedfccb5bb4fc606629fc194883fb37048dfb0411dcfaff73f6facbbf61fac1ce00fab7042cfab00132fa407ab6f9ba6bfdf97d1e85f971c79e
  | 7, 0 => 0x1109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9107d60a21073d4a3106456271012bd590f1d4f220ee46b7e0eaedc2b0e7799c10e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0ac395b80ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f7050d062a04deddba04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff021bc78501fc841c01f2afb10143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x2427675d241d4e53241544ca241148c5233e2fb223068a0122e70b582284770822641004224712a021bdd8fa21bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1cbeb3591c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a44c5b71a3cac2518fbccf41872376216be2ba416a993be1660a9ab15ca65081502b3ab14d5f4d614ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67213159a4e12e935f112718a341252c7fe12518a1a12143a1811fbf13d11f189ee11cf33d111bc967a1162bb26110e5d16
  | 7, 2 => 0x337bd49d33645858332af0ac32fa1c98328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342e7477fe2e672da42e5ce8c32da2f9af2d6758192d15b2c82cec9af42c7a8afd2c100d5c2be3a8ff2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a86726e9630d269d98d625f1c52f255e3d8d25449d5a2527789824fc49b024de8959246bb5092458c7552452cdc4
  | 7, 3 => 0x453133a944fe51e3445a49b8443626984421c37643839dd5437ad2c44318d0d442d7453842cf4f9941d1bbf6416bc30e40cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413cc5ed543c87552c3be403123bca0a203bb48dc83b4b41b53b2b78583b0c847d3ae7d0a73aca590b3ab4eac63a90ed8d3a8189a33a2c9a1338f8099238ed93633882791f3800e7bd37f376e33751054e3728610b3726a6e33709155636e93c0f369da750369cb8c63626a5f935ee7aef35a0434c35847f2a3542839335092c4e34ee3c5033cfe40333c0338b33ab47e9
  | 7, 4 => 0x54d31b0053d9c15753cb1d3b53c9293d539eb8de529f66c25283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc505828d05040efe9503c2a78500fc61b5004196a4fed32064f161cee4eaf84f14e81372a4e2b8c134e0075444def34be4d02db804cf333df4ce293504cd677234c7f67984c2c42b44c06b8254baae61a4a7891e54a4c2d884a3abaf44a1f669f49f6935349f314bd49d7509b49a63be64926913c490ff18948f330194871088748509f2348476cbe4844a42a47cd49bb47b89e9c4769b00847262b3a470a126f46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0
  | 7, 5 => 0x648dba396424cfef6403955063e804d862ec02f962c48a1a62ab79106222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f6013d73a600317915fa7d13f5f634dc05ee98ae25ea5d7675e4e28745e32b7215e23e5ff5e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c3598f40cb598009fc596a63ac595c1ae8593dff4f58f343c758c48c98584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e956447cf1561c13c355e5e1475597d1b05547b9d854ebfe09
  | 7, 6 => 0x78ed8fab78e5caf778d5a2f57838102878247a4177d13a4977c869c377a8227577a4d5ec7733446677161f99765bb5537634d98b75a50a60758f9198755bad64753e177d75033b5d73f63b1173c9d6b4733675f17333f1ae7298c5977220167d720dae277202970771dc8eb771c04099717442d67147ddb0709395f47051442e704d82d86fe300196fbc80dc6fb69bbc6f5bd5f76f2c12466f1dcb1d6efccbdb6e69b79a6e67fb316d2c97716c1b06786bd916aa6b528ff76b51130e6b50e7f46a7a24be6a154a566a108697698ccbd569312ed568d38480673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae
  | 7, 7 => 0x8bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e88083ac2879233e5871cce66868fea9e865812738654e00085a4aeb38583242f856bdd258533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b7982c568298285997581e036f781c9af7b81752d298115ff06804e352d800c08e37f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b922179257756
  | 7, 8 => 0x9e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9cd679fa9cc9eb919cb62c479c467e799c172ec79b13b0519afd85b69ac7edde9ab8b7ce9a2c86ee99eeea2499cf20bc99a208f7997ef51b99595eda9949cbf999330d2b98c0fff498bbfcc5983672d6978f8c23973aef199716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df0193002bab9274261d922d4f2d9224dfdb91201bea90ec1f3a90d6153c904ea41b900c538b8ffa387b8fcdd41e8f8d75078f8d1c798f8821bc8f2ae6e28ee8e5178e2d73338dc45a808d69d10f8d5e72bd8cd53c3c8ca504ad8c2ce74c8c2983ba
  | 7, 9 => 0xb0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae9abaf8ae7dab5fadbee75dad78ba00ad4d1a65acfc9db3acfa5fb3ac724a76abd1ce00abadfb45ab083cc7aaca9169aabe9f12aab824efaaa2ac27aa923ab5aa427bafa9578f43a9399454a9219e7ba8af8f5ca835d4b7a7e72ad3a7be9094a77d2f0ea5e78c65a5bbe715a55b544aa547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a30dd66ea2f85a16a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda19e916aa1537116a13c7f5ea137a000a05598a79fa82ea49f6e672d9f58456f9f4d40e79f47bbb29e7a808a9e090509
  | 7, 10 => 0xc3e0fed7c3dcc8edc3c4d2fec34a5386c32c5e84c3210f03c26d7433c2605d6dc25502c8c216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc003e921bfd79ce2bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bcdb9dfebca54e74bc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b74b3e38b74203acb6d677fbb6c4d658b665dce9b65a9a98b630370ab533010cb511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb34a8473b32ec8b4b1928328b151fdb6
  | 7, 11 => 0xd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd3976826d37a265ed3460116d2d8c274d2cbfd42d2bb95c3d29d4c98d295d5b1d1fce127d1f178f1d1729d00d14559c6cfcea77fcfab6502cf48df1fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cc576b08cc35c40ccbd18687cba5222acb54035dcb045f54cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8393e20c8261d77c74e1866c74069bcc730abb0c71353fdc6eb9d8dc60e06e4c5dfd410c5c1d921c55711b9c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761
  | 7, 12 => 0xe6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3b4f0e8e334c597e27d7739e26f020fe26bf825e1933521e17d8ef4e16a1d4de15485dbe148ad8ce1470e65e12d3c39e1077c27e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dce8d6aedcccb1b4dcc7593ddcbc7251dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb44c7a0db399693db0cbae0dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d7f553e4d74d68bcd70322bed62ae13d
  | 7, 13 => 0xf85d6e15f7d55f41f78bea83f76d0a1af74446bef6fa4ecdf6dedd7af6a2d07af672b767f62e76c6f5ef3d0af5013eedf50128d5f48b452bf3b65185f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f24db3b8f238b68ff226975ef2184e9af1ca359af1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efea776eefe7f471ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21eced04d8ec993de7ec8750edec5a18ebec2db48eebfb57f7ebedbbdfebcba282eb734685eb112028eae4bbcbeaddbe6feadcbe92ea18acbfe909a3aee8f85e2ae8e3d4aae8937318e792017be6cbbc2c
  | 7, 14 => 0xffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fe40c84dfdb58106fd53b015fcf7cf8afcd77fedfc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb643083fb579f69facbbf61fa9f5b04fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf978b0ddf9771726f91bc0fbf8e49492f8d00aec
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0x555555555555000055550000ffff00005555000055550000333333333333000033330f0f3f3f000033330000ffff000033330000333300000f0f0f0f0f0f
  | 0, 3 => 0xff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa
  | 0, 4 => 0x33003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff00000000
  | 0, 5 => 0x555555005555550055005555555555005500550f5f0f5f0055005500ff00ff0055005500550055003333330033333300330033333333330033003300ff00ff
  | 0, 6 => 0xf000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa
  | 0, 7 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f0
  | 0, 8 => 0x50505050f0f0f0f0505050505050505030f030f030f030f0303333303033333030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff00000000
  | 0, 9 => 0xc0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a07070707070707070555055505550555050f050f050f050f0505555505055555
  | 0, 10 => 0xf0f0f0f0f0f00000f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e
  | 0, 11 => 0xf0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f
  | 0, 12 => 0x111155551111555511113333111133331111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f0f5f0f5f
  | 0, 13 => 0x330033003300330030303030f0f0f0f0303030303030303022aa22aa22aa22aa22222222aaaaaaaa22222222222222221f1f1f1f1f1f1f1f1155115511551155
  | 0, 14 => 0x3333333333ff33ff333333333333333333333333330033003333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff00
  | 0, 15 => 0x33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc333333333f3f3f3f
  | 1, 0 => 0x550055005500550050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 1 => 0x5555555555555555555555555555000055555555550055005555555550505050555555550000000055550000ffff0000555500005555000055005500ff00ff00
  | 1, 2 => 0x55aa55aa55aa55aa55775577557755775555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa555555555f5f5f5f555555555555ffff
  | 1, 3 => 0x88008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 4 => 0xa0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa8888cccc8888cccc888888888888888888888888000000008888000088880000
  | 1, 5 => 0xa5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000
  | 1, 6 => 0xaaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8
  | 1, 7 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa00aaaaaa00aaaaaa0000aaaa0000
  | 1, 8 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00aa00aa
  | 1, 9 => 0xaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 10 => 0xaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaff00ff00ffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaaeeeeaaaaeeeeaaaaaaaaffffffff
  | 1, 11 => 0xbbbbbbbb33333333bbbb3333bbbb3333bbaabbaabbaabbaaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaafaf0f0fafaf0f0fafaaafaaafaaafaa
  | 1, 12 => 0xc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 13 => 0xcc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0
  | 1, 14 => 0xcccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33
  | 1, 15 => 0xccccccccc080c080ccccccccc000c000cccccccc88888888cccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0
  | 2, 0 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0
  | 2, 1 => 0xcceecceecceecceeccccffffccccffffccccffff0000ffffccccccccffffffffccccccccffffcccccccccccccfcfcfcfccccccccccffccffcccccccccccccccc
  | 2, 2 => 0xcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcccfcccfcccfcccececececececececcffccffccffccffccffccff00ff00ffccffccccccffcccc
  | 2, 3 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0a0e0a0e0a0e0a0dddddddddddddddddddddddd55555555ddddccccddddccccdd55dd55dd55dd55
  | 2, 4 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 5 => 0xeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaae0a0e0a0
  | 2, 6 => 0xeeeeeeeeeeaaeeaaeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccce0e0c0c0eeeecccccccccccc
  | 2, 7 => 0xf0a0f000f0a0f000f00ff00ff00ff00ff000f000f0f0f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccc
  | 2, 8 => 0xf0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 2, 9 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c000f0f0c000
  | 2, 10 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0
  | 2, 11 => 0xf0fff0fff0f0f0f0f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 2, 12 => 0xf5f5f0f0f5f5f0f0f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f33333f3f33333f3f0f3f0f3f0f3f0f1f1f1f1f1f1f1f1f0fff0fff0fff0ff
  | 2, 13 => 0xfaaafaaaf0a0f0a0faaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0
  | 2, 14 => 0xfafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaa
  | 2, 15 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 3, 0 => 0xfcfcccccfcfcccccfcfcccccf0f0c0c0fcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfccc
  | 3, 1 => 0xfefeccccfefeccccfeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0
  | 3, 2 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefef0f0f0f0
  | 3, 3 => 0xff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000
  | 3, 4 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000
  | 3, 5 => 0xff88ff88ff88ff88ff88ff88ff00ff00ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 3, 6 => 0xffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00
  | 3, 7 => 0xffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaf0a00000ffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 8 => 0xffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaffa0ff00ffaaffaaff00ff00
  | 3, 9 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0
  | 3, 10 => 0xffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeccccccccffeeffeeaaaaaaaaffeeccccffeeccccffccffccffccffccffccffccffccccccffccffccff00ff00
  | 3, 11 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffeecccc
  | 3, 12 => 0xfffcfffcf0f0f0f0fffcccccfffcccccfffafffafffafffafffafffaf0f0f0f0fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ff00ff00fff0fff0f0f0f0f0
  | 3, 13 => 0xffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 3, 14 => 0xffff0f0fffff0000ffff0f0f0f0f0f0fffff0303ffff0303ffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 3, 15 => 0xffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0f
  | 4, 0 => 0xffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0
  | 4, 1 => 0xffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000
  | 4, 2 => 0xffffccccffffcc00ffffccccffffc0c0ffffccccffffc000ffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0
  | 4, 3 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeffff0000ffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffcccc
  | 4, 4 => 0xfffffcfcf0f0f0f0fffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000
  | 4, 5 => 0xffffff0fffffff0fffffff00ffffff00ffffff00ffff0000ffffff00fff0f000ffffff00ff00ff00ffffff00f0f0f000ffffff0000000000fffffcfcfffffcfc
  | 4, 6 => 0xffffffccffff0000ffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaaaaaaaaaa
  | 4, 7 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0ffffffccffffffccffffffccffffcccc
  | 4, 8 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff55555555ffffffff55005500ffffffff33333333
  | 4, 9 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 10 => 0xfffffffff0f0f000fffffffff0f0c0c0fffffffff0f00000fffffffff0a0f0a0fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffe0e0e0e0
  | 4, 11 => 0xffffffffffaaffaaffffffffffaa0000ffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 12 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0fffffffffff0f0f0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21270d583
  | 4, 0, 0 => 0x98e36524cc496e2c420cc49523368508498e1271958495a367c4cc49763350108496e2a420cc49761870d584
  | 5, 0, 0 => 0x23c7c53e420cc50023c7c5a1560a550023c7c5c2685005002638ad584208f5002638f210684cc5002638ae045610858f1f1761c36855860025d8b5584208f58f1f170da15010860023c7c5be4203c50023c7c5a1420af50023c6f9a14202150023c7c5a14209a5001f166958420cc50025d961f173ccc50025b8b9b5561085
  | 5, 0, 1 => 0x24d851a1560cc50025b8b94b420cc500263849a1560cc5002638ca2b5610850023c7c5a14d8a250025b8b958420cc50023c7c5a15253450026196e2e420cc50023c819a150108500258926066850859723c7c5c65610860023c7c5583307e50023c7c5a1400c750023c68558420bb50023c7c5a15609c50025b8b9c6561085
  | 5, 0, 2 => 0x25b8b9083305850023c841a13302150023c7c5083306150025893df1740cc50023c7c1a1400cc50023c7c5c26750850023c865f16854950023c6855842094500263561083300e50025d8f1f16f9085002638ad583307650022b56108330005001f1685003100b5976588f1f17090860024f7c5d0630cc50025d8b558330765
  | 5, 0, 3 => 0x23c7c5a15bd0850023c7c5be6847650023c859a1510cc50023c7c5a14c4cc50023c561083303f50025d8b5c65610850023c7c5d56854050023c65558420cc50023c685583307c50023c849f17195850023c841f13303c5002638da18560cc59623c7c5c36850868f1f1755b36855860024b7c5d0560cc50023c7c5a1400c45
  | 5, 0, 4 => 0x1f1685584209250025b8b9dc420cc500256835f1684cc50024f851d0560cc5002638ad58420cc50025d7c5ba5010850023c7c19d420cc50025d8b558420cc50023c68546420cc500249819a15ed0850023c859f1684c45001f16855833079500258935f1748cc5001a1561083302250025892207685085002638adc6561085
  | 5, 0, 5 => 0x25d7c5c35610850023c7c5a0420c450025d8b5e0420cc50023c7c5be6850850023c841f1684c45002638ad083305850025b8b9cb560cc50025d8b5083305850023c7c5a14009159763c7c5c65610060025b8ba18560cc5001f16f9a14200b50023c841f16848f50023c7c5c156108598e5d961f17190860025d8b5bb561085
  | 5, 0, 6 => 0x23c8a993420cc50025b561083300c50023c7c5a13a4cc5002547c5ba6850858f23368558420c860023c859ed684cc50023c7c5a1618cc58f23370da156108698e5d9622e420cc69763c7c5c3561086002487c5c05610859763c7c5a1400c460025b9622e420cc50023c861c368558500249819c05610850023c8d9f1524cc5
  | 5, 0, 7 => 0x23c8cda15010859523c7c5c6684ff6002638ae0e560cc58f2336cda1561086002638ae18560cc5002638ae21420cc58f1f16f5a15610868f23368558420b860025d8b618560cc58f1f168500310586001f1561083303d5001f1685583f0cc50025d8e22d560cc500245819a1561085001ea68558420cc50023c7c5583c0cc5
  | 5, 0, 8 => 0x23c7b5a0420cc500263835a1524cc50023c7c5003103c50023c7c5a13107850023c7c5a13308050023c685003102150026388604685085001f168558420c150023c7c5a14202d50023c841f1719a15002638ad58420c850025d8b5cf560cc500263976187195850025d7c5e073ccc5002107c5a13300b50025d8dd58420cc5
  | 5, 0, 9 => 0x23c861f16f9a150022d561083300150023c7c5a1404c450023c7c5a1418c450023c685083305e50023c7c5d0524cc5002638c558420cc50023c7c5be6850050022e56108330025002639622b420cc50023c7c5c24f10850023c7c5a15013550023c841f1684cc50023c7c5a1400c550025d8b558408cc50025d9622d420cc5
  | 5, 0, 10 => 0x23c7c5a14a1085001f16854f420cc50023c7c5a1330135001f1685083305a50023c7c5584209750023c851a1524cc50025d8cd58420cc50025d561083300d50023c685583d8cc5976588f1f17190060025d8cdc65610859523c7c5be6850860023c7c558420b4500263962046850850023c7c5c05010850025b8b9584208f5
  | 5, 0, 11 => 0x2638d958420cc50025b8b9583307650023c855a1560cc5
  | 6, 0, 0 => 0x8f1f168558420cc165e538f2187c5a1560cc7002497c5a1560bf1d98008f1d2560ee3302160023c861f1719a15258008f207685582e07668f1f16854b420cc161c008f218819a1560cc60023c7c5c05ed083318007c558420cc0f00b60023c685583bccc0858008f1f168508330aa60023c7c5a1561392798008f1f1685584d0ee6002187c5a1524cc02d8008f1f168558420c36
  | 6, 0, 1 => 0x24f8f21468558331a428f1f168558420cc7002638ada1561083318008f2187c5a1500cc60023c8e22d685583318008f1f16850836ccc60025d8b5f1561083318008f1f1745a1560cc60023c839f1684cc1618008f1f16857b330766002588f2187c5a131180096e187c5a1560cc60023c7c5a1635493318008f1f173dbb68558600258881f1685083318008f1f1719584203c6
  | 6, 0, 2 => 0x23c7c5a1560760ad800975f166558420cc60023c7c5a1509083318008f1f174158420cc60023c7c5a15610835d8008f1f1685083205860023f7c5a1420cc02d8008f2267c5a1420a960023c7c5a161d5823da3c7c5e34f1083305870023c861a15608f0858008f1f178d704f10860024f7c5a1561343e98008f1f174997560cc60023c7c5a15613523d8008f1f168508338036
  | 6, 0, 3 => 0x23c819a15610832180098e2b7c558420cc6002638ade9561083318008f224769a1420cc68f20668558420cc23dc008f1f168558420c060023c861f15608f0f18008f22d861a1560cc60023c7c5a15fd583318008f1f172da13305860023c8d5f1685583318008f1f16855837ccc60023c7c5a1420d81618008f2187c5e0684cc60025d8f1f1719581d98008fe3c7c5c6685086
  | 6, 0, 4 => 0x23c7c558420d60c18008f1f168570420a960023c6857c420a908580096df172da1560cc60023c7c5a1561352a58008f1f1701584208f6002588f1f16eda14218008f1f16853d420cc60023c7c5a15612e4218008f1a1561083302160023c7c5cf684cc1618008f1f168548420cc60023c811f1685581d9a3c7c5ba685585010878f1f168558420cc121c008f1f16859d420c46
  | 6, 0, 5 => 0x23c7c5a1561082b98008f1f15f1082a43c60024f7c5ce685583318008f1f16855844ccc60023c7c558420cc0f18008f1f178d9d420cc60023c7c5a15a10823d8007c5c6561082cc0b60023c8da187c5583318008f2187c5a1524cc60023c8b9ee561083318008f1f16855823c7660023c7c5ad685584218008f1f176da1420cc60023c8b958420cc1058008f1f168552420cc6
  | 6, 0, 6 => 0x21468558420cc02d800911f168558420cc60023c7c5c6685584c98008f1f1685584e0cc60023c851a1560e43318008f1a152d083302160023c68558398cc085a558f1f1719a15610870023c7c5e2685083318007c5a1561323300b60023c7c5a1561093318008f1fc685584208960023c7c5c66b5584218008f1f168558420d2600263975f171958421800861f1684cc02c086
  | 6, 0, 7 => 0x23c7c54b420cc0f180098e3c861c66855860023c805a1561083318008f1f1781cf684cc68f1f168558420cc265c008f1f170158420a960023c7c5a15c10816180098a3c7c59d420cc60023c8dda1561083318008fe3c7c5a1420cc600263811e9685584218008f214719a156108600263861a1560cc02d8008f1f168558454cc60023c7c5a9685583318008f1f868508330536
  | 6, 0, 8 => 0x23c719a1420580858007c5c65610802c0960023c81da15610832180068508330580840b60023c7c5a1408cc161800975f16ed99561086002457c5a1561082fd80098de9685584208f698e5d8f1f171958421c00909f1685584208b6002588f1a1330210698008f1f168558420ab60023c78d3c420cc0858009623c7c5a1410cc60023c8b5cf685583318008f1f1561082b43c6
  | 6, 0, 9 => 0x23c6eda1561080858008f20968558420cc60023c7c5a1560c41d98008adf1561083300b60023c7c5c6420580f18009623c6850823c2160023c7c5c6685544218007c508330580f00b60023c7c5a14208f00d8008f1f1685705010869623c7c5a1420c4161c0096e587c5a1420cc6001f168558420cf02da5b7c5a1561083305870023c841f1685583318009623c819a1420cc6
  | 6, 0, 10 => 0x23c861f1684cc0218008f20668558420b860023c7c5a15612a3318008f1c6685404202160023c7c5a14c91d33180081da1561082e00b60023c7c5c2685584218008f1f16854a420cc60023c7c5c6561082cd8008f1ff68558420cc60023c7c5a0561083318008f22b7c5c656108698e5d961f168508331c008f1f16855823c1160023c7c5a14d9083318008f1a368558420cc6
  | 6, 0, 11 => 0x23c7c5a1420d71618008f1f16ed584203c60023c7c55f420cc0f18008f1f168572420cc6002588f1f14208f0f18008f1f1685083303760023c7c5a1561323318009623c8b5a1420cc6001f16857b420cc02d8008f1f17196c5610860023c7c5c666d584218008f2397c597560cc60024e8f218685583318008f1f16851c420cc60023c7c5a155908331a5d8f1f174958390cc7
  | 6, 0, 12 => 0x1f168558420d00198008f1f168558420c769763c7c5a156100331c008f1f17b5a1400cc60023c861f16851e33180098e3c861a1560cc60023c7c5a1561083398008f1f1719404203c60023c851a1561083318008f1f1685583302960023c7c5a1525393318008f1f168558420dd60025d7c599420cc1618008f1f1795a15010860023c7c5c66857b4218008f1f174108330586
  | 6, 0, 13 => 0x24f7c5c6685583e98007c5a1565083300860023c7c5a1561082e98008f1a1420cc1602160023c7c5c6685580698008f1f1701584d4cc60023c7c5a1560d10698008f1f1685583806a60023c7c5c6685081818007c5a1560cc0680b60023c7c5c66f9a14218009623c861a13d4cc60023c861f1771a1331800975f1719584200b60023c7c5a1561082318007c5a1561080ac0b6
  | 6, 0, 14 => 0x23c886187c5a13318008f1583303c0841a60025d7c5e0665083318008f1f1685133305860023c7c508330580f18008f1f1685083100360023c8b9935610823d8008f1f1685584206560023c7c5a1551083318008f1f168558420cf60023c7c5a123c76161800811f1685584200b60023c7c5ad685081618008f1f168558420da6002638f20e685583318008f1f171958420096
  | 6, 0, 15 => 0x23c7c5a1561341d98008f20768558420b868f2187c5a1560cc109e458f1f1719a15610870023c68540420cc0858008f1f1560760f03060023c7c5a1428cc00d8009623c7c5a1420ca60023c861f1685580c18008f22b7c558420cc60025d8b599561083318009623c68508310216001f1685584208f02d8008f1f1685493e8cc60000096e2e5610833140096da156108330216
  | 6, 1, 0 => 0x23c8860e7c5a1331800961f1685003300b68f1f168558420cc235c009623c7c5083103c60023c7c5aa560cc1bd8008f1f1771cb684cc60025b7c558420cc0f180098e5d8b958420cc60023c7c5a1454cc1618008f1f16857b420cc60023c7c5a1635003318008f2107c5a1420cc60023c7c5a15c508331800925f168558420bf60023c7c5a1561082e58008f206561083303c6
  | 6, 1, 1 => 0x23c7c5be685083318007c5a1420e53300b60023c7c5c568558421800975f1561083303e60025b8f22e561083318008f1f67c5a1420cc60023c7c5a1631003318009623c7c5c66850069763c7c5a156108321c008f1584208f0f02160023c81db3685584218008f1f1701583307660023c7c540420cc0f18008f1f1749583b88f60023c781a1420cc0858008f1f16c558420cc6
  | 6, 1, 2 => 0x23c8b558420cc0f1a3c7c5d0561083307670023c875f1685493318008f2187c5a1560c860023c891ed685083318008f1f1685583301a60023c7c5b5685581d98007c9a1561083300a60023c7c5e0420cc0f18008f1f1685583a88f60023c68508330ac0858008f1f1685584c0cc60023c7c5a1420cc1818009763c7c5c65610860023c7c5c66855e4218008f1f1685584202b6
  | 6, 1, 3 => 0x23c811f1685584218008f2187c5a1630cc60023c7c5a1639584218009623c861f1719a16002588f1f1685083158008f1f1685584a47660023c8cdc6685584218008f2277c5a1420cc68f1f168558420cc115e639763c8b958420cc700258861f1684cc02d80093df1685583e8cc60023c8d1b3685584218008fdf1685083300360023c7c560420cc0d98008f1f168562330766
  | 6, 1, 4 => 0x1e968558420cc0018008f1f1685323305860023c7c5a1560cc13d8007c5a1561083100b60023c7c5a1560cc0518008f1f1685584208f60023c7c558420cc1c18008f218560f53303c6001a1420cc0840b0218008f2187c5a156ccc6002588f1f16f9a14218008f1f1719082cc5860023c7c5a1561392758008f1a1525083302160023c7c5e8684e43318008f1f16d1a1561086
  | 6, 1, 5 => 0x2588f1f1685003318008f1f171940420b360023c8921868544331a3c7c5a156100330587002588f1fa7c5a13318008f1a1561083300d6002638f218684cc1618008f1f16b958420cc68f1f168558420d9331c007c5a1560fa330046001f1420cc0f00b021a3c7c5dc685083305870023c851a1420cc1618008f1f1525083303c6002637a5a1560cc1d980093e3c7c5a1561346
  | 6, 1, 6 => 0x2587c5a1539003318008f2117c5a1560cc60023c861f1685705618008f218685583301a60023c7c1a1561083318008f1f168558330746002587c5a1629083318007c5c6685581d80b60023c7c5a1420e53318008f1f1685584accc6002588f1a1330760858008f1f16854b4208f60023c7c5a1579083318009663c7c5a1420c460023c7c5a1459083318008f1f1684cc1d8036
  | 6, 1, 7 => 0x23c8adf1420cc1618007c5a14208f1600b600218685583302102d8008f1f168508330476001f1685584d4cc02da588f1f1685083304270025a8f1f1685003318008f1f178d3c4208f60023c68558438cc0698009623c7c4cc1d83c6002588f1f1685080c18009623c861f1684cc6002638620d685583318008f23368558420cc60023c7c5d4685584218008f1f168508368586
  | 6, 1, 8 => 0x23c7c5a1561081358008f1f171958420c66002497c5a1420bf1618008f1f16855828863600258861f16854e3318008f207685082e05860023c7c5c6685875618008f1a1420cc0840860023c7c55843c3c0c18008f218719a1560216001f168587560cc02d8008f1a156108330726000008f1f1685003114008f1f17793c420cc60023c7c5c6685584d580097df16e9a1561086
  | 6, 1, 9 => 0x249819a1561082fd8008f1f1685665610860023c7c5083303c0218008f1f168558428cc60023c861f1719580f18007c5a1561344200b60023c68558420cc0498008f1f168558450cc60023c889f1685083318008f1f16d9a15610860023c7c5d2685493318008f1f1685584d0e46001f1561080f03002d800861f1560cc0f00b60023c7c5a1561083118009623c839f1684cc6
  | 6, 1, 10 => 0x23c771a1420cc0858008f1f1685081602b60023c7c5a1560cc0d58008f2066857b420cc60023c6858d390cc0858008f218725a1560cc690a3c861f168558331c008f1f175dd0561086002588f1f1685083218008f1f1685674208f6002588f1f16fda1421a3c7c5a1561083205870023c6851e420cc0858008f1f174958408cc68f1f168558420cc19dc008f218719b3685586
  | 6, 1, 11 => 0x23c7c5a1585083318007c5a1561392880b60023c7c5c6701584218008f1fa68558330216002638f2186854933180093df1685583307a60023c8a1f1685493318008f1a1560f53301160023c7c5a1330580698008f1f16854d420cc6002588f1f172da13318009763c7c5c64205860023c7c5a1420e43118007c5c0561083300b60023c8b993560cc1d9800949f168558420cc6
  | 6, 1, 12 => 0x1f16d5a15610802d8008f1f1719a15607660023c7c5a1560cc0a98008f1f1634e43303c60023c7c5a1561080c9a3c851a1561083307670024f7c5a13e8cc1618008f1f1479083303c60023c7c5c4685584218007c5a1560cc1d80b60023c68558400cc085800976187c599560cc60023c7c55839ccc0f18008f22e6d593561086002487c5a1561082fd8008f2187c5d0560cc6
  | 6, 1, 13 => 0x1f1685584a50802d800931f168558420cc60023c7c5a1501080ad8008f1f1561003303c6002588f2167c5a13318008f1fa7c5583303c60023c7c558420a40f18008f2047c5a14205860025d8f1f16ed584218009623c7c5cf684cc60023c87da151108331800961f168579420cc60023c7c5a158d583318008f1f1771083303c60023c8b99e561083318008f1f168558330786
  | 6, 1, 14 => 0x8f22468544420cc161c008f1f1685584e4fd60023c7c5a161d583318008f1a15608f0841a60023c560cc1d83c0858008f1f16850823c5860023c68558420300858008f218685583302160023c7c5a1561353318007c5a156108330026002467c5a1561083318008f2327c5a15610860025d8f1f171940421a3c7ddf168558420cc7002497c5ba685584218008f22168508330216
  | 6, 1, 15 => 0x23c7c5d0631083318008f1f1749583307f60025b7c5a15610823d8008f1f1685584d10860023c861b368558331a3c7e1a1561083305379023c7c5c668558421c008f1f1561080f03060023c861f1560cc0f18008f206685584208f60023c7c5d2561293b98008f1f16856d5610860023c7c5083a0cc0f18008f2217c5083303c6976588f22e7c508331c008f2187c5ad685586
  | 6, 2, 0 => 0x23c8c1f1685584218008f1a156108320216001f1685083300b00d8008f1f1685173304e60023c7c5c0561083318008f21a7c5a1560cc6002587c5a1420cc16d8008f20768558420956002588f1f1685704218008f1f1685083305069063c7c5a156108331c008f1f1685404208f60023c7c5a161ce433180098de9719a15610860023c7c5a1634cc2058008f20e68558330216
  | 6, 2, 1 => 0x9762d561083314007c5a1560cc0440b60023c7c5ad685583c58008f1cb68558330216002638a5a1561083318007c5a1561082fc0560023c7c5e06850823d8008f1f1685583307660023c815f168558421800961a1420cc0840b60023c7c5c66850800d8009623c7c5a1408cc60023c7c5a1561392898008f20e7c5583303c60025d7c5cf665583318008fe3c861f1684cc6
  | 6, 2, 2 => 0x2587c5083303c02d8008f1f168558404cc60023c7c5a1561063318008f20668558420a960023c7c558420c80f18008f1f168562420cc60023c7c5c6685580458008f1f16d5a15610860023c7c5a15a1083318008f1a1631083302160023c7c5a1560cc1d5800929f168558420cc6002588f1c6685080858008f1a1511083300f60023c8b5a15610823d8008f1f16857c2a4766
  | 6, 2, 3 => 0x23c8a9f168508331a3c7c5c6685584204670023c7c5a1420c41618008f1f1685584e0c860023c7c558420cc0a18008f1f1631083303c60023c7c5c665d584218008f1f1685584208e6002588f1f1719080f18008f1f168558440cc60023c73da1560cc0858008f1f172d583303c60023c7c5b8561083318008f1f1685584a50860023c7bdc66855842180098e5d861a1560cc6
  | 6, 2, 4 => 0x23c7c5cf560cc0f18008f1f1685494208f68f1f1771a1420cc099c008f2397c5a1524cc60025d8f22d561083318008f1fb7c5a15610860023c7c5a1450cc1618009624d7c5a1420cc60023c7c5a1420cc155800002638ad58420cc5962428f1f168508331c008f1f16854b3307660023c7c5a1420cc10da488f1f1719a1561087002478f1f1719584218008f218685583d48f6
  | 6, 2, 5 => 0x23c7e9f1685582e98009263c7c5a15613560024980df168558421800935f1685583e8cc60023c7c5a15611923d800975f166558408cc60023c7c5d0561023318008f1f178d3c3307660023c861f1685563318007c5a14208f02c086002637a5a156108331800976587c599420cc6002588f1f1741083318008f2187c5a1528cc60023c861f1719582cd80095e3c7c5a1420cc6
  | 6, 2, 6 => 0x23c7c5a1560cc0458009623c685083302160023c865f1685584218008f22e719935610860023c7c5a1561392f18008f1a15c1584202160023c7c5c6684761618008f1a1571083302160023c7c5a1420cc00d80098e3c8ad58420cc60022e64d58420cc02d8008f224511083303c60023c86214685583318008f1f1719a1420526001f1684cc1d85802d8008f1f16858f560cc6
  | 6, 2, 7 => 0x1f16854e420cc00d8008f1f168590420cc60023c7c5bb685581d98008f1ef68558420cc60023c861a1330580858008f1f15c1584203c60023c7c5a1560cc28d8009623c7c5a123c7668f1f87c5c668558421c008f1f1685353305860023c7c5a1560cc1118008f1a1561023302160023c7c59f561083318009623c7c5ad685086001f1719a15610802d8008f1fd68558420cc6
  | 6, 2, 8 => 0x218685583300b0298008f1f1749c6560ee60023c68558420b80558008f1a15610833016600158420cc0f02102d8008f1f1561023303c6002498f1f1701584218007c599561083300160023c819a156135331a3c7c5a156108330467001f1749583b8cc02d8008f1f1719a1500766002586854e420cc0858008f1f1685083306e6002588f1f1420cc0f18008f1f168587330586
  | 6, 2, 9 => 0x23c86207685582e18008f1f1685584202f6002438f1f1685584e58008f218685583307d60023c851a1631083318008f1f1685083305d6002587c54e420cc0f1a5d8f1f1561083308770023c8ae187c558331800861f16855823c0b60023c7c5a14d10816180098e3c861a1560c860023c719584203c0858008f22b885f1420cc60023c7c5081603c0c18008f2187c4cc1603c6
  | 6, 2, 10 => 0x23c7c5a14e4a21618008f1f16a1a1560cc60025d66558420cc0858008f1f1685083305260023c74158420cc0858008f1f16dda15610860023c861f16857b3318008f1f170108330586002638f20468558421a3c7c5d26a958420cc70023c7e9a1560cc0458008f218841f1684cc600249861f1685582fd8008f1f1685583eccc6002587c5a1420cc0218008f1f16850823c086
  | 6, 2, 11 => 0x1f168558420cc02d8008f2187c5a15602b60023c7c5a1634e423d8008fdf1685083305660023c7c5b5685081618008f20670158420cc60023c7c5a14790823d8009623c841f1684cc68f1f1719c368558421c008f1f1685584990860023c7c5a1561082458008f22e64d58420cc60023c7c5a15610f3318008f22b839f1560cc60023c7c5a1330761618008f1a156108350186
  | 6, 2, 12 => 0x23c7c5a15d5584218007c5a165158420cc60023c7e9f16855823d8008f1f16855849d0860023c7c5a1615583318008f1f1685294205860023c7c5a1560cc2118008f1f1719a15610860023c7c5a15610834580098da1561083302368f1f87c5a156108331c007c5a15f1082a40b60023c819a1560cc1d98009763c861f17195860023c7c5dc6850823d8008f1f168521420a96
  | 6, 2, 13 => 0x2588f1f1709a14218008f221811f16850860023c7c5a1390cc1098008f1f1685583bccc6002588f1f1719082cd8009623c7c5a0420cc60023c7c5a1500cc1d98008f227861f1684cc60023e7c558420cc0eda5d8f1f171958420e47925f168558420bf23dc009623c7c5a13107660023c7c5a15610023d80096df1685583307660023c7c558420c00f1a3c81da1561082e08f7
  | 6, 2, 14 => 0x23c7c5a161d493318008f1f171d58420cc698e3c7c5c668540421c008f158420cc0f0216002588f1f1685323318008f1f1685584dd0860023c861a1524cc0858008f1f1749583b8cc60023c862047c5a15618008f22e64d4b420cc60023c6855823c760858008f1f1685584206c60025d7c59e561083318008f21d7c5a1560bc60023c6b5a15610808580096df16d5a1561086
  | 6, 2, 15 => 0x23c7c55823c760f1a5d8f1f1719584208f70023c8b5a1560cc1d98008f2187b1a1560cc60023c861f16855823d8008f1f1719a152d0860023c7c5ad561080f18009623c851a1420cc60023c7c5e0684cc1d98008f1a156108348216000008f1f16f9a142140098de9685083305860023c885f16850823d8007c5a152d083300b60023c861a1560cc0298009423c7c5a1420cc6
  | 6, 3, 0 => 0x1f178d3c420cc02d8008f1f1719584950860023c83a047c5a15618009623c7c5a14208c68f1f57c5a156108331c008f218685584b4cc60023c7c5d2671583318009623c7c5a1420c760023c861f1524cc0f1a5d9623c7c5a1400cc70023c7c5d3719a1561a3c8bdf168558420cc7002639623c861a13318008f1f1685583a8cc60023c835f1685493318009623c7c5a1420ce6
  | 6, 3, 1 => 0x23c7c5a15f10826d8008f1f16851d420cc6001f1719a14205802d8008f1f1561083301f60024f7c5a1630fa3318008f1f1684cc1601160023c839f16855823d8008f1a1561082ac2168f1f170da156108331e3c7c5a1561083309670023c7c5e37193c4218008f1f1561083302c6001f16855842ccc02d8008f1f1685584e4c260023f8f1a1420cc0858008f21e68558420cc6
  | 6, 3, 2 => 0x2588f22b7c508331800961f16850823c0b60023c7c5c6561082618008f1f16856e5610860023c7c5a1560f123d8007c5a13307602c0860023c7c5ca685583318008f1f16857c420a960023c891a1420cc17d8008f1f178d083306260023c7c5a1561083318008f1f168549330766002618f1f1685083318008f1f169d083305160023f8f1f1420cc0f18009523c7c5c6685086
  | 6, 3, 3 => 0x23c7c5a14f1083118008f1f168540420bf698e3c7c5a150108331c008f1f16850833010600258925f1685082fd8007c5c6685404200b60023c7c5c6659584218008f1f16f1a1561086002588f207685082e18008f21474158420cc60023c7c5a16310823d80093e0d7c5a1560cc60023c7c5cb6855823d8007c5bb685584200b60023c8c5f1561083318008f1f168558400c46
  | 6, 3, 4 => 0x23c7c5a1561083258008f1fa685583307160023c861f1685583118008f1a1561323302160023c7c5d3685583318008f21c7c5a1560cc60023c7c5a15f1083118008f1f1799a1560cc60023c7c5cf6855823d8008f1f168558420ad60023c7c5a152d083318008f1f168558398cc60023c7c5a1561080c58008f1f168558488cc60023c81deb685584218008f1c6561082cc216
  | 6, 3, 5 => 0x23c7c5a1420cc1a58008f224685444208f60023c7c5cc561083318008f1a15610834ccc60023c7c5584c8cc0f18008f1f16855842ccc6002588f1f1684cc0698008f1f178d3c420cc60023c8b993420cc161800976588f1f17190860026380da1561083318009623c7c5a14202b60023c87e18685583318008f1f1719985610860023c861f16d9a15618008f1f168558330646
  | 6, 3, 6 => 0x2638f218560cc0f18009623c811f16850860023c719a1560210698008f1f1719a15310860023c68558344210698008f1f1719a14205860025d8f1f173d583318008f1f175958420cc6002548f1f1685083318008f214561083303c60023c7c5a1560cc1998008f2187c5a1534cc6001a1560cc0841a02d8007c5a1420cc1600b60025d8f1f1719584098009624f7c5a13e8cc6
  | 6, 3, 7 => 0x23c420cc1603c0858008f1f16eda156108694e3c7c5c668558421c008f1f16855f420cc60024b7c5a1560fa331800961f1685083100b6002588f1f16850823d8008f1f1748ee3305860023c819c6685584218008f1f1684cc1d80860023c7c5a1524cc045800819a1561083300b60025b8b993561083318008f1f1685083305460023c7c5a15f1404218008f1f168558330346
  | 6, 3, 8 => 0x23c7c5a1478cc1d980093df1685584cccc60023c7c5a14e51e2898008f2187c5a123c5860023c7c5c6685404218008f1f1741583b8cc60023c8ad58420cc085800685584208f0840b60023c7c5a15610223d8008f1f168588420cc60023c7c5a6685083318008f1f1685584810860023c7c5a1560fe3318008f1f168567420cc60025b7c5c6685584218007c5a1501083300b6
  | 6, 3, 9 => 0x24f7c5d0560fa3318008f1f168508400c460023c7c5e0719a142180099a3c7c5a1420c46001f15610823c3c02d8008b5a1561083300b60023c6857b420cc0858008f1f1560ee3302760023c7c5dc684cc1d98007c5e0685083300b60024968558420bf085800961f16854e4208f69623c7c5a1400cc161c008f218769a1560cc60023c7c5c6561080058008f1f168558420906
  | 6, 3, 10 => 0x8f1f1685584d4cc23dc008f1f15ed083303c6002588f2117c5a13318009623c7c1a1420cc6002588f1f1684cc1d1800925f1561082fc3c696e3c7c5c668558421c008f1f1561082e43c60023c7c5a14e4e42a58008f207561082e03c60023c861f1685584d18008f1f16b5584208760023c7c5a1561081a18008f22d719a15610860023c7c5dc6d5a14218008f2187c5580f0306
  | 6, 3, 11 => 0x23c7c5a1560760c180093da1560fa3302160023c861c6685583d5800975f1665584208f60023c7c5d05610823d8008f2217c5a1330766002568f1f1685083318008f1a1560cc0841a60023c7c5a1531083318008f1f156108354cc60023c861f170158331800861a1560f53300b60023c7c5a1561043318008f1f1685083305860025d8f1c6561080858008f1a1561080ac216
  | 6, 3, 12 => 0x24f7c5583e8cc0f18007c5c66850802c086002588f1f168508311a3c7c5a1561083105870025b7c5a1561083318009865b7c5a1420cc60023c7c5a1569083318008f1f1560cc0f01a60023c811a1561080858008f1f1719a15250860023c861f16d5a15618008f20668558420cc60023c7c5584203c0ad8008f5a1561083302060023c7c5a15a9083318007c5a1525083300b6
  | 6, 3, 13 => 0x23c7c5e366108331800961f16854e420c468f1f168558420cc1edc0098e3c685583301160023c7c5a1560cc06d8008f1a1561083303a60023c7c5a1631344218008f2047c5584203c60023c7cdf1561083318009623c7c5a1428cc60023c685584208f0858008f2187c5c665d5868f1f16e9a1561082e1c008f2187c5a15612960023c7c5a1501083318008f1f16ada1561086
  | 6, 3, 14 => 0x2587c5a13307602d80098e187a5a1560cc6002588f1a1400cc085a5e8f1f1719a15610870023c87206685583318008f1f1685583207660023c7c5584208f0f18008f22d68558420cc600263885e9685083318008f2187c5a15248f60023c7c5a1400cc00da3c7c5ba6cda156108700265835f168558331a3c7c5d96cda15610870023c7c5e068508331a3c7c5d2560ee330767
  | 6, 3, 15 => 0x2588fdf1685083318008fe3c7c5a14208f60023c861f1684cc00d8008f218685583d4cc6002588f1f1400cc0f18008f1f1685583308360023c81da1561322e1a49909f168558420cc70023c7c5cb6d5a15618008f1f156108330886001f168958420cc0258009623c7c5a13307860023c7c5a1420cc2b18008f1f16858c330766002588f1f1719a11d98008f22468587510cc6
  | 6, 4, 0 => 0x23c7c55844508331a427c5a1561083308b70023c7c5ad561080ad800861f1719a15600b60023c8d9f1561083318009623c7c5a161ccc60023c7c5bb685081618008f1f168549420cc68f1f168558420cc125c009623c861a133021600263839e9685583318008f219861f16855860023c7c5a1561080b98008f1f16e9a1501086002588f1f1685353318008f1f1765a1501086
  | 6, 4, 1 => 0x2588f1f168534421a3c861f1685583304670023c891a1510cc1d98008f20a68544420cc60023c7c5a1420cc1718008f1f168558464cc60023c7c5a1561080658009623c7c5080f0306002588f2187c4cc0f18008f1f1719a14200860023c851a1560ee33180098de968558420c860023c7c5a15610832d8008f1f14f108330246001f1685083300b0218008f2187c59f560cc6
  | 6, 4, 2 => 0x2588f1f1701083318007c5dc685083300b60023c68558435083318008f1f1719a14790860024f851a1560fa3318007c5a1634e43300b60023c7c5a1561233318008f1f156112330336001f16851e420cc02d8008f22e77193420cc60023c7c5a1561083298008f1f16857e560cc60023c68558420c40858008f20868558420cc60023c7c5a1561352e180096e2e68558420cc6
  | 6, 4, 3 => 0x23c7c5e06eda14218008f1f1685083704c60025b8b9f1561083318009623c7c5a1330766001f168558400cc02d8008f1a1575083301c6001fa7c5a1560cc02d8009623c7c5a14e4a260023c7c5dc719a14218008f1f1561083103c60023e8f1f1719584218008f1f168570560766002498f206685584218008f2187c5a13305d60023c7c5a1590cc1d98008f1f1719a1634e46
  | 6, 4, 4 => 0x23c719a156076085800925f16857b420bf6002588f1f1685063318008f214685584208f60023c83df168558331a639623c7c5c6685087001a1560cc1d82102d8008f1f1695a1420cc6002588f1f16d5a14218008f22d6eda15610860023c7c5d5719a15618008f1f1719a15610060023c684cc160210698008f1f1685584c88f60023c7c5a1501394218008f1fa7c5c6685586
  | 6, 4, 5 => 0x2187c5a1560cc02d8008f2137c5a1560cc60023c7c558420b30ad8008f1f168581420cc60023c7c5a156ccc0458000023c841f1684cc5002587c5a1538cc1d9800885f1685083300b60023c7c5a1490e43318009623c7c5a14a50860023c819a1420cc1618008f1f170158420b86002638f2186855823d8008f22e86193560cc6002588f1f1685013318008f1f16855843c306
  | 6, 4, 6 => 0x23c7c5a1420cc0218008f1f1719581d83c60023c7c5a155d0833180098dee68558420cc60023c861f1719a15618008f1a1561353302160023c7c5a1561083158008f1f1741584d10868f2187e1f168558331c00976297c558420cc68f1f168558420cc15dc007c558330760f00b69723c7c5a156108331c008f2217c5c6685086001f1685584203002d80096df168508330586
  | 6, 4, 7 => 0x23c7c5a15a5082158008f22d685083305860023c861583303c085800839f1685583300b60023c7c5584d4cc0f18008f1f1685584206b60023c8ae047c5584218008f1f16b1a156108600263961e9685083318008f1f16f9a15610860023c7c5a15dd083318008f1a161d583302168f1f1719a156108109c008f1a14208f1602160023c7c5e1719584218008f1f168582420cc6
  | 6, 4, 8 => 0x23c8adf15610823d8008f2077c5a15010860023c7c5a1634e43318008f21868584560cc60023c685584d1080858008f1f161d583303c60023c8e9f1685083318008f20e7c5c66855860025d7c599560cc1d98008f1f16851e420cc60023c69158420cc0798008f1f1741583307660023c7c50823c580f18008f1f16855839ccc68f2337c5c668558421c008f1584203c0c0216
  | 6, 4, 9 => 0x23c7c5a1630e43318008f1c0561083302160023c7c5b24f1083318008f1f1755a1560cc60023c7c5a1561003318008f1fa7c5a1560cc60023c85df1685583318008f1f168558420a460023c7c5c66855840d8008f1f1765a1560f26001f168558420c802d8008f22e72d93560cc60023c7c5a1561184218008f1f1771a1420cc600258921f1685083318008f63c861a1560cc6
  | 6, 4, 10 => 0x23c7c5c66858c4218008f1a1560cc1d82160023c7c5cb719a1561a548f1f1719a15610870023c685584e4a20858008f2347c5a1501086001f16858c420cc02da3c7c5a1561083304b7002587c5c66850802d8008f218684f53305860023c7c5a15ed0823d8008f1f1561344203c60023c8e1f1685583318009623c7c5a13301160023c7c5a1420cc0998007c5cb685583300b6
  | 6, 4, 11 => 0x23c7c5cf719a15618008f22d781a1420cc60023c7c5a1561080c18008f2187c5a1560cc60023c7c5584e4a20f18008f1f179da1420cc6001f173da1560cc02da588f1f1685083304670023c7c5a1420e83318008f2217c5a1420cc6002497c5a1561334218008f1f16b5a15607660023c6d5a1561080858008f1f1685653306d68f2247e1a156108331c008f1f175da1561086
  | 6, 4, 12 => 0x1f168558430cc01d800891a1511083300b60025d7c5c66e9584218008f1f171958420306002587c5df685083318008f1f168544400cc60023c7c5b5561080f180093df1685583e88f60023c7c5a1560ae1d9a3c7c5a1561083304270025d7c5ce561083318008f1f1685082a44660023c861f16857c2a58008f1a1561294202160023c7c5a15608f0698008f1f1560cc1d83c6
  | 6, 4, 13 => 0x23c861f16854b3318009763c7c5584202b60023c7c5a1579080ad8008f1f16c158420cc60023f8f1f1684cc1d980093e3c7c5d0560cc60023c839f1685583318008f224719a15110860023c7c5a15610805d8008f1f1685584e4f260023c7c5a1560de3318008f1f1561103303c68f2337c5a156108331c008f1f1561294203c60023c7c5c3685584218008f1f16857b420a96
  | 6, 4, 14 => 0x1f168545420cc02d800961f1685083300b60023c7c5e4719a14218008f2187e9a1560cc60023c7c5a1560f13318008f1f168558420c860023c861f1685583258008f1f16fda1561086001f1685705610802d8008f1f178da1400cc6002588f1f1685082458009623c8b993420cc60023c7c5a1561033318008f2257c5a1420cc6976588f1f171958421c0099a3c7b5a1420cc6
  | 6, 4, 15 => 0x23c6855833021045800925f168558420936002187c5a13305802d8008f1f16853f420cc6002588f1f16850023d8007c5a1561023300b60023c68558420cc2298008f1f16858c420cc6002588f1f1719a14218008f1f16857b420c460023c861f178d3c331a588f1f87c5a1420cc70023c7c5cb685583318008f1a1420cc084036002637a558420cc0f18008f1f168558420d86
  | 6, 5, 0 => 0x23c7c5a15611b2098008f214685584d1086002588f1f1748ee3318008f1f1685583307760023c7c5a1420cc2198008f1a1560cc28c2160023c7c5083303c00d8008f1f168500330a960023c7c5a15611f42180098a3c7c5a1400cc60023c7c5a156d083318008f2187c5c66845860023c861a1524f5331a639623c8b9a1420cc7001c6685584202102d8008f1f1719a1561026
  | 6, 5, 1 => 0x25d7c5ba561083318008f21868558414cc6002588f2187c5a123d8008f1f177558420cc60023c7c5a1561374098007c5c6561080f00b60023c7c5de719584218008f1f1560cc0f01160023c7c5a15611a4218008f1f1719582cc7660023c859f1685583318009623c420cc0f0216002587c5c66854e4218008f2187c5a1330546001f168508330aa02d8008f1f173da1560cc6
  | 6, 5, 2 => 0x23c7c5a1400cc3118008f2127c5a1560cc60023c861a1560cc0018008f21b68558420cc60023c7c5d0560e4331a428f1f1719a15610870023c861f1719a15018008f20b68558420cc60023c851a1560cc1d98008f22468544420cc60023c7c5a1560dd1d98008f1f4561083303960023c8ca2b7c558421a3c7c5e369d58420cc7001f168558420cc1018008f2187c5bb685586
  | 6, 5, 3 => 0x23c7c5a1591083318008f223861a1560cc60023c7c5a1420cc095800901f1685583307360025d7c5c6665584218008f1f1719a15090860023c7c5d0719584218008f1f1685003305860023c7c5a15ed353318008f1fa7c5a13305860023c685583eccc0858008f1f97c5a1560cc6001f174158420cc02d8008f1f168529471086002497c5a1561352fd8008f1f1685083301d6
  | 6, 5, 4 => 0x8f1f16e9a1561082a5c008f1f168558408cc60023c7c5a1420cc0e18008f1f1685584204a60023c64d58420cc0318008f2247c5a1420c460025b7c5dc685083318008f1f168545420cc6002588f1f1685083318008f1f168558420cd60023c7c5a1560ba1d980098e0d68558420cc60023c684cc1d8580858008f1f1685705610860023c7c5e4685083318008f1f16855c420cc6
  | 6, 5, 5 => 0x1f16855823c7602d8007c5ad685584200b60023c7c55843ccc0f1a3c81dfc68558420cc70023c719a15610808580095a3c861f1684cc60023c7c4cc1d8580f18008f1f16855841ccc60023c68558420d10858009762d68558420cc60023c7c5a1420580c18009223c81da15610860023c861f1684cc1618007c5a14f5083300b6002588f1f16850031180068558420cc0840b6
  | 6, 5, 6 => 0x925f170158420bf69523c7c5c668540421c008f1f1561083300e60024d8f1f1749583318008f22b7c558330766976588f1f168508311c00961f16854e420cc6
  | 7, 0, 0 => 0x23c891a1561083302170023c68558420cc0840b7002428f1f168558420cc70023c7c5e9685583307670023c7c5a151108330587000008f1f1719584203c6002588f1f16859d420cc70023c7c5c668558420f570023c7c5a1561083305b78f1f168558420cc2e08f80023c7c5c668558330767000007c558420cc0f00b60023c7c5a156140420cc70023c7c5a1560fa3b8cc7001f168558420f53300b7002498f1f1685584208f7
  | 7, 0, 1 => 0x23c7c5a164d58420cc70023c891f1561083303c70023c7c558420cc0f00b70023c7c5a1561083305670023c7c5a1665584208f700000975f166558420cc60023c7c5a15611b4208f7000008f1f174158420cc6002588f1f16854e420cc70023c7c5a1561083306a70023c7c5a1420cc23c58793e3c7c5a1561083307688f22e7c5a156139420cc80023c7c5a1635583307670023c7c5a15610823c8b70023c7c5e068558420cc7
  | 7, 0, 2 => 0x23c68558420ee3302170023c7c5a156149420cc7000008f1a156108330216002637c5e968558420cc70023c7e9f1685583307670023c7c5a1561083305370024d8f1f168558420cc70023c81df1685584208f70023c8620d7c5a1560cc70023c861f168558330bc70023c7c5a1420dc3305870023c7c5a156134420cc70023c7c5a1561083e88f70023c7c558420cc0f03070023c7c5e3685083305870023c7c5a156139420a97
  | 7, 0, 3 => 0x1f168558420cc2fc0b70023c68558420cc0841a7001f1689a1561083300b78f1f16857c56108330468000008f1f1561083303c60023c7c5a165d58420cc7002588f1f1685083303c70023c7c5a156150420cc70023c7c5a1561083d4cc7000008f2187c5a1524cc6000008f1f16855823c7660023c7c5a156139330a270023c7c5a1420cc2a4587000008f1f16b5a1561086001f168558420cc02c0870025d8f1f166558420cc7
  | 7, 0, 4 => 0x23c7c5a1420cc1604e70023c7c5a156129420cc70023c7c5a156108350cc70023c7c5a156108330a67002588f1f168508330b878f1f168558420cc2e05880023c861f1685583307670023c7c5c668558420bf70023c7c5a15610833024798e3c7c5c668558420cc8002588f1f1685083302170023c7c5a156108330b070023c7c558420ee3303c7002478f1f168558420cc70023c7f9f168558420cc70023c7c5b568558420cc7
  | 7, 0, 5 => 0x23c7c5a156121420cc70023c7c5a164958420cc70023c8b9a164d58420cc70023c7c5c6685584f10878f1f168558420cc23c768001f1685584f1083300b70023c68558539083302170023c7c5a15612f420cc70023c7c5a1561083d0cc7002588f1f168558330767000008fe3c7c5a1420cc6002588f1f168508330a270023c861f168558330b370023c7c5eb68558420cc70023c81df168558420a970023c8b9f168558330767
  | 7, 0, 6 => 0x23c7c5a268558420cc70023c861a1561083d4cc70023c7c5a156108330b27001f1719a1561083300b7002638f1f1685584208f7000008f1f171958420b360023c8b9f164d58420cc7002648f1f168558420cc70023c7c5a1561083308970023c7c5a1561083300870023c7c5a1561083306270023c7c5a15a558420cc70023c7c5c66857c5610870023c7c558539083303c70023c7c5a156108330be7001f16857c561083300b7
  | 7, 0, 7 => 0x23c7c5dc68558420cc70023c7c5b968558420cc7001f16858d561083300b7000008f21468558420cc60023c7c5a163558390cc70023c7c5e9719a15610870023c861f1685583301170023c7c5a15611e420cc70023c68558420cc0f0217000008f1f1685584c8cc60023c7c5c668558420f27001f17a5a1561083300b70024f8f2187c5a1560cc7002558f1f168558420cc70023c7c5d2685583b8cc70023c7c5a156108330bf7
  | 7, 0, 8 => 0x23c7c5a1420cc1605370023c7c5ed68558420cc70023c8a5f168558420cc70023c7c558420cc0f02170023c8edf168558420cc70023c68558420cc288217002498f1f1685583307670023c7c5a1561393307670023c7c5c66858d5610870000098e3c861a1560cc60023c7c5a164d083305870023c68558420cc2e02170023c7c5a468558420cc7002588f1f1685083300370023c7c5a156155420cc70023c7c5a1420cc160567
  | 7, 0, 9 => 0x25d8f2187c5a1560cc70023c7c5a156108330a070023c7c5a15f158420cc70023c7c5d2685584208f70023c7c5a1561083accc70023c7c558420cc2883c70023c7c5aa68558420cc70023c885f168558420cc70023c7c5a159558420cc70025b7c5a164d58420cc70023c7c5b268558420cc70023d8f1f168558420cc7000008f1a1420cc1602160023c7c5a161158420cc70023c7c558420cc2e03c70023c7c5a15613c420cc7
  | 7, 0, 10 => 0x8f20768558420b860023c7c5a1561083c8cc70023c7c5c668558420cc70023c7c5a162d58420cc7002588f1f168508330b37000008f22b7c558420cc6000007c5a15610823c0b60023c7c5a1665583307679763c7c5a156108390cc8000008f1f1420cc1603c60023c7c5a1420f53305870023c7c5a164558420cc7002588f1f1685083307678f1f168558420cc1d85880023c7c5a156134420fa70023c7c5a156124420cc7
  | 7, 0, 11 => 0x23c7c5a768558420cc70023c861f168558510cc79763c7c5a1561083308f80023c861f1719a15610870023c7c5c868558420cc70023c7c5a1561083308270023c81df168558330767000008f1f16857b420cc60025d8f1f174958420cc7002187c5a1561083300b70023c7c5e968558420cc70023c7c5a156153420cc70023c861f168558390cc700000925f168558420bf60023c7c5a1560fa3307670023c7c5a15113c420cc7
  | 7, 0, 12 => 0x23c7c5a163158420cc70023c7c5e36853c420cc798e3c7c5a156139420cc8002588f1f1719a15610870023c861f1685583308f7000009763c7c5c6561086000008f1f1685584202b60023c891f1685584208f7002587c5a1561083300b70023c7c5a15610823c0b70023c7c5a156125420cc70023c8b9f1719a15610870024f8f1f1685584e4cc70023c7c5a163558420cc70022e7c5a1561083300b70023c7c5a1561083dccc7
  | 7, 0, 13 => 0x2668f1f168558420cc70023c7e9f168558420cc70023c68558420cc0842070025893e3c7c5a1420cc7000008f2047c5a15610860023c7c5a1561083b4cc70023c7c5c66e9a15610870023c7c5a156132330b870023c7c5d9719a15610870023c861f178da1560cc70025f8f1f1719a15610870023c7c5a163508390cc70000093df1685583e8cc60023c7c5ce68558420cc7002498f1f168558420bf7000008f1f1685583301a6
  | 7, 0, 14 => 0x24f8f1f1685583e8cc70023c891a156144420cc70023c7c5a1561083b88f70023c7c5a15f108330a970023c7c5a165958420cc70023c7c5a156108330637002408f1f168558330767000008f1f1685584208f6002458f1f168558420cc70023c68558420cc1d82170023c7c558420cc0f03670023c7c5a1420cc2fc5870023c7c5a14f108330a970023c7c5a156108330987002599623c7c5a1420cc70023c7c5a156108400cc7
  | 7, 0, 15 => 0x2658f2187c5a1560cc70025d9623c7c5a1420cc70023c7c5a156139390cc70023c7c558420cc2cc3c70023c7c5a166158420cc70023c7c5a156108414cc70023c8b9f168558420cc70023c7c5a15610e420cc70023c7c5a156108330857000009623c7c5a1400cc60023c7c558420cc1d83c70023c861f168558420cc70024b8f1f168558420cc70023c819a156108330bf70023c68558420cc2cc2170023c861f168558330a97
  | 7, 1, 0 => 0x23c7c5a15d958420cc70023c7c5a1561083303b70023c861f1685583305870023c7c5a1561083302370023c7c5a15f1083305870025f8f1f168558420cc7002498f1f1719a15610870025d8f1f168558408cc70023c839f168558420cc7002638f1f1685583307670023c7c5a1561083300070023c7c5c6685584e5087002497c5a1561083300b7002588f1f168558420cc70023c7c5a14f108330587001f1685584e5083300b7
  | 7, 1, 1 => 0x23c7c5c6685083305870023c7c5cb68558420cc70025a8f1f168558420cc79263c7c5a156108330058002588f1f168508390cc78f1f168558420e43305880023c7c5a1561083309e70023c8b9f16854b420cc70023c7c5a156108330187002587c5a15614e420cc70023c7c5a15614e4208f70023c88df168558420cc70023c7c5ba68558420cc70023c7c5a15ad58420cc70023c7c5d968558420cc7000009623c861f1684cc6
  | 7, 1, 2 => 0x23c7c5a1635083305870023c7c5cf68558420cc7002588f1f1685083308f78f1f168558420cc23c5880023c7c5a768508330587001f168558420fa3300b70023c7c5a1560fa390cc70023c7c5dc68593420cc70023c7c5a1560cc0841a70023c7c5c6685995610870023c7c5e968508330587000008f1f168558420c46002588f1f168544420cc70024f8f1a156108330217001f168599561083300b78f1f16855851108330588
  | 7, 1, 3 => 0x7c5a1560cc1d80b60023c7c5a156108330a87002588f1f178da1420cc70023c7c5a15610823c3c78f1f178da1561083305880023c7c5c668540420cc70023c81df1719a1561087001f168558420cc02c0770023c819f168558420cc70023c7c5d268558330767002077c5a1561083300b70023c7c5c668558420fa70024f8f1f1561083303c70023c7c5bb68558420cc70023c7c5a156147420cc70023c7c5a156108330017
  | 7, 1, 4 => 0x8f1f168558420cc2a45880023c8b5f168558420cc70023c7c5a156108358cc70023c7c5a1561082888f70023c7c5a1560cc1d87370025d8f1a1561083302170023c8d1f1719a15610870023c7c5a1561083e4cc70023c7c5a1561083301c70023c7c5a1561082e08f70023c861f168593560cc7000008f1f1719a15607660023c7c558420cc0f0397002498f1f168558420cc70023c7c5a15610823c2170023c7c5a156139420cc7
  | 7, 1, 5 => 0x23c891f1685583307670023c68558420e43302170023c7c5a15611b420cc70023c829f168558420cc70023c7c5a1560cc1d80b7000008f1f168587560cc60023c7c5a160d58420cc70025d8f1f1561083303c70023c861f168558524cc7000008f1f16850823c586000008f218685583302160023c7c5a1561083308b7000008f1f1685584d4cc690a3c7c5a1561083308f8002588f1f168508330a97002629623c7c5a1420cc7
  | 7, 1, 6 => 0x24f8f1f1749a1560cc70023c7c558420e43303c7002588f1f168508330c470023c8b9f1685083305870023c7c5a1561083e8cc7000008f1f1685584d10860023c68558511083302170023c7c5a156108330337000008f1f1561080f0306000008f2187c5583303c60023c861f168597560cc70023c861f1685583d4cc70023c861f1685083305870023c7c5a156108408cc7002678f1f168558420cc70023c7c5a166558420cc7
  | 7, 1, 7 => 0x8f1f1685583307660023c7c5a156141420cc7000008f1f1685584e4a260023c7c5ad685584208f70023c7d1f1561083303c70023c7c558511083303c7000008f1f170158420cc60023c68558420cc23c217002588f1f1685083305870023c7c5a1561083300770023c7c5a15d158420cc70023c7c5cb68593560cc70023c81df168558420cc70023c80df168558420cc70023f8f1f168558420cc70023c809f168558420cc7
  | 7, 1, 8 => 0x23c7c5a1561083308170023c7c5a156129420ee70023c6855d561083302170023c7c5e3561083303c70023c875f168558420cc7000008f1f1685584a5086002638f1f1719a15610870023c7c5a1561083304c70023c801f168558420cc7000008f1f16d5a15610860023c7c558420cc23c3c7002637c5a1561083300b70023c7c5a1560ee3307670023c78da1561083302170023c8d1f168558420cc70023c7c5a1560cc1d86f7
  | 7, 1, 9 => 0x23c7c5a15614e330767002588f1f168593420cc70023c7c5d268558390cc78f1f168593561083305880023c7c5a15610823c7670023c7c558420cc2a43c7001f168558431083300b70023c7c5bb685995610870023c861f168558330bf70000098de968558420cc6002408f1f168558420cc7002498f1f1685584e50870023c7c5a1561083307f70023c7c560561083303c70023c68558420cc2a42178f1f178da156108330248
  | 7, 1, 10 => 0x23c7c5a15610823c877000008f1f168558330116000009623c685083302160023c68558420cc1602178f1f168558420cc1605380023c7c558449083303c7000008f1f168508330036002498f1f1685083305870024e8f1f168558420cc70023e8f1f168558420cc70023c7c5d2719a15610870023c7c5a1561082cc8f70023c7c5a14e5083305870023c7c5a156108330a17001f1749a1561083300b70023c861f168549420cc7
  | 7, 1, 11 => 0x23c7c5a156108330467002518f1f168558420cc70023c861f16857c560cc78f2077c5a156108330158002498f2077c5a1561087000009623c7c5083303c60023c7c5a1561083b0cc7002588f1f1685083d4cc70023c7c558420cc1603c70023c7c5a15612c420cc70023c7c5a156108384cc70023c861f1685584f0cc78f1f168558420cc2fc8f8002638f1f168558420cc7002638f1e968558420cc7000007c5c6685584200b6
  | 7, 1, 12 => 0x23c7c5a1560cc2e07670023c7c5c6685584200b70023c7c5a15ed58420cc70023c7c5a1561083309f70023c7c5a1420fa3305870023c7c5a156108330b770023c7c5a1560cc1d8217002247c5a1561083300b70023c7c5a1561083307a70023c7c5a156108330b570023c7c5e168558420cc70023c7c5a1560cc1d83c70023c7c5a160158420cc70023c7f1f1685584208f7002488f1f168558420cc70023c7c5a166508330587
  | 7, 1, 13 => 0x8f22e64d58420cc60023c68593561083302170023c861f16858d560cc7000008f1f1684cc1d85860023c7c5d268558420cc70023c7c5a156108330a770023c861f17a5a1560cc70023c7c5a15610c420cc70023c7c5a1560cc2887670024f8f1f1685584208f70023c885f17a5a1420cc70023c861f1719a1560cc70023c81df1685083305870023c7c5a1561083301e70023c891f1719a15610870023f8f1f168508330587
  | 7, 1, 14 => 0x23c7c593561083303c7002638f21868558420cc7001f27c5a1561083300b70023c8a1f168558420cc70023c7c5a1561083305f7000008f1f1719a1561086001f168558420ee3300b70023c7e1f168558420cc70023c7c5df68558420cc70023c839f17a5a1560cc70023c8b5a166558420cc7000007c5a1561083300b60023c7c5a1420cc1604c70023c7c5e068599420cc78f1f16858d561083304280023c7c5a156132420cc7
  | 7, 1, 15 => 0x8f2187c5a15608f60023c891f168558420cc70023c7c5a1561083303e70023c7c5a1561083300b7000008f158420cc0f02160023c7c5a1561083300570023c68558420f53302170023c7c5cd68558420cc7000008f1f1749583b8cc60025d8f1f1685584208f7002588f1f168508330bf7002638f22e68558420cc7001f168558420cc02c0670023c7c5a1561083307370023c7c5c668558420ee70023c7c5a1561083309d7
  | 7, 2, 0 => 0x23c7c5a156143420cc7002588f1f16853c420cc78f1f1685584f108330588976588f1f168558420cc8001f168558539083300b7002588f1f17b5a1420cc78f1f1749a1561083302780023c7c5a15c1584f10870023c7c5a1561082fcb870023c7c5a1561083908f70023c7c558420f53303c7002588f1f168558400cc798e3c7c5a1561083302180023c68558420d43302170023c7c5a15613b420cc70023c7c5a156108330307
  | 7, 2, 1 => 0x23c7c5a156108330c870023c7c5a1561083304170023c831f168558420cc70023c7c5a1561083b8cc7000008f1f16857c420a960023c7c5a1561083306f7000008f1f168558420cc60023c891f168544420cc7002588f2187c5a1560cc7002588f1f16857c420cc7002638f1f1685083305870023c7c5a1560e03307670023c8ba187c5a1560cc78f1f168558420fa3307680023c7c5c6685585390870023c7c5a1561444208f7
  | 7, 2, 2 => 0x23c891f178da1420cc70023c7c5a167158420cc7001f168558420cc0f00b70023c7c5a14e51e420cc70023c7c5de68558420cc70023c7c5a15610838ccc70024f7c5a1561083e8cc7002588f1f17a5a1420cc70023c7c5a1560cc2cc7670023c7c5a1561083301a7002588f1f1719a1420cc70023c7c5e3685584208f70023c7c5a1561083300670023c7c5e868558420cc70023c7c5ee68558420cc70023c7c9f168558420cc7
  | 7, 2, 3 => 0x1f168558420cc2880b70023c8e5f168558420cc70023c7c558420cc2fc3c70023c7c5c668558420b870023c7c5e5719a15610870023c7c5d2685083305870023c899f168558420cc70023c7c5a1561082a48f70023c7c5c668558420217001f168558420cc2e00b7002588f1f16858d420cc7001f168558420cc0840b70023c7c5c6685584203c70023c7c5a167558420cc7000008f1f16854b420cc60023c68558420cc2fc217
  | 7, 2, 4 => 0x23c7c5a1561083302770023c881f168558420cc70023c7c5c968558420cc70023c685584f108330217000008f1f1719a14205860023c7c5a1561083cccc70023c7e1f1685083305870023c7c5c66cda1561087000007c5a1420cc1600b60025d7c5a166558420cc70023c891f168508330a970023c7c5d068558420cc70023c7c5c668558420a270023c7c5a15614e420cc7000008f1f178d3c420cc60023c691a156108330217
  | 7, 2, 5 => 0x23c7c5a1420cc1600b7000008f1f16eda15610860023c7c5584f1083303c7000009623c7c5a14208f60023c7c5a1561083f4cc70023c7c5a15610823c587002638f20768558420cc70024f8f1f1685583307670023c7c5a15c158420cc70023c6857c56108330217002498f2187c5a1560cc70023c7c5a15f558420cc7002588f1f168508400cc7002669623c7c5a1420cc70023d8f1a1561083302170023c861f1685584e4cc7
  | 7, 2, 6 => 0x23c7c5a156108330b870023c7c5e568558420cc79263c7c5a1561083308f80023c7c5a156108330157002588f22e7c5a1420cc70023c7c5a1561083302170023c7a5a1561083302178f22e7c5a1561083305880023c861f168599560cc70023c7c5a156117420cc70023c7c5a1561083303c70023c719a156108330217002588f2187c5a1420cc70023c7c57c561083303c70023c891f168508330587000008f1f1719a1501086
  | 7, 2, 7 => 0x23c7c58d561083303c7000008f1a1560cc0841a60023c7c5a156108330b67000008f1f1685083305860023c7c5b368558420cc78f1f168558420cc23c8b80025d8f1f168558330767002428f1f1685584208f70023c862077c5a1560cc70023c7c5e9561083303c70023c7c5a156108330a270023c7c5a161d58510cc70023c861f1685583e8cc70023c7c5c6561083303c70023c6858d561083302179623c7c5a156108330588
  | 7, 2, 8 => 0x8f1a15610823c2160023c876187c5a1560cc70023c7c5a1561443307678f2077c5a1561083308f80023c7c5c668558420767000008f1f168540420cc6000009623c7c5a1420c46001f168558420cc1d80b70000096df168558420cc60023c7c5a1560e4330767002538f1f168558420cc7000008f20668558420cc60025a9623c7c5a1420cc70023c7c5a164d584208f78f1f1749a1561083307680023c7c5a1420ee330587
  | 7, 2, 9 => 0x23c7c5a161d58420cc7000008f1f15610823c3c60023c7c5a1561083d48f7000008f22d68558420cc60023c861a156108330217000008f1f1781a1420cc60023c7c5a1560cc23c7670023c7c5a156135420cc70023c7c5ad68558420cc70023c7c5cf68599560cc70023c7c5c668558420b370023c7c5a1631083e8cc700263975f168558420cc70023c7c5a15613a420cc7001f168558420cc2cc0b70023c7c5a15e158420cc7
  | 7, 2, 10 => 0x98e5d8f1f168558420cc80023c7c5a15ed08330bf7002588f1a1561083302170023c861f1561083303c70023c835f168558420cc70023c7c5a1561083300c70023c7c5e3685583307670023c7c5a1561083300370023c7c5a156108330bc7002589263c7c5a1420cc70023c8b9a1561083302170023c6855843908330217002588f1f168539420cc70023c7c5a156108330b170025b8f1f168558420cc70023c7c5a153908330587
  | 7, 2, 11 => 0x2588f1f168599420cc7000007c5a1420cc02c0860023c7c5a1560cc1d8717002638f2187c5a1560cc70023c7c5a1560cc2a47670023c68558420cc084187000008f1f168549420cc6002588f1f1561083303c70023c7c5a156139420b870023c851f168558420cc70023c7c5a156108330207001f168558420cc02c0970023c7c5a156108380cc70023c7c5a1561083303670023c8b9f1561083303c7000008f218685583d4cc6
  | 7, 2, 12 => 0x2438f1f168558420cc70023c7c5a1420cc1602170023c7c5a156108330b370023c8adf168558420cc7002588f1f1685083e8cc78f1f168558420ee3307680023c7c5a145d083305870023c7c5a1420cc1603c70024f8f1f1719a15610870023c7c558420cc0f03b7001f168558420d03300b7002608f1f168558420cc70023c7c5a1561083307670023c7c5a156139420a270024f7c5a1561083300b70023c7c5a1560cc1d86d7
  | 7, 2, 13 => 0x23c8adf17a558420cc7002638f1f168558420c87000009623c7c5a13307660023c7c5a1560cc1d85870023c7c5a1561082fc8f70023c7c5a1420cc02c087001f168558420cc02c0a70023c7c5c656108330b370023c7c5a1561083308770023c7c5a1420cc2885870023c7c5a15610823c8970023c7c5a15b158420cc70023c7c5a166d58420cc70023c7c5a1420cc2e0587002588f2077c5a1420cc70023c7c5a15a5584208f7
  | 7, 2, 14 => 0x2498f1f1561083303c70023c7c5c6685584202b70023c7c5a15e958420cc70023c7c5584e5083303c700000861f1685583300b60023c7c5a1561083300970023c68558420cc0841c70023c7c5a156133420cc70025d8f1f1719a15610870023c7f1f168558420cc7002498f1a1561083302170023c81df168558420b870023c685584e5083302170025d7c5a1561083300b70023c861f1749a1560cc70023c7c5a1561083307d7
  | 7, 2, 15 => 0x1f168558511083300b70023c7c558420d63303c70023c68599561083302170023c7c5a15f1584208f70023c7c5a1561083301170023c7c5a156108340cc70023c7c5c668558420e47002598f1f168558420cc70023c7c5a1561082fca970024f8f1f168558420cc7000008f1f168508330086001f168558420e43300b70023c7c5a15613c4208f70023c8a2187c5a1560cc70023c7c5d0561083e8cc7000008f2187c5c6685586
  | 7, 3, 0 => 0x23c81da1561083302170023c7c5a164d583307670023c7c599561083303c7000008f1f1771a1420cc6001f168558420cc23c0b70023c892187c5a1560cc70023c7c5a1561083303970023c811f17a5a15610870023c68558420fa3302170023c7c5a156108330c27000008f1f16858d390cc60023c861f1685583300b7000008f1f16851e420cc60023c7c5c6685585110870023c7c5a1560cc1d86a70023c7c5a156108330517
  | 7, 3, 1 => 0x1f178da1561083300b70023c7c5a15610823c82798e3c7c5a1561083305880023c7c558420fa3303c70023c7c5a1561083309570023c7c5a1561083300470023c7c5ec68558420cc70023c7c5e9685584208f7002497c5a156108330bf70023c7c558420cc0f0337000008f1f168558400cc60023c7c5b5685935610870023c81da156108330b87000008f1fa7c5a1560cc60023c7c5a1561083300a70023c7c5c6685584208f7
  | 7, 3, 2 => 0x23c7c5a1420cc1d8587000008f1f168558420306001f168559561083300b7000008f2187c5a1560cc60023c7c5a1561083302b7000008f2217c5a1420cc60023c7c5a15f158420a970023c7c5a1635584208f70023c7c5e3719a15610870023c7c5a1561083309370023c81df1561083303c70023c7c5a15612d420cc70025d8f1f168558420cc7000008f1a1560cc1d82160023c7c5a167958420cc7002639623c7c5a1420cc7
  | 7, 3, 3 => 0x8f20e7c5a1560cc60023c7c5a162958420cc70023c7d1f168558420cc70023c811f168558420cc70023c7c5a156144420cc70023c7c5a15614b420cc70023c7c5a162558420cc70023c7c5a1420cc2cc5870023c7c5c668558420a970023c7c5a156108390cc70023c7c5a1561083304270023c861f1685583b8cc7001f168558420cc2a40b7000008f1f1560cc1d83c60025d8f1f171958420cc70023c7c5a1560f5330767
  | 7, 3, 4 => 0x23c7c5c6685584205870023c861f1685584208f7000008f1f172da1560cc68f1f87c5a1561083305880023c8e6187c5a1560cc700000961f1685083300b6001f168558420cc1600b70023c7c5a156151420cc70023c7c5a151108390cc7000008f1f168558420c860023c7c5e35613c420cc70023c7c5a1561083308f70023c7c5d2561083b8cc70023c7c5a156108388cc7002588f1f1749a1420cc70023c7c5a156135330bf7
  | 7, 3, 5 => 0x23c7c5a1561083309b7000008f1f173da1560cc6002588f1f1685584208f70023c7c5c056108330bf70023c7c5a1561083e0cc70023e8f1f1561083303c7002638f1a1561083302170023c7c5a158158420cc70023c7c5a156108370cc70023c8b9f1685584208f70023c87df168558420cc70023c7c5a15610823c8570023c861f168558538cc7000008f1f16858c420cc60023c7c5e368558420cc7000009623c7c5c6685086
  | 7, 3, 6 => 0x23c7c5a1561083307170023c7c5a1420cc160517002638f1f1561083303c7002588f2247c5a1420cc78f2247c5a1561083305880023c7c5c668558501087002588f1f1685083300b70023c7c5a156108330a97002628f1f168558420cc70023c7c5a1560cc2fc7670023c7c5e368508390cc70023c7c5a156558420cc70023c7c5a157558420cc70023c7c5a156108330bd70024f8f1f1685083305870023c851a1561083e8cc7
  | 7, 3, 7 => 0x23c861f1685583302170023c7c5a1561083304e7002658f1f168558420cc70023c7c5af68558420cc70023c7c5a1420e4330a970023c7c5a1561080f03070023c861f1685583303c70023c7c5a15e558420cc70023c68558420cc0841e70023c7c5a156112420cc70023c7c5a1561393b8cc70025d8f22e7c558420cc7000008f22468544420cc60023c7c5a156108330c678f2247c5a1561083300f80023c7c5a1561083306d7
  | 7, 3, 8 => 0x23c7c5aa685583307670023c7c5a1595583307670023c861f168558330a270023c7c5c068558420cc7000009623c7c5a1420cc60023c7c5a1561083305870025d8f1f1685083305870023c7c5c6685935610870023c7c5da68558420cc70023c7c5a15613c330767000008f1f1685705610860023c749a1561083302170023c861f168558330b870023c7c5a15cd58420cc7001f168593561083300b70023c7c5a156108330c47
  | 7, 3, 9 => 0x2588f1f168558420c470023c7c5a1420e43305878f1f1685584e5083306380023c7c5a1561394208f700000961f16854e420cc6000008f1c668558420216000008f2187c5a13305860023c7c5d2561083303c70000068558420cc0840b6000008f1f168558408cc60023c7c5a15f158330767002588f1f1685083b8cc70023c7c5a1561083300f7
  | 8, 0, 0 => 0x9263c7c5a156108331e3c7c5a156139420cc79623c7c5a156108331e3c8b9f168558420cc78f2187c5a156108331c008f1f1685584208f68f1f16858d56108331e3c7c5e968558420cc78f1f1719a156108331e3c7c5a15f158420cc78f1f1685584f108331e3c7c5a156108330bf70023c7c558420cc0f1a3c7c5a1561083d4cc70023c68558420cc085a3c7c5a164d58420cc7
  | 8, 0, 1 => 0x8f1f168558420cc2e1e3c7c5a1561083302178f1f168558420cc0f1e3c7c5a15614e420cc78f1f168558420ee331c008f1f168558420cc68f2247c5a156108331e3c7c5a1561083300b70023c7c5c6685584218007c5a1561083300b68f1f1749a156108331e638f1f168558420cc70023c7c5a1560cc1d9a3c81df168558420cc78f1f168558420fa331e3c7c5a166558420cc7
  | 8, 0, 2 => 0x2588f1f168508331a3c7c5a1561083305878f1f168558420cc2a5e3c7c5e368558420cc78f1f168558420cc23de3c7c5a156144420cc78f1f168558420e4331c008f2187c5a1560cc69763c7c5a156108331e4f8f1f168558420cc78f1f168558420cc2cde3c7c5a1561083307670023c7c5a1420cc161a3c7c5a156108330a27
  | 9, 0, 0 => 0x8f1f168558420cc6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e003f0f98000e738e339d00fc631c7318800707ff03c190003ff03ff01c03ffffffffff00ffff0000ffc000003ffffff
  | 0, 1 => 0xf000003ff01ffffffc0003ffff0000ffffffffc00000003ff00ffffffffffc03fffc000000000000ffff00003f003f003f8
  | 0, 2 => 0xfffc631c7318bfc0003ffffffff00001c7318bfc707ff03c19ff03ffffff07ffc0003ffffffff0000fc0f0643c0ffc0ffc07
  | 0, 3 => 0xffff000000003fffc00f0fc00fc00fe3c00003f003f800e3e003f0f980000000fc3e600039ce38ce740000038e339d
  | 0, 4 => 0xff1c1f00000643c0ffc0ffc070f03ff03ff01c3c0ffc000007ffffffffffffffffffc000000ff0000ffffffffc0000000000
  | 0, 5 => 0xfffc631c7318bfff18c71cc62ffffff03ff19ffffffc0003fffffc63000018bfc707ff03c19ff1c1ffc0f067fffffc0003ff
  | 0, 6 => 0xf0fc00fc00fe3c3f0000003f800e3e003f0f98038f800fc3e600e3e00000f98000e738e339d00039ce38ce74000e7000039d
  | 0, 7 => 0xffffffff003ffffffffffffff0000ffff003fffffc0003ffff0000000000003fffc00000000ffff0000003c3f003f003f8
  | 0, 8 => 0xf03ff03ff01c3c018c01cc020f03ff000f01ffc007ff03c190f03ff03ff01c3c007c003c01ffffffffffffffc0000000000
  | 0, 9 => 0x3e003f0f98000f800fc00600039c038ce74000e700e30050f007f007f00ffff18c01cc620f03ff007301ffc018c71cc62
  | 0, 10 => 0xf03ff00000003c00000000000003ff03ff000000ffc0fc0060003ff0000000000e700ffc0500000003ff000000ff00ff007
  | 0, 11 => 0xff03fffffffffc00ffff003f8ff03ffffff07ffc0ffc0fffff0fffffffffffc3ff003f003f80f1fffffff07c3c0ffc0ffc07
  | 0, 12 => 0xff1c031c7318bfc700ff03c19fffc631c7318bfc707ff03c19ff1c031c03003fffffc0ffffff0fc0003fffe3fffffc0ffc67
  | 0, 13 => 0xfc0f003c3f003f003f8f01c00fc00060000e7380339d00039ce38ce74000073803019ff1fff1fff01ffff18c700c62
  | 0, 14 => 0xfffffffc0fffffc707ff03c19ff0000fc0f003fc7003f00018ff0000000000003fffc000000001c1f0000000000003fffc00
  | 0, 15 => 0xfffffffc0fffc038f83f03fe6ff1c1fffffffc00707c0fc3e6ff1c1ffc7f1efffffffffffffffe3e003f0f9bfc7ffffffc1f
  | 1, 0 => 0x1c73003c3f003f003f8f0fc001c001800381800fc3e600e3e003f0f9803818001c062ff1fffffff07fc07f83ffc01e
  | 1, 1 => 0xfffc631c7318bfff18c000000ff00001c73003fff000700060ff0000000000003fffc00000000fc630000000000003fffc00
  | 1, 2 => 0x39c1c73e77fff1fc71cc7bfffc63ffffffc03f18f8e339dffffffffffffffc0e738e339dffffff1fff19ffff18fffffff
  | 1, 3 => 0x380000000000000380fffc7ffc7f1ec0381f381f07bffffff1fff19fc3fe707e3065fffc7f1c7f18ffffffc71cfff
  | 1, 4 => 0x3800000ff1f831f83e10000e700e039d00038003f0f98000e000e03840000000000000000e00000000
  | 1, 5 => 0xf0063e073e6800007380339900039ce000e77c00003f003f8000000e38ce7403f003f003f8000000e000e60000000000000
  | 1, 6 => 0x38e3398000380e38ce13fff18f8e3062000000e38c0000000000000000000000000000000e038e039c
  | 1, 7 => 0xe738e300000039ce000e60000e700e0384ff039c1c73188000e7380301900039c0000e74000e70000000
  | 1, 8 => 0xe38ce600000038e3000000380e380e700000038003980000000000000000e000e038400fc631c73188000e7000039d
  | 1, 9 => 0x39cffffe74000fff8fff9f00039cffffffc000e738e339d00039ce38c000000e7380039800039c0380e10000e70000000
  | 1, 10 => 0x3fce3fce7fffffff8e33ffffffff0000ffffc0e73ffffffff0000ffffffc000e73ffff9d00039ce3fcffc03ffffffffff
  | 1, 11 => 0xff1c1ffc0f067fc7e7ff03c1900039cff8fe743c0fff8fff9f0f03ff03ff01c000fff8e339d0f03ff03ff01c000e738fff9d
  | 1, 12 => 0xe3e00000f980380000fc3e600fc00fc00fe00380000003e000000000000000380000000000000000000003fc7e7ffe3f9d
  | 1, 13 => 0x3f0f980000000fc000000000000000000000000000000e3800380f9003818001c3e20fe01f000ff87c3f0000003f8
  | 1, 14 => 0xe3e00380e13ff8f83f03c1900e3e0000000000000000000000e00003f0f80000e000fc38400e06003f018bfc707c0fc019
  | 1, 15 => 0xe000000000000000003800380e1000707ff03c1900000003f0f9800000000000000e3e003f0000038f800003e0
  | 2, 0 => 0xe3e003f0000038f800003e000e3e000000000380000fc3e000038003f0e100000000fc00000e3800380f900380000003e0
  | 2, 1 => 0xe3fc03f0fffff8f83ffffffff0000ffffffc03ffffffffff00ffff03f0f98038ffc0fffe700ffff03f0ffc038f800fc3e6
  | 2, 2 => 0xfe3ff03fff9c3c0ffc0ffc0700e3ff03f0f98038f800fffe600e3fc03fcf9ffffffc0fc3ffffffff0000ffc03fffc0fc3e6
  | 2, 3 => 0x39ce38ce740380038003f800e0000000f80000003800398ffffe31ff3f9bfff18c71cc6200ffe303f0f9bfff18c7fcc62
  | 2, 4 => 0x39ce38ce74000e738e339d000000e3fc000038f838fc3fe00e3e003f0f98038f800fc3e600e39ce38cff4000e738e339d
  | 2, 5 => 0xe3fce38ce74000e738e339d00e3fc0000000038f838ff3e600e3e003f0f98038f800fc3e600039ce3fce74000003800398
  | 2, 6 => 0x39ce3fce740380038003f800e3e003f0f98000e738e339d0000000000000038ff00fc3e600e0000000f80038f800fc3e6
  | 2, 7 => 0xfc000003c0ffff0000700fc00fc00fe0000003f00000000000000000000000000000000e3fce3fcffc038ff00fc3e6
  | 2, 8 => 0xfc00e000e603ff0000ffc0700fc00fc00fe003f0000000000000000000000038003f003f800e000fc00f80000003f00398
  | 2, 9 => 0xf003ff03ff01fc0000000000000fc00fc00f8003f003f0039800fc00fc0000003f0038003f800fc000000f8003f000000000
  | 2, 10 => 0xf0fc00fc00003c3f0000003e0f0fc000000003c00003f00398f00000fc00003c380038003f8f0e0000000f83c00003800398
  | 2, 11 => 0xfffc00fc00fe3fff18ff003fafffc00ffffffffff003f003f8fffc00fc0ffe7fff003f003fff0fffffffffffc3f003f003f8
  | 2, 12 => 0xf0fc63fc00fe3fff18ff1cc62fffc1ffc0ffe7fff003f003f8fffc1ffc0f067c3f003f03ff8fffc03fc03fe3fffffff003ff
  | 2, 13 => 0xfc00e60000e738e339d00039ce38ce74000003fe3000f0ff80ff80ff3c3f003f003f8fffc63fc73febfff003f003f8
  | 2, 14 => 0xf0fc00fc00fe003fe738e339d00039ce38ce7403fe70000000f0fc00ff8cfe3c3f003f003f8f0fc00fc00fe0000e73fe339d
  | 2, 15 => 0xe3e003f0f98038f800fc3e6000000fff0003c3fe73fe33fdf0fc00fc00fe3c00e738e339df000000000003c3fe73f003f8
  | 3, 0 => 0xffe003f0f9803f0000003e000e3e003f0f9803ff80000000f0fc00fff0fe3c3f003f003f8f0fc00fc00fe0038f83ffc3e6
  | 3, 1 => 0xfffc03f0f98000e73fff39df0ffe0fff0ffbc3f003f003f8f0e3e003f0f9bc00000000000f0ffe0fc00fe3c3f003f003f8
  | 3, 2 => 0x3f00000000038e3000ff00000000ffc03ffffffffff0000000000000000000000000f0fffcfffcfffc3f003f003f8
  | 3, 3 => 0x3f0000000000000000000000fc000000000000fc000000000e38c00003fffc0003ff0000000000000000003f00000
  | 3, 4 => 0xf03ffffff01c3c0ffc0ffc070f03ff03ff01ffc0003ffffffff0000ffffffc03ffffffffff000000ffff000000003f00000
  | 3, 5 => 0x380ffffe10000003fffc00fffc63ffff18bfff18c71cc62fffc631c7318bfc707ffffc19ff1c1ffc0f067fc707ff03c19
  | 3, 6 => 0x39cff8ce74000e738ff39d00039ce38ce74000e738e339d00039c0000000000003ffff98000000ffff000000003fffc00
  | 3, 7 => 0x39cff8ce74000003f003980000000000000000e738ff39d00039ce38ce7400000000000000039cffff000000003fffc00
  | 3, 8 => 0xffff000000e73ffff9d00039cffff000000e738e339d00039c0000000000003ffff98000000ffff000000003fffc00
  | 3, 9 => 0xe3e003f0f9800000000000000e3e0ffff000000003fffc0000e3e003f0f98038f800fc3e600e3e00000000038003ffffe0
  | 3, 10 => 0x39cffffe74000003fffc0000e3e003f0f98000e738e339d00e3fc03f0f98038f83ffffe600e3e003f0f98000003fffc00
  | 3, 11 => 0xf00000000000003f003fffc00000000ffff003c3f003f003f8f0fc00fc00fe003f00000000000e3fcffffffc038ff00fc3e6
  | 3, 12 => 0xf0fc00fc00fe003ff800fc3e6f0ff9cffffff7c3f003f003f8f0fc00fffffe3c3f003f003f8f00000ffff003c3f003f003f8
  | 3, 13 => 0x39c000000000000000000000fc000000000038f8000000000039c0000000000003ffffff0000000000003c3ff83fffffe
  | 3, 14 => 0xfffff00000003c0ffc0ffc070fffff000f007fffffc0003ffffffff0000ffc03ffffffffff00ffff000000003f000000000
  | 3, 15 => 0xffff000000003fffc0e038400ffff0000003fffffc71cc62fffc631c7318bfffffff03c19ff1c1ffc0f0643ffffc0ffc07
  | 4, 0 => 0xffffe38ce7403fffc00000000039ce38ce74000e738e339d000000000000003ffff8e300000ffff000000003ffff800398
  | 4, 1 => 0xe3fc03f0f98038f800fc3e6000000000000003fffc0fc00000ffff000000003fffc0003e000ffff000000003fffc000000
  | 4, 2 => 0xffff03f000003fffc0003e000ffff000000003fffc00000000e3e003f0f980000000fc00000ffe003f0f9803f0000003e0
  | 4, 3 => 0xfffffc0000003fffc00000000ffffe3fcffc03fffc0fc3e600ffff0000000038f800fc3e600039ce38ce7403fffc0fc3e6
  | 4, 4 => 0xf0fc00fc00fe3c3fffffe33fdf0fc00fc00fe3c3fffff003f8f0ffff0000003c3f003f003f8f0fc00fc00fe3c00000000000
  | 4, 5 => 0xfffffffff01c03fffffffc0000ffff000000003f003f00000000000ffff00003f003f000000000000000003c3ffffffc3fe
  | 4, 6 => 0xffff0000000000003fffc0000e3e003f0f9803ffffffff9d00ffff0000000000e73ffff9d000000ffff000000e738e339d
  | 4, 7 => 0xff03ff03ff01ffffffc0003ffff0000ffffffffc0000000000f0fffffffffe3c3f003f003f800fffffffff9803fffc0fc3e6
  | 4, 8 => 0xff0000e38c003fc0000000000ff0000e000e63fc0000000000ff03800380e13fff18c71cc62ff00001c73003fc707ff03c19
  | 4, 9 => 0xffe3e003f0f9bff8f80000000ff000003f0003fc0000000000ffe0000000f83fc0000000000ff039ce38ce77fc0e70000000
  | 4, 10 => 0xfffc00fc00003fff0000003e0fffc000000003fc0003f00398ff0000fc00003fc0000000000ffe3fce3fcfffff80038003f8
  | 4, 11 => 0xff039cffffe77fc0e70000000ff0000ffff003fc0003f00000ff00000000003ffff83ffc3feffff9cff8cff7fff003f003f8
  | 4, 12 => 0xffffffffff003fffffff003f8ffffff03f0f9bffffff8e339dffffff0000003fff003fffff8fffc00fc00fe3ff8f83ffffe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61a025b06800096318611880048210c3108000303520140800012901250000092109241a800248400004200000009240a0
  | 0, 1 => 0x70000024a01ccc921000035f3300002490bdccc0000000257006dad6db56a001b6b52495080049296db528001b211b241a8
  | 0, 2 => 0x6648211c73189980000d348e26600001452189543037603c19550129912f045540002d268b1550000900a0441c04a40dbc07
  | 0, 3 => 0x444929ffff281100002db68a0706c84fc90fe1c00002d242f02261a027f0f988800009b42e611258ce38ce744400028a2295
  | 0, 4 => 0x99141600000643c09480928070b037b012501c2c0948000007776dadffffffdddb6b76dbf5f770000b6dabdddc0002492a57
  | 0, 5 => 0xee9042145218aab618c30c462aa916b012510aaad31800014aaa9042000010b74505a402819991c1f480506664d258000119
  | 0, 6 => 0xb0fc846c90fe2c2d21000035822a2c026d0f988b8f8096c3e622a2c00000d18449a528a239d11279c6184e74449a5000031d
  | 0, 7 => 0xccb6d6b6da6a2effffdb6d7ffbbdb7b6db5bdeeedb5800035fbb9252000095e23fffd24950888b6d60000423c2d212d243f8
  | 0, 8 => 0xe016b016700838018c018c020f025b000f01d74006e403c110d013b012f00434006c003c01ffb6d6b6daffffe494a492a57
  | 0, 9 => 0x22036027f0b98080d800d800611279c030cc74040c600c30050f007b006f00eba418c018c420f0273006301db8018c51cc62
  | 0, 10 => 0xf037b036f01c3c09480928070c037b036f000280dec0d940608037b0125000140ce40dbc05040129036f0000c0de00db007
  | 0, 11 => 0x7f037bb7ffbdde00deed6d6f05f037b936f05cfc0dec0dbe570f6fff6fff6bc3dbb59bb69af0f0f7f4b6f03c3c0dec0dbc07
  | 0, 12 => 0xee18031c5318b74600e602c11cc58231c3308330703d601c08cc18031803002fedffc0dbf5fb4b5ad036fd62be4dec0dbc47
  | 0, 13 => 0x440809d80f00341f213f241b8d01c04d800060449a7300331d11259ce18c664441073003019cf1b7b1b6f01fba610c600c42
  | 0, 14 => 0xdd3c9fd80f46774707f603c19dd181bd80f04774705b602819dd1012900a04621f6fd249508881c1f48050211124a7f6fca0
  | 0, 15 => 0xffbedfd80fd7d9aab27603f46ff1c1ffedfbfea8707dbb56eeff1c1fdc5f1ef75f6fff6fdb9dd71b2b5ba6c77474ff64bc19
  | 1, 0 => 0x4448211c7308383f211f241e8e0d8001c101808b01809bc2e622e1e025f07888b018011c062df1f7fdb6f07f487d936d801e
  | 1, 1 => 0xeed8631c7318bbb618c618c42eed8631c7318bbb6108714862ee9042104210a23f7bd24950888d86308210011124a5f7dca0
  | 1, 2 => 0x556eb51c73cf7ff71dc71cc7bffd863befbbde67618eaaa695eefdef7df77abbad739c719caeed96b1d7718bbb618cf3cce2
  | 1, 3 => 0x1002380200008200820380ffdc7fdc7f1eccf11f311f07befdb7b1f7f19f876c607c7065efd87b1c7f18ffffbdc71cf7f
  | 1, 4 => 0x24844000420000003820080cc3b833b83e10449e508e039d22238027d0f98008e008e03840002000200810008e00040100
  | 1, 5 => 0x1e24e7e0e3e68449273823399112694e080e75c09213d243f8112484e288e7441b213b243b8102484e080e60400002000210
  | 1, 6 => 0x21000000004096338e3398002388e38ce12aa452b8e30c2000108e38c2000000020820000001084104000409e138e039c
  | 1, 7 => 0x1102108208854009e738e318810279ce184e60009e718e138c66279c55565a8449e7304311911279c4104c74009e71041108
  | 1, 8 => 0x11279ce38ce74440c638e3295112794e388e74449a538a239d112694c208c74448e428e2395114a318e398d4449a5208231d
  | 1, 9 => 0x116fbdefbdef4449ef78eb79d11279ce79cef4449e738e339d11279ce38ce74449e738e339d11279ce38ce74449e730c331d
  | 1, 10 => 0x1327fce3ece7eeedf7b8e33dfbbb6d68208d7ddc9e73df7bff770210b6dabdd549e73df7bbd33279ce7dcffc45bef7bef7bd
  | 1, 11 => 0xdd1e1fda0f87774fe7f643d19552f9dfb8fe747c9fff8fbf9f1f037b836f85c649fff8eb79d0f27ff436f43c549ef78fbf9d
  | 1, 12 => 0x22e2c02490f988b82009b43e620ec846c90fa08382009243e02080000000900038200000100004000249028374fe7fee3f9d
  | 1, 13 => 0x22412027f0b980104809fc0a0000000024000001048004800020e3802790f908b838093c3e22de09b249ff86c3d2109243f8
  | 1, 14 => 0xe3e023a0e11578f8244a91100e3e0012040002090000000020e1a027f0f80018e809fc3a422c16027f038a6554d89fc0b9
  | 1, 15 => 0x22e2c026d0f988b09009b42e622a3c023c0f188a393529164e22824026d0b988a090009024600e3e027f0680838f8096c3e0
  | 2, 0 => 0x22e3e027f0f988b8f809fc3e622e3e00360d188b8f809fc3e622e3e027f0f988b0d809fc2e622e3c027d0f988b8b009b43e6
  | 2, 1 => 0x33e7f427f0ffddf8f82dfebf7778240b6dabdc8bbfb5bfd7ee22efed6ff5fb88b8fa49fd7e622e7e427f0fb88b8f809fc3e6
  | 2, 2 => 0x2fe3fb27fff9cbe0dec0dbe472ae3fb27f5f989b8fa49fffe623e3f827fcf9eefdfd89fc3ffbbb6d60240d7eabdfd89fc3ee
  | 2, 3 => 0x11679ce79cef4c392139243f820e4846490fa04192139243b8eefbe33ff3f9bbb698c79ce66aafbe32ff1f9bbb658cffcce2
  | 2, 4 => 0x11279ce3cce74459ef38eb39d004128e7fc280cb9f939fc3fe32e3e0a7f0fd88b9f919fc3ee31e79ce79cff4c69e738e33dd
  | 2, 5 => 0x11e7fce3ace74469f738e339d00e7fc41244208b8fa39ff3e622e3e0a7f8f988b8fa19fd3e61167bce7fcef4459a539b63bd
  | 2, 6 => 0x33e7fce7fcffccf9b539b63ff33e3f0a7f8fdcce9f738f33df338250824895c8b9ff19fd3ee22e6d466d0fb88b8fc09fc3e6
  | 2, 7 => 0x406c84fc906a12d294bf240a7406c84fc906a1012003f240a0400000900000001200120000033e7fce7fcffccf9ff39ff3ff
  | 2, 8 => 0x90fc84e880e621ff21129290f80fc846c906a203f2112001088090000000001c3b213f243f860e880fc90f8141b213f243b8
  | 2, 9 => 0xf091299125943c24002400250e0fc84fc90fa343f213f243b8c0fc84fc906a2c3f213b243f8a0fc846c90fa203f211b241a8
  | 2, 10 => 0xf0fc84fc90fe3c3f213f243f8f0fc84d800d63c3f213f243f8f0d800fc90bc3c3d213d243f8f0f080b490fc3c2d213c203d8
  | 2, 11 => 0xfbfed6fc90fffebf31bf243faf7fc84fedafffdff213fb6bfff5fc84fc9afe7cff213f243fff0fdadfdb5fe3c3f213f243f8
  | 2, 12 => 0xf8fce7fcb1fe3bb618ff3cce2fdfc9ffc9ffe7f7f25bf26bf9ddfc9fd80f467d3f237f27ff8fcfc87fc93fe3effb5bf243ff
  | 2, 13 => 0x516e94fe98ef5449e73ce339d116f9ceb8ce75012423fe70a0f0ff84ff90ff3c3fa13fa43fcfefce7fcf3febfbf31bf34bfa
  | 2, 14 => 0xf0fe94fc90fe247fe73ae339d91b79ce38ce7603fe71241108f0fd8cff9cfe3c3f213fa63f8f0fd8cfd94fe145be73fe73bd
  | 2, 15 => 0x62e3e0b7f0f988baf81bfc3e6404920fff0283c7fe73fe73fdf1fe94fe98ff7c6de73ce33ddf192109208957c3fe73f653f8
  | 3, 0 => 0xa2ffe46ff0fba8bfb11bb43eea2f3e027f0f9a03ff91248108f0fda4fff0fe3c3f213fb43f8f0fda4fdb0fe18baf83ffc3e6
  | 3, 1 => 0xa2fffc6ff4fb945bef3fff3bdf2ffe4fff0ffbcbfb13fb43fef2f3e0b7f0fdbca4902490256f0ffe4fdb0fe3c3fb13f243f8
  | 3, 2 => 0x49296ff52800124a7aeb480334929492595c01b6b5b6d5a80049294925000000000000000f3fffcfffcfffcffb53fb63ff
  | 3, 3 => 0x444929ffff2811124a76dbc00444800feda281110482dfe8a0440108f3ce201109212492908440000924a0010124a7f6d4a0
  | 3, 4 => 0x4f4b7bffff29d3c0dee4dbc070f4b7b4b6f01ddd24a7fffef7770000b6dabdd11b6b7fffda8444929ffff2811124a7fffca0
  | 3, 5 => 0x446ba9ffffe91112ca7fffea4eed96bffff38bbb618e79ec62eed96b5d7718b7574fffffcb9dd1c1fda4f0677574ff64bc19
  | 3, 6 => 0x516fbdffbdef445bef7bff7bd116fbdebade74449e738e339d006fbd492542151b6b7ffffb8544929ffffac111b6b7fffda8
  | 3, 7 => 0x556f9cffdeef555ba53fb6bbd556e94da4ac75559ef3dffbbd55279cf3cee75540842492a15446fbdffff6a1112ce7fffca0
  | 3, 8 => 0x64c929ffffb8155bef7ffffbd556fbdffffef555bef7efbf9d556fbddb6fc7555bef7ffffbd556fbdffffef5552ce7fffeb5
  | 3, 9 => 0x66e3e0b7faf999a0902492a4644ebe9ffff681132da7fffca022ebe96ff5f988b8f809fc3e600ebe9492540193a6a7ffffe0
  | 3, 10 => 0x77effdffffffddf2de7fffef777e3f0b7fafddde9f73cf3bdf22effd6ff5fb99bafa7ffffe666ebe9fffff999b2da7fffee6
  | 3, 11 => 0xf49000924a94313f6b7fffda8c4d929ffff283c3f6b7f6d7f8f0fc84fc90fe203f6b524950877effdffffffddfbff7ffffff
  | 3, 12 => 0xf6fec4fedaffa8bffb5bfd7eef5ffbdffffff7d7fa53fb6bfdf4fdadfffffe3d3f6b7fffff8f4d929ffffbc3d3f213fb6bf8
  | 3, 13 => 0x88ffff4925422236ded24940088fed6480042223cfc804810088b7de41044222249489240a08892520000003dbffb7fffffe
  | 3, 14 => 0x8fffff4b6f43e3e4dec0dbc078dffff492f426effffd24975fbbb6d60000d7e23fffdb6d5a888ffff492542223fffd249508
  | 3, 15 => 0x98ffffc925c6223fffdae978c88ffff4b25c33bbfffd75dd6aeeda731c7318b77ffff64bd19dd9e5fd80f0663ffffd2dbd0f
  | 4, 0 => 0x99ffffebade7667ffff2cb71d99ffffebade7666df7b8e339d999252820885623ffffaeb58888ffffcb2d42263ffffa69798
  | 4, 1 => 0xaaf7fe67f4fbaabcfc89fc3e6aa9252024091a23fffdbfd5a888ffff4b65422a3fffdb6d7e8a8ffff4925d2223fffdb6d5a8
  | 4, 2 => 0xaaffff6ff5fbaabfffdbfd7eeaaffff6ff5fbaabfffd2d974eaafbfb6ff5f9aab6dedbfd6e6aafff66ff0fbaabfb59bb43ee
  | 4, 3 => 0xc8fffffdb56a323ffff649508bbffffeffdffeefffffbff7ffbbffffcb6dd7eefcfca9fe3f7bbb7dee3ccf7eabfffdbfd7ee
  | 4, 4 => 0xfafed6fed0ffbe7fffffef7fdf9fed6fe98ff7e3fffff6d7f8f8ffffd925d63e3fffff6d7f8f8fed6fc90fe3e2494a400250
  | 4, 5 => 0xcfffffffff6bf33fffffffda8ccffffdb6f42333fffffffda8ccdb7bffff28333fb5bfb69a8cc9252924a003ebffffffd7fe
  | 4, 6 => 0xeeffffdb6fd3bbb6deffffee6eef3f2b7faf9b77ffffffffbdddffffdb6fc7777ffffffffbddddb7bffffad776df7bcf3b9d
  | 4, 7 => 0xff937b936f95ffedb5a492b5fff9252b6dabdffe494a492a57fcfffffffffe3f3fb5bfb6bf8eefffffffffbbbbffffffffee
  | 4, 8 => 0xff935af3ceb5ffe4d6b4d3a57ffb6d6f2caf7ffedb5b492b5fffb3d2b3caf5fff69ce79ee77ffda739e7b9dffe797f693e5f
  | 4, 9 => 0xfff3f2b7fafdfffcfca4dab57ffd372b7fabdfff4dca4daa57fff2d2b6dafdfff494adb6af7ffb7def3cef7ffedf7b4d3b5f
  | 4, 10 => 0xfffed6fedaffffffb5bfb6bfffffed6da4ad7ffffb5bfb6bffffda52fedabdfff694b692a57fff7fef7fefffffdb5bdb6bff
  | 4, 11 => 0xfffffffffffffffffff6dbf5fffdb7bffffbdfff6deffffef7ffdb7bdb6f95fffffdbffebffffffdeffdeffffffb5bfb6bff
  | 4, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffefbfdfffffffdb6fd7ffffffffffffffffffffffffffffefeffffff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 616 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 616 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 600 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_616 : ∀ i, 576 ≤ i → i < 616 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_616 : ∀ i, 384 ≤ i → i < 616 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_616
private theorem wjoin_0_616 : ∀ i, 0 ≤ i → i < 616 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_616
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 616 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_616 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 616 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 1 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 8 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 32 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok z5_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c5 : span (Z 5) 19 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 179 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 179 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 179 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 179 → Z 5 i = true := z5_m2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 32 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok z6_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c19 : span (Z 6) 32 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok z6_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c20 : span (Z 6) 32 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok z6_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c21 : span (Z 6) 32 672 = true := by decide +kernel
private theorem z6_b21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok z6_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c22 : span (Z 6) 32 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok z6_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c23 : span (Z 6) 32 736 = true := by decide +kernel
private theorem z6_b23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok z6_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c24 : span (Z 6) 32 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok z6_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c25 : span (Z 6) 32 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok z6_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c26 : span (Z 6) 32 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok z6_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c27 : span (Z 6) 32 864 = true := by decide +kernel
private theorem z6_b27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok z6_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c28 : span (Z 6) 32 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok z6_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c29 : span (Z 6) 32 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok z6_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c30 : span (Z 6) 32 960 = true := by decide +kernel
private theorem z6_b30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok z6_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c31 : span (Z 6) 32 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 6 i = true := span_ok z6_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c32 : span (Z 6) 32 1024 = true := by decide +kernel
private theorem z6_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 6 i = true := span_ok z6_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c33 : span (Z 6) 32 1056 = true := by decide +kernel
private theorem z6_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 6 i = true := span_ok z6_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c34 : span (Z 6) 32 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 6 i = true := span_ok z6_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c35 : span (Z 6) 32 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 6 i = true := span_ok z6_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c36 : span (Z 6) 32 1152 = true := by decide +kernel
private theorem z6_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 6 i = true := span_ok z6_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c37 : span (Z 6) 32 1184 = true := by decide +kernel
private theorem z6_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 6 i = true := span_ok z6_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c38 : span (Z 6) 32 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 6 i = true := span_ok z6_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c39 : span (Z 6) 32 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 6 i = true := span_ok z6_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c40 : span (Z 6) 32 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok z6_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c41 : span (Z 6) 32 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok z6_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c42 : span (Z 6) 32 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok z6_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c43 : span (Z 6) 7 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1383 → Z 6 i = true := span_ok z6_c43
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := range_split z6_b20 z6_b21
private theorem z6_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := range_split z6_b22 z6_b23
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := range_split z6_b26 z6_b27
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := range_split z6_b32 z6_b33
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 6 i = true := range_split z6_b36 z6_b37
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := range_split z6_b40 z6_b41
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1383 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1383 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1383 → Z 6 i = true := range_split z6_m2_4 z6_m1_10
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1383 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1383 → Z 6 i = true := z6_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 29 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 925 → Z 7 i = true := span_ok z7_c28
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 925 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 925 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 925 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 925 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 14 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := z8_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 1 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok z9_c0
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_b0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 10 := S_full.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744000688865280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000688865280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744000688865280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114006__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114006__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744000688865280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744000688865280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114006__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114006__k11

theorem PEqualNP.Outside.V_meta_114006__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365573944550536562574912630292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114006__k11.Seven.upper, PEqualNP.Outside.V_meta_114006__k11.Seven.lower⟩
