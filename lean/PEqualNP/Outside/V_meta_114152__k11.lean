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

namespace PEqualNP.Outside.V_meta_114152__k11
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
def goal_63 : Nat := 0xfffffffcffa0c000fffffffcffa0c000fffffffcffa0c000fffffffcffa0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 21), (5, 37), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [34, 35, 36, 21, 37, 14, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 21, 25, 49, 26, 50, 23, 27, 51, 21, 28, 52, 23, 30, 54, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [36331450275880, 36331348823586, 7778371898901, 12125248694286, 36378592028706, 36378693152804, 20947111784472, 21032640981040, 14435504885288, 24284116555800, 14435570557476, 12151018496526, 36340090542120, 12189236011544, 12176451769621, 14324272214030, 7791442007317, 7838637233444, 20938522372120, 36340088316456, 36378592027682, 14375811821589, 24245647190040, 7744196515854, 12176788566030, 36339837111832, 24331310732580, 14388696719896, 36314167521314, 12236733290536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 17
  | 5 => 282
  | 6 => 1890
  | 7 => 1050
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfec30205d64035ecc6501e7cc649e047b19bb269aff7b1b299a18fd898e2d5b752c0073650552b09405e41ef3f15dbb52e367cff19f69b3b14b5edb212f7375f073157c8
  | 5, 0 => 0x33234fe9329f6f5a3212957e316d7e2a311c284c3117db2530b4fb2c2fb1c5da2e34c3e22c40d3b52ba2fd4e2a00d64527d7402126a0a2f2251e19f124e39deb23fd4b272367f38322ebc4102172d9782168d34e210111c11fcacef91fc31d6c1f44884e1f14c67b1f139f521f12a88a1db9a1351ca40f641be27a6719a7b787190a317a1876fef217c6f08516aa4d4d15e68d47152f9aef148473b913ac90e712be37ef12b6d5f210b2a5060fdbf8460d013a140bea84250b77bd350b5492b109d86e59096fc0fc090d3fc608ee2e870895d5240660cea80547257e0524cb0403b51dbc034f1075030398b6030086590208b0e301fc1f6f01a1f4ad00da57b7
  | 5, 1 => 0x66e1a8f2654c635d647ec5136456e8686364554363076b8962531cc86212601d606381155fd9e9c25e56b7345cee7ac55ce551e85a6a6e3759fd137259916b3459913b725927943b5883b7bb583977d657bccbeb56dabce756ad325a5566029654fb6cbe529d716b52015e12515079bc4fb3ee284f6994234f29cdb14d278c124d260d7b4c8d8e094c655f864abd08af4907e94948ea7d82483e0266473db4f0470398284701dcc74563cc514500298e4296a57f41e2af2840acdd033f7683993e400e993cae9b063c5cbf843c3c27ee3bfb72ee3a6844a439c0728d3958b8ce389811ca38112dff37bad15e36522a833551fb3b34e1035c34203197336ad38c
  | 5, 2 => 0xb0b68054af500badae15097dac26f726ac1a0a43ab732be0a9df76dca905a175a86dd56ea858d3d5a84ab352a7754950a7533993a6514ce3a4ad6409a4158995a0b5980f9f50d3879e1a87e49d74a8b09d0835879c81411d9b9dc8a197a5a96d9563c19e943584a2916bde058fc3b2d78d0bc2288be8b39f8bcc6c4d8a5f763589a0bc1487df3d2b869a8cae85eac24b85c62bdf828600cd81e1f01481d4a82a8156d10080fb96ec7fad5bdb7e0612dc7dd7e3407d5c27de7c7b6bcc7c2e14667bda0d0878d53c7b77abfcaf7659f05b74451508737122597140f7b370101ca86f49b9b86f2439406ef2d6c56e4d4a246b56f85e69627d7e682ea30668025dd3
  | 5, 3 => 0xea4b23c6e94342bde88ab32ee727e803e667f866e3c3ff15e28cf92ee26e0930e1f291ffe1dedbc9e1528627e12cd983df0efc26d98dfcc5d8c458cbd8bffd1dd80b27c4d769ce4bd66c0203d661fbd9d2bad0b0d2b5681cd27e8dd1d1fc586fd0f0480fcfa94982cea392aecea0e012ce9bf037ccd544b2cc026e61cadbb340caba927bc9b746d5c6a7c7efc50eb80fc45106bcc3158424c1e7b20ac1d3374bc1c6d95ec0e147c6c061436cc0584e7abf06c7edbed2e895be72e73fbd93b5ffbcc4838fbcb6d387bc47cf28bc2cd059babcce74b9dea8fdb8fc4184b7d063b9b707c6a4b6874a2ab61b617fb579029eb525ee9eb4680342b33c2577b2f1ac83
  | 5, 4 => 0xff9d871bff80c455ff3a8b08ff047324fef64dfdfe0111d4fd68f87efcbe428afc84a2c0fad88dc0fa26129cf8219d0bf6a0dbf2f69f031bf63127f8f5c85b15f4dc4d35f46fac24f2f2f485f2f2dc26ef900c94ed6e3c04ed3f9180ecae48d1ec558534eb544963
  | 6, 0 => 0x87edc3e087600ac084de90c07fb97b207f238ae07e8fdfb07b3971307ad452907317183072c6d1f06fc084b06d8340c06ac1f1606aa83e806aa428206a973f706a0f18c05f8968a05d866b405d132ca05a0c98105518964053de0eb04e74cd204c8704804b2f78004acf974045dd3cc045a31c50413870c040f9ee504031eb703c8465603b633bb03521989033d4fa7032c26c1032bb4cc032653cf031cc44e02cf3d8b029909dc02931e600282d72b0276de4e02620266025e5084021bc78501dbd5b801d1a7a201cfc98501bb348101765b48015e878b0135d8f101339fc10110f0d100f0f7d200d2cec20083fc0b005fda4900276699001d606f00094a57
  | 6, 1 => 0x11647fb0112cf0ca1120eaba10db8f9d10b0d6d4108d6dfb107ccc2b105df8b210583fa8103642c110306e62102a083d101c01b70ffcef120f78671a0f3e842d0f3882430f24e2180f1d4f220eff6bfe0efb16280e7799c10e72c4850e62efad0e38b01a0e35ce700e1586060de3fee00de3c6b80dd920b80dbe9d660d8980780d73b5410d5989820ce0e7820cb592470cb26ec30c99dd980c8aade10c62c50a0c4f09050c4e1af20c3031440bed97cd0be385490bdb49890bce859c0bb5193e0aaa7d3a0a642bcd09e33d1b09b87a770980b12c095cae8a094735c209447f510935e1c208df58de08da930f08c24c0a08aec0ce0892d6c10890e91d088fc13e
  | 6, 2 => 0x195ba19d1939724f19098a7918f7901a18a57000184b8856183396281801d73117b577ad17a4fc3a177c84401768039c1766b2a617616bc017442904170f297b16f2b71316d2f6e416c82cb916b599cd1692fa081682720416764e001642b0ca163500e31631d0491627d0d115f978b815c7d8c515b3558a159fa24f1589fe21156585c31501900414fbe9f214e4897514b67c2e14a68a171456a98c1450c3d0144353ac1440bb0014390a691426d7f9141710ed1406885c13d56c2a137f9474133c75d612f4feb712e4520812dace4412be37ef128d22c3128c7367125b452f1257206612529928123d7664123aa32011f0853e11e323be117c6c9f1165b80e
  | 6, 3 => 0x227d7602225cc5752253b8b02251ff68224712a02225c94e220ed72c22094a8b220256a921d9f9f721c625b821bff3c421ad4121215bed4a2150b5152142ed05213a9b1920f75b5a20ee334f209e212c208757682079e931202873352012dee12001fb171ffca32d1ff5872e1fe8adaf1f92d0461f5043851f1208151f03ffb41f01a0ae1f0113411ef4fbe41eac8e6b1ea40c521e771d801e2b10ba1de9dcf51de485bd1ddb27851d9b67cf1d96888e1d793c9f1d6ac6a41d5b138f1d35b1b81d1b904d1cb981321c57ee821c37c9811c1389a81c0005191b3ea7541b3c56f91b24770d1ac90d1a1a00182819c2bfe6198e54c219801457195fc4ba195d11de
  | 6, 4 => 0x2a9b9dcc2a624a072a5da1ce2a348fdd2a10d2a929faa0ef29ee69cb29e98c4a29e3170329e1415e29b13d06293ab39028df5ed828c57cdb28c1097a28b0994228a600a2289db7bc287f88be287524372856925a282c00da27bc766a27a7444d27966615277100c2275a19cd2747c8d4273d8d5f271c0af926e44b2626c3059626c174ae26b7adad2686b2d4266c06c0264d853d262c23dc260700d325be15cd25a9f5f825a7cb8425939c47254d644325449d5a2512cf27250324b124fc642624ac95762418bf8f241148c523e1773223cb270a23c362392391042423844d182375690e2367f2b1233463e32332c8b52320390222ed074d22d07bdb22c9969a
  | 6, 5 => 0x331d4d4f32ce763632905c9632631be5323f48cf321213ce31fe0d0531f93b9e31f109a731eea58131edca9031c97665316ac36031445117313e1908312fa3cc30fbee6230f26b6130d9089d30cf848730cbe07c30a56afb309c702a30843acc306914e63058c065304c99cb2fdaeecf2fc59a5b2fbb95322f6977a52f53ef9a2f08af502f085c782eedf6b22ec5bb312e672da42e61a2d32e5ce8c32e34c3e22e1e3c662daa50022da6a7942d80fbe62d7c113b2d6cede02d15b2c82ccb393b2cab5dc82c6fcbe02c5f7a752c1706cb2c0dfd712bdc6d1a2bce28e12bacb5dd2ba593ef2b2d316e2b06d9a92affde8e2ae09e972add4adb2ac2e44e2abb4315
  | 6, 6 => 0x3ae911df3ae7d0a73adf412f3a7849183a3e870d3a0d2d5f39d94ba6399f79f5399be097398fafa6397c2e2339761b0f3974e3e63963151438fd527838ca7f2e38a4f2203882791f387ed2f3386754d3381b167138167ae6380a297437fb9b4d37f3088337bdf5e537a610c0378b21f737866f113751054e37334e0e372947ae370d76eb36c989cd36ba137536b918a336a75b3736a46877369da7503698c59b367ff6ad3649c639363250b43626a5f935bdf35535bd609135a90238359e05143571c98535676a72355c5a49353ea5f834dd53e134d3cd2334c590fd349cce1f34477e94343038db33bb8756339ae0f833905d713334e2be333277b333292e07
  | 6, 7 => 0x4618114d45f655d745ecefed45d1d18145b3bc37459636134572d42b455665ca452dd6fb452209ab44809a334444bb3743ce69ec43a44fc6437c8be1434afcaa430b758942cb120c42a671fb4232da254209a8fe41f6af7241d0b38c41cce2274195fe36417e354b41670288415e26f64158260c411f391140eb049540cf7eac40998d92406c5d244069bbff3fa6ae2d3f8917d63f6dc2573f4d2ac13f349da03f2cff073edba1bf3ecf576d3eb96c723e5889e93e3740d13e3495853e2197f13e1787fc3d75b7c83d192f863d0964093cdf4be63ca52f1e3c9b23ae3c998df33c7d3ccb3c73a5c93c631bf23c144d0b3bfb72ee3b819cd73b4051343b1828e5
  | 6, 8 => 0x4e51bb324e2f67324e2b86574e11a42f4def34be4dccafbf4da018084d9404604d6a632d4d5425494d4ed8184d4e38404d2cfd6a4d093abf4ce105324ccff76b4c4ec5324c41a5474c18075c4be611734bd252364ba3d5f54b86fea84b6a24814b69f9e04b6036db4b213aa84affe19c4aef72714ae52d904a9d18b04a7193ec4a423f4b49fdfc16497971f74974297e4948367349363034490a157348f4880a48dc2ce348becf094875bf9f4866a60f48554a58481a46ba47b015c247abf32c478537a34768e364476781d1476695b3475fb5234745c130472f1f1d470148f846ea8ed446d93eaa46c276fb469a7725466710ac4661748a465c2a004623e4c7
  | 6, 9 => 0x54a15171549a0f155485cacc546fa0ed5451683c5448f61754454ddb543736905415a57f541366c4540ce6b3540c696853da739953d9e84553d94a1b53c4437a5358e49b534612a752e5fe1d52e32a1152d83cd952c2bfe952aeeac65295d8ff526db96e5247eb0452384ea75230ad9d51d9883e51c8501851b4e80b5170c534515e6cf95149c4d650f19bae50ef708950d732fa50d0fdf250a658f4502fe96450282051501ff7e95018a23e4ffd24aa4fcbf4c84fc110ab4fbb12c84fb1818e4fa8ae874fa780704f9eaa684f5a5bb44f56bb034f4d4ca74f4337e44f3fb9f84f2ad7144efc39e04ed554144e9640f84e93893b4e800dbd4e7817e84e55ae65
  | 6, 10 => 0x5c6c73625c1ce2e75c1c8a2d5c1c1f025bbfac375b8cab0a5b6021595b419de15b0b15e75abdb0d15aba925b5aae4c025a9fccc95a73293c5a67f1405a57b7e95a38db5f5a1edad05a0242a659d783b559d5a08d5979cd845956c09e5948ee2a5948d5da59417320592ec8b7592e0344592bda1e5918e547591381dd58df13965890fe33581edb6c581235c857e4acff57d2d917578abe42577fa7ce57701574575a7dd15756148756b8adc2569dbf215694a49256934c7f5672e7af566162e956301aa3561c13c355e6934e55de840055d85f3c55d024dc55b4877655a79284557ba261556673e855664940550abdec54d6aa0e54d65d2a54d31b0054b5fefb
  | 6, 11 => 0x652113216518378f65116b22650e098b64e4416864cf1649649790ec648dba3964678459644ebeb6644cb14364394f1b642a547b6403955063ea524263ce05fd63a95cdc63767e4c6361f6766343286f62d7517862d04245627534ba626a2d94624a6bf461aa4e78615ffae861313ef861104d2d60e511ce60dfba3a60008e555ff654bb5ff46bb55fe2bf8a5fd341775fce5da45fbd69ea5fb4ab965f83559f5f7c0a1b5f634dc05f5e53d75f5e014b5f48d9705f2896395f23304a5ee1a3815ec9a9675e99ad0f5e885f865e4e28745e32b7215df0df425dc0b3195d9955205d6b6dd35d69a1635d4d5b135d19db805d0ada5e5d06d9565c8091a95c7e4343
  | 6, 12 => 0x6be2a0816bb0531f6b9577d26b8e682c6b56f85e6b50fa1b6b3bd1b46b1e85c56afa25aa6aed17256ab0add56aafcc266a937e0a6a7be9356a77798b6a60d4496a4084ac6a08248d69e439ed69d97a09699eb8cf69877c046981d8ec69627d7e695fe4d2692d3cc6692ce4c469121b33690ea34068fc363068fc125968f336c768d60ea468d3848068b18ed36899b2cf68719e196858d30f684f99756846f5ca6814245667ade17b67ab0e37679aee0e671e27a76710b3c06704624e67025b0466f62a33669194e7662d86e865ccf43a65c3b99765acf12965ab0aa865a6801c6592fe756581a161657d22846564cbee6560cf94654c635d65489c24652362f0
  | 6, 13 => 0x75db4fb375c9bd8f75b70d84758349f87561bf90755bad64750ac3d8750a9f4875033b5d74fb71a574cc0a5b74c1541f74b3d2c874650d0a741523d573c1b73e737be103736e90817362fa8572e4e7ad72a45890727e8ec57270a6507266c8cd722597be7206a3bd71f8f1c771b691eb71930be77186c0587178a3a4715b5fcd71571922713604d370e8ab1970caec667094df4c708a13e570778bd6705b80cb704b95256ffbabf06f8047b06f7dafcd6f0b8e696f0136706eab5bb86e9c42ba6e67fb316e3bd3816e1a0e3b6e0726606dc5ca206db828076db80caf6db1567c6d8ea1006d163e0c6d07e3fc6d047c6a6cccf6586c73f9c46c6352d66c02236f
  | 6, 14 => 0x7f6ebf8b7f432cc57f3d059f7ec62da27ec0d3d37e7129a27e6c50b17e685c9b7e5c28fa7e43fb347dfe098b7df672ba7df2ebf87de4a6ad7d36d36a7d24f7ed7d2293997ca64ce07c948efd7c8c76107c6b04577c696c817c6543ea7c0c76ca7c0231e97beb928d7bd557067bbcc2a87b4880637b4643357b12a20e7ae098ff7ad66d417abafbee7ab508717a9cfeb77a74ad4e7a33a75f7a2ddffc7a1b738279fd4a7279dcfad579cbbf4879baccb27981b3dc793c7825790614fe78ed8fab78eaae9c788e6d497875334a7801950377c9e2ae77b77db77730f7cf771adf5076ed538b76e3448f76dffcb676bfe6e576921639760d33a87601fb9d75f19626
  | 6, 15 => 0x86ee53f28661bed6863c4b93861b183485f987dc85e4d3c685c92b7c85a6dfa285a0a7a9859c4fc9859ba3a585972e5d859703a0858d40ba8587a68e855bc94d85306b1d85266f5f8521f79c85164c9d84d4a58184bd147584a4658f8427d92283da7b5d83d798bb83cd53da83cbef1f8398f88d8369ee1c833ea1778334154482f9f87c82e5648582d2062982b5cbb5827302848256b78f82435bd3821b434281f8d22381f7e2f181e036f781db440181cdeb3081ac586b81831c858115ff0681029ce380fb96ec80fb55b980ac3fbd809fa5f5808bda1d8082700e802683fb7ff578267feacf6f7fe42b567fdc51257fd69ac67fb6138e7f99808e7f8677f8
  | 6, 16 => 0x901c981a9008da148fb0175f8f4ff6308f4951688f42f14c8f124cd18ee7445a8eca88fd8ebfe1518e74c8688e57380e8e328f0d8e24b6c48e124cfe8e03bf888dbd9d078d9c7ce88d8afc188d827fa68d7d9de38d5612568d5331338ce7b9ed8cce3aa18cc53a928cc170658c6cdaab8c3243cc8c22ca0a8c1f30358bf354c18be8b39f8bdc89f78bcca44d8bbcd1228b7d14a98b67f2148b0dc3298b0d9f6e8aff8d4d8af03ffe8a90f3578a579df089e2b31789b7e9ab89867d5288a54dd5888d19cd8847cad2883bcfd187fe473587cc16fc87bb583487b7621e87b2772887a82b5187a215718799548b87613c02875f9e6c875c9fc48759805b87085e3a
  | 6, 17 => 0x9970388c996f2f4d994aaa6f9941429c993d5a91990f3f6698bb67c198547015984507759838bfd697f66f0a97eb23e597bcbf8d979dde0e973574c89728d2d096a3b84f969ade58967d50c89667176a962ced2c960ce6fa95f373c695f2c4f695c4bcf29569885d9551033e952d84f894eb0a56949861fc945f04c8945ed8439426f9e0940a0bbf93bf2c8b93a3241d93923913938889679387f31393248d5592f8097f92e3794a92c752d192b0cdd992ada2199294944c923b4d4391e3f23191d02bb991bec33e919d30bc9193c3f3918b802a9183b672917a4d8491760406916aa19a91544f28913376dd90f045d090dff35d9075958f90583bbe90539ba6
  | 6, 18 => 0xa34c049aa2f7c798a2d337a6a2845312a252df2ba24a1842a209da88a1c8336ca19e916aa188d53da1520cffa116c3ada109bfc6a0fc95f1a0e6f21aa0c0e1c5a07a0ca7a0570c04a05598a7a04686a99fd456449fc0eaad9fab89fc9f90bdbe9f6083199f5d440c9f5933989f4c8d889eccec0a9eb9419e9e7a808a9e687bc49e3889469dc063eb9d2edf449d204a039d098c519d07c8ca9ce8810a9ce4dd839cb62c479c88d9da9c64f7779c58eaf39c4fe18a9c3e1d799be5e6819bd032639b947de49b718e509b5d5b049b5960639b4e726f9b0c8a479afc5c499acf7e069aafbc649a9a17399a91fdfd9a8472b59a7eb7879a61b0119a6137be9a11fa26
  | 6, 19 => 0xac7be725ac3dd80eac385c2cac37cd3bac05f031abf3719aaba6a522aba085baaba04590ab9751ccab96558dab6263abab4eef17ab32ee62aaf3f215aaca9169aabbbd70aab6fb82aab09c49aa9e0b5faa6fb7cdaa4d5ccaa9f65c2ca9f38682a9e238aca9c5e82fa9a1f8a8a93f0c6fa8bef6f2a8677dbfa84515efa7af5e17a791a954a7876473a76714d6a76625afa7413c57a7402b2ea719dc19a710032aa6f02346a6dedfa7a6d91a4fa6d4cbb2a6d411dda6cf7934a6ba2feda6821a40a6402e78a630f9dba5eb7ddea5e78c65a5894032a52d92a2a4ec446aa4ba0a0da42185e1a4105ff6a406ac0fa3fa20aba3e19919a3c03731a383cd26a35f9fd5
  | 6, 20 => 0xb6043ba0b5a988f9b587f407b5532aa1b4ff49ecb4f3c0b6b4d3b8d7b4b5fce6b4909cdfb47eb3d7b4680342b4568036b4124c57b3d2d00eb33b6ccfb338479bb32c20e1b321bfb6b2ef5c37b2e55436b2d771ebb2c9f5a5b2ac420db285b0bab24e74b2b23e9c82b1acf4cfb19242abb18b9d34b1734f23b15941acb13bb3ffb1072594b0c28d96b0b59da7b0b208f8b0954e0ab07b80feb0655dbeb04949e8b043c4f8b032546bb01037e0aff18c23afbff875afbdf924afacd222af5121a9aef42069aecef14dae5f5ab6adf0db2aadd15b64ada1eb12ad788a9dad5e3b4dad41bf5ead3d4463ad1a4d52ad0896e6acf202e9acdd9c1bacb904a5ac9ed1a0
  | 6, 21 => 0xc07d2ccfc0703ce0c0507792c003e921bfd2d6c8bf818b26bf49e520bf2582a5bf17dff2bf176b9dbee49a65bea01cbabe934fb4be70358cbe4c855bbe4b7f02be43ef97be0a1de6bd9f0e1dbd9f050dbd336f56bcfc5e97bcbad3a3bca2df68bc82cd3abc811ed7bc75785abc0d4457bbdb6806bb9df1ffbb99999dbb20fe0dbb1e73e5bb1d02e4bb03698cbaed8d9bbae1668cbab9d668ba7213bfba69ed33ba5e10acba07fc03b9e5d7d3b9cb3344b9ae9075b91a9c7eb9111ea7b8dffdc6b8d98466b8b723fbb8749894b8139d58b7ed4b8fb7d870d8b7cd6d02b7b29f24b784a116b77ec32fb74203acb7041aceb6b3ec66b6a9ebddb678cda6b63efbf5
  | 6, 22 => 0xc90bced1c8f46d55c8d6c0e0c8aaa2a0c861adecc828ca87c826c13ac80121c9c7f0881dc7c0bca8c7b194f6c7af3e81c7aa896dc78f3582c73f404fc7261422c71c2625c719b06ec709aed7c6e1c14bc6e0ea3bc6b1f2e9c692d8d1c63b577dc631aee6c606effbc5cbebe2c5938cacc5935825c570937cc51487c6c4f8b4ddc4ce51a5c462f2bcc4573584c452bcf6c44b3c18c444b9b7c4300942c396df4cc396b020c386462ec34afc7cc300f68ac2f26ad5c2cf8e29c2a6c748c290f99bc2715381c26fd132c257d739c23c1fbfc2278493c1f999d8c183ea12c1778f6fc155cd02c13dd85fc1212a29c10baab8c104a0b1c0ca83e9c0a29196c08895f2
  | 6, 23 => 0xd2098f46d1f6bef8d1d895e8d19883dbd1926dd6d18fb7f8d18e0e53d189894dd17c0583d1729d00d1678902d15bca1bd15456abd1370472d1348cf6d123383dd0fec72ed069b8bfd046bf35cfd43243cf85801dcf764727cf468f73cf3c2a5fcf14380ccf08ffb0ceff9216ceace33ccea0ddaece9abd74ce64c7f7ce5abbf3cdfd96b0cdbf8c0bcd573a87cd4d26edcd19dcd5cd03c5cbccd6cac3ccd6a789cccbda27cc9b7c2ecc9b146acc6b76c8cc679555cc5fb16fcc3a7a0ecc22c925cc026e61cbd0e412cb9bbbe0cb8aba10cb6d6a53cb521ba7cb2e296ecb269dc3caf4afa6cade585dcac03323ca8ab1a8ca3d6618c9dda500c9d7e03fc9c73859
  | 6, 24 => 0xd9392a2ed90d3b3ad9026b77d8fdbd27d8f6c28dd8af0c8ed8997d34d88dc970d84718c9d833f3e3d8323b7ed801cf71d7ecf578d7cf16e2d7b1e63cd7a547b1d794942dd778a424d775e161d775d268d75d32d1d732f190d6f7dcf9d6f41cafd6e9ac51d6e942bbd6ae20bad677d6c3d66030a0d64e9b40d643a811d63f1363d634439fd62dfe99d60d5102d604e0bdd5ce376ed5c70b38d5becfc7d59a6537d5620d4dd52b32b5d5218509d4a79947d49a26f2d46c1991d43698b9d3ca4879d3c3ff33d3bfc934d3b30d2cd3988779d3218eabd3011eefd2ed4bbbd2e3fee8d2bb95c3d2a19f05d28779c3d27b0670d2594467d2534c70d24421bfd21c960a
  | 6, 25 => 0xe1e09a37e1c42e7fe1933521e190c29ee16d968be148ad8ce12d3c39e1091038e0d380e5e0c9d67be0c609b9e077b685e0580566e0506808e047c9dbe03b2f70e0055f76e0015e6edfb2d70adf7d60e7df580298df31e557df0a453fdebd7a25deba314fde4c9931de32a814de279771de1adeb5dde681ddddb835e9dd7c1569dd6c2f2edd3e035ddd2e1100dcf881addce83a72dcde9eaedcd8bc5fdcd025a5dc8c2deedc68c8a8dc509933dc404a56dc3bf838dc331ca6dc078996dbfd7f9cdbd0fff0db8b834bdb578244db126eefdb0cbae0db0ba4e8da9ed008da86b7b4da85435ada7cb18ada7b5f73da5e0d86da499a3bda45ffc3d99b76ead9984439
  | 6, 26 => 0xea5b756dea2e2300ea18acbfea0a409dea04092de9ffccc4e9ff0eade9fbbe01e9f56816e9cf6fdfe92ff9f7e8f85e2ae8ee5800e8a1a56fe894f86ce75ce978e75bcd1fe754bd06e73ffacae731a210e6e6fc24e6def4f1e6dc491ce6ae5d5de6a54f96e6a3e1f4e68f825fe689cb6ce6742d63e66b32cee65b3ebbe656946ae643407be632b7aee5d8ff68e5c9c5e3e5c42ea4e59f57d4e59f2db7e59bb830e598f35be546899ce5208276e50bb6ebe4d2f1c6e4c5bc9de4aedbe5e4162ea8e3cd2715e3433d8ae33ec67be33301d0e3120e08e303f5b9e2ddd790e298795de28233c5e26c401ce25fbd7fe235a5a9e224fbc1e21c3aa4e2044deee1fe0030
  | 6, 27 => 0xf28f741ef269d97af266f3d5f261284cf23bc34ff22bff2af21db613f2128b75f208b645f1f944f1f1f50eeef1ef3ec7f1d18543f1b37782f19d343af16f0b5cf1365899f118a607f0fdf4d9f0f24b23f0c74ca8f09f9de4f0452349f037184ef0026914efeea7d8efeca372efde14fdefd04255efbc91e9ef924ed6ef493bb6ef43da90ef102f1cef102adceec1b166ee8e859cee862914ee7f03c5ee65d977ee2db70dee1892baee086729edfae1cdedf6860bede2e58aedd0674eed1ce0b4ec993de7ec40473cec23eb2fec1fc9b0ebf69771ebedbbdfebc46f2cebbeb5daeb6d7619eb698929eb60b92eeb2b5246eb0ed36beaead4afeae300c0ea87845b
  | 6, 28 => 0xfb242862fb0411dcfac1ce00fab7042cfab00132fa4e3850fa407ab6fa0ed644f9ba6bfdf964ae18f945cee0f8f42195f8ea9930f8e35ce1f8ce71c0f8c43d05f8c23d90f8b6e0daf8aaeed9f88a61d5f8867918f86fda8ff85c44a8f83a78a0f821d21ff813c818f7f0a952f794ffadf790e048f786a4aaf7759eb3f73066ddf720ee6af719df12f6f17fddf69be126f65f748ef6561caff641f30df633852ff629cceaf61a6ac5f60e5294f59df86ff58341b2f55a79e4f5170febf50dd10ff50128d5f4e73e58f496cb4af48d90fff48d1ed8f486daccf4289207f428106bf3d68d79f3b8beaef38dfe05f38cd58bf32330cff2ef1263f2d60a2cf2ba8bba
  | 6, 29 => 0xffbed04cff995fd2ff6cf4caff63f199ff62afe9febdea76febcfa88fe7c009ffe4c734cfe40c84dfe1b79eefe08e54afdff2131fdfb2e21fdf889b6fdd331f3fdd2ea63fdd0f259fdb58106fd8ed468fcf7cf8afcd77fedfccb5bb4fc9d3e49fc606629fc2a9b04fc194883fbcba88afb872f22fb6b10b0fb607e87fb57f77cfb42761cfb37048d
  | 7, 0 => 0xf1d4f220ee46b7e0ec8db060eaedc2b0e7799c10e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0ac395b80ab417a50a4423ee0a37662809559fcd092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f707978f740758a4b0072cc77206fc084b06edc88306ac1f16068b88000675dea205fd5b980580a2f7053de0eb04d5ab2904c8704804b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f5274027df79d024753ff0232bda8021bc78501f2afb10143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1face0891e268b4a1dc4750a1d96888e1d793c9f1cbeb3591ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a44c5b71a3cac251a0381c218fbccf418723762184b8856182129ae16be2ba416a993be16a299131660a9ab15ecfb5014d5f4d614ba503714b33fef148099ea145da40e13d2224a13b45aae137a88fd13659f5c1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a6
  | 7, 2 => 0x2be958a62b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734299687c82962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d227624ed4271c0af926e9630d269d98d625f1c52f255e3d8d25449d5a2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca241148c523e17732233e2fb223068a0122e70b582284770822641004224712a021bdd8fa21bd913e216e0155216351582151742e20c46e7420bdcc172061d50f
  | 7, 3 => 0x3bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3ab4eac63a90ed8d3a8189a33a2c9a1338f8099238ed936338a530ae3882791f3800e7bd37f376e3378b21f73751054e3728610b3726a6e33702131136e93c0f369da7503626a5f935ee7aef35a0434c35847f2a3542839335092c4e3499b06f340c034a33cfe40333c9d70033c0338b33ab47e9337bd49d33645858332af0ac32fa1c9832dbd398328c7aad3237c454323545cd3221249f31fb38f831d4a15631c9766531b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d6758192d15b2c82cec9af42c7a8afd
  | 7, 4 => 0x4a13515249f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe4844a42a47cd49bb47b89e9c479702754769b0084745c13047262b3a470a126f46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed0453133a9452209ab443626984421c37643839dd5437ad2c4434afcaa4318d0d442d74538425f623e41f7bc0441d1bbf6416bc30e4131bcee40cf7f42405b27603fe5749c3fcbe0843faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a20
  | 7, 5 => 0x5acdc93c5ac0007d5aa9db335aa1e07d5a9fccc95a57b7e95a2630c359f055ac598009fc592ec8b758f343c758c48c98589acb7d584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e956447cf1561c13c355e5e14755de84005597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f1530589cf5283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e509dca56507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e9640f84e81372a4e2b8c134e0075444def34be4cf333df4ce293504c7f67984c2c42b44c06b8254b238a544afeec724a3abaf4
  | 7, 6 => 0x69312ed568d384806899b2cf68085fc3673363ea672bcafc6710b3c06645b3a5662d86e865fdd91265ea6b2765d4c13e65cf800f65b1cc9d6592fe7565440bea64de2bae648dba396424cfef6403955063e804d863ce05fd62ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fe2bf8a5fd341775fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e75f30c5e4e28745e3d3ec55e32b7215e23e5ff5e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de1
  | 7, 7 => 0x7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b92217925775678ed8fab78e5caf778d5a2f5788a0f2b783810287825282078247a4177c869c377a4d5ec7733446677161f9976d6d9ae765bb5537634d98b7608388a75a50a60758f9198755bad64753e177d751d4ba075033b5d74cc0a5b73cc3af873c9d6b47333f1ae7306f3a57220167d720dae277202970771dc8eb771c04099717442d67147ddb070caec66709395f4704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e69b79a6e67fb316d7bfd536d2c97716c1b06786bd916aa6b528ff76b51130e6a7a24be6a154a566a10869769d97a09698ccbd5
  | 7, 8 => 0x899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b879233e58786864c871cce6686e89b8e868fea9e865812738654e00085a4aeb38583242f856bdd2585678de28533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b7982c568298285997581e036f781c9af7b81752d298164d2ff8115ff0680a0c4e6804e352d800c08e37fc9e4ab7f1d799d7ed86a567ec62da27ec4ae837e584d187e26d7447df672ba7df19bd27dcd5ae67d9c6bf17d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157bbcc2a87ba446cd7b3afd9f
  | 7, 9 => 0x9ab8b7ce9a6b20e899eeea2499cf20bc99a208f7997ef51b997cdd4f9949cbf999330d2b98eb3ddb98c33da398c0fff498995e8e9847b04f983672d697f66f0a978f8c23977d3d9c9716e5d696f293b496dc2e2596d76d9f96a2744c961f70ec95fd810195267c5e94f982ed94f7acee94f0857b94eb0a5694c9b8e9945f04c893d864889387f31393248d559306df0193002bab922d4f2d9224dfdb91865312917853b291201bea90d6153c904ea41b9014d366900c538b8fb0175f8f8d75078f8d1c798f2ae6e28ee8e5178e2d73338dc45a808d69d10f8d5e72bd8cd412cf8ca504ad8c2ce74c8c2983ba8bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab
  | 7, 10 => 0xaaca9169aab824efaab6fb82aaa2ac27aa62649baa5c6920aa427bafa9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3c0adf6a33d1ad6a33b3f73a2c412e4a291472fa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda19e916aa1537116a13c7f5ea138e8c2a137a000a0ca0feca05598a7a0451f0a9fa82ea49f6e672d9f58456f9f4d40e79f47bbb29ee135369e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9cd679fa9cc9eb919cb62c479c88d9da9c467e799c172ec79b13b0519afd85b69afc5c499acb4d9c9ac7edde
  | 7, 11 => 0xbd1e4c92bca54e74bc770586bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b7604e59b74b3e38b74203acb6d677fbb6c4d658b676c421b665dce9b65a9a98b5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b32ec8b4b2c3e744b20d9da0b1ce9eb1b151fdb6b0e3d783b0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaed4c7cdaec04cbbae9f33ceae9abaf8ae7dab5fae5d2921adbee75dad78ba00ad4d1a65acfc9db3acfa5fb3abf8c158abd1ce00abadfb45aba085baab083cc7
  | 7, 12 => 0xce5abbf3ce1679b9cdffe65ccdf37e53cd974070cd10d5fecc576b08cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6d6c48fc5dfd410c5c1d921c55711b9c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec34a5386c32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0703ce0c0689cc3c021465fc003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bb
  | 7, 13 => 0xdc743a4adc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb8b834bdb44c7a0db399693db0cbae0dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d52b32b5d5067746d4d32304d4c31f21d4a036c4d4823c91d3c8b82fd37a265ed3460116d2d8c274d2cbfd42d2bb95c3d29d4c98d295d5b1d1fce127d1f6bef8d1f178f1d1729d00d14559c6cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccec24d60cea4683ace5e7691
  | 7, 14 => 0xebedbbdfebcf3f33eb734685eaf7c09eeae4bbcbeaddbe6fea3a2400ea18acbfe97bcb6ae909a3aee8f85e2ae8e3d4aae8937318e78db220e6bb6c5ce6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94e4bbaa12e4716d0fe3c2c3b4e3b8f07de3b4f0e8e3638e9fe334c597e30e0f1fe27d7739e26f020fe26bf825e235a5a9e1c42e7fe1933521e16a1d4de15485dbe148ad8ce1470e65e12d3c39e1077c27e0cf511de0655558e04f2be7e0015e6edf1e7feedeee27ecdeba314fde5fb41fde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dda8e490dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93
  | 7, 15 => 0xf978b0ddf9771726f91bc0fbf918b0a2f8e49492f8d00aecf8c7eac5f85def00f85d6e15f85c44a8f7d55f41f78bea83f76d0a1af738a0e1f6fa4ecdf6dedd7af6a2d07af672b767f62e76c6f529912bf5013eedf50128d5f4e98e04f4b826c9f48d90fff48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f24db3b8f226975ef2184e9af1ca359af1c331a0f1a5004df1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edb739eced80b709ed750da2ed66da21eced04d8ec993de7ec8750edec2db48eebfb57f7ebf69771
  | 7, 16 => 0xffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfdf88911fdb58106fd53b015fcf7cf8afcee17a1fcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa63ce06fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfd
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050500000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff0000000000aa00aa0000000000550055000000000000ffff
  | 0, 1 => 0xaaaaaaaa00000000aaaa000000000000a0a0a0a0000000005f5fffff000000005f5f5f5f000000005555ffff00000000555555550000000055550000
  | 0, 2 => 0xff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ffaaffaa00000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 3 => 0x5555000055550000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff
  | 0, 4 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 5 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff0055ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 6 => 0x50005000500050003333330033333300330033333333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff
  | 0, 7 => 0x5f00ff005f00ff005f005f005f005f0055ffff0055ffff0055555500555555005500ff005500ff005500555555555500550055005500550055000000550000
  | 0, 8 => 0xcccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa000000aa000000a000a000a000a0
  | 0, 9 => 0xff00ff00ff00ff00ff00ff00aa00aa00ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f0
  | 0, 10 => 0x303030333333333030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff00
  | 0, 11 => 0xaaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a05550555055505550505555505055555050505055555555505050505050505050303333303033333
  | 0, 12 => 0xf0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c
  | 0, 13 => 0xf5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0f5f0f5f0f0f0f0f0f0f0f0f
  | 0, 14 => 0x1515151515151515115511551155115511115555111155551111333311113333111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 15 => 0x333300003333000033003300ff00ff00330033003300330030303030f0f0f0f0303030303030303022aa22aa22aa22aa22222222aaaaaaaa2222222222222222
  | 1, 0 => 0x33333333cccccccc333333333f3f3f3f3333333333ff33ff333333333333333333333333330033003333333330303030333333330000000033330000ffff0000
  | 1, 1 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333333ffffffff
  | 1, 2 => 0x5550555055505550550055005500550054545454545454545050f0f05050f0f0505050505050505050500000505000004444cccc4444cccc4444444444444444
  | 1, 3 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 4 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 5 => 0x5577557755775577555f555f555f555f5555ffff5555ffff5555cccc5555cccc5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 6 => 0x5f5fffff5f5fffff5f5f5f5f5f5f5f5f5f5f0f0f5f5f0f0f5f5f00005f5f00005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 7 => 0x88888888aaaaaaaa8888888888888888888888880000000088880000888800008800880088008800808080808080808077777777777777776666666666666666
  | 1, 8 => 0xa0a0a0a000000000a0a0a000a0a0a000a0a08080a0a08080a0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa8888cccc8888cccc
  | 1, 9 => 0xa0aaa0aaa0aaa0aaa0a0ffffa0a0ffffa0a0f5f5a0a0f5f5a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000
  | 1, 10 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a0a8a88888a8a88888a8a80000a8a80000a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2
  | 1, 11 => 0xaaa0a0a0aaa0a0a0aaa00000aaa00000aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 1, 12 => 0xaaaa0000aaaa0000aaaa0000a0a00000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8a0a0a0a0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0aaa0aa00aaa0aa00
  | 1, 13 => 0xaaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa3333aaaa3333aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaa
  | 1, 14 => 0xaaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000
  | 1, 15 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaaa0aaaa0000aaaaaa88aaaaaa88aaaaaa00aaaaaa00
  | 2, 0 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000
  | 2, 1 => 0xaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 2, 2 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaccccaaaaccccaaaabbbbaaaabbbb
  | 2, 3 => 0xafafaaaaafafaaaaafaf0f0fafaf0f0fafaf0000afaf0000afaaafaaafaaafaaaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaffaaffaaaaaaaa
  | 2, 4 => 0xc000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbb3333bbbb3333bbaabbaabbaabbaaafafffffafafffffafafafafafafafafafafafafaaaaaaaa
  | 2, 5 => 0xc8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000
  | 2, 6 => 0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000
  | 2, 7 => 0xcccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 2, 8 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888cccccccc33333333
  | 2, 9 => 0xccccccccffffffffccccccccffffcccccccccccccfcfcfcfccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000
  | 2, 10 => 0xcfcfcccccfcfcccccfcccfcccfcccfccccffccffccffccffccffccff00ff00ffccffccccccffccccccfcccfcccfcccfcccccffffccccffffccccffff0000ffff
  | 2, 11 => 0xdddddddddddddddddddddddd55555555ddddccccddddccccdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f
  | 2, 12 => 0xececccccececcccceca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0a0e0a0e0a0e0a0
  | 2, 13 => 0xeeaaeeaaaaaaaaaaeeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececccccccccececececa0a0a0a0
  | 2, 14 => 0xeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaa
  | 2, 15 => 0xeeeeeeeeeeaaeeaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccceeaacc00eeeecccccccccccceeeeccccaaaa0000
  | 3, 0 => 0xf0a0a0a0f0a0a0a0f0a00000f0a00000f050f050f050f050f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeee
  | 3, 1 => 0xf0f00000f0f00000f0f00000a0a00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0f0f0a0f0f0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0f0a0f000f0a0f000
  | 3, 2 => 0xf0f0f0f050505050f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f00f0ff0f00f0f
  | 3, 3 => 0xf0f0f0f0f0a0f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0a0e0a0f0f0f0f0c0c0c0c0f0f0f0f0a0a0f0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a00000
  | 3, 4 => 0xf0f0ffff0000fffff0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0a0f0a0
  | 3, 5 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0ffff
  | 3, 6 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f5a0a0a0a0f5f5f5f555555555f5f5f0f0f5f5f0f0f5f55555f5f55555
  | 3, 7 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00
  | 3, 8 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0
  | 3, 9 => 0xfcccccccfcccccccfca8fca8fca8fca8fc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 10 => 0xfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfccccccccccc
  | 3, 11 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0
  | 3, 12 => 0xff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafefeccccfefeccccfeaafeaafeaafeaa
  | 3, 13 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00
  | 3, 14 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ffaaffaaff00ff00ff55ff55ff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000
  | 3, 15 => 0xff50ff50ff50ff50ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffff
  | 4, 0 => 0xff88ff88ff00ff00ff5fff5fff5fff5fff55ffffff55ffffff55ff55ff55ff55ff55ff5555555555ff55ff00ff55ff00ff555555ff555555ff550000ff550000
  | 4, 1 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0ffa0ff00ffa0ff00ffa0a0a0ffa0a0a0ffa00000ffa00000ff88ff88ff88ff88
  | 4, 2 => 0xffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000ffa8ffa8ffa8ffa8
  | 4, 3 => 0xffaaffaa00000000ffaaffa0ffaaffa0ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffa0ff00ffaaff00ff00ff00ffaaff00aaaa0000ffaafaaaffaafaaa
  | 4, 4 => 0xffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaaaaaaaaaa
  | 4, 5 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffafffafffafffafffaf0000ffaf0000ffaaffffffaaffffffaaffaaffaaffaaffaaffaaffaaff00
  | 4, 6 => 0xffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcccccccccccccc
  | 4, 7 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffaaffaaffeeffeeaaaaaaaaffeeccccffeeccccffecffeca0a0a0a0ffccffccffccffcc
  | 4, 8 => 0xfff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff0aaa00000fff0fff000000000fff0ff00fff0ff00fff0ff00ffa0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 4, 9 => 0xfffafff0aaaa0000fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0fff00000fff0fff0ffa0ffa0fff0fff0ffa0ff00fff0fff0ff00ff00
  | 4, 10 => 0xfffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcccccfffcccccfffafffafffafffafffafffaffaaffaafffafffaaaaaaaaa
  | 4, 11 => 0xffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff0000a0a00000ffff000055550000ffff00000000ffffffff000000000000
  | 4, 12 => 0xffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffaa0000ffff0000ffa00000
  | 4, 13 => 0xffff5555ffff5555ffff5555ffff0000ffff5555aaaa0000ffff555555555555ffff3333ffff3333ffff333333333333ffff1111ffff1111ffff0f0fffff0f0f
  | 4, 14 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0a0a0a0a0ffff8888ffff8888ffff8888ffff0000
  | 4, 15 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaaaaaaaaa
  | 5, 0 => 0xffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00
  | 5, 1 => 0xffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffffc000ffffccccffff0000ffffccccffeeccccffffccccffccccccffffccccffaacc88
  | 5, 2 => 0xfffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeaaaaaaaa
  | 5, 3 => 0xfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffff0000
  | 5, 4 => 0xffffff00ffaaff00ffffff00ffaa0000ffffff00ffa0ff00ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfcffffcccc
  | 5, 5 => 0xffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffaaffaaffffffaaaaaaaaaaffffff55ffffff55ffffff00ffffff00ffffff00ffff0000
  | 5, 6 => 0xffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccffffccccffffffccffff0000
  | 5, 7 => 0xffffffff55005500ffffffff50505050ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff00aa00aaffffffff00550055ffffffff0000ffff
  | 5, 8 => 0xffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff5f5f5f5fffffffff5555ffffffffffff55555555ffffffff55550000
  | 5, 9 => 0xffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0ffffffffaaa00000ffffffffaa00aa00ffffffffaa000000
  | 5, 10 => 0xffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc000c000ffffffffafafafafffffffffaaaaffffffffffffaaaaaaaa
  | 5, 11 => 0xfffffffff0f00000fffffffff0a0f0a0fffffffff0a00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeaaeeaaffffffffcccccccc
  | 5, 12 => 0xffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffaaafaaafffffffff0f0f0f0fffffffff0f0c0c0
  | 5, 13 => 0xffffffffffccffccffffffffffaaffaaffffffffffaaff00ffffffffffaaaaaaffffffffffaa0000ffffffffffa0ffa0ffffffffffa00000ffffffffff55ff55
  | 5, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xade8f9021c4bae967cd4b4b1699a3df34b968f871a44ba6997cd4b4b76997cd4b4ade99a3e0b4b9ea86814b4ba68f7cda44b16997cdd74b9ea66914b4b96a76914b4ba6a96914b4baea46914b4ade9982dd74b7a987cd4b4
  | 4, 0, 1 => 0xbc6a56914b4
  | 5, 0, 0 => 0xade8f849f3690a16002ca98df36914b5002cc98df37194b5002b752ccc13c2a5002b78adf36914b5ade63872046914b6002b7a3e1c795a45002b798df352cd15002b798e0b75da45002b798e4d6214b5002637cd4b330155002b798df352cb35002637b1a452d095002e598e1c6914b5002b7a92126914b5002e5aa6146914b5
  | 5, 0, 1 => 0x2e7aa1a452cc95002c69cdf36914b5002eb961f36914b5002c5a66637cd4b5002f1a91a452ca15002b798e0b71d4b5002b798df3675415002cca5a637cd4b5002b798df352ccc5002f1a92786914b5002b798df36714b5002e7aa1a452ca15002b798e0b690845ade6383e046914b6002e5aa5a452cf85002f19c9f36914b5
  | 5, 0, 2 => 0xade63915f36914b6002b7a61f36294b5002e1b42987cd4b5ade617cda452ca16002b7985f3691465002b77cda452ced5002b798df3690b85002e5aa6296914b5002b798d8452d095002f1a91a452cc95002b798df3690c25002e7aa1a452cf75002f1b1a8f7cda45002b7a3df36903d5002b798e426914b5002b7a3e617cda45
  | 5, 0, 3 => 0x2f1a1df3691095002b798e4a60d4b5002b7a668f7ccc45002b7a3e126904f5002c598df375da45002f1ab2a46914b5002b798df36694b5002b77cccc0a8235002e5aa5a452d0950026382da452c155002cc97df36914b5ade637cd4b3301f6002b798da44248c5002b798e408714b5002b78adf352c685ade63955f352ce36
  | 5, 0, 4 => 0x2b77cda452cab5002f16914b424185002f1a91a4424845002a46914b424005002b798e0b6914b5002c598df3690845002b798df352c695002b798e0f6794b5002d898e36775095002b798df36917a5b32c198df36914b6002e7aa1a4424845002b7985f3691455002d6a2df3691095002f1b42967cd4b5002b7a2a617cda45
  | 5, 0, 5 => 0x2f1abe8f691095002d498e36691095002b7981f36914b5002e5aa54b424685002b7985a452c4f5002b798d4b424705002b7849f36901c5bc6b7a65f36294b6002b798df37718a5002b798df3690ec5002e5b42a96914b5002b797e1c6914b5002c598df371d4b5002b798e0b691675002dfb42997cd4b5002e7985eb6914b5
  | 5, 0, 6 => 0x2b798e4d6ed4b5002f1ad1a452d095002b798e0b52c685002b77cd4b2d42a5002b76914b424525002e7aa2296914b5002b7aa6096914b5ade6d98df36914b6ade638e5f36914b6002b798e1b6914b5002b798df3680845002b779da452d095ade637cda452cd16002b798e0f691455002b77cda44248a5002637cda452c0c5
  | 5, 0, 7 => 0x2b7a92616914b5002e7aa1a452d095002b77cda44442a5002b7985f36814b5ade6393df36914b6002b798df3665435002b77cd9052d095002cca92636914b5002b7a3e637cccc5002637cda4424875001f36914b4242d5002b77cccc2102a5002f1a92296914b5002e1a624852d095002b798e486294b5002ecb96a96914b5
  | 5, 0, 8 => 0x2e5aa68f691095baeb7a65f36914b6002e7aa2206914b5002637cda452ca65002e5aa64052d095adeb57cda452ce26002637cda052c155002d8a2e36691095002c598df3691675adeb57cda452ce76002b77cccc3002a5002eeb9ea86914b5002f1a91a452d095002c598df36914b5ade637cd4b330a16002b798df362d4b5
  | 5, 0, 9 => 0x2b7a3e6382da45002f1a914b424685002e5aa631691095002c598df352c685002e198df37154b5002f1b42a46914b5002b7a9de56914b5002e7aa14b424685002e198df36614b5002b798df36814b5002b7a22637cda45002e198e48771095002b798e1c6f94b5002f1b1a997cd4b5002e7b42a86914b5001f352ccc0a8155
  | 5, 0, 10 => 0x2e998df36914b5002e1a61f37254b5002c59d1f36914b5002b7a660b63d4b5002b7985f3690845002cc98e1a6914b5002e5aa5a452ce75ade637cda452ccd6002b7a3e267cda45ade63955f352cc96ade6382da452ca16002b798d4b3304f5002b7a3e097cda45002b77cd4b3302a5002e7aa24752d095002dd98df36914b5
  | 5, 0, 11 => 0x2636914b424505002637cda4501095002e7ac6a8691095002b7a65f375cc45002e7ad5a452d095002597cda452d095002b77cd9a52c2a5002b798da44d5095002e56914b424165adeb57cda452cfa6002b798df34b9095002b798df367d4b5002b77cd4b338255002c898e1c6914b50028f849f3690155002c6a61f36914b5
  | 5, 0, 12 => 0xade637cdb36914b6002c598e0b6914b5002617cda452c155002f196df36914b5b9ea86914b424a16002b7a0e127cda45002f1a928f691095002f1a929652d095002c5a3e637cda45002b798df3330235002b77cda452c2b5adeb57cda452cc96002b782da452c2a5002b7a3e127cda45002b7a5a127cd4b5002e7aa28f691095
  | 5, 0, 13 => 0x2b798e0b6917b5adeb07cda452cc96002b798e0e6914b5002b798df34248e5002f1a5a787cd4b5002637cda452cfe5002f1a91a452d055002b7a96636914b5002e7aa235691095002e798e478d5095002b7a35f3690e75002e7ac1a452d095ade637cda452ced6b16637cda452ca16002f1a9283691095002b798da452c3f5
  | 5, 0, 14 => 0x2a86914b424035002b77cd4b4246d5ade637cda052ca16002b798df3681465002a96914b424045002e7aa1a452ce75002b798e496914b5002e5a3df3690e75002b7a3e127cc685002b798e486814b5002ebade8f7cda45002b7a3e637cda05002e7aa1a4515095ade8f92df3691096002b7985f36914b5002c5a65f363d4b5
  | 5, 0, 15 => 0x2b798df3681455002b7a666382d4b5002b7985f352c685002b77cda44e9095002c598da452c4f5002b798df3330845002c57cda452c2a5002b7a3df36911d5002e5aa5a452cc95002b7a3df36916c5002b798da452cdc5002b77cd8b52c2a5002b798df352cb55002b7a3df33302a5002e5aa5a452ca15002f1a91a452ce75
  | 5, 1, 0 => 0x2b77cda052c2a5002c598df36917b5002b7a3e407cce75002b7a65f36194b5002e798e196914b5002b798df3330c05002b798df376d2a5002e798deb6814b5002637cd4b4246b5002b798da452cb05002b798df3665445002e5985f36914b5002e5971f36914b5002b7a66097cd4b5002e76914b424175002b798df3691115
  | 5, 1, 1 => 0x2b798df3690ac5002f1abda452d095002e5aa5a4424845002b7a31f3691095002b7a3df3474685002b798da052c4f5002d698df3775095002637cd9652d095b1ac198df36914b6002de98df36554b5
  | 6, 0, 0 => 0xb72b7a3e637cda4425c00b42637cda43f0846002b78e1a44c9090a9800adeb57cda452d096ade637cd4b324a124dc00ade7b7cda439c846002b798df375da4351800ade8f9e9f3691096ade987cda452d09285c00ade637cda452ce76002636914b4244f055800addf3691334242a6002b798df36914b0edad0ade637cda452ca17002d0ade637cda4519800ade637cda452d006
  | 6, 0, 1 => 0x2d0ade637cddd52d800adeb1aa1f3691096002e7aa2636914b425800ade638ddf3691096002b7a0e637cd091a1800ade8298df36914b6002b7a66637cd8a52d800b42b798e317cda46002b798df3690ad211800b968f98df3691096002b798e407cd4b37d80098df36914b3c4156002b798df377d93425800ade638d6207cda46002e1a52637cd4b425800ade638a5a452c4f6
  | 6, 0, 2 => 0x2b798df352d051a1800ade9c98df352cc96002eeade637cda4515800ade637cdd7690a16002b798df36914b2a9ae7b86b798e4d52d097002b798df36914b389800ade8f7cda42842a6002b798e127cda452d800ade58849f36914b6002b798e4d6f58352d800b62637cda45f53e6002b798e387a5a4425800b62b7a2df3691096b06b798df36914b425c00bc6a47cda452d096
  | 6, 0, 3 => 0x2b798df352c6803d800ade638c5f3424686002b7aba637cda4425800ade63871f36917b6002b798df36914b34d800ade637cd4b470686002d2ade637cd4b1a1800ade8f98e477cd096002d0ade638d5f3691800ade637cda4210396002e798deb6914b425800ade637cda459ce76002b798e366914b425800ade637cda452d1b6002d098df3721a452d800ade637cda4424616
  | 6, 0, 4 => 0xade637cda452d0916dee598df36914b424a17002b79d1f36914b311800ade637cda45d14b6002cdade8f98df3691800bc6a498da452d096002f1a92586914b425800ade998f9f352d096002b798e1c6914b361800ade637cda452cfd6002b77cda45ece70a9800ade8f98da42844f6002b798df36914b039800adea8a3df3691096002637cda432484055800ade637cdd0691096
  | 6, 0, 5 => 0xade637cdbd6914b171c00b96638c5f3691096002b798df36917652d800ade636917b39c4f6002b77cda452d090a9800ade638ea127cda46002b798e357cd091a1800ade637cda4458236002c6addf36914b0a9800b3ab798df36914b6002d0ade997cd8f52d800ade7898df3690846002b798e4d60d4b39d800addf352d163302a6002b798df36914b009800b3eb798df36914b6
  | 6, 0, 6 => 0x2b798df36917b2f1ab798e297cdb56914b7002b798df3690a1211800ade637cdd7690c96002b7a3e63855f3691800ade63811f36914b6002b798df3690e71d1800ade638fdf352d096002b7aa5a452d09151ab798df36915c52d097002b7a3df3690c90a9ab798df36914b3249c7002b798df36754b425800ade636914b464426002637cd4b39c68055800addf37314b3242a6
  | 6, 0, 7 => 0x2b798dcc52cc913dab798df36914b424a57002b77cda452c930a9800b62638d1f3691096002b798df34d1091a1800ade636914b4244f6002b798e4d7bd4b425ab7aa1f36914b424a17002638a5a452cda055800adeafa3e63691096002b798e4d60d4b389800b1ab798da452c4f6ade637cda457d4b325c00bbae798deb6914b6ade6391df352d09285c00adea997da452d096
  | 6, 0, 8 => 0x2b77cda44ad090a9800b0ab798df36914b6002e1ade987cd4b425800ade9998df36654b600000ade637cd4b331400ade63931f352d096002637cda45ed09055800ade637cda452d106002b798df36914c425800ade6f7cda452c986002b798df36914b3c5800ade638a6046914b6002b7a3e63690c913d800ade637cda452d146002b798df36914b341800b9ecc98df36914b6
  | 6, 0, 9 => 0x2b798df369157425800ade637f5f3691096002b798da452c9313d800b42b7a3e637cc686002b79a1f352d09195800ade8f849f36914b60028b7cda452d09055800ade637cda4484846002c598df36914b425ab798df36914b424a07002b798e1c6914b369800b41f36914b0a8156002d0b06637cda452d800b42b798df3691456002b798e297cda45ed800ade8b7cda44a9096
  | 6, 0, 10 => 0x2b798df3690f5211800bc6b7a3e297cda46002b79d5f36914b425800adea9849f36914b6002e1b42637cd9552d800ade6391e357cd096ade637cda452d092c9c00ade637cdbd52c686002e7ade617cda452dab798df36914b4245a7002b798df3690b6211800adeb07cda452d096002f19e2587cda452d800bbab77cda452c2a6002b7a2e297cda452d800bc68f7cda4424156
  | 6, 0, 11 => 0x2e798e207ada452d800b1a637cda452cfc6002b7a61f36914b39d800bc6587cda452ca16002c198df36914b271800ade637cda4324846ade637cda452ce707dc00b42636914b13c156002b798df36914b32d800ade4d60d4b4242a6002e1a61f36554b425800adea88d5f3691096002b798da452ccf13d80098df3725a452c156ade6c98df36914b425c00ade637cd956294b6
  | 6, 0, 12 => 0xbc6b7a668f7cda4425eb7a3e6f98df3691097002b798df36914b379800adeb498da452d096002637cda452d0c055800b32b7a3e637cda46b42c1ade637cda452deb798df36915d424a17002b7a16637cda4425800ade297cd4b1a02a6002b798e177cda452d800ade6383da452cda6002eeade636914b13d8007cd4b424680a8156002b798df3515091a1800ade637cda452cf66
  | 6, 0, 13 => 0x2b79f5f36914b425800ade8f98df3690f96002b798df369101211800a92636914b424156002b798e2952c6813dab7a3e63935e9691097002e7b42637ada452d800ade63921dc691096002b77cda439c2a08d800b42b798e366914b6002b798df36914b43dab798df36d5a452d097002b798df352ce71a1800ade638a5f36814b60026352d091a04f055ab798e4b7cda452d097
  | 6, 0, 14 => 0x2b798df36919852d800ade7a7cda452ce76002b798df3691714258009edf36914b39c156002b798da452d09191800ade637cdc752cc96002b798e257cda452d800ade638a5a452cda6002b79cdf36914b425800ade637c9a452d096002b7a92638a5a452d800addf36914b2b4986002b798df3690a1071800addf77cda452d096002b7881f36914b0a9800baeb798df36914b6
  | 6, 0, 15 => 0x2b798df36fd4b425800b96637cda452ce76002b798df369152425800ade637cd4b424496002b798df36917b425800bc6587cda452cc96002637cda452cad055800ade638a5b86914b6002b798e297b5a452d800adeb298de9691096002b798df352ce21a1800ade637cda46394b6002d7ade8f7cda4425800ade637cda252d096002b798e127cd4b1a1ae7ade638e1a44a9097
  | 6, 1, 0 => 0xade637cddc69109285c00bc6b7a59f352d096002b7a2df36914b425800b42b77cda452c2a6b32b798df36914b285c00ade637cda4424356002b798df36914b48d800b9e637ad4b424686002b798e527cd8a52d800ade637cda42b4916002b798e3652d091a1800ade637cd4b46c686002b798df36914b0dd800ade63881a452c4f6002b7a3e637cda4311800ade637cda45854b6
  | 6, 1, 1 => 0xade63811f36914b39dc00ade637cda452c9e6002b798df36914b25d80098df36914b0e4156002637cda452d0d03d800ade637cda452d046bc6b7a65f36914b415ee7ade637cda450d097002b798df3715a452d800ade8f7cde5690e76002b798df36914b269800ade637cda452d186002f1ade8f7cda4425800b42b798df36754b6002b798df36914b42d800ade637cda452c076
  | 6, 1, 2 => 0x2b7a61a452d0913d800ade637cda4448236002b798e0b6914b311800ade637cda4498786002b7aa1f36914b39dab7a3e638a5f3690a17002d0ade636914b13d800ade637cda452d226002637cda442423055800ade6391df352ce76b32b798e4d7cda452dc00ade63831f36914b6002b7a3e63901f3425800ade637cdc96914b6002b798df36918a211800ade9698df352cf36
  | 6, 1, 3 => 0xade637cda452cc4285c00ade638b1f36914b6002b798df36910915d800b06b798df3690846002d898e297cda44f9800b72b798e4d52d096002b798df352ccc0a980098df36954b424116002baade636914b13d800a3e637cda40540f6002b798df36914b3ad800addf352d091a02a6002b798e297cda408dab798df36914b4243c7002b798df3690c9071ab798df36914b484597
  | 6, 1, 4 => 0xade637cda452cc9165c00adea9795a452ca16002b7a3e637cda4025800ade637cda452c736002b7a666383df352d800ade637cda052d096002b798df36914b431800ade7e7cda452ce76002b798df3284841a18009e2637cda452c156ade63955f36914b425c00ade63811f352c686002b798df36914b47d800ade637cda4494846002e7ade63871a452d800bc6b7a0df3691096
  | 6, 1, 5 => 0xade63901f352d09285c00b9e63911a452d096002b7a3e637cda4109800ade637cd4b3c4686002b7a92636914b425800b9ea87ada452d096002637cda452ca1055800002e5aa5a452d095002e57cda452d090a9800ade638a9f36914b6002b7a5a8f98df3425800adda44244f0a8236002e798e477ad4b425800ade8f7cda44e4e76002b798d4b4246813dab798df36917052c767
  | 6, 1, 6 => 0xade637cda450d09285ef1ade637cdde691097002b798df3484841a1800ade637cdbe52d096002d098df36914b3f1800b7eb7a65f352d096002b798df36914b3a5800ade637cdcb6914b6002b798df36917d211800ade7b7cda452ce76002e7ade6383da452d800ade8f98e48691096ade638a5f36914b1c9c00ade767cda452ce76002b7a3df3691160a9800ade636908413c426
  | 6, 1, 7 => 0x2b7a5a8398df3425800ade637cda452d1d6002b798df36914b399ab798df36914b4249f7002b798df36916c52d800ade637f9a44247d6002b798e408c5f3425800b96636914b4244f6002f1b9ea96914b425800ade637cda452c4e6002b798df355d091a1800ade637cda452cad6002dfb42637cda452d800ade637cddf50d096002d1addf36914b0a9800adea098df3691096
  | 6, 1, 8 => 0xade9698df352d09285c0098df36914b2d8156002e5adea96914b425800ade6798df352d096002eeade637cda052d800ade637ccc9210686b42b798df36d5a452dc00ade637cddd50d096002b76914b2844f0a9800ade7b849f36914b6002b798e507cda452d800ade997cda152d096002637cda452d21055800ade638e1a44c8a16002b791df352d090a9800ade63835a452d096
  | 6, 1, 9 => 0x2b798e4752d0913d800addf352d093302a6bc6e1ade997cd4b425eb798df36914b284427002b798df369179425800ade997cd8f52cc46ade8f98df369109285c00ade637cda4664846002e1ade637cddc425800b52b798df377d096002637cda452cf5055800ade637cda452c396002b798e287cda452d800b9e636914b424516002b79d1f36914b39d800adea9795a452cc96
  | 6, 1, 10 => 0x2f1ade997cd4b325800b62637cda44f9096002b7ab6127cda452dab798e447cda452cc97002b798daa52d09121800ade637cda435c846002b798df36ad09211af1ade637cda46294b7002b7aa1a452d0913d800ade8f98df3691056ade63921a452d09285c0098df36914b324156002b7a665e7cd4b425800ade637cda4424236002b798e147cda4211800991f36914b424146
  | 6, 1, 11 => 0x2b798e137cda452d800ade7898df36914b6002b798e5c7cda4211800ade637cda45a8be6002b7a3e637cddd425800ade637cde06914b6002b798df369170211800ade637cda4458846002b7a3e637cda403d800ade639361c6914b6002b798df36914b351800b42b798df36917b6002eeade637b5a452d800ade9e98df352d096002b77cd4b3242a095ab79e2637cda452c207
  | 6, 1, 12 => 0x2b798df36914b285800adda452cc913c2a6002b798da452d091f9800ade8f691394244f6bc6b7a65f36914b39dc00ade637cddc690e76002b798e2952cda1a1800ade637cda4600b96ade6f98df36914b39dc00bc6d0ade8f7cda46002b798e3869132325ab7a0e637cda4424a1700000ade6382da452d400ade6395df34a9096002d0ade8b7cda452d800b86637cddc655096
  | 6, 1, 13 => 0x2b7a2df352d091a1800b1ab7a66637cd4b6002d0addf352c680a9800ade637cdb26914b6ade637cda452d05285c00bc6587cda4424846002587cda452d09001800ade987cdc96914b6ade637cdb06914b425c00a3e637cda439c156002b798df35ed091a1800ade8f7cda44e4f16002b798df369109189ab798df36914b424727002637cda452d01055800ade637cda44241e6
  | 6, 1, 14 => 0x2d0ade637cda052d800ade637cdc652ce76002b7a668f7cd8f425800ade99a3e637ccc96ade637cddd52d09285c00addf36914b424176002b798df3690f8211800bc6b7a3df3424686002b798e1e7cda452d800addf36914b424666ade637cda452ca103deb798e317cda4424a17002b798e076914b42580098df36913e424066002b7971f3795a452d800b7ab798df36914b6
  | 6, 1, 15 => 0x2b798df377d2a39d800addf36914b3382a6002b798df36914b3d5800ade637cda4260846002b798df47cda452d800b42b7a92636914b6ade638d5f369109285c00ade637cda45c9096002b798df36914b3b9800ade637cda452cb66addf36914b39ca1261c00b42b798d4b1a04f6002b798df35614b425800ade637cdc952c686002b7a9e637cda452d800ade637cda452d216
  | 6, 2, 0 => 0x2ccaddf36914b0a9800ade637cd4b47c686002e198df365543425800ade8698df3691096002b7a3e637cdbd691800ade637cda452cc96002b7a3df36910908d800ade63901f352ce76002b798e2c7cd4b1a1800ade637cda452ca96002b7989f36914b425800ade637cda4424826002e198df37694b42580098e297cda4210156002b7a3e637cda431580098df36918a52c156
  | 6, 2, 1 => 0x2b798e1c7cda4211ab7a66637cd4b324a17002e1ade639214b425800b06637cda452c156002b7a82987cda4425800ade637cda452cae6002b798e4d60d4b285800ade637cda450ce76002b77cda45450908dae0ade8f98df3691097002b79ae637cda439d800addf3771a44242a6002f1a3e817cda4425800b06637cda452c096bc6b798df36919952dc00ade638edf36914b6
  | 6, 2, 2 => 0x2c698df36914b31d800ade63771a44244f6ade637cda452d0928dc00ade8f8a5f36902a6002b798e197cda452d800ade637cda4458c06002637cdd769109055800addf36914b424806ade637cda452ce729dc00b32b798da452c4f6002b77cda439c840a9800bba6387df36914b6002b7a926352d091a180098df352ca11a01560028f7cda44242a055ab7a65f363d4b424a17
  | 6, 2, 3 => 0x2b798df352cad1a1ab798df36915a52d097002b798df36914b249800b86639219552d096002b798df36914b405ad0ade8f98df3690a17002b798df37654b325800ade637cda452c5f6002b7a5a637cd4b39d800b42637cd4b3f0686002b798df3690be1c9800ade637cda452cf76002b798df369167325800b868f98df3655096002b79edf352ce71a1800ade638a5f375da46
  | 6, 2, 4 => 0x2637cda45f54b055800addf36914b4241d6002b798e486914b39d800ade637cda4559096002b798df352d1d1a1800ade9798df352d096002b798e167cda452dad4ade63935f352d097ade637cdbd6914b285c00ade63690e72104f6002b798df3779a4425800ade8f98df3690e76002636914b13c42055800b42b798df36902360028f98da44244f055800addf36914b3102a6
  | 6, 2, 5 => 0x2b798df36914b359800ade637cdb152ca16002b798e3869145425ab798df36914b424757002b7a3e29849f3691800ade8fa0a637cda46002b798df36bda452d800ade637cda45350960028f98df3690f1055800ade63815f36914b6002637cd4b48468055800ade637cddb6914b6002b798e0f7cda4211800ade8f98e296904f6002b798df36914b45d800b62d098df36913e6
  | 6, 2, 6 => 0x2b798df36914b029800ade8f98df3690aa6002b7aa5e569109211800ade8f98df3690e26002db98df36914b425800ade407cd4b4242a6002b798df352c680e5800ade637cda4424476002b7a3e63849f3691ab798df369145424a17002b798e4d60d4b325800ade636914b3104f6002b77cddf4a9090a9800ade8f8bdf3691096b06b7a3e637cda4425c00ade638f2366914b6
  | 6, 2, 7 => 0x2e7a3e637ada4425800ade636912c4244f6002b7aa614795a452d800b32637cda452cfc6002b7a3e638d9a442580098df3691802f8156002b798e0b6914b39d800ade6b7cda44242a6002d898df36910922180098df352cc91a0156002b7a0e637cda439d800ade637cd9b52cc96002b7a86637cd93425800addf3691394241c6002b798df34246808d800ade637cda4490e76
  | 6, 2, 8 => 0x2b7a61f36914b285800ade638a5f3690846002c598df36914b311800ade637cda46294b6002637cda46654b055800ade637cda4424366002b798ddf4a90913d800ade63871e56914b6002b798df36914b1118007cda452c2a0540f6b42b798df36914b1c9c00b62637cd3e424686002b798e277cda452d800baab798df36914b6002637cda442484055800addf3691434242a6
  | 6, 2, 9 => 0x2b798da450d0913d800bcab7971f36914b6002b79ae636910913d800addf36914b0a8096ade63811a452d09259c00ade636914b3044f6ade637cda452d091d9c00ade7898df352c686002b798df352d2132580098df36914b35c156002b798df36b1a4425800ade639014b4244f6002b7aa5f06914b425800ade637cda442486600263851f36914b055ab798df36914b39ca17
  | 6, 2, 10 => 0xade63849f36914b285c0098e5c7cda452c156002b798df37754b39d800ade637cda452d256002b798da452c4f10580098df36914b424046002b798e317cda439d800b22637cda452d096002b7ab2637cda452d80098da452c4f0540f6002c1ade637cda452d800b426387df36914b6002b7a59f352d090a980098df36917052c156002d598df36914b42580098df36914b458156
  | 6, 2, 11 => 0xb9e637ada452d09285c00ade8f98e047cda46ade638d9a452d09285c00b8eb798df36654b6002b798da452c4f025800ade637cda4601416002b7921a452d090a9800ade637cdd7691096002b77cda42842a08d800adda44248413c2a6adeb5935f36914b425eb798df36914b388a17002b798df352ca11a1800addf36914b1082a6ade637cda452cf82a1c00ade8f7cda44242a6
  | 6, 2, 12 => 0x2b76914b4584f0a9800ade99849f36914b6ade637cda452cc907dc00ade636914b13c426002b7a3e636910913d800ade638e1a45c1326002b798df36e9a452d800ade637cda452c406002b798e357cda439d800ade637cda45e14b6002b798df36914b331800b32b798df36917b6002b798d4b4b50913d800ade9698d4b4244f6002b798df36914b3c9ac1ade637cda452c0f7
  | 6, 2, 13 => 0x2f1962297cda452d800ade637cddf4248f6002b7a3e637cda43c5800ade637cd4b484686002b7a0df3691090a9800ade638d9dd52d096002b798e3869109235800b96637cda452ca16002b798e027cda452d800ade637cda45f54b6002b7a61f36914b325800ade9f7cda452d096002b7a3e127cda4425800ade63819f36914b6002b7aa5e56914b3e180098df36914b328156
  | 6, 2, 14 => 0x2b7a0e636910913d800b9e638d5eb691096002b7aae637cda452d800addf36914b4142a6002b798df356509181800ade637cddc725a46002b798df352cf51a1800ade997cd8f52ce76002b798df37014b325800ade637cd4b2d8686002e198df352d091b1800ade7b7cda452cad6002637cda452cf8055ab798e017cda452d097afeb798df36914b425c00ade8f98df3691106
  | 6, 2, 15 => 0x2b77cda452c2a03d800ade317cda44242a6002637cda452c98055800ade637cd4b324196002f1a89f36914b42580098df36914b3f0096002b798e477cd4b285800ade637cda4424846002b79e6637cda452d800ade63935f36294b6002b798df36914b3d1800addf3690c90a8236002c6ade637cda4211800ade637cda4600be6002b798df36917b311800ade637cd4b324686
  | 6, 3, 0 => 0xade9a98df36914b425c00ade638a5f36901c6002b798e147cda452dab798df36914b388ae7002b77cddd52d090a9800ade637cda4424836002b798e0f6914b30d800b4e637cda452d096002b798df36919952d800addf363d4b424196002b7aa1f36914b285800ade637cdcc324846002b797df36914b39d800002e7aa1a452d095002637cda44241c055800b3263961f36914b6
  | 6, 3, 1 => 0x2b798e1a6914b425800ade637cda45c14b6002e598df36914b325800ade637cda452d166002b7986297cda452d800ade637cda452c386002f1b9e8f7cda442580098df36914b3a0156002b798df369144425ab798df36914b3c4a17ade638a6046914b285c00ade637cda4525096002b798da452d0513d800ade637cda452cd76002b798df36ad4b425800ade8f98df3690f66
  | 6, 3, 2 => 0x2b798df36914539d800ade63985f36914b6002b798da452d090d1800ade63971f36914b6002b798ddd52d0913dad0b06637cda452ca1700263871f36914b055800002c598df36914b5002b798df36914b281800ade637cda454d096002b78d5f3691090a9ab7a3e63935f364d097002b798df36914b265800ade637cda424c846002b798da452c4f03d800ade638c5a44244f6
  | 6, 3, 3 => 0x2b798df3559091a1ab7aaa637cda452d097002b798df36914b2c9800b9eb798e4752d09600000bc6a46914b425400ade637cda452c5a6ade8f98df36d5a4425c00ade8f98df339c686b86d0ade63935f352dc00ade637cd4b424566002b798df36654b4a9ab798df3731b552d097002b7a3df369139285ab798e297cda452c597002b798df352d011a18007cda452ce70a8156
  | 6, 3, 4 => 0x2f1961f36914b42580098da452ce713c156002f1b1a637cda452d800ade637cda452d156002b798e477cd4b325800ade8f98e29690da6002b7a65f352cc90a9800addf36914b44c2a6002eeade637cda4211ab798e047cda452cc97002b798e356910913d800ade637cda452c3d6002e198df36554b39d800b9eb7aa1a452d096002b79b2637cda452d800b42637cda4210156
  | 6, 3, 5 => 0x2b798df3785a4425800ade6b98df3690eb6002b798df36914b391800ade637cda452cf86002d09de637cda452d800b16b798df36914b6002d698df36913e425800ade637cda4574a16002e798deb69145425800ade638d9a4515096002b798e4d60d09211800ade63919f36914b60026383df36914b055800ade8f98df3689096002b7aa1f36914b325800ade637cda452cca6
  | 6, 3, 6 => 0x2b7a42637cda452d800adea98a5e56914b6002b798df3691803c5800addf36f5a452c2a6002b798e297cc841a1800bc6b7a91a452d096002d0ade637cdd7691800ade637cd8a52c686002a9795a452d09055800ade9963d4b4244f6002cbade637cda452d800ade8fa2df3691096002b7a666352cc913d800b42b7a3df36902a6b06b798df36914b39dc0098df3424841a0156
  | 6, 3, 7 => 0x2b798df36914b3bd800ade63921c96914b6002c1ade637cd4b1a1ab798e296914b368a17002d0ade8f98da413d80098e297cda452c156002b7a76637cda4425800ade707cda452d096002b798df369109071800ade637cda452d206002b798df36914b261800ade8f98df3725a46002b7aa1f36914b3dd800b9e637ada452ce76002b798e366914b39d800ade8f7cda44e4c96
  | 6, 3, 8 => 0x2638e1a44c909055800b85f36554b4242a6002b798df352d091f1800ade637cda452ce86002b798df375d091a1ab798df36917b424a17002637cd9552d09015800ade637cda452cea6002b798e207cda4211800ade617cda452d096002b7a3df3424680a9800ade636f5a452c4f6002b798df369109301800ade637cda4424586002b77cda4515090a9800ade637c5a452d096
  | 6, 3, 9 => 0x2b798d4b1a04f109800ade8f98d091a04f6bc6b7a3df369109285c00a3df369109054146002d9ade637cda452d800ade638e229691326002b77cda452ce707d800addf36914b39c2a6001a452d0913c2a055800ade63691454244f6002b798df3771a428580098deb6914b424036ade8b7cda452d09285c00ade63871f36914b6002e1b32637cda452dab798df36914b424597
  | 6, 3, 10 => 0x2b7a2df37754b425800ade987cda4424846002b798df369169325ab798df3725a452ca17002b7a3e637ccf11a1800b86636554b4244f6002b7a61f36914b3d1800adea4a3e636910960028f98df3690a1055800ade637cd7d52c686002f1ade8f7cda4415800b42b798df3690846002b798e0f6918352d800ade296914b13c2a6002b798e007cda452d800adea4a5a6352d096
  | 6, 3, 11 => 0x2b7a3e637cda42b5800b42b798df3691446002b798e5b7cda452d800ade6383df36914b6002b79adf369109071800b428f98df3690fc6ade637cda452cc9259c00addf36914b3882a6002b798df36913f425af1ade8f935f3691097002b7a3e7b7cda439d800ade636914b39c4f6002b7849f36914b0a9800ade637cda452c3c6002b7a3df36910922dab798df36914b424a87
  | 6, 3, 12 => 0x2b77cda452d16085800002b798df36814b5002b7a8e637cda452d800ade63929f36914b6ade6380df36914b425c00ade637cd802f8686002b798dfc7cda4425800b9deb6914b4242a6002637cda45ece7055ac6ade638e1f36914b7002eeade617cda452dab798df36914b4581f7002b78d9a452d090a9800ade63861f36914b6002b7a2df36914b3c1800b6ab798df3691416
  | 6, 3, 13 => 0x2b798df3771a4325800af2637cd4b424676ade6f98df36914b325c00ade63851f352c686002b7a66637cd4b311ab798df36d54b424937002b798da452ce213d800ade637cd9952c686002b798df36916d52d800ade637cda452ca46002b7aa5e56914b425af1ade997cda452cf57002b798e126914b13d800b16637cda452ce76002b7a928398da4425800ade637cd09210686
  | 6, 3, 14 => 0x28f98df3690c9055800ade637cda4424916002b798df352d161a1800ade638a5f36914b6002b798df36914b449800bc5f36914b4242e6002637cdcc52cc9055800ade63901f352ca16b9ed498df36914b425eb7a92636914b424a17002637cda452d09055800ade8f98df3690396002b798df352cd71a1800b1a637cda452c156002b798df377d2a285af1ade997cda452cc97
  | 6, 3, 15 => 0x2bb98da452d09135800ade63971f352c686b42637cda452cfc285c00ade637cda450ca16002e598df369109211800ade636914b3f44f6ade7b7cda452ce7285c00ade637cdc36914b6002637cde66914b425800ade6b98df3690a16002b798df36914b005800ade637cda45bd4b6002f1b42587cda452d800addf3691160a8236002b798df3759a4425800ade637cd7052c686
  | 6, 4, 0 => 0x2b7a3e7898df3691800addf3690a12102a6002637cda452c93055800ade637cdb152c986002b798df36916e52d800ade637cda452c7a6002b798da96914b425800b9e637c1a452d096002b7a46637cda43c5800ade047cda452c2a6002e598e147cda452d800ade969e2637cd4b6002b798e517cda452d800ade637cd2a424556002b798df369133425800ade9ea3e637cd096
  | 6, 4, 1 => 0xaddf352ccc0a96b7a3e637cda4424727002b7a3e5d7cda4425800ade8f98df3690a16002b798e046914b13d800addf36914b3c42a6002b798e477cd09211800addf36914b4502a6ade637cdb56914b39dc00bc6587cd4b424686002b7a5a637cd4b285800ade8f7cda4424146002b798e2d6914b425800adda452d0913c2a6002b798df36917f52d800ade638e1a44c9096
  | 6, 4, 2 => 0xbc6b7a61f36914b425c00ade637cddd4c9096002b798df36918852d800ade8f7cda45d5096002b798e387b9a4425800ade63901f352cc96002b798df352cf81a1800ade638ea297cda46002ee98df36914b055800ade63921a452ca16ade637cda4424a108dc00ade637cddf4a8c96002d0ade637cda4071800ade63690a12104f6002b798e5a7cda452d800adea87cda4424846
  | 6, 4, 3 => 0xb42b798df36914b165c00ade639362960d4b6002b798df36917b39d800ade637cda46254b6002b798df369143325800ade636914b3c44f6002637cda453909055800ade927cda452d096002b79ae637cda432580098e4d60d4b424156b52b7a3e637cda4425c00ade637cda45c4e76002b798e0b6918f52d800ade638a5a45ad4b6002d0ade617cda452d800ade839e2637cda46
  | 6, 4, 4 => 0x2b798da452d090a1ab798df36914b324a77002b798df36917b2f9800b62637cddd4f9096002b798df342468071800ade637cd4b480686002b7a2df36914b39d800addf3690c92102a6ade637cda452d09081c00ade637cd4b260686002b7a0e637cda4285800ade8f98df3691216002b77cda452ccb0a9800ade63875f36914b6ade7898df36914b285eb798df36914b424af7
  | 6, 4, 5 => 0x2637d5f36914b055800ade637cda46454b6002b7a5a637cd4b325800ade637cd4b3a8686002b7a3e637cda43d5800ade639354b424716002b798df36914b425800b1ab798df36914b6002e198df37259552d800ade637ed4b424636002b7a3e637cda42d9800ade637cd4b458cc6002f1ade8f7cda439d800addf36914b4241a6002b798df37314b2d980098e297cd4b1a0156
  | 6, 4, 6 => 0x2b77cd4b39c680a9800b628198df3691096002b798e317cda4285800ade637cda452d1e600263881f36914b055800adea998e0f6914b6002b798e486914b325800ade637cda450d016002b798e1c7cd4b1a1800ade638a5a452cb16002b798da43248413d800ade637cdbc6914b6002b7a3e637cda4325800ade638c1f3691096002b798df37314b325800ade997cd4b4246e6
  | 6, 4, 7 => 0x2b798df36914b10d800ade637cda459d096ade637cda66914b425c00ade7b971f36914b6002b78a5a452cda0a9800b42b7aa5e56914b6ade637cda452d21285eb79ba637cda452d097002d0ade637cc841a1800ade637cd4b4241b6002b798df36914b24d800ade638a5e86914b6002c698df36919552d800ade63885f36914b6002b7a2e366914b425800ade637cddd52ca16
  | 6, 4, 8 => 0x2b7a3e637cda4405800addf36917b4242a6ade637cda452cf5285c00ade638e9f3691096002b798e0f7cd4b1a1800ade63829f36914b6002d098df36914b055ab798df36915f424907002b798e537cda4425800ade6382da452cc96002b798e357cda4285800ade637cd9e52cc96002b798d4b39c6813d800ade8398df3690c96002b798df36914b33d800ade637cda44ad096
  | 6, 4, 9 => 0x2b798df36f94b39d800ade637cda452c6a6002b7a62297cda452d800ade93a3df3691096002b798df36e5a452d800ade637cda452ce06002b7a3e63859f3691800ade637cdd7690c46ade637cda452cc9285c00bbab798df36914b6002b798df36914b419ab798e297cda452c1f7ade637cda45794b425c00ade6b7cda44247f6002987cda452d09055800adea498da452ce76
  | 6, 4, 10 => 0x2b798df36914b355800ade637cddd52cc96002637cd4b42468055800addf3725a452c2a6002d0ade638e1a44c9ab7ad6637cda452d097002b798e317cda4325800ade997cd8f52ca16002ccade637cda4211800ade638c9a452d096002b798da45490913d800ade636917b4244f6002b798df36914e425af1ade8f7cda464d097002b798e4d60d4b425800adea97954b424686
  | 6, 4, 11 => 0x2e5aa5e56914b425800ade637cdcc6294b6ade637cda45f54b1cdc00ade637cda4424466002b798da452d1813d800bc6b7a3da44244f6002b78a5f36902a08d800addf3691120a8236002b798e297cd4b1a1800b9eb798e35691096002b798df36914b0b1800ade8b6914b4244f6002b798df3691091d1800ade637cda45ecf16002d0adda452c4f0a98007cda44242a08c156
  | 6, 4, 12 => 0x2b752d091a04f0a9800ade637cda4310846002d898df36913e39d800ade63881f36914b6002d498df36913e425800ade638e132424686002b7a1263971f3691800ade637cda439c236002b798dc96914b13d800ade637cda45e4e76ade8f98df3690e7285c00bc6b7a3df3690f16002b798df57cda452d800ade638d5f3690c96002b7a3e637cda4629ab798df36914b404a17
  | 6, 4, 13 => 0x2b7a91a452d090a98007cda452ca10a8156002b798df369145285800ade997cd8f52cf56ade637cda452d09171c00ade637cdd852d096002b798e4d6794b425800ade637cda4574986002b798dfa7cd4b425800b42637cda452c0f6002b798df36916452d800ade2a7cda452c2a6002c1ade8f98df3691800ade637cda4509096002b798df36c54b425800b96638a5f36914b6
  | 6, 4, 14 => 0x2b798da44c9090cd800b42b798df36914b6ade637cda452d05289c00ade63901f3424846002b798df37754b35980098e477cd4b424156002d07cda452cfc0a9800b86637cd9552ca16002b798df352cb624dab798df3725a452c5a7002b7a3e3e7cda4425800ade637cda452ca26002b7a65f363d4b325800ade99a3df3690e76002b7a3e637cca11a1800ade638d9a44c9096
  | 6, 4, 15 => 0x2b7aa2297cda452d800ade63902147cd4b6002b798df35ece71a1800ade637cddf4a8d76002b798df352cc924d800ade8f98da413c426002d898e366913e425800ade987cda452d096ade637cda452ce71c9c00ade637cddf6294b6002b798e478a5f352d80098da452ca113c156ade637cda46294b285c00aa1f36914b424156002b77cda452cad0a9ab798df36914b4241f7
  | 6, 5, 0 => 0x2b798da452c4f139800ade636914b2b44f6002b798df371d4b311800bc6b7971f36914b6002d098da452cfc13d800ade636914b3a44f6002b7a3e637cd211a1800ade7b6914b39c4f6002637cda42101503d800b8ab798df36914b6002b798df36919752d800ade8f98df36917d6002b798e046914b259800aeab798df36914b6002b798df36914b26d800ade637cda452c766
  | 6, 5, 1 => 0x2b7a5a637cd0921180098df36914b36c156001f36914b3242a055ab798df375da4424a17002b798df369145325800addf3691090a8236ade637cdb46914b425c00a3df369139424156002b798df369147425800ade637cd9960d4b6002b798df352d091a1800ade637cda452d1a6002b798df369084025800b32637cda452ce56002c6ade637cd4b1a1800addf36914b0e42a6
  | 6, 5, 2 => 0x2b798da452c4f0e5800b86637cd9552cc96002b798df352d1e1a1800ae1f36914b424296002b798df36d94b425800addf3691162102a6002b798df37319952d800ade9998df352ce26002b798df369084109800ade637cdb752cc96002d87cda44f9090a9800ade8f8a5f3691396002e798deb6914b285800ade8f98df3324686bc6b798df3771a4425c00ade638d9a452ca16
  | 6, 5, 3 => 0x2b798e017cda452d800b42b798e4d60d4b6002d898da44f90913dab7a3e637cda43c4a17002b7a56637cda452d800b96637cda452d096ade637cda45f54b285c00ade8f98df3690d76002636914b3244f055800ade637cd4b24c68600000ade8f849f3691400ade636910913c236002b79e1f36914b0a9800ade8f98e147cda46002b798e4869109211800ade8f98df3691996
  | 6, 5, 4 => 0x2b798df369109091800addf36914b4244c6002b798df37757d52d800b46b798df36914b6002b79e2636914b13d800ade6598da452d096b06b798df36914b325c00ade637cda452ce16002d098df352c68055800ade8f98e5c7cda46002b77cda452ca10a9ab7aca637cda464d097002b7a3e637cda4265ab798e4e7cda452d097002b7a3e637cda45c1800ade8f98df3691166
  | 6, 5, 5 => 0x2b798df369105211800ade636914b2844f6ade637cda46654b285c00adea87cda452d096002f1a5a587cd4b425800b9e637ada452cc96002b798df36914b255800ade638d9a452cc96002f3a06637cda4425800ade6391df352d096002b798e4d7a94b425800b86637cd9552d016ade637cda452d09225c00bc6b77cda44241c6002eeade637cd4b1a1ab798df36914b424777
  | 6, 5, 6 => 0xade637cda45c14b285eb798df36914b458a17002b798df352d09331800ade637cddd424846ade6f7cda452d09261c00ade637cda42100f6002b7a65f375d8f425800ade637cda452cfb6002b798df36914b37dab798df36914b35ca17002b77cda452d210a9800bc68f961f3691096002cdade637cda452dab798e147cda452ca17002c598df36918f52daccade638e1f36914b7
  | 6, 5, 7 => 0x2b798df36914b36d800addf36914b3242a6002b798da452d2113d800ade8f7cda44e5096002b798df352cc909580098df3771a4424156ade63971f36914b285c00b62637cdda691096002b79edf36917b39d800addf36914b3d42a6002ecade637cda452d800b32637cda452c156002b798e31851f3691800ade8f98df3690f86002b77cda452cb60a980098df66914b424126
  | 6, 5, 8 => 0x2b7a3e637cda4261800ade63881f352c686002b798df36918552d80098df3690e7210156002b798da452cb613dad0ade637cda452c1f7002f1a0e587cda4425ab79a6637cda452d097002b798e157cda452d800ade637cda45814b6002b7a428f98df3691800ade637cda452c3a6bc6b7a66297cda452dc00ade638a5f3771a46ade6f98e297cda452dc00ade637cda45ecad6
  | 6, 5, 9 => 0x2b77cda4458c00a9800ade637cda452cc66002b798df36914b421af1ade63921a452d097002b798da452cc913d800ade6360d4b4242f6002b798e547cda4425800ade8f98df1691096002b798da45514b425ac198df36914b4249c7002b798e046914b0e5800a3e638a5f3690156002b798da452cf513d800b42b7a61f36914b6b72b798e4d7cd4b425c00adeaf98da452d096
  | 6, 5, 10 => 0x2b798df373da4425800addf36914b4042a6002b79f1f36914b425800ade8f98e1c7cda46002e5aa5f36914b425800b22637cda452ce76ade8f98df369109165eb798df36914b3e0a17b32b7a66637cda452dc00ade997cd8f424846002b798df36915d425800ade637cda452c226002b7a66637ccc921180098df36914b310156002b7a2df369132425800bc6587cda452d056
  | 6, 5, 11 => 0x2d8a2df36913e42580098df377d2a424156002b798df369169425800ade637cdd7690e76002b798da455509115800ade987cd4b424686002b798df36914b251800b16637cda452cc96002b7aa6407954b425800ade8f7cda439c2a6002b77cda76914b425800ade637cda452d076002d0addf36902a08dab798df36914b39c9c7002d0ade637cd4b1a1800b1eb798df36914b6
  | 6, 5, 12 => 0xade617cda452d40098df369143424156002b7a3e63690e713d800ade637cda46814b6002b77cda852d090958009ae637cda4424156002e7ade637cda052d800ade63902297cd4b6002b798da452d0113dab7a66637cdb552d097002b798df36f5a4211ab798df36914b4249d7002b798e297cddf4a980098e407cd4b424156002b77cda45414b425ab798df36915f52ce77
  | 6, 5, 13 => 0x1f3691092102a055800ade637e5f352d096b52b798e387cda4425c00adea8881f36914b6002b798e297cda450d800addf3424680a8236002e1ade637cd9952d800ade637cda45eca16002b798df36914b339800b62b798df3775096002b79ae638a5f3691800ade8f98e0f7cda46002b798e47881f352d800ade637cd4b4845d6002e5aa6636914b425800b96d098df36914b6
  | 6, 5, 14 => 0x2b798df37494b425800b86637cd954248460029698df352d09055800bc6b7a3df3690a16002b7aa68f795a4425af1ade997cda452d097002b78a5f3690840a9800ade637cddc691096ade6f98df36914b425c00addf36918a52c2a6002637cda452c15025ab798e1c7cda452ca17002b7a2df36914b285800ade8498df3691096002b79ca637cda452d800b32b798df36914b6
  | 6, 5, 15 => 0x1f36914b4582a055800ade637cda439c84600263691092104f055ab798df36914b4249e7b9ab798df36914b425c00ade9698e297cd4b6002637cda452c42055800b02b798df36914b6002e598df352d091a1800a3e637cda4424156ade637cda452d0925dc00ade637cda452cf96ade637cdb56914b325c00b42b798e477cd4b6002b7a26637cda4425800ade636914b368396
  | 6, 6, 0 => 0x2b798e488a5a452d800ade737cda452cc96002b7a6e637cda452d800ade637cdd352d096002b798e296908413d800ade637cda352d096002f197df36914b425800ade636918a52c4f6002b7a3e638a5f3691800ade637cda452d026002b798e366917d52d80098e486914b424156002c1addf36914b0a9800b9ea298da452d096002b798df36914b2a1800b42b7aa1f36914b6
  | 6, 6, 1 => 0x2c1ade636914b13d800ade637cda452c796002b798e51921a452d800ade637cda45ecc96002b798e127cda4211800adea49e2636914b6002b798e037cda452d800ade63889f36914b6002b798df37194b425800ade637cda452cc46002b798df36914b179800ade6382df36914b6002b798df36914b349800addf375da44242a6ade6383df36914b285c00addf352ca11a02a6
  | 6, 6, 2 => 0x2b798df36912c425800adda452c4f1082a6002b798df36d54b24d800adea87cd4b424686002b7a3da44244f0a9800b42b7a3df3691396ade637cda452d091cdc00ade637cda45a8ba6002b798df36914b321800a0e637cda4424156002b798df3705a452d800addf36914b3302a6002b798df36914b02d800ade637cda452c6f6002b798df3690e2211800ade63869a452ce76
  | 6, 6, 3 => 0x2b8ade8f7cda4425800ade8f7cda43c42a6002f1ade8f7cda4325800addf352d211a02a6002b7a92636914b285800ade637cddf4a9096002b7a3df3755a4425800addf36917d52c2a6002b798dd76910913d800adeb398df352d096002b7a0e638a5f3691800b9e637ada4424846002b77e1a452d0909d800ade8b7cda452cc96002b798e3669109211800ade6352ca11a04f6
  | 6, 6, 4 => 0x2f1961f36914b39d800ade637cda450d096002b9ade637cda452d800ade637cda459cc46002b79ae637cda4425800ade8e98df3691096002b798da452c4f101ab798e297cda452ca17002b798df36914b305800ade638a5f3691466002b798e3d7cda44d980098df36914b414156002b798df36914b3cd800adea98c5e5691096002b798df36915b52d800ade63901f352d096
  | 6, 6, 5 => 0x2b798e097cda452d800ade637cda45994b6002b77cda4600be0a9800addf352cc91a02a6002b7a3e63690f113d80098df37754b424156002b798d4b4846813d800ade637cda452c416002b7a3df34e5091a1800ade636917d52c4f6002b7ac6637cda4425800ade637cd4b424326002637cda452c1503d80098e317cda4424156002b798df37752a425800ba2b798df36914b6
  | 6, 6, 6 => 0x2b798df352d2d425800ade9698df352d096002d098df36917c52d800ade63811f3690846002b7851f36914b0a9800bc6947cda452d096002b798df36b9091ed800addf36919952c2a6002b798df36914b025800ade638f1f36914b6002b798e477cd4b385800ade638a5f37754b6002b7a3e63875f3691af1ade99935f352d097002b77cda4424840a9800ade638c6297cda46
  | 6, 6, 7 => 0x2b798df3690a108d800addf36914b4582a6002b798da44248413d800ade638d6297cda46002b7aa2477cd4b425800ade637cda452c426002b7a3e637cda4425800ade63691802f84f6002b798d4b3246813d800b1ab7a3e637cda46002b79c5f36914b39d800ade63955f352d096002b798df377d9b425800bb2e598df36914b6002638d5f369109055800addf36914b35c2a6
  | 6, 6, 8 => 0x2b798df36eda452d800ade637cda43c4846002b798dff7cda452d800ade63851a452c4f6002d898df36913e285800ade5c7cda452c2a6002b77cda452d1639d800ade636919952c4f6002b798df3690d0211800ade637cda439c1c6002e798e346914b425800ade63921a452d096002b7a92636914b325800ade637cd4b324596002b7a3e637cdcc325800addf36917052c2a6
  | 6, 6, 9 => 0xb42b79be637cda452dc00ade63691534244f6002b798da45c14b13d800b42b7a12637cda46002b798e267cda452d800ade637cdca52cc96002b798da452d1613d800ade8f98df3690936002637cda453d09041800a65f363d4b424156ade637cda45ece7285c00ade638a5a452c4260029998df352cc9055800b8663911f352d096002b798e107cda452d800ade636914b35c4f6
  | 6, 6, 10 => 0x2b798e0f6914b4c9800ade987cddc691096ade637cda452d01291c00addf36914b4542a6002b798e0d6914b325800ade63971a452c4f6002b798e0b6914b425800b62b798e36691096bc6d0ade997cda452dc00ade8398df3691096002b7a66297cd8f52d800ade637cda452c206002b798df3691804d9800b42b798df3771a46002b798df369124425ab798df36914b39c597
  | 6, 6, 11 => 0xade8f98df3690c9285c00bbab7a3e637cda46002b798df36914b415800ade8f98df3691066002b798e237cda452d80098df36f5a452c156ade637cda452cd72c9c00ade63935f350d096002b77cda452cf80a9ab798df37314b324a17002637cda452c15035ab798df36914b424a17002b798df369146425800b428f98df3690156b1ab798df36914b285c00ade637cda46194b6
  | 6, 6, 12 => 0x2b798df37754b425800b62637cda44f8c96b1ab798e4d7cda452dc00ade8f98e4d60d096002b798df36914b03d800ade638c5f3691096002b798df3771091a1ab798e347cda452cc97002f1961a452d0913d80098df36914b054136002b798df36914b471800b4ab798df36914b6002b798df3690c908d800ade8f9adf3691096002ccade637cd4b1a1ab798df36c9a452d097
  | 6, 6, 13 => 0x2b7a3e638a5f31a1800addf36914b39c986002b798df36914b3c1800ade637cdad691096002b798df3739a452d8008a5f36914b0a8156002b798df339c841a1800ade638a5f3691456002b77cda44242a07180098df36914b2fc156002d098df36914b29d800a3e637cd091a0156002b77cda452c980a9800ade6898df352cc96002b798da452cf813d80098df369145424156
  | 6, 6, 14 => 0x2637cda452ce7055800ade638a5a4368846002b7a36637cda4425800b86638a5f36554b6002d0ade63901f352d800ade637cda452cb46ade637cda452cc92c5c00ade63959a452d096002b798e357cda4425800ade637cda457c906002b7a2df36917d52d800b42b798df377d2a6002b798df369109215800addf3691093002a6002b798df36916352d800adea9795a452ce76
  | 6, 6, 15 => 0x2b798df3690e7245800ade9998df352cb66002b7871f36914b0a980098e296914b13c156002d0ade6b98df3691800ade6390e296914b6002b798df36914b2ddab798e447cda452ce77002b798da44244f071aeeade637cda452ca17ade637cda452cc91c9c00bbab798df3691466002b798da452c9813d800ade637cd4b310686002b798df36914b439800ade637cda45794b6
  | 6, 7, 0 => 0x2b7a65f363d4b425800b42b77cda42102a6002b798df369123211800ade9998df352cc96002b7999a452d0912d800ade637cda452d136002b798df369134425800adeaca92636914b6002b798df369110071800ade637cda43c41c6002637cda452d0914d800ade8f98e207cda46002b7a3df369148425800ade63905a452d096002b798df36917f515800b42b798df3691436
  | 6, 7, 1 => 0x2b76914b39c4f0a9800ade6a98df3691096002638d9a452d09055800ade63845f36914b6ade63911f36914b389c00ade637cd4b424266002b798e1c6914b13d800ade8798df3691096002b7a3df369109001800ade638d9a44a9096002b798e386913239dac1ade638a5f36914b7002637cda452ce2055800ade7f7cda452d096002b7a2df36910921180098e127cda452c156
  | 6, 7, 2 => 0x2d0ade636908413d800ade637cda452cc56002b798df36914b021800b9e638a5eb6914b6002c3ade637cda452dab7a3e637cda44241f7002d0ade8f98df3691800ade638da296914b6002b798df3725a4211800ade637cd43424686002b783df36914b0a9800ade6b98df3424686002b798df36914b0f9800addf36913f4242a6002b798da452d090c1800b42b7a5a637cd4b6
  | 6, 7, 3 => 0x2b798df36914b04d800b9663901f352d096002b798df36914b429800ade637cda43ac846002f1a05f36914b425800ade98921a452d096002b77cd09210680a9800ade637cda45a14b6002b798df36f5a452d800b42b798e486914b6002b7a628f7cda442580098df36914b0540e6002b798df36914b035800ade637cd4b424316002bd98df36910920580098df352c680540f6
  | 6, 7, 4 => 0x2b7a3e637cd091a1800bb6b798df36914b6001f36914b4242a055800ade637cda4515096002b798df352d09129800ade637cde26914b6002b798df36914b171ab798df36c54b424a17002b7795a452d09059800ade6383da452c4f6ade637cdaf6914b425eb798e147cda452c3c7002beade637cda452dab798e207cda452ca17002b798df352c68025800ade9998df352d016
  | 6, 7, 5 => 0x2b7a926369109211800b86637cd9552d096002637cda428484055800ade639214b42468600263811f36914b055ab79ee6f7cda452d097002b77cd4b458680a9800ade297cda452c2a6002b798d092106813d800ade637cda4529096002b77cda452d120a9800ade637cda461d4b6002e7aa1f36914b425800ade637cda452cbf6002d0ade8398df3691800ade637cd4b1a0426
  | 6, 7, 6 => 0x2b798da452d09061800b5ab798e38691096
  | 7, 0, 0 => 0xade637cda452d092f8a18002b798e587cda4424847002b798df363d4b424687002b798df36914b4c8e7700000ade638a5a452c4f6002b798e297cda452d397002b798df36914b4246c7ade637cda452d0939ca18002b798e297cda442484700000ade637cda452ce760000098da452d0913c156002b798df36918a52d097002b798df36913e4c9097002637cda452d39424157ade637cda452d092842a8002d0ade637cda452ca17
  | 7, 0, 1 => 0xb9e637ada452d096002b798df36915f52ca1700000ade638d9a452d096002e1ade637cd9552d097bc6b798df3691a152d098002b798df36914b424787002b798df352d0928468700000ade637cda452ce26002b798df377da442484700000ade63849f36914b6002b798df36914b2849c7002b798e477cda452d097002b7a65f36914b4242a7002b77cda452d090a8157002c1ade637cda452d097002d0ade63935f36914b7
  | 7, 0, 2 => 0x2b7a3e8198df3691097002b7a3e637cda4424f17002b798df352d21424687002b798df36917d52d097002b798df36914b4f8a17002d0ade637cda452cc97002b798da452d0913c427002b798e4d7cd4b424687002b798df36918052cc97002b798df3795a452d097002b7a66636914b4244f7002b798da452d0913c157002b798df36914b424677002b798df36914b324c77002b798df377da452cd77002b798df37ada452ca17
  | 7, 0, 3 => 0xade637cda4284846002b798df369180424be7ade63811f36914b424a18002b798df352d0932468700000ade63811f36914b6002637cda452d09054117002e7ade637ada452d097002b77cda452d324242a7002b798df36919352d09700000addf36914b4242a6002b798df36919552ce77002f198e587cda452d097002b79ae637cda4424847002b798df36914b424657002d6ade637cda452d097002b79ee637cda452ca17
  | 7, 0, 4 => 0xade637cda452cf16002b798df36914b424d77002b798da452d324244f7002d0ade637cda452c687002c9ade637cda452d097002b79c6637cda452d097002b798e147cda452d097002637cda452d093f0157002b77cda452d090a8237002637d9f36914b424157ade637cdcc6914b42459800000ade636914b4244f6002b798df37a5a452d097002b798df36919952d097002b798df36914b4e5097002b798df37ada452cc97
  | 7, 0, 5 => 0x2b798df36914b39c4f7002e1ade637cda4424847bc6b798df377da452d098002b7a3e637cda4424da7002b798e5c7cda452d097002b79ee637cda452cc97002b7aa6637cda4424847002b798df352d091a0607002d8ade637cddf691097002b798df36917052d097002b798df36914b459097002b798df36914b4f8c97002b798df36914b424c37002b7a3e637cda4424847002b798e297cda452cfc7002b798df36914b4242f7
  | 7, 0, 6 => 0x2b798da46554b4244f7002b798df36914b424f87002637cdcc6914b424157002b798df36914b39cbe7002b798df36916552d097002b798df3791a452d097002b7aa5f3795a452d097002b798e297cda460d4b7ade637cda452d09284848002b79d2637cda452cc97002637cda460d4b424157002b77cda46554b4242a700000ade637cda4324846002b798df36914b39c2a7002b798df36917752d097002b798df36914b4e1097
  | 7, 0, 7 => 0x2b7a3df36914b4e5097002b798df36914b424d97002638a5f36914b424157002f1ade637cda452ca17ade637cda452d0928496800000ade638a5a452cda6002b7aa663795a452d097002f2ade637cda452d097002d0ade637cde56914b7002b798df36914b424987002b798df36914b424117002b798df36914b424717002b798df36d5a452d09700000ade637cd4b39c686002b798e297cdcc6914b7ade637cda452d09368a18
  | 7, 0, 8 => 0xade8b7cda452d09600000b42b77cda452c2a6002b798df377da44a9097002b798e588a5f36914b7002b7a3e637cda44241c7002b798df36916252d097002b77cda452d0913c2a700000ade637cda45ed096002b798e297cda452d36700263961f36914b424157002d8ade8f98df3691097002dfade637cda452d097002b798e387cda44c9097002b798df36914b424fc7002b7aa6637cda452cf87002b798df67cda452d097
  | 7, 0, 9 => 0xade637cdc96914b6002b77cda452d092f82a7002d0ade637cda4424847002b798df369180424847002b798e297cddf6914b700000bc6b7a3df3691096002b798df37954b424687002b77cda452d0939c2a7002b798df87cda452d097002b798df371da452ce77ade6f98df36914b424a18002b798df3691a152d097002b798df352d091a0677002b798e407cda452d097002b798e1c7cda452d097002637cddf6914b424157
  | 7, 0, 10 => 0x2f1ade637cda452cc9700000addf352d091a02a6b62b798df36914b424a18002b798df3755a452d097002b798da452d0939c4f7002b798df36918352d097002b798df352d091a0657002b798e5e7cda452d097002b7a8a637cda452d097002b798da452d0913c2a700000b42b798da452c4f6002d0ade637cda46654b7002d0ade637cda452d397002b7ada637cda452d097bc6e1ade637cda452d098002b798df36918f52cc47
  | 7, 0, 11 => 0x2d0ade63971f36914b7002b798df36917d52d3e7002b798df36916a52d097002e7ade8f98df3691097002b798df36914b424bc7002b798df3731a452d097002b798e387cda452ca17002b798df36914b4bd097002b798da452d092f84f7002b798dfe7cda452d097002b7a5a637cda452d097002b798df36b9a452d097002e598df3795a452d097002b798e0f7cda452d097002b8ade637cda452d097002b798df36914b39cd87
  | 7, 0, 12 => 0x2b798e587cda452d097002b798df36919e52d097002b7a3e637cda44a909700000b42637cda452cfc6002b798df36913e42484700000ade7b7cda452ce76002b798df36914b4d9097002b798e297cda452d097002b798df3771a452d09700000adea498da452d0960000098df36914b284156002b798df37ada4424847b9eb798df36914b4a909800000ade6352d091a04f6002b798df352d39424687002b798df378da452d097
  | 7, 0, 13 => 0x2b798df36914b324c47002a998df36914b424157002b798df36914b4ed097002b798dfb7cda452d097002b7a3e637cda463d097b9eb798df36914b424a18002b7a3e638a5f36914b7002b798df3725a46554b7002b798e2e7cda452d097002b798df36914b424907002b798df36914b39c847b86b798e387cda452d098002b79ee637cda4424847002e7ade638e1a452d09700000ade637cda452cad60028f98df36914b424157
  | 7, 0, 14 => 0x98df36914b32415600000ade637cda4424236002b798df3775a452d097002b798e4d7cd8352d097002f2b42b798df36914b7002e1ade638a5f36914b7002b7a3e637cda4424a1700000ade637cda452c396002b7a66637cda452ca17002e198df36914b424157002b798df36914b284157002b798df36916b52d097002b7aa6638a5f36914b7002b798df36914b39cda7002b798e387cda452cc97002b798df377da452d097
  | 7, 0, 15 => 0x2f4ade637cda452d097002b79ae637cda452d097ade637cda463d4b424a18002b77cda452d090a829700000ade7898df36914b6002b798df36914b4c5097002b798e2987df36914b7002b798df36917b424e77002b798e3d8a5f36914b7002b7a3e63935f3691097002eeade638a5f36914b7002b798df377d4b4a9097ade637cda452d2a424a1800000b62637cda44f9096002b798e347cda452d097002d0ade637cda452cfc7
  | 7, 1, 0 => 0x2b7a65f36918f52d097002b798df36914b4c8a17002b798df37314b424c97002b7a66637cda452cc97002b798df37a1a452d097002b798df36914b324157002b798df36914b424727002bdade637cda442484700000ade637cda452ca16002c6ade637cda452d097002b77cda452d092102a7002b7a66637cda452cf57002b798da452d0913c487002b798df352d093f0687002b798df36914b424b17002b798df36914b50d097
  | 7, 1, 1 => 0x2b798df37a9a452d097002b798df36914b521097002b7aa6637cda452d09700000ade637cda452d216002b798df36915152d097002b798df36914b424937002d0ade637cdcc6914b7ade63935f36914b424a18002b798da452d092104f7002b7a3e637cda452d097002d8ade637cda452ce77002d4ade637cda452d097002b77cda452d093682a7002d0ade637cda460d4b7002b7a3e637cda4424c97002d8ade637cda44f9097
  | 7, 1, 2 => 0x2eeade637cda452d09700000ade637cda452cc96002d0ade638a5f36914b7002e7ade637cda4515097002b7a0e637cda452d097002f1ade637cda4424847002b798df36914b424007002b798e297cda46014b700000ade637cda452cf56002d098df36914b424157002e1ade637cda452d097002b798df360d4b424687002637cda46014b424157002f3ade8f98df369109700000ade637cda452cb66002b798da452d093684f7
  | 7, 1, 3 => 0x2b798df36914b39cad7002b798df36914b424217002e198df36919552d097002b798df36919552ca17002b7a62637cda452d097002b798e1f7cda452d097002b798df36dda452d097002b798e3d7cda452d097002d0ade63961f36914b7002b798df36914b4c8c97002b798df3711a452d097002b798df36914b4244d7002b7a3e637cda4424687002b798df36914b4242e7002b798df37314b424687ade637cda452d09324a18
  | 7, 1, 4 => 0x2637cda452d3e424157002b798df36913e4a9097002b798e407cde552d09700000ade8f98df3690e76002b798df3691090a8237002b798e297cdeb6914b7002b798e587cd4b42468700000ade637cda452d016002d8addf36914b4242a7002637cdeb6914b424157002b798e297cd4b424687002b798e317cda452d097002e4ade637cda452d097002e7ade637cda452ce77002d0ade637cddf6914b7002b798df36914b424ba7
  | 7, 1, 5 => 0x2b798df36919552cc97002b79ee638a5f36914b7002637cda452d09054107002b79ea637cda452d097002b798e387cda44248470027b98df36914b424157002b798e297cda452d3e7002d8ade636914b4244f7002b798e207cda452d097002b798df36919252d097002b798df36914b4a8e77002b798df36914b424037002b798df377d4b424687002b798e357cda452d097ade637cda452d09284688002b798dfb7cd4b424687
  | 7, 1, 6 => 0x2b7ab6638a5f36914b7002b798df36914b4f5097002b798df36914b424257002b798df36914b39ca17002b7a3e637cde569109700000ade638a5f3690846002b798da452d0913c4b700000ade637cda46294b6002d0ade637cda452d097002b798df36914b2842a7002b798df36918052d0970000098df369109210156002b798df36914b424c77002e1ade63935f352d097002b798df36914b2844f7002b798df36918f52ce77
  | 7, 1, 7 => 0x2b798df3751a452d097002e7ade636914b4244f7002d0adea998df36914b7002b7a3e637cda464d09700000ade637cd4b28468600000ade8f7cda44242a6002b798df36914b4249c7002b798e4d7cda452ce77b06b798df36914b424a1800000b06b798df36914b6002b7aa2637cda452d097002b798df36914b465097002d0ade8f98df36914b7002b798df36914b2f8a17002b798df369109210817002e7addf36914b4242a7
  | 7, 1, 8 => 0xade8f98da44244f6002b7a3e637cde9691097ade637cde56914b424a18002b7a3e637cda44e5097002b7a3e637cd4b424687002b798df36914b515097002f5ade637cda452d097002b798df36914b3244f7002b798df37ada452d097002e1b42b798df36914b7002b7a66637cda4424847002b77cda452d2a4242a7002b798df36915f52d097002b79fa637cda452d097002b798df36910921015700000ade637cdd7691096
  | 7, 1, 9 => 0x2bcade637cda452d097002b79da637cda452d097002d8ade638e1f3691097002b798da452d2a4244f7002b7aa6637cd4b42468700000ade8f98df3690f1600000ade637cd4b484686002b798df36914b4f9097002b798df36914b39cc9700000ade637cda45f54b6002b77cda463d4b4242a7002b798df36914b424457002eeb42b798df36914b7002b798df36914b3242a700000ade636914b13c426002b798e4d7cda452ce27
  | 7, 1, 10 => 0x2b798df3691092107d700000ade637cda4424846002b798df36918c52d09700000ade637cda4600be6002b798e047cda452ca1700000ade637cd4b324686002b799a636914b4244f7002b798da463d4b4244f7002b77cda452d092842a7002e1ade637cd4b424687002b798df36914b424107002b798df36914b324be7002b798df3709a452d097002b798e317cde5691097002b79ee637cda452d097002b79de637cda452d097
  | 7, 1, 11 => 0x2b7a46637cda452d09700000ade637cda45c14b600000ade637cda452d166002b798df36914b39c687002f1ade638a5f36914b7002b798df36914b4245d700000ade637cda452cd76002b79d2637cda452d09700000ade63851f36914b6002b798da452d092844f7002f198df36914b424157ade637cda452d39424a18002b798df369132424847002b7935f36914b4242a700000ade637cda46654b6002b7ab6637cda452d097
  | 7, 1, 12 => 0x2b798da452d093244f7002637cda453d4b424157002b798e207cdeb6914b7002b7a3e637cda4424fc700000bc6587cda452d096bc6b7a66637cda452d098002bdade637cda452d097002d0ade637cda46014b7002b798df36914b4248d7002b798daa6914b4244f7002b77cda452d093242a7002b798df36914b4248f7002b798df36917052d327002b77cda86914b4242a700000ade63971f36914b6002b798e4d6914b4244f7
  | 7, 1, 13 => 0x2d0ade637cdeb6914b7002b77cda452d091a02a7002b798da45554b4244f7ade637cdb56914b424a18002d0ade637cd4b424687002d7ade637cda452d097002bbade637cda452d097002b798e388a5f36914b7002b798df36914b368a17002b798df36014b424687002b798df36914b424bd700000ade637cda452cf86002638e1f36914b424157002b798df369195424847002b798e387cda44a9097002b798df36914b284847
  | 7, 1, 14 => 0x2d0ade7b98df36914b7002b798df36914b4c1097002b798da452d091a04f7002b798df36917352d097002b798df36914b49d097002d0ade637cda452d3e7002b7a3e637cda460d097ade637cda452d093f0a18002b798df3795a452ce77002f1ade637cda452d097002f1ade587cda452d0970000098e297cda452c156002b798df36914b284967ade637cda452d0928498800000ade637cda44241c600000ade637cda452c986
  | 7, 1, 15 => 0x2b798df36914b424dd7002b798df36914b368c97002b798e487cda452d097002b798df3691092104f7002b798df3745a452d09700000addf36914b39c2a6002b79be637cda452ca1700000ade63871f36914b6002ccade637cda452d097002b798df37ad4b424687002b798df36914b424597002daade637cda452d097002b7a3e637cdcc691097002b798df36914b324847ade7b98df36914b4241f8ade9998e387cda452d098
  | 7, 2, 0 => 0x2b798df36914b4e4e77002b7a3e638a5f3691097002b79ee637cd4b424687002b798df36914b424277002b7a66638a5f36914b7002bcade637cd4b424687002b798df36910939c847002b798e297cda452c157002b798df3729a452d097002b798df36914b424bb7002b798df352d3e424687002b798df36914b424e57002b798df3691092102a700000b42b798df36908460029998df36914b424157002b798df36914b424887
  | 7, 2, 1 => 0x2b77cde56914b4242a7002b7a3e637cddf691097bc6b798df36919552d09800000ade637cd09210686ade637cdcc6914b424a18002b798e387cda452d097002b798df36914b424c47002b798df36914b4582a7002b7a3e63961f3691097002b798df36914f52d09700000ade6383df36914b6002b798df3691092f8847002d8ade637cda452ca17ade637cda460d4b424a1800000ade636914b39c4f6002b7a5a63961f352d097
  | 7, 2, 2 => 0x26498df36914b424157ade638a5f36914b424a18002b7a86637cda452d097002b798df36914b4246e700000ade638a5f36914b6002637cda452d32424157002b79a2637cda452d097002b798e447cda452d097002b7a0e63961f3691097002b7aa1f37ada452d0970000098df36914b424156002b798df352d091a05d7002b798e477cdeb52d097ade637cddf6914b424558002b798df36917b52d09700000adea9795a452d096
  | 7, 2, 3 => 0x2b798df36914b424097002b77cda452d394242a7002b798e337cda452d097ade637cddf6914b424a1800000ade638e1a44c9096002e7ade637cda452ca17ade637cda452d09284908002f1adea97cda452d097002d8ade637cda452cc97002637cda452d090540f7ade63961f36914b424a18002b798df36914b424817002b798e297cda452d327002b798df36914b424b97002b798de56914b4244f7002f1ade8f7cda452d097
  | 7, 2, 4 => 0x2637cda46554b424157ade638e1f36914b424338002b798df36f5a460d4b7002b798df36914b3f0e77002b798df36914b4a8a17002b798da452d394244f7002e1ade637cda450d097002f1b42b798df36914b7002b77cda452d164242a7002b798df36918252d097002b798df36914b42442700000ade8f98df3690a16002b7a66637cda452d097002b798df36914b424517002b798df36914b42415700000adda452d0913c2a6
  | 7, 2, 5 => 0x2b798df36914b4247d700000ade637cda452d09600000b1ab798df36914b6002b7a66637cd8f52d097002e1ade8f98df3691097002f1ade637cd4b424687002b798df369126424847002b798e1c7cda452ce77002e7ade637cda452cc97002b7aa68f98df3691097002b798e297cda46554b7002b798df36918f52ca17002dab42b798df36914b7002b798df36918d52d09700000ade637cda45ece76b9ee1ade637cda452d098
  | 7, 2, 6 => 0x2b798df36914b424237002d0ade638e1f36914b7002b798e4d7cda452ca17002b798df36914b4a8c97ade8f98df36914b424a18002b798df36914b4240f7002b798e577cda452d097002b798df36918352ce77002b798e5f7cda452d097002b7992637cda452d097002b798df36914b425057002b798df36914b424547002b7a02637cda452d09700000ade8f98df3690c96002b798df36914b4c909700000ade637cdcc52cc96
  | 7, 2, 7 => 0x2b798df37bda452d097ade8f98e4d7cda452d098002b77cda452d093f02a7002b7a6663935f352d097002b798df37b9a452d097002637cda452d0913c157002b798df36918f52cc97002b798e437cda452d097002b798df36914b4a5097adea998df36914b424a18002b798df36914b39cbc7002d898df36914b4f9097002b798df3731a452ce77ade637cda452d09284938002b798df36910936884700000ade637cda452c936
  | 7, 2, 8 => 0x2637cda452d092f8157002b7aca637cda452d097002b798da452d093f04f7002b798e297cda452ce77002b798e528a5f36914b7002b798e387cd4b424687002b7a72637cda452d097002b798df36914b324a1700000bbab798df36914b6002b798e297cda452c2a7002637cda452d0939c157002e1ade637cddf52d097002637cda452d090a815700000b42637cda452c156b86b798df36914b424a18002b798e297cda452c4f7
  | 7, 2, 9 => 0x2b798df36914b4dd097002b79a2637cd4b424687002b798df377da452ce77002b798e29849f36914b7002d0ade637cda452c0970000098df352d091a0156002b798e4d7cda452cc97002e798df37ada452d097002b7a66637cd4b424c97002b798e367cda452d097002b798e297cda452cbe7002b798df36919552d097002b798e587cda452ce7700000ade639358352d096002e7ade63935a452d097002b77e1f36914b4242a7
  | 7, 2, 10 => 0x2b798df36914b284687002d8ade637cda4424847002b798df36f5a452d097002b77cdcc6914b4242a7002b798df36914b324b67002d0ade8f98df3691097002b798df3735a452d097002b8addf36914b4242a7002b7a3e637cda4601097002d0ade9998df36914b7002b798df36914b424337002b7a52637cda452d097002b798e2f7cda452d097002d0ade637cda452c157002b77cda460d4b4242a700000ade638a5f352c686
  | 7, 2, 11 => 0x2b798df36914b4241f7002b798df36914b4242a700000b42b798df36914b6002b7961f36914b4242a7002b798df36914b484687ade637cda46014b424a18002b7a3e637cdeb691097002b798df36915952d097002b798df36914b4244f7002b78a5f36914b4242a7002b798dcc6914b4244f7002b7a66637cd4b424687002b798df352d091a015700000ade63881f36914b6002b798da460d4b4244f7002b798df36914b505097
  | 7, 2, 12 => 0x2b7a3e637cda452ce77002e7ade637cda4424847002c1ade637cda452ca17002b7a3e7b98df3691097002b798e586914b4244f7002b798df36914b324687002b798df36914b424be7002b798df375da463d097002b7a3e637cda44f9097002b798e296914b4244f7002b77cddf6914b4242a7002d0ade637cda452d327002b798df36914b424e77002b798e527cda452d09700000ade987cda452d096b42b798df36914b424a18
  | 7, 2, 13 => 0x2637cda452d0921015700000b96637cda452d096002b798df36912a424847002dcade637cda452d097002b798df3795a452ca17002e1ade637cda452ce77ade637cdeb6914b424a18ade637cda457d4b424a18002b798df352d32424687002b7aa6637cda452ce77002b798ddf6914b4244f700000addf3691090a8236002b798df36914b424e2700000ade637cd4b424686002b798e127cda452d097ade637cda452d092849c8
  | 7, 2, 14 => 0x2b798e047cda452d097002b798e357cdeb691097002b798e297cda452cda7002b798df37754b4f9097002f1b9e637cda452d097002b798df36918152d097002637cda452d09368157002b7a61f36919552d097002b798df371da452d09700000addf36914b2842a6002b7a468f98df3691097002b798df36918f424847002d0ade637cda46554b7ade7b98df36914b424a18002b798e297cda452c847ade637cda452d3e424a18
  | 7, 2, 15 => 0x2b798df36914b424f17002b7aa5f36914b4242a7002d0ade637cda452d417002b798df3795a452cc97002b77cda45454b4242a7002b798df36914b424d87002e5ade637cda452d097002b798df36554b424687002b798df375da452d09700000ade636914b2844f6002b798df36914b4e4a1700000adea87cda452d096002b7a3df36914b4242a700000ade6391df352d096002b798df369109284847002b798df36917e52d097
  | 7, 3, 0 => 0x2b798df36914b424297002d0ade637cda452c2a7002637cda452d09054127002b798df36914b499097002b798df36914b424487002b7aa6636914b4244f700000addf36914b3242a6002d0ade637cda452c4f7002b7a3e637cda452cf1700000ade8f7cda44e5096002e1addf36914b4242a7002b7a3e636914b4244f7002b7a06637cda452d097002b798df36914b424167002b798e4d7cda4424847002b798df36914b424057
  | 7, 3, 1 => 0x2efade637cda452d097002d0ade637cda452cbe7002b798df36914b42484700000ade636914b3244f6002b798df36918052cbe7002b798df36914b4e4c97002d898df36914b424157002b798df3691092107b7002b798df3691092107f7002f1ade8f98df3691097002b798df369109324847002b77cda452d090a8217002d0ade637cda452ce77002e1ade636914b4244f7002b798df36918052ce77002b7a2e637cda452d097
  | 7, 3, 2 => 0x2b798df37ada452ce77002b798df36e1a452d097002b798df37b5a452d097002b798df352d0939c687002b798df36d5a452ca17002c4ade637cda452d097002b798df352d091a02a700000b42b798df352c686002b798df36914b424da7002b7a92637cda452d097002b798df36914b324c37002b798df35654b424687002b798df352d091a04f7002d8ade638a5f36914b7002b798da452d0913c4d7002637cda452d0d424157
  | 7, 3, 3 => 0xb32b798df36914b6002b77cda46014b4242a7002e798df36914b424157002b7a3e638e1f3691097002b798df36914b4248b7002b798df36914b4f8e77002b7a9263961a452d097002f1ade637cda452d057002b798df369109210687002b798df36914b3f0a17bc6b798df36914b424a18002637cda452d09054147002b798e296914b424da7002b798df36914b424967002b798df352d092f8687002b798df36914b284987
  | 7, 3, 4 => 0x2d0ade636914b4244f7002b798e297cda452c397002b798df3725a452d09700000ade637cda439c846002b798da46014b4244f700000a3e637cda4424156002b798df36914b424127002b77cda452d090a8257002b798df36917c52d097002f1ade997cda452d097002e7ade638a5f36914b700000ade637cddc691096002b79be637cda452d097002d0addf36914b4242a7bc6b798e4d7cda452d098002b79ee637cda452ce77
  | 7, 3, 5 => 0x2b77cdeb6914b4242a7002b798df3731a452ca17ade638e1f36914b424a18002b798df36914b4241c700000ade637cda452cc46002b798df36914b435097002b798df377da44c9097002b798e297cda452d2a7002e3ade637cda452d097002b798df36914b3f0c97002d8ade637cda452d097002637cda452d2a424157002b798df36918352ca17002b7a868f98df3691097002b798e366914b4f909700000ade8f98e297cda46
  | 7, 3, 6 => 0x2b798df3795a4424847002b798deb6914b4244f700000ade63901f352d096002637cda452d09284157002b7a668f98df3691097002b798df36914b4244b7002b79e263961f36914b7002b77cda452d3e4242a7002b798df36914b424ff700000ade637cddf4a9096002b7a3e637cda4424157002b798e297cda463d4b7002b798df369109210787002b798df36914b424637002637cda463d4b424157002b798da452d194244f7
  | 7, 3, 7 => 0x2b798df36918352cc97002b798df36914b4240670000098df36914b0540f6002b798e5d7cda452d097002b798e587cda452ca17002d0ade637cda452c847002d098df36914b424fc7002b798da452d0913c45700000ade637cda450d096002b798e147cde56914b7002b79edf36914b424e7700000ade6b98df3691096002b798df3771a4655097002b798df36914b424147002b798e297cda452ca17002b79edf36914b4242a7
  | 7, 3, 8 => 0xade637cda452c096002d0ade637cda452cda7002b798df377da452ca17002b798e4d8a5f36914b7002b798df36914b424a77002b79ee636914b4244f7002b798df36917552d097002e7ade637cda452d09700000addf3691092102a6ade63936447cda452d098002b798e0f7cda452cc97002b798df37c1a452d09700263935f36914b424157002b798df36914b284907002b798da452d3e4244f7002b798df36914b424ad7
  | 7, 3, 9 => 0x2637cda452d0932415700000ade63921a452d09600000addf36914b4582a600000ade63691092104f6002b798df369139424847002b798df352d0921068700000ade637cda452c426002637cda56914b42415700000ade8f98df3691096002b798df36914b424397ade9998df36914b424a18ade637cda452d09284158002d0ade637cded6914b700000ade9698df352d096002b798df36916a52cc97002b798df3731a452cc97
  | 7, 3, 10 => 0xade8398df3691096002b798df3769a452d097002b799a637cda452d097002b79e2637cda452d097002b798df36918f52d097002b798e587cda452cc97002b798df36919452d097002b798df3765a452d097adea998df377da452d098002b798df352d09368687002b798e297cda452cc97002b798df36914b0540f7002b798df36914b4a9097002f1ade637cda452ce77002b798df36914b424557002b7a3e637cda44c9097
  | 7, 3, 11 => 0xade638c5f3691096002e3b42b798df36914b7002b7aca8f98df3691097002d8b42b798df36914b7002637cda452d091a0157002b798df36919b52d097ade637cda452d32424a1800000ade637cda452d056002b798df36914b39ce57002b798e4d6918352d097002b798df36914b424a17002b798e386914b4c9097002b798df36914b4a1097002b798df377da452cc97002eeb9eb798df36914b7002ccade637cda452ce77
  | 7, 3, 12 => 0x2bbade636914b4244f7002f1addf36914b4242a7002b798df36a9a452d097002b798df36914b485097002b7aa6637cda452ca17002b798e486919552d097002b798e387cda452ce77002b7a4e637cda452d097002b798df36914b39cc47002b798df36914b284937002b7a3e637cda465509700000ade637cddd52d096002b798e4d7cda452d097002b798e297cda452c687002b7a3e637cda452ca1700000ade637cda452c0f6
  | 7, 3, 13 => 0x2b798df36914b424c97002f0ade637cda452d097002b798df3691093f0847002c6ade637cda452cc97002b798e4d7cd4b4a90970000098df36914b39c156002b798df3695a452d097002b798df36a1a452d097002b798df36914b424f57002d8ade637cd4b424687002b7a2df36914b4f9097002b798df36914b424b6700000ade638d5f3691096002b798df36917b52ce77002e1ade637cda452ca17002b798df36914b4f1097
  | 7, 3, 14 => 0x2b798df3721a452d097002b77cda452d090a8277002b798df36915552d097002b7a3e637cda452cc97002e7adea998da452d09700000ade997cd8f52d096002e7b42b798df36914b7ade637cda46554b424a1800000ade9998df352cc96002b798df36914b425037002b798df36914b4247b7002b798df36914b4247f7002b798df352d091a0637002f1ade636914b4244f7002e1ade9998df352d097002b798e297cda46294b7
  | 7, 3, 15 => 0x2b78e1f36914b4242a7002b7a3e637cda4424e77002b798df3701a452d097002e1ade637cda452cc97002637cde56914b424157002b798df36914b425017002b7a66637cda452ce77002b798df36914b39c157002b7a3e637cda44242a700000b42b7a3e637cda46002b798df36914b424607002f3ade637cda452d097002b798e087cda452d097002b7aa6637cda452cc97002b798df36914b13c427002b7a3e637cda44244f7
  | 7, 4, 0 => 0x7cda452d090a8156002d0ade637cda463d4b700000ade637cda4515096002b798df3731a4424847002b798df36914b424197002b798dfe7cda4424847002b798df36b9a4424847002b7a3e637cda4424be7002b798e247cda452d097002b798df36914b424687002d0ade637cda452d2a7002e7ade637cd4b424687002b798e297cde56914b7002b798e3e7cda452d097002b798df36918342484700000ade637cdbd6914b6
  | 7, 4, 1 => 0x2e1ade637cda452d017002b798df352d2a424687ade637cda46014b424728002b798df36918052ca1700000b86637cd9552d096ade637cda452d092844f800000ade297cda452c2a6002b798df36914b324ba700000ade8f98df3424686002b798e386914b4244f7
  | 8, 0, 0 => 0x2b798df36914b325ae1ade637cda452d097adea998df36914b425eb7a3e637cda452d097002b798df36914b285ab798df377da452d097ade63961f36914b425eb798e297cda452d097ade637cdcc6914b425eb798df36918352d097ade637cda452d093f1c00ade636914b4244f6ade637cda452d39425c00addf36914b4242a6ade637cde56914b425c00ade637cda452ce76
  | 8, 0, 1 => 0xade637cda452d0913deb798df36919552d097ade637cda452d32425c00ade637cda452d096ade9998df36914b425eb798df36914b424157002b798e297cda452d80098df36914b424156ade638e1f36914b425ef1ade637cda452d097002b798df369109211ab79ee637cda452d097ade637cda452d3e425eb798df37ada452d097b42b798df36914b425eb798df36918052d097
  | 8, 0, 2 => 0xade637cda452d091a1eb798df36914b424c97ade63935f36914b425eb798df36914b424a17ade637cda463d4b425eb798df36914b4a9097002b7a3e637cda4425ae7ade637cda452d097b62b798df36914b425eb798df36914b424da7ade637cda452d09211c00ade637cd4b424686ade637cda452d092f9eb798df36914b424e77ade637cda452d090a9c00b42b798df36914b6
  | 9, 0, 0 => 0xade637cda452d096
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc001c0019000707ff03c1c0003ff03ff00c03ffffffffff00ffff0000ffc000e7000039a00fc630000194000003ffffff
  | 0, 1 => 0x39ce38ce68000e70000000000000e000e6003ffffffffff00ffff1fff19c03f18fffffff00fc631c7319403f18c000000
  | 0, 2 => 0xff0000ffffffffc00000003ff00ffffffffffc03fffc00000000039cffffe68000003fffc0000fc00fc00ff0038f800fc3e3
  | 0, 3 => 0xf00001c73197fc707ff03c1cff0000ffffffffc0003f03c1cff03ff03ff00ffc0003ffffffff000003ff00ffffffc0003ff
  | 0, 4 => 0xffff00003f003f003fc000000fc00ff0038f800fc3e300000003f0f8fc00e738e339af00000e38ce683ff18c71cc65
  | 0, 5 => 0xff03ff000000fffffffffffffffffff0000003fff18ffffffffffc63ffffffffc0003ffffffff00000000000000003fffc00
  | 0, 6 => 0xfc000000193fc707ff03c1cff1c1ffc0f073fffffc0003ffff1c1f0000073fc0ffc0ffc03ff03ff03ff00ffffffc0003ff
  | 0, 7 => 0xffffff0000ffffffffc000067fffc63ffffffc3ff18c71cc65fffc630000ffc3ff18c71cc650ffc63000019403f18c000000
  | 0, 8 => 0xe3e003f0f8c038f800fc3e300e3e00000f8fc00e738e339af0039ce38ce6bc00e7000039a00039c0000000000000000398
  | 0, 9 => 0xffffff0000ffffc0e7000039aff0000000000003fffc00000000ffff000000003f003f003fc00fc00fc00ff003f0000003fc
  | 0, 10 => 0xff1c1ffc0f073fc0ffc0ffc03ff001f000f003ffffffffffffff0000000000003fffffffc00ffffffffffffffc0003fffc00
  | 0, 11 => 0xf0039c038ce6bc00e738e339af0039c038c0083ff18c01cc650f00631c731943ff18c71cc650f00630073007fc007ff03c1c
  | 0, 12 => 0xff0000000000003fffc0000000003ff0000000000003fffc0000000003ff000000f800fc3e300e3e003f0f8c000f800fc003
  | 0, 13 => 0xffffff03ff19ffc0fffffffff0003fffc00ff3fffffffffffffffc00fc00ff3fffffc7ffc67ffffff03ff19ffc0ffc0ffc03
  | 0, 14 => 0xf1c631c730143ff18c700c650f1c031c73197fc700ff03c1c0ffc631c731943c700c700c04ffffff03ffffc03f0000ffffc
  | 0, 15 => 0x1c1f0000000000003fffc00000000fc0f00003f003f003fc001c00fc00073c00e7380339af0039ce38ce6bc00073803018
  | 1, 0 => 0xffe3e003f0f8ffc7ffffffc1ffffffffc0fffffc707ff03c1cff0000fc0f003fc7003f0001cff0000000000003fffc000000
  | 1, 1 => 0xff1fffffff07c007f83ffc01ffffffffc0fffc038f83f03fe3ff1c1fffffffc00707c0fc3e3ff1c1ffc7f1f7ffffffffffff
  | 1, 2 => 0xfc001c7319000000071cc0000fc601c7019403f003f003fc00fc001c0019003f00000000000e06003f0f8c03818001c061
  | 1, 3 => 0xf00001c730003ff0007000640fe06000701843c000000000000fc631c7300003f18c70006400fc63007018403f18c000000
  | 1, 4 => 0xfffffffffffc3c0e738e339a0ffc7ffc7f1f43ffffc7ffc670fffff1c73ffc3ff18fffffff0ffc631c731943ff18c000000
  | 1, 5 => 0xfffc7f1c731f7fffffc71cc67fffc63ffffffc03f18c0fc3e3f0fc63e38ce6bfff18ff1fc7dfffc631fff19ffff18c71cfff
  | 1, 6 => 0xffffffffffffffffffc7ffc67ffffff03ff00c03fffc000000f0ff9c1f8c19bfff1fc71fc65ffffff1c73fffc00e7071cf9a
  | 1, 7 => 0x39ce38ce68000e000e03820000000000000000e000000000000000380000000000000380fffc7ffc7f1f7c381f381f079
  | 1, 8 => 0x38000000000000000e00000000000000000000e0000003c7e0c7e0f86f0039c0380e68000e000fc3e3
  | 1, 9 => 0xf0039ce000e6bfc0003ffffff0f0000fc73ff4000003f003fcf00000e38ce68000e738e339a000000e000e60000000000000
  | 1, 10 => 0x380e380e68000003800398000380e000e60000e000e038200038000000000000038e03980f0063e073e67c00073803398
  | 1, 11 => 0xe000e60000000000000000380e38ce083ff18f8e306500039ce38ce680000038e30000000000000000000000000000
  | 1, 12 => 0x39c00000000000000000000000000000000000e038e339a000000e000e600000038e3398000000e000e600000038e3000
  | 1, 13 => 0x39c0380000000e700003800f039c1c73197fc0e73f03c1cf0039ce00c063c00e700e3002f0039c0000e68000e738e339a
  | 1, 14 => 0x39c0000000000e738e039a00039ce000e60000e70000000000000e000e60000e7380000000039c0380e08000e70000000
  | 1, 15 => 0xf003800380e0bc3f18c71cc65f0039c0000e6bc0000000000000039ce38ce60000e7000000000039ce38ce08000e738e3000
  | 2, 0 => 0xf0039ce000e63c00e700e0382f0039c0000003c000038e3398f00000e38c003c00e038e039af00000e000e63c00000000000
  | 2, 1 => 0xff039ce3ffe6ffc0e738e33fff0fffffffffffc00e73ffff9af003ffe3ffe6fc00e73fffffff0039ce38ce6bc00e738e3000
  | 2, 2 => 0xff03ffe38ce6ffc0e73ffffffff039ce38ce6bc00e73ffff9af0039cff8cffbc00e738ff3fb00039c03f0f8ffc0e73fe3f9e
  | 2, 3 => 0xf003ffe38ce6bfc0ffc0ffc030003ff0000003c00e738fff9af003fce3fce6ffc0e7f8e3f9affffffe38cffffc0e738e339a
  | 2, 4 => 0x3fc7e7ffe3f9eff039ce38ce6bfc7e7ff03c1cf0039cff8fe6bfc0fffffffffff03ffe3ffe6ffc0e738e339a
  | 2, 5 => 0xe3800380f8bff807c003fe000fc000000ff0038f800003e300e00003f0f8c0380000003e00000000000000038000000000
  | 2, 6 => 0xe00003f0f80000e000fc382ff1c1f03f0070000f800fc00300000003f0f8c0000000fc0000000000000000000000000000
  | 2, 7 => 0x3f0f8c00000000000000e3e003f0000038f800003e000e3e00380e0bff8f83f03c1c00e3e00000000000000000000
  | 2, 8 => 0xe00003f0f80000e000fc38200000003f0000038e000e03e200e0000000f800000000000000003800380e0800707ff03c1c
  | 2, 9 => 0xffffffffffc03fffc0fc3e300e3ff03fff8c03fffc0fc3ff00e3e003f0f8c038f800fc00000e3e00000f80038f80000000
  | 2, 10 => 0xe3ff03f0f8c038f800fffe3ffffff03f0ffffffffc0003ff00ffff03f0f8c03ff800fc3ffffe3e0ffffffffc0003ffffff
  | 2, 11 => 0xfffe31ff3f9c3ff18c71cc6500ffe303f0f8c3fff8c71cc650ffc631ff31943ff18c71cfe5ffe3ff03fff8ffc0ffc0ffc03
  | 2, 12 => 0xe3e003f0f8c0000038fc398f0e39ce38cfebc00e738e339af0039ce38ce680380038003f8000000e000e60000003800398
  | 2, 13 => 0xf0039ce38ce68000e700fc000f0039ce38ce68000e70000000000000e3fc000038f838fc3fb00e3e003f0f8c000003800398
  | 2, 14 => 0xf0e3fce38ce6bc00e738e339a00e3fc0000000000e7000000000e3e0e3fcf8c038f800fc3e300e3e003f0f8fc00e738ff39a
  | 2, 15 => 0xf0039ce3fce6bc38f800fc3e3f0039ce38ce6bc0000000000000e3fc03f0f8c000e700fc00000e3e003f0f8c000e70000000
  | 3, 0 => 0xe000e6000000000000000fc00fc00193fc0ffff00003000000fc000000000000000000000000000003c38ff38ff3fb
  | 3, 1 => 0xfc0000000000000000000000000000000000038003f003e0000000fc00ff0000003f00398000000e000e60000003f00000
  | 3, 2 => 0xfc001c00190000ffc0ffc03000000000000003f003f0000000fc000000f8003f003800398000000e000e63fff0000ffc03
  | 3, 3 => 0xfc00000000003f0000000e000e000fe000000380039800e0000000f80000003f003fc000000e000e60000000000000
  | 3, 4 => 0xff0000ffffffc3ff003f1cffd00ffffffffffc03f003f003fc00fc00fc0000003f0000003e000fc000000000000003f00398
  | 3, 5 => 0xffc63fc73197fff07ff03ffcff1c1ffc0f073fff07ff03c1c00fc00fc0fff3fffffff003ffffffff0000ffffff003ffffff
  | 3, 6 => 0xff80ff80ff803f003f003fc0ffc63fc73ff43ff003f003fc0f0000e000e603ff18c71cc6500fc63fc00ff03ff18c71cc65
  | 3, 7 => 0xfc00fc00ff003f003f003fcf0039cff8ce6bc00e738e339a00039cfc00003c00e738e339a00039c0000000000003fe3000
  | 3, 8 => 0xff9cfc00ff003f003f003fc00039c0000003c3fe738e339af0039ce38ce6803fe7000000000039c000000003f003fe33fc
  | 3, 9 => 0xe3e003f0f8c000e03ffc39a000000fff0003c3fe73fe33fef0039cff8ce6bc3f003f003fcf0039ce38ce6bc00000000000
  | 3, 10 => 0xffe003f0f8c038f800fc3e300ffe0000000003f003ffc3fc00fc00fc00ff003f003f003fc00e3e0fff0f8c038f800fc3e3
  | 3, 11 => 0xffe0fff0ffc03ff800fc3e300fc00fc00ff0038f800fc3e3000380e380e6800000000000000ffe0fc00ff003f003f003fc
  | 3, 12 => 0xff00000000ffc03ffffffffff0000000000000000000000000f0fffcfffcfffc00e738e339a00fffc03f0f8fc00e73fff39a
  | 3, 13 => 0xfc000000000000fc000000000e38c00003fffc0003ff0000000000000000003f0000000000003f00000000038e3000
  | 3, 14 => 0xff0000ffffffc03ffffffffff00039cffffe6803f18ffffc65000000ffff000000003f0000000000003f0000000000000000
  | 3, 15 => 0xfc00ffff193fc707ffffc1cff1c1ffc0f073fc707ff03c1cff03ffffff00ffc0ffc0ffc03ff03ff03ff00ffc0003ffffff
  | 4, 0 => 0xffff003fffffffffc67fffc63ffffffc3ff18ffffc650ffc631c7319403f18ffffc000ffc631c7319403f18c000000
  | 4, 1 => 0xffffe60000003fffc00000000ffff000000003800398000000ffff0000000038003980000000000000000e03ffff82
  | 4, 2 => 0x39cfc00e63c00e738ff39a00039c03f0e0bc00e738e339af0039ce38ce68000e7000000000039c0000000000e03ffff9a
  | 4, 3 => 0xf000000000000000e73ffff9800039cffffe08000e73fffc00000000ffff000000003fffc0000039c0000003c00e73fe339a
  | 4, 4 => 0xf0039ce38ce6bc00e70000000f00000ffffe63c00003fffc00f0039cff8ce6bc00003f00398f0039ce3fce6bc00e738e339a
  | 4, 5 => 0xe3e00000000038003ffffe0000000ffff003fc0fffffff9b0003ff0000003fc0e73fffffff0039cffffe6bc00e73fffc00
  | 4, 6 => 0xe3e003f0f8c000003fffc0000e3e003f0f8c00000000000000e3e0ffff000000003fffc0000e3e003f0f8c038f800fc3e3
  | 4, 7 => 0xfc00fc00ff003f000000000f0e3fcfffffefc00e73ffff9af0039ce38ce68038ff00fc3e3000000e000e60038f83ffffe3
  | 4, 8 => 0xfc00fc00ff00000038e3398000000000000000000000000000fc00ffff000000003fffc00000000ffff00003f003f003fc
  | 4, 9 => 0x39c00000003ff18ffffffd00fc00ffffff003f003f003fc00fc000000000000003ffff98000000ffff000000003fffc00
  | 4, 10 => 0xffe0ffffffc000003fffc0000fc00fc00ff0038f800fc3e300ffe003f0f8fc3fe73fffffef0039cffffe6bc00e738e339a
  | 4, 11 => 0x3f00000000000e3e00000000000e70000000000000000000003f18c000000000000ffffffc000000000000
  | 4, 12 => 0xff03ff03ff00ffffffc0003ffffffff0000ffc03ffffffffff00ffff000000003f00000000000039c0000000000000000000
  | 4, 13 => 0xfffff1c731943ffffc0000000f039c00000003ff18c71cc65fffffffc0f073fc707ff03c1c0fffff1c03013fffffc0ffc03
  | 4, 14 => 0xf00000000000003ffff8e300000ffff000000003ffff80039800ffff000000000000380039800ffff0380e0803fffc000000
  | 4, 15 => 0xffff000000003fffc0003e000ffff000000003fffc000000f0ffffe38ce6bc3fffc000000f0039ce38ce6bc00e738e339a
  | 5, 0 => 0x3f000003ff800fc3e300fc000000f80038ff00fc3e300e3e003f0f8c000e700e0382000000000000003fffc0fc000
  | 5, 1 => 0xffff03f0f8c03fffc0fc00000ffff0000f8003fffc00000000ffff0000000038ff00fc3e300e3e003f0f8c000e700fc382
  | 5, 2 => 0xfc00fc00ff003f003f003fc00039ce000e6000000000000000fffffc0000003fffc000000f0ffffe3fcfefc00e738e339a
  | 5, 3 => 0xffff000000003f003f003fc00e3e003f0f8fc3fffffe33fef0039ce38ce683ffffff1cffd00fffffc00ff003fffc000000
  | 5, 4 => 0x39cffff000000e70000000000000ffff000000003fffc0000039ce38c00000000000000000fffffff0ffc03fffc0fc3e3
  | 5, 5 => 0xffff000038f800fc3e3f0ffffffffe6bc00e73ffff9af0039ce38ce683ffffffffc6500ffffffff00003fffc000000
  | 5, 6 => 0xff0000000000003fffffffffc00ffff0000000000003fffc0000fc00fc00ff003ffffffffe300ffff03f0f8c03fffc000000
  | 5, 7 => 0xff00001c73003fff000700064ff1c1ffc0f073fc0ffc0ffc03ffffff0000ffffc0e7000039afffc630000197fc0003ffffff
  | 5, 8 => 0xff0380e380e6bfc0003800398ff00000000003fc0e000e0382ffffff1fff19ffff18ffffffffffc631c73197fff18c000000
  | 5, 9 => 0xff039ce38c003fc0e73800398ff039c0380e0bfc0e70000000ff0000e38ce63fc0000000000ff0000e38c003fc0000000000
  | 5, 10 => 0xffe3e00000003fc00000fc000ff00000000003ff80000003e0ff00000000003fc0fff8fff9bff039cffffffffc0e738e339a
  | 5, 11 => 0xfffc000000003fc0003f00398ff00000000003fc0003f00000ff00000000003ff8ff38ff3fbff039ce3fce6bff8f800fc3e3
  | 5, 12 => 0xff0000ffff003fc0003f00000ff00000000003ffff83ffc3ffffff9cff8cffbfc0e73fe339afffc00fc00ff3fff0000003e0
  | 5, 13 => 0xffe3e0fffff8ffc0e73ffff9aff039cffff003fc0e738e339aff039c0000003fc0003ffff98ff00000000003fff18ffffc65
  | 5, 14 => 0xffffffffff003fffffff003fcffffff03f0f8fffffff8e339affffff0000003fff003fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48000c1008000303520140800012901250000092109241a8002484000042000921000010800000000000000000009240a0
  | 0, 1 => 0x258c618462000963104110800248460806200124a4b6d4a00049290d35080012084b2c4a00048210c31080012084208400
  | 0, 2 => 0x3300002490bdccc0000000257006dad6db56a001b6b5249508006dad6db56a00124a5b6d4a0006c846c906a001868096c1a0
  | 0, 3 => 0x700001452195983037603c1c660000b49a2d1980002402814550129036f00d5400009b68a3550000024a00ccc921000035f
  | 0, 4 => 0x440000b6da28089b213f243fc220000b490bd04586809fc3e311000026d0b8dc096338e339a700000a288a481d208471cc65
  | 0, 5 => 0x990252000000dddb6b7ffffff776daddb6fd7ddd2086fbeef7770000b6dabdddc0002db6af7770000924a95d1124a7fffca0
  | 0, 6 => 0x290000000113b8505a40281caa1c1f4805072a8d25800011caa1416000007374094809280399037b012500e649b5800010b
  | 0, 7 => 0xbb9252000095e6e49480000477f9042b6dabdc3e41085148653b9042000095c2f618c30c4650b90420000114224108000000
  | 0, 8 => 0x11a2c026d0f8c478f8096c3e311a2c00000d0fc09a528a239ab0279c6184e6ac09a5000031a8026940000420809210000318
  | 0, 9 => 0xbbb6d60000d7eeedb5800035fbb9252000095e23fffd24950888b6d600004208ad212d243fc22fc846c90ff08ad21000035c
  | 0, 10 => 0xcc0c1f480f0233004ec04bc00cc001b000f003fedb5adb6bffff9252924a95f32db5adb69a8bbffff6db5ffeef6dedb6d6f7
  | 0, 11 => 0xf0279c030cc6b409e718e318ad00318030c0083e418c018c450f0063147319435218c31cc210d00630063007b8006e403c14
  | 0, 12 => 0xdd0252024a00e21bffd24950888037b01250011124a5bffca0440129036f000440d809fc2e31163e027f068c440d800d8003
  | 0, 13 => 0xdf937b036f11ffc0deedffef7aa037bb5b5bd375bffdbffdabdd6ed66eda6af752dec3dfc23dd037b036f00f740dec0dbc03
  | 0, 14 => 0xf186318630143e610c600c450f18031c53195b8600e602c140e58231c3309038600c600c04ffb7ff036fd7d9ad6b40dbf5c
  | 0, 15 => 0x881c1f48050211124a7f6fca0440809d80f00089f213f241bc221c04d800073c09a7300331ae0259ce18c663801073003018
  | 1, 0 => 0xee71b2b5ba6d3b874ff64bc1cee3c9fd80f473b8707f603c1cee181bd80f053b8705b60281cee1012900a05221f6fd249508
  | 1, 1 => 0xff1f7fdb6f07ccc7d936d801fffbedfd80fd7d56ab27603f43ff1c1ffedfbfe64707dbb56ebef1c1fdc5f1f7b9f6fff6fdbc
  | 1, 2 => 0x6d8211c7319011208471cc2003d8601c701948b6002f242f402d8001c1019003600020000011c06026f0b8c07018011c061
  | 1, 3 => 0xfd8631c731943f61087148650fd06214721943e41084108450cd8631c730802b618c70c46409d8630c7118423618c208400
  | 1, 4 => 0xffdef7df77b43ed739c719cd0fdc6f5c771b43f65ac75dc650ffce71c735b43f618cf3cce50fd8631c731943f618c618c45
  | 1, 5 => 0xafdc771c731f67f69cc71cc677fd863befbbdc67618cbbc6e378d863aaa9a49bf618e71ec755fd8631e7b19cff618c71ce77
  | 1, 6 => 0xffdb7bbfffbdf7f6dec7dfc67dddb7b0b6f00e236dec249400d2db181f1c19b3f61ec71fc65bffef71c73dfed1bad471cf3a
  | 1, 7 => 0x10278c6384e28408e008e03821002000200808008e000401000001002380200008200820380efdc7fdc7f1f78711f311f079
  | 1, 8 => 0x20000080008400092138201880024846080e20009211000108000000e08020078ee0cee0f86b027942380e68448e009f43e3
  | 1, 9 => 0xb02694e080e69dc9213db6bff272484f4d2ff4889213d243fc702484e288e68809633861398202484e080e60809213000318
  | 1, 10 => 0x302784e380e68c09a138a039a202784e180e60409e118e038a00278441004208096138e03982d24e7e0e3e67809273823398
  | 1, 11 => 0x20258ce184e60009631041108502388e38ce092e452b8e30c540258ce38c6210004238e30804000008208000000421041000
  | 1, 12 => 0x80279c4104422009a510001088002100000001c09e338e339a702684e288e698096338e3398602484e288e610096338e3188
  | 1, 13 => 0x80279c6384622009e7186138887279c55565b7989e7344391ce0279cc10c463409e710c310ab0279c4104c6a009e71861188
  | 1, 14 => 0xc0279cc30c422c09e738e139aa0279ce184e62809e73041318a02694e080e62009e7386118890279c6384e2a409e710c130a
  | 1, 15 => 0xf02390a388e4bc128c638e632f026948208c6bc00842082212e0279ce38ce63809e730c3318d0279ce38ce2b009e738e3188
  | 2, 0 => 0xf0279ce38ce6bc09e738e339af0279cc30cc6bc09e738e339af00318e38ca4bc09e538e239af02694e288e6bc09a5308231a
  | 2, 1 => 0xf5279ce3cee6fcc9e738e33dff06fbdefbdeebc1bef7bef7baf027bde3ade6bc09e739e73baf0279ce38ce6bc09e738e339a
  | 2, 2 => 0xf927dee38ce6fdc9e73df7bfff7279cf3cef7fd09e73df7bbaf2279cf79cffbc49e739f73fb91279c67d4fafd89e73ce3b9e
  | 2, 3 => 0xf827ffe3ade6b749ffd0dbd0b8827ff4125423d09ef78fbf9af127fce3ece6ff09e7f8e3f9afbb7dee38cf7feedf7b8e33df
  | 2, 4 => 0x40002490283f8fe7fee3f9efe379ef38ee7bb8fe7f643d1cf42f9dfb8fe6bfc9fffdffffffd27ffe3efe6ff49f7b8f3b9b
  | 2, 5 => 0x10e3802790f8b33826c927fe022f4842490ff0478b009243e311e08026d0f8c0382009243e00080000000900038200000100
  | 2, 6 => 0xe1a027f0f80418e809fc3a2aa553627f02f0450d809fc0a311412027f0b8c0104809fc0a00000000240000010480048000
  | 2, 7 => 0x11824026d0b8c46090009024300e3e027f0680038f8096c3e010e3e023a0e099b8f8244a91400e3e00120400020900000000
  | 2, 8 => 0x11e3e027f0f8c478f809fc3e311c36027f0b8c478f009f43e311e2c026d0f8c4709009b42e311a3c023c0f0c46393529164b
  | 2, 9 => 0x11efed6ff5fac47bfb5bfd7eb11e3e927f5f8c479f909fc3eb11e3e027f0f8c478f809fc3e311e3e027f0f8c478f800d8343
  | 2, 10 => 0x99e3fb27f5f8d578fa49fffe3bbf7f627f0ffeeedb5809035f99f7f627f0faccfdf909fc3ff77e3e0b7fafddde0902db6af7
  | 2, 11 => 0x1ffbe33ff3f9c7f698c79ce6719fbe32ff1f8c3fef8c75cd650fd9633ff33943fe38cf3cfe5dde3fb27fff8f760dec0dbe43
  | 2, 12 => 0x11e7e467f0fac8196939fc3b8f0e79ce79cfebc29e738e33daf0679ce79cee88392139243f820a484e080f608192139243b8
  | 2, 13 => 0xf0279ce3cce6a019ef19fd1a8f067bce3ace6a019ef1049108404128e7fc280c79f939fc3fb31e3e0a7f0fccc69b138b03db
  | 2, 14 => 0xf0e7fce3ace6bc29f738e339a80e7fc4124422029f7104110851e3e8e7fcf8d478f829fe3e311e3e867f4f8fc19ef39ff3ba
  | 2, 15 => 0xf1e7fce7fcfefc78fc29fe3f3f1a7dce3ccf6fc6094209225391e7fc67f4fae479ff19fd3eb91e3f027f0f8e469f710d134b
  | 3, 0 => 0x206c84e880e6001b21120010802d800fc9039265294bf240a3004800fc902800000024000000048004800003c79ff39ff3fb
  | 3, 1 => 0xfc84480042002d211000108009000000000003a203f243e0226c84fc90ff081b213f243b8202484f080e6001b213f241a8
  | 3, 2 => 0x22d8009c109d08a44a6449654229000900095003f213f241a800fc846c90fa083f213a2039820b484e080e6157f21129290b
  | 3, 3 => 0x22fc84fc90ff08b6003f242f422f484f490ff08bd213d243fc22f080b490fd08ad213d243fc22b484f080f708ad21340035c
  | 3, 4 => 0x779000b6dabdc9ff213f34bfd22fdadfdb5ff08bf213f243fc22fc84fc90ff08bf213f243fc22fc84d800d708bf213f243fc
  | 3, 5 => 0xfd863fcf3397bbf27ff27ffcee9c1fd80f973bbf27f603d1c66fc8dfc9fff2effb5bf243ffbbb6d69000d7ddff213fb6bff
  | 3, 6 => 0x32ff84ff90ff8cbfa13fa43fe2ffce7fcf3ff4bff31bf34bfd2fb4c6f0c2f74bf618e71ce752afce7fcb1ff03ff39d71cd6d
  | 3, 7 => 0x62fc84fe98ff08bf633f653fcf06f9cff9ceebc09e73ce339a806f9cfd946a3c1be73ae339a806f9c4904421012423fe70a0
  | 3, 8 => 0xa2ff9cfd94ff28bfa53f243fca2b79cd104d73c3fe73ae339af0b79ce38ce6a03fe7124110880b79c41044218bf633fe73fc
  | 3, 9 => 0x11ebe06ff0f8cc1be93ffc3ba004920fff0283cbfe73fe73fef2ff9cff9cffbcbfa53fa63fef2b79cf38cf7bca4842482256
  | 3, 10 => 0x11ffe46ff0fac47cf809fc3e300ffe449204208bf693ffc3fc22fc84fed0ff08bf693f6c3fc11ebe0fff0f8c478f82dfc3e3
  | 3, 11 => 0x33ffe4fff0ffccfff93ffc3ff33fec4fed0ffccfcf82dfc3f733b7c4f3c0f7cce490249025722ffe4fdb0ff08bfb13f243fc
  | 3, 12 => 0x334929492595c01b6b5b6d5a80049294925000000000000000f3fffcfffcfffcedf73cf33df91fffc6ff4fafc1bef3fff3ba
  | 3, 13 => 0x444800feda281110482dfe8a0440108f3ce201109212492908440000924a0000124a7f6d4a00049296ff52810124a7aeb480
  | 3, 14 => 0x770000b6dabdd11b6b7fffda8446dadffff6a11124a7fffca0444929ffff2811124a7fffca0444929ffff2811124a76dbc00
  | 3, 15 => 0x46d929ffff393b974fffffcbcee1c1fda4f073b974ff64bc1cdd4b7bffff28f740dee4dbc03dd4b7b4b6f00ddd24a7fffef7
  | 4, 0 => 0x544b29ffffa8b7f6deffffce77fd96bffffbdd3f65affffce54fd8639e7b1953365affffca00fd96b5d771942365ad249400
  | 4, 1 => 0x646dadffffee191b6b7ffffb8644929ffffac1909213cb2b98446dadffff6a081b6b7a69798006dad492542151aea7ffffa2
  | 4, 2 => 0xa06fbdfdb5ee3c1bef7bff7ba906fbd6ff5eabc1bef7aeb79af0279ce38ce6a01bef524950880279c4104421d1beb7ffffba
  | 4, 3 => 0xf40210924a84b91bef7ffffb8d46fbdffffeab11bef7fffda8c46fbdffff6a3112ce7fffca0c4279cd34e423c1bef7fef7ba
  | 4, 4 => 0xf46fbdfbefe6bd1bef76dbf1af46fbdffffeebd12ce7fffeb2f46f9cffdeeebd1ba53fb6bbaf467bcf7feeebd09e73cf3b9a
  | 4, 5 => 0xebe9492540113a6a7ffffe044c929ffffb83f5bfffffffbb886fff4925423ddbef7fffffff46fbdffffeebd1bef7ffffba
  | 4, 6 => 0x55ebe9fffff8d572da7fffee355e3e0b7faf8d560902492a4344ebe9ffff681132da7fffca011ebe96ff5f8c478f809fc3e3
  | 4, 7 => 0x22fc84fc90ff003f6b5249508f5effdfffffefd7bff7fffffbf5a7dcf3cef6e47bff5bfd7eb75a6c4f2caf6d57afa7ffffe3
  | 4, 8 => 0x66fc84fedaff19ad633cf3bdc66b58cd34ed719a4002492a5444fdadffff6a113f6b7fffda844d929ffff2808bf6b7f6d7fc
  | 4, 9 => 0xe6b79cd34ed71bff7bffffffd66fdadffffff19bf6b7fffffc66fdaddb6fd719bf6b7fffffc66fdadffffff19b64a7fffef4
  | 4, 10 => 0x77ffedffffffddf6da7fffef777fec4fedaffddfcf82dfebf711ffed6ff5fafdbfef7fffffef6ffbdffffffbdade73cf3bde
  | 4, 11 => 0x88db7b492500223fb5920010888f3f2012040222df7904110888b6d640004222369cc2084008892522490282224948000000
  | 4, 12 => 0xdd937b036f00eeffffd24975fbbb6d60000d7e23fffdb6d5a888ffff492542223fffd24950888ffff492542223fffd249508
  | 4, 13 => 0x8fffff5d775b63ffffd659d4d8fb7de51465363f69cc71cc65eeffffd92f473ba797f603c1c8effff592743377fffd2dbd0b
  | 4, 14 => 0xf89252820884b23ffffaeb588c8ffffcb2d422a3ffffa69798a8ffffc925c62a2db5b82039898ffff6ba5e2a63fffd2c970a
  | 4, 15 => 0x88ffff4b6542223fffdb6d7e888ffff4925d2223fffdb6d5a8f8ffffebade6be3ffff2cb71af8ffffebade6be2df7b8e339a
  | 5, 0 => 0x99db7b6ff5b8e67ffd9bfc3eb99fed66ed0fae67dff99fd3eb99f3f227f0f8e66df798f13cb999252024090e23fffdbfd5a8
  | 5, 1 => 0x99ffff6ff5fae67fffdbfd7eb99ffff6ff5fae67fffdbfd7eb99ffff4b65d2e67fffdbfd7eb99fbfb6ff5f8e67fffdbfd7eb
  | 5, 2 => 0xaafffffdb5ff2abfb5bf243fcaab7def184f72aa494a40025488fffffdb56a223ffff649508f9ffffeffdfefe6df7b8f33db
  | 5, 3 => 0xbbffffdb65d7eeffb5bfb43ffbbf3f2b7f0fdfebfffffef7fefab7def38cf7abffffff7dffdaafffffdb5ff2abffff64975c
  | 5, 4 => 0xccffffffff6a333ffff6dbd08ccffffffff6a3336deffffca0ccb7def3ce62332494a492800bbfffffff5ffeefffffffd7ff
  | 5, 5 => 0xdddb7bffffb8f77cfcadfebe3fcffffffffeebf3ffffffffbafcb7def3cee6b3ffffffffdedccffffffff6a333ffff6dbd08
  | 5, 6 => 0xff9252924a95fbbfffffffffceeffffdb6fd73bb6deffffef4eefed6fedaff377ffffffffebddfffffffffaf77ffff6dbf4b
  | 5, 7 => 0xffda739e7b9dfff694a796a77ff9e5fda4f97ffe4dee4dbe57ffb6d6924ad7ffedb5a492b5fff9252924a95ffe494adb6af7
  | 5, 8 => 0xffb7d6f3caf7ffedb5bcb2bdfffb6d6d24ad7ffecf4acf2bd7ffdb7b9f7f9dfff69cefbeef7ffda739e7b9dfff69ce69ae57
  | 5, 9 => 0xffb7def3cef7ffedf7bcf3bdfffb7def3cef7ffedf7b4d3b5fffb7def3cef7ffedf7b4d3b5fff935af3ceb5ffe4d6b4d3a57
  | 5, 10 => 0xfff3f2936ad5fff4dcadfeaf7ffd372936a95fffcb4adb6bf7ffd252b6dabdffedfffcfbfdfffb7def7deffffedf7bcf3bdf
  | 5, 11 => 0xfffed6da4ad7ffffb5bfb6bfffffed6da4ad7fff694bfb6af7ffda52da4a95fffdffbdffbfffff7fef7fefffffcfcadfebf7
  | 5, 12 => 0xffdb7bffffbdfff6deffffef7ffdb7bdb6f95fffffdbffebffffffdeffdefffffff7bff7bfffffed6fedaffffffb5bfb6bff
  | 5, 13 => 0xfffbfbfffffdffffffffffffffffffffffffffffffffefbfdfffffffdb6fd7fffffffffffffffffffdb6fd7fff6deffffef7
  | 5, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffefbfdfffffffdb6fd7fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 758 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 744 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 758 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 14 744 = true)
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
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_720_758 : ∀ i, 720 ≤ i → i < 758 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_758 : ∀ i, 672 ≤ i → i < 758 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_758
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_758 : ∀ i, 576 ≤ i → i < 758 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_758
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_758 : ∀ i, 384 ≤ i → i < 758 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_758
private theorem wjoin_0_758 : ∀ i, 0 ≤ i → i < 758 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_758
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 758 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_758 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 758 then wireAt i else 0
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 17 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 32 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok z5_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c8 : span (Z 5) 26 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 282 → Z 5 i = true := span_ok z5_c8
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 282 → Z 5 i = true := range_split z5_m2_0 z5_b8
private theorem z5 : ∀ i, 0 ≤ i → i < 282 → Z 5 i = true := z5_m3_0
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
private theorem z6_c43 : span (Z 6) 32 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok z6_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c44 : span (Z 6) 32 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok z6_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c45 : span (Z 6) 32 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok z6_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c46 : span (Z 6) 32 1472 = true := by decide +kernel
private theorem z6_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok z6_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c47 : span (Z 6) 32 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 6 i = true := span_ok z6_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c48 : span (Z 6) 32 1536 = true := by decide +kernel
private theorem z6_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 6 i = true := span_ok z6_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c49 : span (Z 6) 32 1568 = true := by decide +kernel
private theorem z6_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 6 i = true := span_ok z6_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c50 : span (Z 6) 32 1600 = true := by decide +kernel
private theorem z6_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 6 i = true := span_ok z6_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c51 : span (Z 6) 32 1632 = true := by decide +kernel
private theorem z6_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 6 i = true := span_ok z6_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c52 : span (Z 6) 32 1664 = true := by decide +kernel
private theorem z6_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 6 i = true := span_ok z6_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c53 : span (Z 6) 32 1696 = true := by decide +kernel
private theorem z6_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 6 i = true := span_ok z6_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c54 : span (Z 6) 32 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 6 i = true := span_ok z6_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c55 : span (Z 6) 32 1760 = true := by decide +kernel
private theorem z6_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 6 i = true := span_ok z6_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c56 : span (Z 6) 32 1792 = true := by decide +kernel
private theorem z6_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 6 i = true := span_ok z6_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c57 : span (Z 6) 32 1824 = true := by decide +kernel
private theorem z6_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 6 i = true := span_ok z6_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c58 : span (Z 6) 32 1856 = true := by decide +kernel
private theorem z6_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 6 i = true := span_ok z6_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c59 : span (Z 6) 2 1888 = true := by decide +kernel
private theorem z6_b59 : ∀ i, 1888 ≤ i → i < 1890 → Z 6 i = true := span_ok z6_c59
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
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 6 i = true := range_split z6_b44 z6_b45
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 6 i = true := range_split z6_b46 z6_b47
private theorem z6_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 6 i = true := range_split z6_b48 z6_b49
private theorem z6_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 6 i = true := range_split z6_b50 z6_b51
private theorem z6_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 6 i = true := range_split z6_b52 z6_b53
private theorem z6_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 6 i = true := range_split z6_b54 z6_b55
private theorem z6_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 6 i = true := range_split z6_b56 z6_b57
private theorem z6_m0_29 : ∀ i, 1856 ≤ i → i < 1890 → Z 6 i = true := range_split z6_b58 z6_b59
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
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 6 i = true := range_split z6_m0_24 z6_m0_25
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m0_26 z6_m0_27
private theorem z6_m1_14 : ∀ i, 1792 ≤ i → i < 1890 → Z 6 i = true := range_split z6_m0_28 z6_m0_29
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1890 → Z 6 i = true := range_split z6_m2_6 z6_m1_14
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1890 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1890 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1890 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 26 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1050 → Z 7 i = true := span_ok z7_c32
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1050 → Z 7 i = true := range_split z7_m4_0 z7_b32
private theorem z7 : ∀ i, 0 ≤ i → i < 1050 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 16 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060818407424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060818407424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060818407424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114152__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114152__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744060818407424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744060818407424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114152__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114152__k11

theorem PEqualNP.Outside.V_meta_114152__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683138825736263301222245597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114152__k11.Seven.upper, PEqualNP.Outside.V_meta_114152__k11.Seven.lower⟩
