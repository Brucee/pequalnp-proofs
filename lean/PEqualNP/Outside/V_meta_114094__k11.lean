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

namespace PEqualNP.Outside.V_meta_114094__k11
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
def goal_63 : Nat := 0xfffffff8ffcca000fffffff8ffcca000fffffff8ffcca000fffffff8ffcca000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (3, 19), (3, 35), (4, 36), (5, 13), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (16, 18), (16, 24), (16, 48), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 14, 14, 14, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [18, 19, 35, 36, 13, 37, 22, 38, 15, 23, 39, 24, 40, 13, 25, 41, 26, 42, 15, 27, 43, 13, 28, 44, 15, 30, 46, 18, 24, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [7842795694116, 36314302001187, 12155330241293, 23150446784536, 12240894299427, 7744382052365, 36374197834288, 23150446454797, 23236329022482, 15535082119972, 12236715336739, 15535469503245, 15535016447272, 15539311480104, 23236328301330, 36374265206832, 15539377087268, 15483913906194, 15440979043085, 15483592838413, 23231832007716, 37430877228323, 12236717299752, 23235958809392, 15483913056280, 23231596733232, 15483913906200, 12125265471501, 15535083883812]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 141
  | 6 => 1284
  | 7 => 904
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd63a1d72b247d080aa99fb64a917e989409b11db
  | 5, 0 => 0x692529e4654c635d6412445a640b5a3d62531cc85fd9e9c25f425e615e56b7345ae8a9525a98e9285a6a6e375927943b57c60ee757bccbeb520dc430515079bc50c16c734f29cdb14abd08af48ea7d824770f2ed476ee5414620553f3e51e2723e400e993d12534b3cf1e83a3cae9b063c5cbf843c3c27ee3afc5c8e375c000f36a0466f36522a833158f838313c33b52fd6e65d2e8f47322e34c3e22d8cfa5127d7402126dcde722392afd9228fe299210bef42210111c120e001921fcacef91f7899361f44884e1f139f521b78a4411b6edf47189ec82d15e68d471513d93412b6d5f21294332c0fdbf846066f640a0524cb04030086590208b0e300da57b7
  | 5, 1 => 0xec558534ea7ca2d2e727e803e1528627de305198db7c93b1d8c458cbd80b27c4d769ce4bd5e5f376d317920cd2bad0b0d0db7c7dce112de3cd49ede6caf38a42c7e0e1f1c7ce1594c7cd7a89c50eb80fc3158424c1c6d95ec15176eac121bb45be72e73fbb141c4bbabc7f27b963eeb1b88b14e2b7d063b9b0b68054af500badac1a0a43ab732be0aa33c074aa27172da905a175a86dd56ea84ab3529f175b5b9cb4d9f49c725f5899d5cfe68df3a4428de3a0ef8bcc6c4d8a2d423288dcb2f887df3d2b87d90bee869a8cae828f168e8259d86381d4a82a7a9865ae77bed80c77abfcaf76c66b177659f05b7445150872d47755700d18097005d9606b56f85e
  | 5, 2 => 0xff949176ff3a8b08fcbe428afbbca190fbb9923ef7f28dcbf7deb3a3f2f2f485f2f2dc26f2db9c81f2db0d1df1d41ea2f099ff9f
  | 6, 0 => 0xe62efad0e38b01a0de3c6b80dd920b80d8980780d5989820d4965320ce0e7820ce076eb0cb26ec30c8aade10c5b24f60c1508ab0bed97cd0b38ebe60b2ade930a450ed20a1ed27d098ce866095cae8a09534d29094735c209447f5109308a8508d010fd088fc13e0885999c087e210f087600ac084de90c07e8fdfb073a1e5806fc084b06aa428206a973f705f8968a05d1bf9104c24e3a049fc5470476ccc0045a31c5041fddb204031eb703521989033d4fa703347537032c26c1028e06ff02620266025e5084025a327d0244ff43021aeacf01ec9eeb01d1a7a201cfc98501bb348101915bcb016217b8015e878b0148469b00d2cec2007a657e0044de7a
  | 6, 1 => 0x18f7901a18e2d95718a57000184038d5182de78f17f8e33f17b577ad17a4fc3a17a2d2bd178dd166177c84401768039c1766b2a617616bc0174baffd172c9edc16f4bd9116e7c4d316c82cb9169a44a516827204163fa4f015c7d8c51575aca91550fcf615231f5a1501900414e2bddd14dca63e14b67c2e148964fb147ca2171478c2a51458838f137556b7134dc8f6133622cf1317a5e3130cc59b12e4520812e25bb9128f11a5128d22c31281ae721252992811d58a0811c73fa0116edf4811647fb0114b651f10db8f9d10b44504108d6dfb107ccc2b10583fa810550f1f101744010f6adb3d0f4cb4460f3e842d0f1fda390f1d4f220e7a64700e67f23c
  | 6, 2 => 0x266a0530264d853d262c23dc25fc606325d5c2eb25826ef3257bfd9a250324b124f23b8224de8535247d35e9243361de2418bf8f23c3623923844d18235f775322ed074d228e2dfd227d7602225293a72251ff6822056e60220256a921f09a2a20f3f92320ee334f20e6c00d209e212c208757682012dee1200fae582001fb171ffca32d1faaa9621f84781b1f5043851f1208151f01a0ae1ef4fbe41eac8e6b1e87e4731e647e261de9dcf51dc13c901d6f3fd21d5b138f1d3d16731c7200081c5e45b51c37c9811c1b380d1bafcb001b69c04a1aef955f1ab036231a7543dd1a74674019ffae0b19801457195d11de195ba19d1939724f19252545191cdc0d
  | 6, 3 => 0x33292e07331d4d4f331a168c32e1b7b032dcea1e326f47aa326b7eba321213ce31fe0d0531f93b9e31f109a73174cb8a311523a930cf848730cbe07c30ca8a8030a56afb3058c0652fcf19442f76b8ec2f3f17542f2806c62f085c782ea1b13c2e672da42e61a2d32e5ce8c32e55b6562e34c3e22e1e3c662df5eb342d7c113b2d6fecbc2d15b2c82cdd53ec2cd4fb9f2c6fcbe02bdc6d1a2bc607db2ba593ef2b9d786a2b2d316e2b0586a02b023bcf2ae09e972add4adb2a7ab71e2a6a78342a5e4fbe2a5da1ce29faa0ef29f975fa29f7843a29e98c4a2988b0dc293ab390291e187f28b49b4928a600a22878744428752437279bc877271c0af926b7adad
  | 6, 4 => 0x3df292063ddade863dd7f6b33dc1e23a3d988b833d0964093ce827fd3ce31c9c3c9b23ae3c998df33c97f3253c8c569c3c32255f3bebdee63b2b8c203b1828e53ae911df3ae7d0a73ad0183e3a8e6cb13a7849183a3ec4f93a25176d3a1a2e5b39efcfc43981662238dbb0d73882791f383c03dd382840ff381b167138167ae637f3088337afc7eb37866f11375667b037334e0e372947ae370d76eb36ffb97a36c989cd36a75b373687f2d83663e3d335ed1da435bd60913574572e355c5a4935561907353ea5f8353acf9b352d5a7834c87da234623299344a042034493f0b34477e94343038db33bb8756339ae0f8337d025e3334e2be333277b3332e5508
  | 6, 5 => 0x4ce105324c973cc44c90df3d4c5d8cf44c41a5474bc75c214aef72714ae52d904ab798c44a923ef74a5cf90f49aa6efd4979c319497971f7490a157348dc2ce3486b64bf4866a60f481eb31147a4be29477548e04773439a4768e3644712f207469df156468fb7484681f9d745aa01d4456a0da9455c568f455665ca454a8f0c4471ded443c9bef143a44fc643984462433b7a2342ea2c67429c56e94233185b42261df341f6af72417e354b417b7bfb4158260c411f391140cfc2e240be47d740bba6ab40af2504409e540e4022c6b93fce893c3fa6ae2d3f6dc2573f4d2ac13f349da03f0f2d2f3e66698b3e3740d13e3495853e2197f13e19c86e3e1787fc
  | 6, 6 => 0x592e0344592bda1e59261f81591381dd590cf89558e855895770157457561487569dbf215694a4925672e7af56454b8156301aa355eceb2955d024dc55cc539355b48776557ba261556992af550abdec54d6aa0e54d31b0054d02ab7549a0f155485cacc5448f6175415a57f53deac7d53d9e84553bc11e753a1cc3a539b2a7153679b3f532f5c3452e5fe1d52d83cd952c2bfe95295d8ff5290449e52816c53526c6cc451d9883e51c85018515e6cf95149c4d651042cd050f3d63550800a0a50723bfc4ffc954d4fa25b594f6cd6a04f5a5bb44f4d4ca74e11a42f4def34be4dddbd3a4dd467a74d793c804d54c2514d5425494d4ed8184d1c63754d0522bd
  | 6, 7 => 0x6489d37b6486675a646784596403955063cc1f8063a95cdc63767e4c6361f676635c6b736354f84263289ee862d7517862d042456269df11623b90856205dfe961cb900d617e5c61615ffae861313ef860d6266a60c3e962604a91e85ff46bb55ff120485fd17b735fce5da45fc9a70c5fb4ab965f98a71c5f83559f5f249bb65efa38285eae62c05de385605dc0b3195d06d9565d017bdb5cd702ae5cb1bffe5ca277bc5c6f92b05c5f6f745c34a3835c22b63d5bfe026c5bdfd0575bbdea0d5b6021595b0f21b05abdb0d15a9fccc95a82c9205a4a35135a3ab9d059e3104159d783b5599f16e65979cd845978c965597009a0596cd74b5951222e5948ee2a
  | 6, 8 => 0x7094df4c707dbe04707446687071a95d703d8e66701b844b6f9a60426f8047b06f5558a86f23e5556eeef0fd6ebd60ee6ea524106e75901b6e67fb316e3f9ba66d4bb8f06d2c97716d07e3fc6cbc1b146c8919b36c73f9c46c6352d66be2a0816bdd55766bb22c416b9b09886b9577d26b8e682c6b56f85e6b50fa1b6ae811116ae617c06aa705576a937e0a6a77798b6a5b304c6a168b1b69eb9c1569c6c71a692ce4c468f336c768d60ea468851bef6864d2b368355d6a67e8ff20679aee0e6710b3c06632b3ca662d86e8661fff7e65e645726581a161657d22846564cbee654c635d653823436518378f64e4416864cf164964b2c684649790ec648dba39
  | 6, 9 => 0x8082700e802683fb7eed72497eda3da57eb18a9f7dfc55fd7de4a6ad7d9717387d48dbaa7d36d36a7cef36237cd6dda47ca64ce07c83fa2e7c696c817bfcb2317b6dc8d17b6ccb7a7ae098ff7a2ddffc79fd4a7279cbbf4879baccb2799a9955795f477b791436eb79134aa078ef740f78eaae9c78c8c111788e6d4977e7131077b598817791cc42775fc3917730f7cf76ed538b766b6d2c75c9bd8f7584e52275812e52754994f875464425752c84ca750ac3d8750a9f4874fd5d9b74f70e50749da263741dbc06734e5fdd72fee48d727e8ec57237ac4e722597be7207a96e7206a3bd71fa80bd71dac97b715b5fcd71406e98713f41d67123d0a370e8ab19
  | 6, 10 => 0x8c7176808c22ca0a8bf354c18bebacde8bcca44d8ba63b588b0dc3298b0005b88af03ffe8a90f3578a27aab289e2b31789b7e9ab897f8acf8921a23c891a839388cc1a6788a54dd588659a438847cad287fd623e87b7621e87b277288799548b878245b7876e5c8d87613c02875c9fc4872a8f31871a62ca86ee53f2864adbad85f987dc85d58be585add12885a6dfa285a0a7a985972e5d8587a68e853f845b84e7240384bd147584a4658f8431f08b8427d92283db0d0e83cd53da83ae8fff8398f88d833ea17782e5648582b5cbb5828f168e8256029481f8d22381f7e2f181e036f78188e41a81831c858115ff0681029ce380fadcfb80b490e3808bda1d
  | 6, 11 => 0x9821c74097f5104797eb23e597620dce9716d45f970528f396ea78a596bf9379969ade58967d50c8962ced2c9569885d956870619545b3bd952d84f8949861fc945f04c8945ed843944c28d9944b4dba93fa387993f6543493ebb1c3938889679387f3139383c390932a29bb9306338592f8097f92e3794a92b72fbd9294944c923b4d43921916fa91d02bb991563981913376dd90f4a3c290dff35d90cd4e6d908ce6cf906b762e90571a8c901f39418ffae1398fb940028f7d75788f5b1dec8f48c3a58f3ff0668f2c0d788ee7445a8edb04f08ebfe1518e944cba8e03bf888dd4abe98db529bc8d7d9de38d72c0518d5a8a078d2560e58cc53a928c79b526
  | 6, 12 => 0xa7876473a773cc94a7402b2ea719dc19a6f02346a6d91a4fa6ba2feda659fc6ba645c626a6402e78a60e9a5ba5e78c65a52d92a2a4c7f41aa46fa7c0a46cdf88a42185e1a3a2a797a37fa95fa34c049aa3413974a2845312a258083ca255ec0da1d02890a1959c35a1550e8fa138dcc6a137312ea05598a7a04686a99fbdde149f90bdbe9f5d440c9f15bd259eaceaa39e7a808a9e687bc49e4451bf9e08f0349df9740b9d704a089d6fc8f59d5ddd8e9d4a38e39d1529409ce920829c3e1d799c2a65bb9be5e6819bd46f8b9b50b54e9af1a6d19a91fdfd9a6137be99e249eb9970388c9941429c993d5a91993a2a0899358bae989cc3f098594b849838bfd6
  | 6, 13 => 0xb587f407b4f3c0b6b4d70275b46aa33fb443d81ab4124c57b3cd69dab3a3c63eb34f931db33b6ccfb2e55436b2d771ebb2ac420db23e9c82b21d3e3db1d533d4b1be1eb7b1acf4cfb18f793cb18b9d34b184f7d2b17ffef1b16ad6c1b1503b6eb1072594b0cefa4ab0bb1d23b080e360b05185b0b04949e8b01037e0aff18c23aebf4213ae761a3eae2a8a69ae1a9e91add15b64ad5e3b4dad318b0aacf202e9ac9a9a26ac44923cac3dd80eac37cd3babc22377abaf2061aba085baab6263abab32ee62ab31f666aaef81dbaabbbd70aab98ddaaa9e0b5faa5d14c6aa4d5ccaaa3f9f59a9f65c2ca9f38682a8f6e57ba84056b2a7f17b8fa7cc2ceca791a954
  | 6, 14 => 0xc184527ac183ea12c10baab8c107291bc094a830c003e921bfb006e1bfa1d1d1bf818b26bf2b98dbbf2582a5bf046649be934fb4be4b7f02be251f1ebe0052b8bdeadf26bde87088bdd53dcabd9f0e1dbd9cdeeebd539bc1bd1e8435bcfbb864bce07baabccebb4cbc71a72fbc6ef27cbc651ef1bbc6d299bb9e01f2bb5099a3bb1d02e4baeee8e9baed8d9bbae4a408bae1668cbab32979baa33badba7213bfba07fc03b9fa3e92b9f80dc2b9e5d7d3b9e46027b9cb3344b99d6e0db8d98466b8b723fbb88b60e6b8509e1fb7ed4b8fb7d870d8b7cc6bbeb7730b09b74203acb72a9255b709cdf7b7055a36b6a49d94b62a1246b6149ba4b6043ba0b5c26ed5
  | 6, 15 => 0xcd5aaeb0cd577e27cd4d26edcd4472fccd380d04ccefe047cc679555cc5fb16fcc5a1f5acc3a7a0ecb6d6a53caf4afa6cabefc16caadef0eca9f4341ca6dc8b2c9e53fd7c9dda500c97f9950c948329bc91682c8c8f46d55c8d6c0e0c861adecc828ca87c81f4512c7f2201ec7f0881dc7b194f6c7af3e81c797c627c76f8becc74b3492c7477ddac71c2625c719b06ec6e0ea3bc6afe9e5c6acd2b2c6a4e1adc6a3b830c65e3ff9c606effbc5eb77fec5e4b17fc59c8622c5938cacc58808a4c56ca22bc4e4b0cdc48f42f4c4573584c444b9b7c43c8d60c4300942c3d57869c3b221dbc3880913c2e24138c2d4eaadc2a6c748c26fd132c1c6e78bc19962da
  | 6, 16 => 0xd92de8d4d8f6c28dd8af0c8ed833f3e3d801cf71d7ecf578d7a547b1d794942dd7884408d7806947d775e161d775d268d70c055fd6e942bbd6c76f17d6c33523d6859cf8d64bba7dd6322a42d62b9a69d6017e5ed5c70b38d5becfc7d5620d4dd5218509d4a66e56d4a447f0d48eede0d463dac8d40ce887d3dce3ffd3ca4879d3b30d2cd3988779d38a77c7d36cc114d3011eefd2ed4bbbd2a19f05d29ce071d28e64c0d27ce222d27b0670d2534c70d1d895e8d1926dd6d17c0583d17b31add15bca1bd1591894d1348cf6d123383dd102c2cfd0fec72ed0ef8261d069b8bfd04f4769d046bf35cf7e45bacf3c2a5fce7d85b8ce2d2e4bcdfd96b0cdbf8c0b
  | 6, 17 => 0xe5b86001e59f57d4e598f35be572c578e546899ce50916fee507d126e5006501e5004e88e4c5bc9de4b4ac56e49e377fe4162ea8e4109370e3451700e33301d0e31fc00be3120e08e2cd9d63e29091b2e235a5a9e21c3aa4e1e5fc99e1933521e16d968be157e5fce14a12a0e12b4448e1091038e106812ce07e4a0ce061e65be0580566e047c9dbe03b2f70e0015e6edf580298df31e557df0a453fde13b04bddee4a8cddecb329ddb835e9dda09034dd8be815dd7a362cdd2e1100dd1acfd1dc94a494dc8c2deedc86e723dc404a56dc331ca6dbf491e5dbaefd73dba4b892da76f003da45ffc3da3f8560d9fc28ebd9dc7d96d9c21cfdd99fdf10d9984439
  | 6, 18 => 0xf2b5422df219efbff2138996f1c8d2f0f17c89a7f148371cf118a607f0c12065f02f1c02f0026914eff505e1efeea7d8efe426b8ef6dedc2ef333455eee49c29eec703b6eec1b166eeacb159ee70bfd5ee484ac1ee1892baee086729edd55083ecfa7143ecf0a546eced23a8ecd78c36ecb5b2dcecb21760ebedbbdfebd4db2cebc46f2ceb7f10a0eb735b7feb6d7619eb60b92eeb5f57cbea9bc983ea4e4c53e9fa2499e9eff5dce9cf6fdfe9c195fce952b5fae945fffbe8e2d05ee8715a10e832a85be82fa076e7eb92a8e788c630e754bd06e74fbb2ce727880ee6f60d7fe6c6a498e6a3e1f4e689cb6ce63eca6ce5e696c4e5d8dd73e5ca48eee5c296c6
  | 6, 19 => 0xff6cf4caff63f199ff62afe9fee8feb7febdea76fe675092fe3526a8fe1b79eefe1216f5fe08e54afdf889b6fdd331f3fd70665efcf7cf8afccb5bb4fc5a6972fc24eccafc194883fb7326b3fb3bb51ffb37048dfb2cdf55fb0411dcfaefb676fa4e3850fa407ab6f9b452b6f943d659f9124589f8e35ce1f8ce71c0f8b7fbc7f87bb36af86510bbf821d21ff80e7297f7759eb3f76dd305f71b9671f71b773df719df12f6f23eccf6e2eb91f6b8ca74f6846db8f6561caff64526d0f63fdbb0f609a54af60545d0f5f969a5f582fd0ff5679c8ff55a79e4f5392904f51b0d51f50128d5f4e22f4df497472af48d1ed8f3986f05f38dfe05f2ef1263f2ecd598
  | 6, 20 => 0xffe9bb3bffcd5bcdffbed04cff982a3a
  | 7, 0 => 0x108d6dfb107e9cd91073d4a31064562710550f1f0f1d4f220f13f97e0efed3900ee46b7e0eaedc2b0e6bec110e3d41a10e239eb20df434990cfc97570cefa10e0cb26ec30c6db15d0c5108db0c1f0e000c1508ab0bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a37662809e50258092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f707b7d8dc0758a4b0072cc77206fc084b06edc883068b880005fd5b9805c16e280580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee502dfa17f027df79d024753ff0233cdd8022cc5a50143c50100fce9f100d2cec200bf5a2e00a9b6ee0096d21400472e2600276699
  | 7, 1 => 0x23453a87233e2fb2232a2f9122ecda2f228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee1200fae581fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d2c03951ca63d3d1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac2519ffae0b18fbccf418723762184038d517e6a14b177ca58616f4bd9116beacff16be2ba416a993be1660a9ab14ba503714b33fef148099ea145da40e1418f1d313d2224a13b45aae137a88fd1318f67212718a3412518a1a11f189ee11d58a0811cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6
  | 7, 2 => 0x32dbd398328c7aad327b491d3237c45431fb38f831b123d5317830773155c7bc311523a930f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542eec600d2eb078632e672da42e5ce8c32da2f9af2d9604fc2d15b2c82cec9af42c7a8afd2be3a8ff2bcf76f72b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a55b8a42a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867271c0af926e9630d269d98d625f1c52f2527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca
  | 7, 3 => 0x45315ed0443626984421c37643839dd5437ad2c4435117054318d0d442d74538429c56e9425fb333425f623e42261df3421188b841d1bbf641a8a422416bc30e40cfc2e240cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c97f3253c87552c3c5929e03bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a46a2a23a25176d38ed93633882791f38598945383cba103800e7bd37f376e3375667b0373fe0343728610b3726a6e33686c9cc35ee7aef35c14f9935a0434c35847f2a3542839333cfe40333c0338b33ab47e9337bd49d331a168c32f0feb8
  | 7, 4 => 0x5637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d53b866f55283cb5c5208bc6f51f3fa1b51cf165451940cc75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe95004196a4fed32064f89ea6c4eaf84f14ea184244e0075444def34be4dbd02604cf333df4ce293504c8f8b814c7f67984c2c42b44c06b8254b4314be4a9d762e4a3abaf44a11bb6049f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f045dd3277455ae285453eb0fa
  | 7, 5 => 0x6710b3c06645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d8635c6b7362ec02f962c48a1a6222d9da61e3275261ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485cd702ae5c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b06b72c5acdc93c5ac0007d5a9fccc95a2630c3593dff4f59199dcf58f343c758c48c98584e7c4657fff4be5795b1c456e5014556b6aa0b56a42bcf56816423566162e9565c8c94
  | 7, 6 => 0x7c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b6ccb7a7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b922179257756790f0c3278ed8fab78e5caf778247a4177c869c377a4d5ec7778a69a7733446677161f9975a50a60758f91987580196f753e177d74787b7f73c9d6b4734110bf7333f1ae72b011097246ca777220167d721410dd720dae277202970771c04099717442d67147ddb0709395f4704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d9d83796d2c97716cbc1b146bdd55766bd916aa6b528ff76b51130e6b50e7f46ae617c06a7a24be6a4240da6a108697698ccbd569312ed567e78b16672bcafc
  | 7, 7 => 0x8f8d75078f8d1c798dc45a808dc125a48d69d10f8ca504ad8c2ce74c8c2983ba8bbdd7668b5ee6068b5e8acf8b0255648af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f4901c87d0b47b879233e587271649871cce66871a62ca868fea9e8654e00085a4aeb3856bdd25853f845b8533794e851cbea0850f19b08505f60184e7240384b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b79831a15d582859975823479d081e036f781c9af7b8115ff06811087fe80a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837eae52a37e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee5
  | 7, 8 => 0xa1e0e7dda1537116a13c7f5ea0da3fd3a05598a79fca64329fa82ea49f6e672d9f58456f9f47bbb29f15bd259e7a808a9e70e56c9e1595ea9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d1529409cec116c9cd679fa9ccdd7609cc9eb919cb62c479c172ec79afd85b69ab8b7ce99eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf9993a2a0899330d2b98c0fff4983672d69831b2f19794ee85978f8c239716e5d696d76d9f96a2744c96402df995fd81019526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df01922d4f2d9224dfdb90ec1f3a907c9566904ea41b900c538b
  | 7, 9 => 0xb7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b645ef01b6149ba4b5e7039ab53e2772b511a1d5b4f3c0b6b43a8cbdb4368c92b3f83c3eb3573cd9b32ec8b4b151fdb6b1503b6eb0d55eebb01eb719b01037e0afa94676af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadeb8e97adbee75dad8192d2ad4c29b9acfc9db3acfa5fb3abd1ce00abadfb45aba085baaaca9169aab824efaaa2ac27a98c50e3a9578f43a94dc2fda9399454a9272e61a9219e7ba835d4b7a7e72ad3a77d2f0ea6e9585ba659fc6ba5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1e
  | 7, 10 => 0xc74e1866c74069bcc730abb0c71353fdc5e4b17fc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec488a302c4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc0579f48c003e921bf569422be855e35be713df6bdffebbcbdd53dcabdc03678bdb3e450bdac25f6bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc7ede10bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9fa3e92b9cdc7a0b9586fefb917a88ab8bf053ab8b0067bb7f033fdb7d43899b7b81514
  | 7, 11 => 0xd8d80e0bd8d24cefd8b486f5d8af0c8ed878299ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d57aeb5ed541c232d5067746d4cb7836d4a036c4d4823c91d443aeabd3c8b82fd37a265ed36cc114d3460116d29d4c98d29ce071d1fce127d1f178f1d1e29dcad14559c6d04f4769d04b8feed0028e09cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60cea4683ace5e7691ce1679b9ce0c3e43cdffe65ccdf37e53cd974070cd577e27cd5739facd44cd80cc576b08cbc63ce5cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9f4341ca6dc8b2ca5cc39cca472c2aca3c7572c927175ac9202378c85a12cdc8261d77
  | 7, 12 => 0xe9bd5441e924edcee909a3aee8fc5d97e8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e758e99fe6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3b4f0e8e3451700e334c597e27d7739e26bf825e235a5a9e21f8cf5e1933521e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edeee27ecdec00046de5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dd3ef29adcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665f
  | 7, 13 => 0xfcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6a2d07af672b767f65560c0f62e76c6f5f969a5f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1699345f101ad9ef0e60ae7f0cdc61bf0c2a293f0c12065f0ac8b34f050fcfcf002dfd9f0026914efea776eefa6e514ef860791ef0811efeecf8610eeb392ddee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed7d2d17ed66da21ec8750edec2f8c84ebfb57f7ebedbbdfeb5f57cbeae4bbcbeaddbe6fe9e711a8
  | 7, 14 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fe675092fd53b015
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e40cfc2e23e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000055555555000000003333ffff0000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 2 => 0xaaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x33003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 5 => 0xaa00aa00aa00aa00555555005555550055005555555555005500550055005500335577003355770033333300333333003300ff003300ff0033003333333333
  | 0, 6 => 0xf0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 7 => 0xffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff0000
  | 0, 8 => 0x50505055555555505050505050505050333033303330333030333330303333303030f0f03030f0f0303030333333333030303030303030300ffffff00ffffff
  | 0, 9 => 0xccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a050555550505555505050f0f05050f0f
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f00
  | 0, 11 => 0xff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0fff0fff
  | 0, 12 => 0x2222aaaa2222aaaa2222222222222222113311331133113311115555111155551111333311113333111111111111111111111111000000000fff0fff0fff0fff
  | 0, 13 => 0x33333333330033003333333300000000333322223333222233330000333300003300ff003300ff0033003300330033003030f0f03030f0f03030303030303030
  | 0, 14 => 0x3333ffff000000003333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc333333333333ffff33333333333333333333333333330000
  | 0, 15 => 0x44cc44cc44cc44cc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff
  | 1, 0 => 0x5555555550505050555555550000000055550000555500005544554455445544550055005500550054545454545454545050f0f05050f0f05050505050505050
  | 1, 1 => 0x5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa555555555f5f5f5f5555555555ff55ff55555555555555555555555555005500
  | 1, 2 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577
  | 1, 3 => 0x8888aaaa8888aaaa88888888cccccccc88888888aaaaaaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 4 => 0xa0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988cc88cc88cc88cc
  | 1, 5 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a888a888a888a888a5a5a5a5a5a5a5a5a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aa
  | 1, 6 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa00aa00aa55aa55aa55aa55aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aa00aa00
  | 1, 7 => 0xaaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000
  | 1, 8 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000
  | 1, 9 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 10 => 0xababababababababaaffaaffaaffaaffaaffaaaaaaffaaaaaafaaafaaafaaafaaabbaabbaabbaabbaaaaffffaaaaffffaaaaaaaaffffffffaaaaaaaaffffaaaa
  | 1, 11 => 0xbbbbbbbbaaaaaaaabbbbbbbb33333333bbbbaaaabbbbaaaabb33bb33bb33bb33afafafafafafafafafafaaaaafafaaaaafaf0f0fafaf0f0fafaaafaaafaaafaa
  | 1, 12 => 0xc3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 13 => 0xcccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8
  | 1, 14 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000ffffffffcccc0000cccc0000
  | 1, 15 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00cc00cccccccccc00000000cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8
  | 2, 0 => 0xccccccccffccffccccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000cccccccccc00cc00
  | 2, 1 => 0xcfcccfcccfcccfccccffccffccffccffccff00ffccff00ffccccffffccccffffccccffccccccffccccccfcfcccccfcfcccccddddccccddddccccccccffffffff
  | 2, 2 => 0xeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdddd5555dddd5555ddccddccddccddcccfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0f
  | 2, 3 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 4 => 0xeeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeccaa88eeccaa88eeaaeeaaeeaaeeaa
  | 2, 5 => 0xf000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccc
  | 2, 6 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000
  | 2, 7 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f00f0f0f0ff0f0f0f00000f0f0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 2, 8 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0
  | 2, 9 => 0xf0fff0f0f0fff0f0f0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0fffff0f0f0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0
  | 2, 10 => 0xf5f55555f5f55555f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f0f0f3f3f0f0f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00ff
  | 2, 11 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0
  | 2, 12 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaa
  | 2, 13 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 2, 14 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfccca888fccca888
  | 2, 15 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8
  | 3, 0 => 0xff000000ff000000ff00000000000000fefefefefefefefefefef0f0fefef0f0fefeaaaafefeaaaafeccfeccfeccfeccfcfcfcfcfcfcfcfcfcfcfcfcfcccfccc
  | 3, 1 => 0xff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffff
  | 3, 2 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00
  | 3, 3 => 0xff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffff
  | 3, 4 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff5555555555
  | 3, 5 => 0xffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 6 => 0xffccccccffccccccffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaa
  | 3, 7 => 0xffccffccccccccccffccffcc00000000ffccff88ffccff88ffccff88ffccff00ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffcceeccffcceecc
  | 3, 8 => 0xffeeaaaaffeeaaaaffccffccffccffccffccffccffccff00ffccffccffccccccffccffccffcc0000ffccffccff00ff00ffccffccfcccfcccffccffcceecceecc
  | 3, 9 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 3, 10 => 0xfffcf0f0fffcf0f0fffafffafffafffafffafffaaaaaaaaafffaf0f0fffaf0f0fffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ff00ff00
  | 3, 11 => 0xffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcffccffccfffcfffccccccccc
  | 3, 12 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ff000000
  | 3, 13 => 0xffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333
  | 3, 14 => 0xffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffff0000ffffa8a8ffffa8a8ffffa0a0ffffa0a0
  | 3, 15 => 0xffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0
  | 4, 0 => 0xffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 4, 1 => 0xfffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f0aa00a000fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffcccc
  | 4, 2 => 0xfffff0f0fffff000fffff0f0ffffa0a0fffff0f0ffffa000fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0ff00f000fffff0f0fcfcf0f0fffff0f0fafaf0f0
  | 4, 3 => 0xffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffafaffffaaaafffffafaaaaaaaaafffff0f0fffff0f0
  | 4, 4 => 0xffffffccffccffccffffffccccccccccffffffaaffffffaaffffffaaffffaaaaffffffaaaaaaaaaaffffff00ffffff00ffffff00ffff0000ffffff00ffccff00
  | 4, 5 => 0xffffffff00000000fffffff0fffffff0fffffff0fffff0f0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffcc
  | 4, 6 => 0xffffffff88888888ffffffff88880000ffffffff55555555ffffffff33333333ffffffff33003300ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 7 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa000a000
  | 4, 8 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 9 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff00aa00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 10 => 0xfffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff3333ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffcc0000
  | 4, 11 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x941f4655484909f165548494222520b548be22861b5494218654b54
  | 5, 0, 0 => 0x24381dff6554850022f78932414cd50022f78995520a150022f85195414c550024e88548414c750025387e18414cd50025387d484148950022f861ff6550150025387df65210550024e88618414cd50024e88548414895002538ae18414cd50022f78995414aa50022f78995414945001e263948414cd50024b889a9521055
  | 5, 0, 1 => 0x22f789bc520cd50024e885483347150025078995520b550022f789bd6294850022f861e26d59550022f85595414cd50024b88948414cd50022f78595520b550022f789483347a50022f85dff6550550022f7d1b46554850022f861ff6ed0550022f81dbb520cd50022f65548414ba500242821955f0cd50022f78995520965
  | 5, 0, 2 => 0x24b889ff5210550022f655483347650024b889053345750022f789053345f500248851955f8cd50024278995520b5500253815ff6554850025384995414cd50022f655484148e500242821ff6554858be0d78995414cd600253521053340f50025387d483347150021f5210533400500239789d0414cd50022f78995518f65
  | 5, 0, 3 => 0x22f88a187fdc650024e88548414cd50025086195414cd50022f789bb520ad50022f65537414cd5001e2655483347350025387218654cd500195521053342150022f789954fcf6500250889c6520cd500248851d0414cd5002538ad48414cd50022f7c595520f050022f521053343e50022f789d0414c550022f62548414cd5
  | 5, 0, 4 => 0x25387d053345750024e885ff5210550024b889b7520cd50022f789b56554850025388148414cd50024e885053345750024685195414cd500242821bb520cd50024e885ad5210550024e789cf6b5055001e2655484148c50024b889cb414cd5001e26d5955200c50025383e05654cd50022f789955212150025387d48414cd5
  | 5, 0, 5 => 0x24e8b148414cd5001dc65548414cd50024386207654cd50022f78993520f650022f789483b0cd50024b521053340d50022f7899539ccd50022f789b565457500242861ff6550550024e8b621414cd50022f889e26d54850022f861b4654b550025387dff5210550024e885cf414cd58be297898c414cd60022f861c3654cd5
  | 5, 0, 6 => 0x9322f78995520f660024e892215210550024286208654cd50022f789953347c5001e265548414c250024e885bf520cd50022f789955c14850025389e1f520cd50025387e05520cd50025387d48404cd50024b889c6520cd50022f789bd520b050024e88542414cd50025387e0f414cd5001e2521053343c5001e2655483f4cd5
  | 5, 0, 7 => 0x24e521053340e5002427b595520cd50022f655483d0cd50022f78948414b350024278995520ad50024b88a18414cd50024b8894841489500221521053340150022f655053345d500248789d05ad0550022f861fe65505500222521053340250025386205654cd50025088948414cd50022f789bb520b5500253815f6655485
  | 5, 0, 8 => 0x22f789b55203b50024b88948334715001e26553d414cd50022f789955202b50022f6d5955202050022f889b4520b550025387dc6520cd5001e2655053345a50022f789484149150022f889c3520cd500242821955212750024e885c6520cd500250861c6654cd5
  | 6, 0, 0 => 0x22f789bf6b5955218009220c78995414cd600251789be655483358008bd053343b0801b600218789953347103180094e2f861053343b60023d78995520c01c58008bdc6520eb3342060022f8b195521053358008bde2654f33345760022f849e2655053358008bdff655482e47168bde265548414cd18dc0078948414cd0ec0c60022f78948435053358008bdff655481c4206
  | 6, 0, 1 => 0x24e7898d521053358008f5e26556a5210560022f78995520cd1398008be1b78995414a560022f7fde2655484058008bdff789d05210560022f86de2655052f18008bde7655053341060022f789c662d483358008bdff789481c43b60025387d955210533580093a2178948414cd60022f789c4655483358008be22789b7520cd60022f815e2654cd15d8008be0f7fde2655056
  | 6, 0, 2 => 0x1e265573520cd0318008be18789c6654b560022f7fd955a5052e580094e1f78948414cd60022f7fde26554241580094e1f76d48414cd60022f861c9655053358008be057fde26554860022f78995521053558008bde265572520cd60019552105080170318008bdf0789955b90560022f789b7654cd15d8008be2678995520cd60022f78995414d815d80078995521243340c6
  | 6, 0, 3 => 0x22f789ca655053358008be22521053344060022f78995505053358008bde2521053582f60022f6556e414a508180092de26dd95520cd60022f789bb414cd15d8008bde2655484990560022f861e26e5953358008bd95521053342060022f789bf654cd15d8008bde2655484488960022f78995414cd06d8008bdf6789955207160022f7899556d053358008bde778995334716
  | 6, 0, 4 => 0x22f7896e414a50ed8008be18789954b49c600243789be655483358008bde26554845d0560022f78948414cd0ed8008bde274991414cd6001e26c148414b0031800789c6655483340c693a2f789954fd05335c008bde2655053344360022f789955210534d8008be2278148414cd60022f789954ed053158008bde2655482247160022f7fde26dd955218008be2271987520cd6
  | 6, 0, 5 => 0x1eb78995521050318008be1878995414ad60022f861e26a5954158008bdff789bb5210560022f7d1e265548415a2f789c6655483346e70022f6557c414cd0818009222f85195414cd60022f78995609483358008bdff789bf6554860022f789d1655053358008bdff789953d85760022f7ad95521052158008be18789953347160022f719953342006d80094e2f861c6654cd6
  | 6, 0, 6 => 0x22f78995521243358008bde25f1053343b60022f7c995521053358008bd9559d484142060022f789cf6fd953358008bdc6520cd0ec206002537d9db65548415800909e2655484148960022f839e2655053358008bde264d48414cd60022f7899d655483358008be187899540ccd60022f789d6655052958008bde7655053345268bde265548404cd1c5c008bde2655484144c6
  | 6, 0, 7 => 0x25376d9552105225a538be2e86195414cd70023578995521052198008bd955210508017600242861e2655053358008bde2719ab520cd60022f78995521052998008bdd24c1053342060022f789954141b05d8008be187fd954d905600248851954ed053358008be216fd95520cd60022f78948414a80ed800789955ad484140c60022f789955a5052258008bde2655484149f6
  | 6, 0, 8 => 0x24378995521013358008be2b78948414cd60022f789484143b05d80094e1876d95414cd60022f889b4521053358008bde2654cd15c3260022f78995520c71c58008bde259d484143b68d22f861e265505335c008bde265573520cd600195414cd15c200318008bde265548414bd60024e789ad635484158008e5e265548414c060022f861e26552741580094dde65548414cd6
  | 6, 0, 9 => 0x22f78994521053358008be1178995414cd6001ff65548414200318008bd9765548414cd60022f6b595521050818008be0065548414cd60022f78995520c51c580087de2521053340c60022f789c6679483358008bde268948414cd60022f789d05f9483358008bde265553414cd60022f892216554841580078905334570ec0c60022f821bb520f03358008bde26550515c156
  | 6, 0, 10 => 0x22f789ad521050ed8008bde271595520cd60022f7899558d053358008be1c861e2654cd60022f78995414cd0d9a2f789bb521053347170022f789b063d48415800921ff789954ed0560022f7fde2655480c98008bde265548488cd60022f789c66556e2958007fd95521052e40c60022f78948414cd1458008bde26c148414b060022f789c6655483358008bdef65548414cd6
  | 6, 0, 11 => 0x22f789c66557c33580078995521053440760022f78995521053258008bde2520890ec3260022f78995521272718008bde265548414c160022f789c8655482d58008bde265548414cf60022f789d25cd30335800909e2655483349c60022f78995521053758008bdeb78995521056002538be0f655053358008bde2655483342860024e7898d414cd15d8007fde2521050ec0c6
  | 6, 0, 12 => 0x22f7dde2655484158008bde265548334426002468bde2749053358008bd954f1053342060022f789c66556752180078995531053340960024e7fde2635484158008bd95414cd15c2060022f789c65211d3358008be18788cd0ec3260022f85148414cd0ed8008bde2655053348160022f78995520e0199800889e2719483340c60022f789955ad484158008bde265548414876
  | 6, 0, 13 => 0x22f789b5655483358008bde2414cd15c3b6001e271995334570318008bde274130414cd60022f88987521052258008bde265543414cd60022f789b1521053358008bde2654891c45760022f789c66554805d8007d9e2655484140c60022f7899560d484158008bde2749c64c0cd60022f78995521053698008bde26554837c7160022f655053342004180079de2655053340c6
  | 6, 0, 14 => 0x2478be18655053358008bdff65548414b960022f655052242006d80094e2f861954148960022f7fd95521050818008be2286187414cd60024e789ce521053358008bdff789954141b60022f87de25210533580093a2163548414cd6001e265548414890318008bde2414cd0ec1060000092e225210533540092d95521053342060023e7899552105335800939e273d8d414cd6
  | 6, 0, 15 => 0x22f789a5521053358008be0f815e2654cd60022f7fde2521050ed8007fde2719955200c69322f7899552105335c008bde2719ad655486001e265548334270318008bde2679483346a60022f789cb6dd9533580092de2521053343b60025393a22521053358008bde2655484b4b560021878995414cd0318008bde265562414cd60023d78995521053018008bde26ed81520cd6
  | 6, 1, 0 => 0x22f789483f0cd0ed8008bde678995414cd60022f789954fd052718008bde276595520cd60022f6550515c2005d8008be187fde26547160022f7e9e265548415a3b8bdff789955210570022f521052243b0818008bdff69d955210560022f789d5655484158008be1865545414cd60022f78995490cd15d8008bde2719483ac8960022f73d95414cd0818008bde265548334726
  | 6, 1, 1 => 0x22f88548414cd0ed8008bdff789935210560022f861df655053358008be22789c6520cd60022f789a9655481c580078d95521053340b60022f789cf414cd0ed8008be18414cd0ec2060022f65505334a70818008bde2655484a0cd60022f789955cccd15d8008be1d789953dccd60022f861e2718eb335800939e2521053343d60022f789d05090533580092e2f88948414cd6
  | 6, 1, 2 => 0x22f789a8655484158008bdf678995521056002557d5e2655484158008bde265580508cd60022f789955211c2718008bde2655484146760022f79de2655053358008be1678995414cd6001e265548414c70318008bdff78995521246002308be186550533580090de2655483eccd60022f861955dd053358008be1471995520cd60022f78951414cd0d58008bde2655482b4716
  | 6, 1, 3 => 0x22f861c66d1953358008bde26554842ccd60022f789c6654cd0418008bde265569334716001e265548414f13358008be08520f03343b68bde265548414cd1e5c008bde26554849c7160022f789b0414b015d8008bde2655484b49760022f789c6654cd15d8008bdff789955cd4860022f78948414cd0a5800909e2655483347160022f789955ad05295800921e26557e4eccd6
  | 6, 1, 4 => 0x22f7ade26550515d8008be07655483c0cd60022f7899e520cd09d8008bde275195414cd60022f78995520f60558008bde2655595210560025376d95520cd1c580076d95521053340060022f851955ad484158008bd954fd053342060022f821e26ed48335a2f7899552105334627001e265548414c50318008bde265548334146001e26554841ccd0318008bde265548414896
  | 6, 1, 5 => 0x22f789955f1052258008bdc6655482242060022f789955ad0515d8008bd9e655483342060024278995521274158008bde24fd053343b60022f7fde2719955218008be187fd95414f060022f78995520cd09d8008bd95521053340e60022f65548414cd14d80092de271995520cd60022f789a35210533580078995520fb3340460022f861e265505335a468bde271995520cd7
  | 6, 1, 6 => 0x22f78995529053358008bd955f9483342060022f789d7655053358008bde2719482243b60022f885c6655483358008bde2679483343b60022f78995414da15d80090e2f78995520ad60022f81dff655484158008bde273dc6654cd60022f861c6654cd0818008bde2655483347f60022f881e2521053358008bde265548424cd60022f78995521233358008e1e265548414cd6
  | 6, 1, 7 => 0x22f7fd95414b915d8008bd95520f63342060022f78995521063358008be18789954141760022f7897e520cd0ed8008bdff6550515c2060022f87de2414cd15d800789954148915c0c60022f861e2655674158008bde2719483e4cd60022f861e2718cd0ed8008bde265548414c760022f65548414b50818009222f789d0414cd60022f789d24c1052258008bd955210c334196
  | 6, 1, 8 => 0x22f789483d8cd0ed8008bdff789b56554860022f7fde2414570ed8008bde265548414c860022f789955210f3358008be1378995414cd600248789d04ed053358008bde265548414c560022f78995441053358008bde26554841ccd60022f78995414e53358008bde2521052d43b60023d78995414c015d8008bde265548270626001e271995520b50318008bde265549414cd6
  | 6, 1, 9 => 0x22f789955cd482ad8008be18789ad6550560022f88987520cd1c5800915e265548414cd60022f72d95414cd0818008bde2655483343460022f789955211a3358008bde2719483343260022f789c66553f3358008bd95604e43342060022f821b4655483358008bde265548414ac60022f78995561052258008bde165548414cd60022f87dff789484158007899552105334776
  | 6, 1, 10 => 0x22f78981390cd0ed8008bde2655484143169322f7fde265548415c0090de2654fb3345760022f789af6554841580078995520cd1c40c60025078995521053358008bde2520e63343b60022f889a961d48415800789955212d2700c60024378995520cd1d18008be22789c63345760022f655483c0cd04d8008bde265548490b56002187fde2655050318008bdff7ad95521056
  | 6, 1, 11 => 0x23d789ac655484158008be0f655053342060022f78995520f2335800901e265548414cd68d1e265548414cd1b9c008be1885195414cd60022f7d9e26550515d80078995521052b40c60022f789cb414cd0ed8008be2264948414cd6001e26a595521050318008bd95334710801b60022f851955210522580094e2f861953347160022f78995520cd0a98008be1865505334006
  | 6, 1, 12 => 0x22f74148414cd08180090dff78995520fb60022f520cd1c43b0818008bde2655052245760022f78995521053518008bde2655483e8cd60024e7898d509053358008be227fde27194860022f789955210537d8008bde2655814d0cd6001e265548414cd0098008bde26556b4fd0560022f78995520cd1d58008be22789483342760022f78995521052118008e9e265548414cd6
  | 6, 1, 13 => 0x22f78995521142258008bde2654cd15c2760022f789c6655482fd8008bde26555f5210560022f83de2414cd0ed800789955a5053340c60022f789c6655482d58008bdff79de26550560022f789bb520fb3358008bd95521013342060022f789d2655053158008bde2655483d8b06001e26554849d05031a538be1871995520cd70022f78995414890418008be18789953e0cd6
  | 6, 1, 14 => 0x22f7899552112335a468be1878995414cd70024878995414cd16d8008bdff655484148f60022f861fc65505335a2f7fde2655484146270022f78948404cd0ed8008bde2655813347d60022f65542414cd0818008bde26556a414a560022f81595520cd0818008bde2655484144960022f789c6520cd1ed8008bde26e595520cd60024b78995521052258008bdff789c6654576
  | 6, 1, 15 => 0x22f86195414890818008be1b789954e10560022f7ede2655484158008bde2655484b49c60022f78942414cd0ed8008be05789483343b60024e789bf635483358008be23789955210560022f861ff789954158008bde26554844d0560023d789954fd053018008bde2655113344d60022f789955f96b5218008bdff655484950560024b861e2655053358008bde2520cd2803b6
  | 6, 2, 0 => 0x22f78995521052b58008bde26550531c5760022f789a9655484158008bde272dc6654cd60022f86195414cd06d8008bd954d9053341060022f88595521052258008bde26556e2947160000093a21521053354008bde253d053343b60022f6dd95520cd08180094e1e65548414cd6001e265548414c00198008bdff789955202760022f789cf655052258008bde265548334716
  | 6, 2, 1 => 0x24278995521053358008bd95428cd0801b60022f82195520f02258008bde2655053145760022f7899551105335a2f8a61878995414cd70022f6ed48414cd081a4378995520fb3347170022f6fd95520cd0818008bde26dd483343b60022f789aa52105335a2f7899552105378cd70022f861e2414890ed8008be2186195414cd60022f7fde2655484258008bde26554840ccd6
  | 6, 2, 2 => 0x22f86208654f0335a348bde265548414cd70022f789bf520cd0ed8008bde265569414cd60022f83de27199533580093a2f88548414cd60022f7a9e2655484158008bde26550f3345760022f7899552127415800789483343b0c80c694e2f8b99552105335c008bde2655484149360024e8bde273d053358000025387d48414cd50022f789955210511d8008bde26557c334716
  | 6, 2, 3 => 0x23d7d5e2655484158008be1865565414cd60022f789954fd052258008bde270595520cd60022f7fd95520f62e58008bde2655481c41760022f861f3655053358008bde2749303347160022f789c66d5955218008bdff655483d82060022f78995520dc3358008bde2741c6520cd60022f789c7655484158008bde2655675207160025376d9552105335800919e26553b414cd6
  | 6, 2, 4 => 0x22f65548414b10818008be22789c6520b560022f789c6655423358008bdff789483d83b6002538be1f521053358008bde26557c49d0560022261d48414cd0318008be0b7fd955210560022f86136414cd0ed8008bde2719955209060022f7899555905225800789953347115c0c600242789955f1053358008bde2655483346560022f789c6520cd0758008bde265548414b76
  | 6, 2, 5 => 0x22f861e2679953358008bd95520cd0c8206001ff7899552071031800789954ed053340360022f789ad655481c58008d9e265548414cd60022f789d05ad48415800655053342006c0c60022f78905334a90ed8008be22861ff6550560022f789954c50533580094e18655053340c60022f871e2655483358008bdec65548414cd60022f7899e655482258008be1878995414cb6
  | 6, 2, 6 => 0x2538be22719483358008bde2520cd0ec3260022f87e0f789053358008bd95521052e415600148414cd0ec200318008bde26557e520896001e263548414cd0058008bde270d95520cd60022f789c6654b515d8008bd95521050801560022f78995549483358008bde265548428cd6001e2719483accd0318008bde274d95521056002486553b414cd0818008be18789c6654896
  | 6, 2, 7 => 0x22f7899c655483358009398d521053342060022f78995520b509da4d8be1878995414cd70022f789b4655482d58008bde2655483d88960022f78995521050b98008be1878995414b560022f789c66ed483358008be08655483347860022f789484143b0558008bdff78995520fa60022f85195520cd1c58008be18789955f8cd6002487893b414cd0ed8008bdff78995520756
  | 6, 2, 8 => 0x22f78995414ad15d8008bde2655813908960023278995414cd1518008bde26a595414576000008bde26d5955214008bde2654cd1c41060022f789955211e4158008bde2655484148b60022f88987521053358008be18719954d8cd60022f87e05789483358008bde2654cd1c45760022f65548414d205d8008be19861e26550560022f861e2654f63358008bde26552d270576
  | 6, 2, 9 => 0x24b78995520cd1c58008bde2521053543b6001e265548414d00318008bde265566521056001e265588521053358008bde26554847d0560022f789955e5483358008bd95414cd0801b6002538be186550533580094d9552105334226001e26556e414a50318008be2787de2520cd60022f789cb655052258008bde2765d0520cd6001e265548414cd0318008bde2655483c0ad6
  | 6, 2, 10 => 0x22f80de2719483358008bde2719483accd60022f7899549d0515d8008bd95520891c4206002448bde2655482718008bde254148414cd60024e789925210533580092de26a5955210560022f7899552105221800909e2655053345760022f83df6789954158008bde2654e43344160022f78995520f62958008bdff789955207160023178948414cd0e98008bde2655484909c6
  | 6, 2, 11 => 0x22f789c6655480558008bde2520891c43b60022f88595520cd1c5800921e2719954eccd60022f821de655483358008bde7789953cccd60022f789cf654cd1c58008be18654cd1c42060025376d95414cd15d8008be0f78995414896001e26557c414cd0318008bde26c948414cd60022f521053343b08180071995520cd0800c60022f78995521053398008bde2414cd0ec1b6
  | 6, 2, 12 => 0x22f7fde265569415a2f789955210533461794e467899552105335c008be0a65548414cd60022f861e2334710ed800789d24c1053340c60022f789c6645483358008be057d9e26554860022f78995521012258007899559d484140c60022f789c664148335800909ff78995521056001e2719483343b0318008bde2735c6520cd60022f789d05210522580094e1883195414cd6
  | 6, 2, 13 => 0x22f789955b9052558008bde2655785210560022f78948414cd0798008bde2655424148960022f815e26554822580094dff76d955210560022f65548414a60818008bd954142006c1760022f861e2655013358008bde26553e414cd60022f655484149f0818008bd95521243342060022f7b595520f0335a348bdff789955210570022f861e274105335800789955210505c0c6
  | 6, 2, 14 => 0x22f789955b9052958008be18655053345e60022f7899555d484158008bde2655483d4cd60022f78948490cd0ed8008be1879d95414cd60022f86205789953358008bde2749053346060022f7899552105335800939e27198d520cd60022f65573520cd0818008bde26556e414bc600248789955ad3b4158008bde266d053345060022f789c0655483358008bd9552105334116
  | 6, 2, 15 => 0x93a2f7899552105315c008bde2334570ec3260022f789b06294841580090a08655483c0cd60022f789c65bd483358008bde25cd483343b60022f789954fccd1c5a338bde265548414cd700243811e2655483358008bde26dd95520896001e26b595521050318008bde26c1484149260022f78995521053418008bd484143b0801760022f78995581484158008bde26d995520cd6
  | 6, 3, 0 => 0x909e265548414cd1c5c0085195521053340c60022f789c66554834d8008bde26ed484148960024381de2655483358008bde26fd955208960022f78995521052a18008bde26557c414cd60022f78995521050c18008bdff775955210560022f6c148414b00818008bdc6655483342060022f861e26dd953358008bde2719953341b60022f82195521273c18008bde265505334126
  | 6, 3, 1 => 0x22f861954d9052258008bde26e948414cd60022f789955210505d8008bd95521053042060022f789d24c1053358008be2261d053345768ee2f789c665548335c008be18789bb414cd60022f7fde25203b0c98008bdeb655484141560022f7899559d484158008bdeb655484142060022f861e26fd953358008bde2719483343b60022f789955090531d8008bde9655483346c6
  | 6, 3, 2 => 0x22f7896b521050ed8008bdff789951c45760022f789b0521242c180092e2261d48414cd60022f861ff789953d98008bde2655483343360022f78995519053358008be1778995414cd6002518bde2655482d580078995414cd0400c60022f78995520b51c58008bdeb789484143b60022f789955210522980078995414cd15c0c60022f6556b521050818008bdf4789c6655486
  | 6, 3, 3 => 0x195521052242003180094e2f861ff6550560022f789955ed053358008bde274942414cd60022f7899a655053358008bde2655484610560022f78995561053358007fde2655484140c690e347899552105335c008bd05334570ec2060022f78995521051918008bde26b5955210560022f789c63accd15d8008bdc66554808017694e2f7cd9552105335c008be227fd87521056
  | 6, 3, 4 => 0x22165548414cd0318008bdff789c6520eb60024278995605483358008bde2520eb3342760022f789bb520cd2718008bde272d9533471694e2f7c19552105335c00789cf655053340c60021865505334200318008f5955210530020600248789954ed052258008bde2655482243260022f789954fd053018008be22719b4520cd60022f7fd954142006d8008be1f52105334206
  | 6, 3, 5 => 0x22f789955b5484158008bde2655483e0cd60022f8a1b465548335800861e2414cd0ec0c60023d78948414c00ed8008bdff521052e43b60022f861e2655050558008bde2685484148360022f789c66c1482c18008bdff521050ec2060022f789cb6a5954158008bde265581390ad60022f78995521273d98008be18789953343260022f851955210533580078948414890ec0c6
  | 6, 3, 6 => 0x22f789955210905580090d95520fb3342060022f789c6520cd035800939e2635484148960022f7e5e2655484158008bde2521053346b60022f861b4655053358008bde2655053341060022f83de2654cd1c58008bde26553c414cd60022f7ade2719955218008be2271948334206002438bde2655482d580082195520f03340c60022f78995414cd15d8008bde265548414d76
  | 6, 3, 7 => 0x243789483eccd0ed80092de265548414cd6002558bde2655483d98008bde265548450cd60024e861e2635053358008bdf665548414206001e26554b414cd0318008bde2719955ad4860022f79d95414cd0818008bde2741483347160023065548414cd07d8008bde26555c414cd60022f789955b93f4158008bde26555d414a5693a2f789d2414cd295c007899552105334056
  | 6, 3, 8 => 0x22f65548414cd0e580090a0878995520cd60022f78995520fc3358008bdf6789484143b60022f791e2521053358008bde2655423347160022f789b06553f4158008bd95521052242060022f79de2414cd0ed8008bde2655053345860022f6554842ccd0818008bde2655052241b6001e26553f414cd0318008bdff789955210560022f7899f655484158008bdc6654cd15c206
  | 6, 3, 9 => 0x22f78948414890ed8008be1f789c6520cd60022f8859552105335800789c6655482240c60025383ddb655053358007899e655483340c60024278995521013358008bde2655484148260022f789cf655053358008be18655053342060022f7899559d0515d8008bde27498c414cd60022f78995414cd155800921e26553b414c560022f789c6334570ed8008bde2655483341a6
  | 6, 3, 10 => 0x22f78995520d309d8008bde265548414b460022f861e2414cd0ed8008bde265505334a7600218789c6654cd0318008f5e271995520c060024e7898d5210531d8008bde27198f520cd60022f7fdc6655482e5a2f8a5e265548414cd70022f789da655343358008bdff789955f10560022f861e2654891c58008bdff719955202060022f789954145705d8008bd95520cd09c206
  | 6, 3, 11 => 0x22f789955212422580094e0576d95520cd60022f78995521050b58008bdff789d24c1056001e265548414b50318008be08655483c0cd60022f85195414cd2958008bdff789c65203b6001e26557e520cd0318008bde2520cd0ec27600243789955f548335a3b8be1878995414cd70022f789b76a59552180078996521053340a60025376d955210133580094e4386195414cd6
  | 6, 3, 12 => 0x22f789c6520eb2d58008bdff789955190560022f789955cd482258008bde265548414cc60022f78930414cd08d8008be1878995490cd60022f789d8655483358008bdfe78995521056001e2655483d8cd0318008bde26554b414cd6001ff78995414570318008bd955210531c20691a2f789d265505335c008bde26b5954145760022f789bb520cd1c580094e0578995520cd6
  | 6, 3, 13 => 0x22f78995559053358008be18789955cccd60022f789955c5483358008bd95521053142060024b88995521053358008bde25210531c3b60022f79de2719953358008be1878995414bd60022f65505394cd0818008be086557c3c0cd60022f861954d8cd1c5a2f78995521053346f70022f789954fd053358008bde265548414c460022f78995521050618008be1865505080176
  | 6, 3, 14 => 0x1e2655483349e031800789cb655053340c60022f8ae18789053358008bde26f595520cd60022f789bb5212741580078995604e43340c60022f789955211b3358008bde25210e3343260022f85195414cd15d800909e26ed48414cd60025393a18655053358008be2272d87414cd60022f6554d521053358008bde265548414cb68bde265548414cd171c008bdf6789c6655486
  | 6, 3, 15 => 0x22f861e26c1052c18008be18789c6654cd60022f885ad655484158008be1878994414cd60022f895e2629484158008bde265548414ab60022f789cf6b5954158008bde26550536c4a60022f78995414cd15980092e2278948414cd60022f6554e414cd06d8008bde2521053143b68bde271995520cd189c008be2d78995414cd60022f789c6655482258008bde267995520cd6
  | 6, 4, 0 => 0x22f78995521052fd8008be1881d95414cd60022f819e2655483358008bde2521052c02c60022f7fde2655483e18008bde265574414cd60022f7899552071055800921e26553b3347160022f78995521052d580083de2655053340c60022f78995520cd13d8008bde26557e520cd60022f7fd955210505d8008be147fd9552105600195520cd1c4200318008bde266595414cd6
  | 6, 4, 1 => 0x22f865e2655484158008bde265575414cd6001e265548404cd0318008bde2655483d8cd60022f7899551d0533580094de065548414cd60022f78995521053198008bdff789954145760022f789b8655483358008bde265584414cd6001e274148414cd03180093a1e78948414cd6001e2520cd1c43b031a4d8bde265548414cd70024b78995414cd15d8008be187ade2655056
  | 6, 4, 2 => 0x22f78995520cd1b5a2f78995521053344470022f789c66554831d8008bde2520f23343b60022f71995520b50818008be1f7d9e25210560022f789a0655484158008bde265568414cd60022f789955210512d8008bde275dc6654cd6002538be18655013358008bde265548408cd60022f861e26556b4158008bde26558a520f660022f7fde2655050418008bd954148915c206
  | 6, 4, 3 => 0x22f7c5e2655484158008be1f789484148960022f78995604e43358008be2a78995414cd60024e7898d520cd1c58008bd98521053341d60022f78905224570ed8008bde265548398cd60022f78948414d40ed80092dff789955210560022f78995569052018008be2165505334576001e265542414cd031800815e2655483340c60024278995520fb335a468bdff78995521057
  | 6, 4, 4 => 0x22f7fde273d954158008be08654f03345760022f861ff655050818008bde265505334266001e26dd95520cd0318008bde271995520c860022f87e1878905335800861e2655052240c60022f789c6655483158008be226dd87520cd600218655053340c02d8008bde265548414b260022f789c6520b50ed8008bde5789c6520cd60022f78995520cd2798008bde272d95414cd6
  | 6, 4, 5 => 0x22f7899560540335800789bf655483340c60022f65548414ad0818008be0f78995414cd60022f6a5955210508180094e0c65548414cd60022f78995554cd1a18008f61878995414c060022f7b995521053358008be1a789955210560022f65548334710818008be187fd95414b960022f785c6655483358008be217fd955210560022f655484b49c0818008bde2654cd1c41b6
  | 6, 4, 6 => 0x9522f7899552105335c0090de2655483ec8960022f789b5655484158008be087fd95520f060022f789d0521053358008bde2655052944660022f889e2719482258008bde2520cd1c43b60022f885cf65505335800941e271995520cd60022f78995520cd1158008bdf8789955210560022f789484b49c0ed800789bb521053340c60022f78995520cd1c18008be187fde24143b6
  | 6, 4, 7 => 0x22f78995521383d98008bde26556c414a56001e265548420cd0218008bde2655484149060021865536414cd0318008bde2655483cccd60022f6554849d050818008bde265548334a060022f78995604f7335800921e273995414cd60022f79de2655052258008be22861e2718cd60022f78948414ad0ed80090995521053342060022f78995521013358008bde26a5484143b6
  | 6, 4, 8 => 0x22f7899553d053358008be187d9e26550560024278948414cd0ed8008bde269148414b060022f851955f9483358008bde265580520cd60022f789c66548915d8008bde2679953345760022f78995509053358008be0578995520cd60022f78995521050598007fde2655483d80c60022f65569414cd0818008bde27199552084600243861e2654fb3358008bdff65565521056
  | 6, 4, 9 => 0x22f789955f8cd15da2f861e2655053346270022f789ae521052c180094ddb521053343b60022f78995521053618008be18789954148960023d8bde2655483d98008bdc6520cd0801d60022f86195414cd02d8008bde2655484b4f668bde26556e414a5225c008bde25a5053343b60022f89de2655483358008bd95520710801760022f7894849d050ed8008bdff789954fd056
  | 6, 4, 10 => 0x22f7899554ccd1c58008bde265554520cd6001e265548334320318008bd954c5053342060022f7f5e26554841580078995521052740c60023d78995521052358008be1078995414cd60022f7fde2679955218008ede265548414c060022f78995520f02d58008bde2655052d45760022f789955208909da538ede265548414cd70022f789b7655483358008bdff789bd655486
  | 6, 4, 11 => 0x22f789c66a5955218008bd955210a3342060022f8b621655053358008bdff789955f94860022f78995428cd06da2f82195520f03347170022f789b0520b01c58008bde26ed48414cd6001e265548414150318008bde26fd95520cd60022f789953d8cd15d8008bde2655484547e60022f861ff789c66558008be18789953342760022f789c66b9483358008bde265505334486
  | 6, 4, 12 => 0x22f891e2655484158008be1a851955210560022f7fde2655483d98008bde265548374716002538bd95414cd0418008be0265548414cd60022f7ade2655481c58008bdff789b86554860022f861954d9053358008be2e7898c414cd60022f520cd0ec320818008bde5521053343860022f789c6655482b580078995521053343f60022f789cc521053358008bde26556e4e1056
  | 6, 4, 13 => 0x22f78995414cd2a58008bde2719955212760022f789955ad481c58008e5e26553b414cd60022f78948414cd091800909e271995520cd60022f7fde2655484098008bde26ed7c414cd60022f7a1e2655483358008be1878995414c760022f789c6655443358008bde265505364cd60022f78995414b215d8008bde2655053341c60022f789d0414cd2958008be1465530414cd6
  | 6, 4, 14 => 0x22f7fde272d954158008bd87521053340d60022f78995521052c58008bdff78995604e460022f861e2655053158008bde271dc66554860024b789cb6550533580094ddb71995520cd60022f851d0521053358008bd953347115c2068d22f789c665548335c008bde2719955a4cd60022f7fde2655481b58008bde2655053342560023478995520cd1b980095e0c78995414cd6
  | 6, 4, 15 => 0x22f87de2520cd1c5800921e26553b414cd6001e265548224710318008be18655674d90560022f789d0414cd15d8008bde2655483343260022f825e2655483d98008bde23347115c3b60022f78995414cd1658008bde265548410cd60024e88595521053358008bde2655484149d60022f789c6655482dd80065548414cd0800c60022f78995414cd0dd80078995414cd06c0c6
  | 6, 5, 0 => 0x22f78995521050558008bde2655013345760022f78948414cd03d8008bde265505334696
  | 7, 0, 0 => 0x22f86195521053342070022f65548414cd0800c7002358bde265548414cd70023d8be1878995414cd70022f789db655483347170022f789954d9053345770022f861e26552d414cd7002538bde271995520cd70022f78995521053345b70022f789b0655483347170000078948414cd0ec0c60022f7899552133414cd7001e265548414f03340c70022f789d265505334a570024e8bdff789955210570023d8bde265548414897
  | 7, 0, 1 => 0x22f7fde2655484d90570022f78948414cd0ec0c70022f78995521053345470022f789c665548334b570022f7899560548414ad70022f789956354841489700000939e263548414cd60022f7899552115414897002488bde26553b414cd70022f78995521053346670022f7fde265548414e470022f78995414cd22457790e2f78995521053347180022f78995605483347170022f78995521052248670022f789cf65548414cd7
  | 7, 0, 2 => 0x8bd955210533420600253789db65548414cd70022f7a5e2655483347170022f7899552105334527000008bde2655053341b6002418bde265548414cd70022f7fde26554841489794e2f7899552130414cd80022f78995414db3345770022f789955212b414cd70022f78995521053ec8970022f861e26558d414cd70022f78948414cd0ec2f70022f789d2655053345770022f7899561d48414cd70022f861e2521053343b7
  | 7, 0, 3 => 0x8bde2521053343b60022f7899562d48414cd70022f789955213f414cd70022f78995521053c0cd700000789c6655483340c6000008bde2655482247160022f7fde27499552105793a2f78995521053347180022f789955212d3349c70022f78995414cd294577001e265548414cd0300970022f861ff78995414cd70024e8bde263548414cd70022f65548414eb3342070022f7899552139414cd70022f861e2655053eccd7
  | 7, 0, 4 => 0x22f78995520cd0ec327002438bde265581520cd70022f7899552120414cd70022f7899552105348cd70022f7899552105334a270022f821e2655483347170022f78995521053342370022f7899552105334ad7000008be18789953347160022f78948414eb3343b70023b8bde265548414cd70022f7b5e265548414cd70022f789a965548414cd7001e265548414cd3000c70022f65548414cd080197001e265995521053340c7
  | 7, 0, 5 => 0x8bde265548414cd224718000008bde265573520cd6001e2655484c1053340c70022f655484ed05334207000008bd95521050801760022f861e271995520cd70022f789c6655483340c7000008bde265548490cd60022f789955f1053c0cd70022f7899552127414cd70022f78995521053bccd7002488bde2655483347170022f789dd65548414cd70022f7fde265548414a570022f889e2655483347170022f78995414cd15c4d7
  | 7, 0, 6 => 0x8bde26c148414b06000008bde271995520cd60022f889e261d48414cd7002558bde265548414cd70022f78995521053348570022f78995521053340970022f78995521053346070022f7899556948414cd70022f7fde26554841457790e2f78995521053340480022f789484ed053343b70022f7899552105334be7001e26556e521053340c70022f7899552119414cd70022f7899561948414cd70022f8899561d48414cd7
  | 7, 0, 7 => 0x22f78995414cd0801b70022f7899560548390cd70022f789da71995520cd7002538be1878995414cd70022f7899552116414cd70022f65548414cd0ec207001e276d95521053340c7002438be0878995520cd7002478bde265548414cd70022f789c6655483accd70022f7899552105334c070022f7899665548414cd70022f82195521053c0cd70022f7899552105334af7001e26c195521053340c7002538bde265548414897
  | 7, 0, 8 => 0x22f879e265548414cd70022f78948414cd0ec2070022f8b9e265548414cd7000008bde26556b5210560022f65548414cd2702070023d8bde2655483347170022f789955212d3347170022f7899561d053345770022f65548414cd2e42070022f7899865548414cd70022f7899552145414cd70022f78995414cd15c547000008bdeb789955210560022f789cb65548414cd70022f789ab65548414cd7001e265581521053340c7
  | 7, 0, 9 => 0x22f789c6655484148970022f78995521053a0cd70022f78948414cd2703b70022f7899e65548414cd70022f83de265548414cd70022f7899555548414cd70022f8a1e271995520cd70024b7899561d48414cd70022f789a665548414cd7002308bde265548414cd7000008bd95414cd15c2060022f789955dd48414cd70022f78948414cd2e43b70022f7899552130414cd70022f78995414cd15c5270022f789df65548414cd7
  | 7, 0, 10 => 0x8bdff655484142060022f789c6655483342770022f789c66d195520cd7000008be1f78948414cd60000078995521052240c60022f78995635483347170022f861e271995414cd7000008bde2414cd15c3b60022f78995414f03345770022f7899561548414cd78bde265548414cd1c45780022f789c6655484eccd70022f789955211c414cd70022f78995521053349a70022f789955b948414cd70022f7fde265587521057
  | 7, 0, 11 => 0x22f789955ad484ed0570022f789b365548414cd70022f8761878995414cd70022f78995521053347e70022f7fde2655483347170020878995521053340c70022f789db65548414cd70022f7899552142414cd700000861e2655053340c60024e8bde265542414cd7000008f5e265548414c060022f78995520fb334717000008bdff65548414b960022f78995521053b4cd70022f789b065548414cd70022f789955f948414cd7
  | 7, 0, 12 => 0x8be22789c6520cd60022f789c6655483342070022f789955fd48414cd70022f789d265530414cd70022f78995521052c09c70022f861e2655484148970022f789c6655483343b70024878995521053340c70022f78995521052240c70022f789955211d414cd70022f7899560548414cd70022278995521053340c70022f78995521053d8cd70022f7899b65548414cd7000008bdff789484143b60022f7fde265548414f07
  | 7, 0, 13 => 0x22f789955210533492793a2f7899552105334a580022f78995521053fccd7002578bde265548414cd70022f7a5e265548414cd70022f65548414cd0801f7000008bdf6789955210560022f78995521053a8cd70022f789c6655483349c7000008bde778995414cd60022f7899560505390cd70000090de2655483eccd60022f789c665548334b970022f861e2655053340c70022f789be65548414cd70023d8bde265548414c07
  | 7, 0, 14 => 0x8be1878995414cd60023f8bde265548414cd70022f65548414cd2c0207002438bde2655483eccd70022f8619552136414cd70022f78995521053ac8970022f789955b905334a570022f7899562948414cd70022f7899552105334627002348bde265548334717000008bde265548414896002398bde265548414cd70022f65548414cd1c42070022f78948414cd0ec3570022f78995414cd300577000008bde271995334576
  | 7, 0, 15 => 0x1e2655484b5053340c70022f78948414cd2c03b70022f7899563148414cd70022f7899552105404cd70022f889e265548414cd70022f7fde265548414c070022f789955210c414cd70022f7899552105334807000008bdff789c6655486002558bdff789955210570023d8bde26556e521057000008bde2655483342760022f861e2655053accd70022f78948414cd1c43b78bde265548414f03347180022f821e265548414cd7
  | 7, 1, 0 => 0x22f789ac65548414cd70022f7899557548414cd70022f789c865548414cd70022f7899559d48414cd70022f78995521053343a70022f78995521053342270022f789955b9053345778bde265548414cd2948980024f8bde265548414cd70023d8bde26c1955210570022f815e265548414cd7002538bde2655483347170022f78995521053340070023d78995521053340c7002488bde265548414cd70022f789954c105334577
  | 7, 1, 1 => 0x22f7fde26556e521057002438bd9552105334207001e26558d521053340c70022f861e26553b414cd70022f789b0655053345770022f789b765548414cd70024a8bde265548414cd70022f7fde2655484c10570022f7899552124334b070022f78995521053349870022f86e1878995414cd70022f789955210533417700248789955213b414cd70022f789955213b414897000008bde265548414c760022f851e265548414cd7
  | 7, 1, 2 => 0x22f789c665548334717001ff78995521053340c7002438bde2521053343b70022f789ad65548414cd70022f7899552138414cd70022f78995521053340170022f78995605483c0cd70022f78995605053345770022f789bf65548414cd70022f7899b65505334577001e265548414fb3340c70022f8620c78995414cd70022f789cb65587414cd78bde265548414cd2949580022f789db65505334577000008bde265548414c56
  | 7, 1, 3 => 0x22f7fde265548414f670022f78948414cd0ec3870023d8bde265548414cd70022f78995521052242070022f789955212d414cd70000078995520cd1c40c60022f7fde276d955210570022f7899552105334a47002488bde274995414cd70022f78995521052243b70022f789c665548334b070022f7fde26c1955210578bde265548414cd300718001e265548414cd030087002518bde271995520cd70022f7f1e265548414cd7
  | 7, 1, 4 => 0x24e8bde2521053343b7000008bde2655052245760022f78995521053348678bde265548414cd2945780022f861e265505334b970022f885e265548414cd70022f7899552105358cd70022f78995521052708970022f861e2655053342070022f78995520cd1c46e70024e8bd95521053342070022f78995521053e4cd70022f78995521053341b70022f861e2655053343b70022f78995521052e48970022f7fde265581521057
  | 7, 1, 5 => 0x22f78995521053eccd70022f655484d9053342070022f78995521053343270022f821e2655483c0cd70022f821e2655053345770022f7899552105400cd7002588bde265548414cd7000008bde271995520b560022f7899563548414cd70022f861e2655483347170022f65548414e43342070022f7899552115414cd70022f805e265548414cd70022f78995520cd1c40c70022f861e2655053349c70022f789955d948414cd7
  | 7, 1, 6 => 0x22f795e2521053343b70022f789484d9053343b70022f65548414cd224207002488bde2655053345770022f78995521053340870022f7fde26558a5210570022f78995521052949c70022f7899559548414cd70022f789b765587520cd70022f7fde265548414cd70022f7d5e265548414cd7002328bde265548414cd70022f7cde265548414cd7002438bde271995520cd70022f78948414e43343b70022f889e265505334577
  | 7, 1, 7 => 0x8bde265548414ad60022f7c1e265548414cd7000008bde26a5955210560022f889ff789955210570022f78948414cd2243b70025378995521053340c70022f78995520eb3347170022f74995521053342070022f895e265548414cd70022f78995520cd1c46a7000008bde2655483347160022f7899552134414cd7000008bde2655484b49c60022f821ff789955210570022f789a165548414897000008be187fde2655056
  | 7, 1, 8 => 0x22f789bb521053c0cd7002348bde265548414cd7000008bde265569414cd6000008bde26554849d0560022f78995521053347b70022f78951521053343b70022f65548414cd2942078bde2749955210533423800000909e265548414cd60022f78995521053347d70024e8bde271995520cd70022f6554e521053342070022f789d2521053343b70022f825e265548414cd7002488bdff789955210570022f78995521053344a7
  | 7, 1, 9 => 0x22f789c6655484d8cd70023d8bde2655053345770022f861e265505334717002428bde265548414cd7002318bde265548414cd70022f78995521052c08970022f789954b5053345770022f78995521053349b7001e271995521053340c70022f789955213b3347170022f789c665548390cd70022f78995521052247170022f78948414cd2943b7001e265548421053340c70022f789ad6558d5210570000094ddb65548414cd6
  | 7, 1, 10 => 0x2448bde265548414cd70023d8bdff789955210570022f78995521053a4cd70022f78948414cd15c3b70022f7fde2655484b50570022f7899552124414cd70022f7899552105384cd7002538bde265548414cd7002538bddb65548414cd70022f789c6655483348970022f78995521052248370022f861e265505334b070022f65548414cd15c2070022f7fde2655484e10570022f78948439053343b78be087899552105334718
  | 7, 1, 11 => 0x22f78995520fb3c0cd70022f78995414fb3345770022f7899552105334b870022f78995520cd1c42070021878995521053340c7000008bde2520cd0ec3260022f78995521053347470022f7899552105334b570022f789d065548414cd70022f78995520cd1c43b70022f789955cd48414cd70022f7ade2655484148970023c8bde265548414cd70022f78995635053345770022f789d271995520cd70022f7899552105334467
  | 7, 1, 12 => 0x2438be1878995414cd78bde26556e521053348980022f789c665548414cd70022f7899552105334a370022f7fde26558d5210570022f7899552108414cd70022f78995520cd2707170022f789c665548334a57002438bde2655484148970022f83de276d95414cd70022f7fde2655053345770022f78995521053341d7002328bde2655053345770022f78995520cd2e47170022f789955b148414cd70022f7899552105334997
  | 7, 1, 13 => 0x1e265548414eb3340c70022f789955a505334b970000094e2f86195414cd60022f79de265548414cd70022f789ce65548414cd70022f815e276d95520cd70022f8859563548414cd70000078995521053340c60022f78995414cd15c4a70022f789cf6558d414cd70022f7fdf5789955210570022f7899552129414cd70022f7fde265548414fb7000008be2261d48414cd60022f6558752105334207000008bde2654cd1c4576
  | 7, 1, 14 => 0x22f789bb65548414cd7000008bde2719483accd60024e8bde2655484148970023d8bde26553f414cd70022f895ff78995521057002538be2265548414cd70022f789c665548334577001e265548414cd030077000008bdff789955207160022f78995521053346e70022f78995521053349770022f78987521053343b7001e378995521053340c7000008bd95414cd0801b60022f875e265548414cd70022f78995521053345e7
  | 7, 1, 15 => 0x93a488bde265548414cd8001e2655484ed053340c70022f7899552105390897002438bde2655483349c70022f78948414f03343b70022f65548414d23342070022f789955212f414cd70022f78995521053342f70022f825ff789955210570022f861e265548414cd70022f78995521053343d70024e8be1878995414cd70022f78995521053340c7000008bd48414cd0ec2060022f78995521053340670022f65548414f0334207
  | 7, 2, 0 => 0x22f78de265548414cd70022f7899552105334ca70022f78995521053344070022f80de265548414cd70022f78995521053accd7000008bde26556e414a560024e8bde265548414c770022f78995521053346a7000008bde265548414cd60022f861e265536414cd7002538bde2655053345770022f78995520e03347178bde265548414fb3347180022f861e265505390cd70022f78995521364148970022f7899552135414cd7
  | 7, 2, 1 => 0x22f7899564148414cd7001e265548414cd0ec0c70022f789cd65548414cd7000008bdc6655483342060022f789955210538ccd70024378995521053eccd70022f78995520cd2c0717002538bdff789955210570022f889e271948414cd70022f78995521053341970022f789d2655484148970022f78995521053340770022f789da65548414cd70022f861e2655053348970022f789e065548414cd70022f789c665587520cd7
  | 7, 2, 2 => 0x1e265548414cd2700c70022f8a1e265548414cd70022f78948414cd3003b7000008bde265567521056000008bde2719483343b60022f789c6655483c0cd70022f789c6655053345770022f861e2655053dccd70022f86de265548414cd70022f7899552105294897001e265548414cd2e40c7001e265548414cd0800c70022f7899564548414cd70022f65548414cd300207000008bde26557c414cd60022f861e274995414cd7
  | 7, 2, 3 => 0x22f655484c1053342070022f78995521053b8cd70022f79de2655053345770022f7fde2655483d8cd70000078995414cd15c0c693a3d8bde265548414cd80024e7899563548414cd70022f861e265505334a570022f789c265548414cd70022f789955213b414cd7000008bde265548414176000008bde274930414cd68d22f78995521053347180022f861e265505334bc70024e8bde274948414cd70022f6619552105334207
  | 7, 2, 4 => 0x22f78995414cd15c0c794e2f7899552105334718000007fde2655484140c6000008bde26b5955210560022f789484c1053343b70022f78995521053f8cd70022f7899552105224577002438bde2655483347170022f7899558548414cd70022f6556e521053342070022f789955bd48414cd70022f7fde271995521057002308bd95521053342070022f78995521053342770022f831e265548414cd70022f789b465548414cd7
  | 7, 2, 5 => 0x22f789b0521053343b70022f65581521053342070022f7899552105334b970022f789d665548414cd7000008be1465548414cd60022f78995521053341570022f78995521053342070022f76d95521053342070022f7899552105300b070022f7899552111414cd794e2f7899552105334b080022f78995521053343b70022f861e2655053341070022f6c195521053342070022f7896e521053343b70022f861e265505334577
  | 7, 2, 6 => 0x22f7899561d484148970022f78995414eb334577000008bde2655053341060022f78981521053343b70022f7899552105334b67000008bde2655053345760022f789a765548414cd70022f789955cd484c0cd70024e8bde2655483347170025390de265548414cd7002358bde2655484148970022f789db521053343b70022f861ff789955210570022f78995521053349c70022f7fde2655484140c70022f789c665548334c07
  | 7, 2, 7 => 0x1e265548414cd2c00c70022f851955213b414cd70022f7fde265548414eb70022f789955a548414cd7000008bd95521052242060022f78995521363347170022f7899552105080177000008bdff789955210560022f861e265587414cd70022f789c6655484c0cd7001e265548414cd1c40c70000092de265548414cd60022f78995520e4334717002468bde265548414cd70022f789955b948414b070022f789954ed05334a57
  | 7, 2, 8 => 0x22f789955e948414cd7000008bde2521052243b60022f78995521053c0897000008be2165548414cd60022f8219552105334207000008bde273d95414cd60022f78995520cd224717000008be18655053342060022f789955212c414cd70022f789a165548414cd70022f789bf6558d520cd70022f789b065548414b0700253939e265548414cd70022f789955212e414cd78bde265548414cd1c46e80022f789c66556e520cd7
  | 7, 2, 9 => 0x22f821e2521053343b70022f789db71995520cd7000008be18789053343b60022f811e265548414cd70022f78995521053340d70022f861e2655053c0cd70022f789d2655483347170022f78995521053340370022f7899552105334bb70022f789c665548414b570022f88995521053342070022f789c66c195520cd70022f65548431053342070022f7899552105334ae70024b8bde265548414cd70022f789954ed05334577
  | 7, 2, 10 => 0x22f78995520cd1c46870022f78995520cd1c46c70022f78995520cd2947170022f65548414cd080177002488bde2521053343b70022f81de265548414cd70022f78995521053341f70022f7fde2655484ed057001e265548414cd0300a70022f7899552105380cd70022f78995521053343570022f889e2521053343b70022f789c665581520cd7000008be08655483c0cd60022f86dff78995521057002488bd9552105334207
  | 7, 2, 11 => 0x2378bde265548414cd70022f78995414cd15c2070022f7899552105334b070022f87de265548414cd7000008bde26553f414cd60022f78995445053345770022f78995414cd15c3b7002538bde265548404cd70022f78948414cd0ec3a7001e265548414d13340c7002518bde265548414cd70023d8bde2655484149c70022f78995521053347170022f789c66f995520cd70022f789955212d4149c70024378995521053340c7
  | 7, 2, 12 => 0x22f87de276d48414cd70022f7fde2655484143b70022f78995520cd1c45770022f7899552105300897001e265548414cd0300b70022f789b052105334b070022f7899552105334837000008bde271995520896000008bde267995520cd60022f78995520f03349c70022f78995414cd2705770022f78995521052248570022f7899557948414cd70022f7899563d48414cd70022f78995414cd2e45770022f7899556948414897
  | 7, 2, 13 => 0x22f65548414cd0801b70022f789955212a414cd7002538be1865548414cd7000008bde26557e520cd60022f7ade265548414cd70023d8bd955210533420794e2f789d265548414cd80022f7fde265548414b970022f655484b5053342070022f861e265505334c070024e78995521053340c70022f821e271995520cd70022f7899552105334787000008be18789c6654cd60022f7fde2655484141570022f7fde265548414207
  | 7, 2, 14 => 0x2498bde265548414cd70022f7899552105300a5794e2f7899552105334a58002438bde265548414cd7001e265548414e43340c7000008bde2655483d8cd60022f78995521304148970023d8bde2521053343b7000008bdff789954145760022f789955ad48414cd70022f789484b5053343b7002488bde271995520cd70022f78995521053340a7000008bde265548414b560022f7fde2655484149c70022f889e271995520cd7
  | 7, 2, 15 => 0x22f7d9e276d955210570022f65548414fb3342070022f7899552105334c37000008bde265581390cd60022f861e26556e414cd70022f78995520cd1c46670022f7899552105334507001e2655484d9053340c70022f861e265530414cd70022f78948414d63343b70022f6558d521053342070022f789955b9484148970022f789c871995520cd70022f78995521053341370022f7899552105344cd70022f8ba1878995414cd7
  | 7, 3, 0 => 0x22f78995521053340470022f789de65548414cd70022f789db655484148970023d7899552105334c070022f78948414cd0ec3270022f789a9655875210570022f7fd9552105334b970022f789955f9484eccd70022f78995521053340b70022f789b0655484148970022f7fd95521053342070022f7899561d483347170022f7898d521053343b7000008bde272d95414cd6001e265548414cd2240c70022f7899552105334387
  | 7, 3, 1 => 0x22f78995521053342c7000008be0f78995414cd60022f789955b948414a570022f861e276d95414cd70022f78995605484148970022f78995521053348d70022f7fde2521053343b70022f7899552125414cd70024e8bde265548414cd7000008bd95520cd1c42060022f7899564948414cd70022f861e26c195414cd7001e274995521053340c70022f78995521052247e70022f78948414fb3343b70022f78995521053348f7
  | 7, 3, 2 => 0x22f789955213a414cd70022f789955f148414cd70022f78995414cd2c05770022f789b065548414a57000008bde265548404cd60022f7899552105390cd70022f7899552105334417001e265548414cd2940c7000008bde274148414cd60023d8bde271995520cd7000008bde2520cd1c43b60022f789c6655484b4cd70022f78995520f03347170022f78995414cd1c4577001e26554c521053340c70022f861e265581414cd7
  | 7, 3, 3 => 0x22f7fde265548414b070022f789c66558d520cd70022f789d252130414cd7002578be1878995414cd70022f78995521053348970022f789c6521053accd70022f7899552127414f070022f7899552105388cd70024278995521053c0cd70022f7fde265548414717000008bde265542414cd6000008be0578995520cd60022f789955f548414cd70022f795e265548414cd70022f7d9e265548414cd70022f7899552136414cd7
  | 7, 3, 4 => 0x22f8620878995414cd70022f7899554548414cd70022f789955210536ccd70022f889e2655484148970022f789d05213b414cd70022f82de265548414cd70022f7fde271995520cd70022f78995521052248070022f789d265548414cd70022f789c6655483eccd70022f821e265548414897000008bde26dd95520cd6000008be1878995414896001e265548414cd15c0c70022f7899552140414cd70022f789954ed30414cd7
  | 7, 3, 5 => 0x22f78995520cd3007170022f861e26558c414cd70022f7899553148414cd70022f7899553948414cd70022f7899552105334bc70022f88a1878995414cd7000008bde26ed48414cd60022f789c6655484d0cd7002438bde2655053345770022f7899552105334957000008bde26fd95520cd6002488bde2655484148970022f7899559d484d90570022f78995521053dccd7002318bde2521053343b7002538bd9552105334207
  | 7, 3, 6 => 0x22f789a465548414cd70022f789955a948414cd70022f65548414cd0801d7002438bdff789955210570022f789955210e414cd7000008bdff78995520f660024e8be2278948414cd7000008be1865536414cd60022f7899552105334c770022f78995521053346870022f78995521053346c70022f78995414cd15c507002538bde2521053343b7002488be1878995414cd70022f7899552105334a57002528bde265548414cd7
  | 7, 3, 7 => 0x65548414cd0800c60022f789955b9483347170022f78995521053341070022f7899e655483347170022f78995555483347170022f789ae65548414cd70022f78995521053345770024e8bde2655053345770022f789c965548414cd70022f78995521303347170022f71995521053342070022f7899559148414cd7001e265587521053340c70022f7899552105334c570022f78995521053344d7002568bde265548414cd7
  | 7, 3, 8 => 0x8bde265548414156002488bde265548414c570022f78995414e43345778bde2655484b5053346280022f789955212d41489700000921e26553b414cd6000008bde2655483343260022f789c6521053343b7
  | 8, 0, 0 => 0x9222f7899552105335e2f889e265548414cd78be087899552105335c008be1878995414cd60022f7899552105225a2f7899560548414cd78bde276d9552105335e2f789b065548414cd78bde26556e52105335e2f7899552130414cd78bde265548414cd301c008bde271995520cd60022f78948414cd0eda2f78995521053c0cd70022f65548414cd081a2f7899561d48414cd7
  | 8, 0, 1 => 0x8bde265548414cd081e2f78995521053343b78bde2655484ed05335e2f78995521053accd70022f7899552105335a2f861e265548414cd78bde265548414cd031c0078995521053340c68bde27199552105335e538bde265548414cd70022f78995520cd1c5a2f7fde265548414cd78bde265548414fb335e2f7899563548414cd78f62f7899552105335e2f789955212d414cd7
  | 8, 0, 2 => 0x8bde265548414cd15de2f7899552105334a578bde27499552105335e2f78995521053348978bde2655484d905335e2f7899552105390cd793a2f7899552105335e438bde265548414cd78bde265548414cd2c1e2f78995521053347170022f7fde2655484158008bde2655053345768bde265548414cd271e2f7899552105334b97
  | 9, 0, 0 => 0x8bde265548414cd6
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
  | 0, 0 => 0x1c700739cd8000e3fe318c9001fffffffffc007ff8e0f83800007e07fe01c007fffffffff001ffe0001ffc000007ffffff
  | 0, 1 => 0xfffffe0001fffff8007ffffffffe0000001ffc007fffffffff001ffe0000000000007fff800001f81f801fe00000071f07c7
  | 0, 2 => 0xf00000739cdbc38e3fe318c9f0e001f8c63243ffff8e0f8380fe000383e0e3ff81f81ff807ffe001fffffffff80001ff807
  | 0, 3 => 0xffe0000000000000007fff800000001fffe000007e07e007f8000001f801fe3c000071f07c7f00001c7c1f1c3c71c01ce736
  | 0, 4 => 0xffffe00000e3ff81f81ff807ffe07e07fe01ffffff80007ffffe07e000001ffffffffffffffffffe0000003ff8007ffffff
  | 0, 5 => 0xf1c700001cdbc38e3fe318c9f0e38ff8c6327c38e380000c9fffffff8c63e43ffff8e0f838fffffe0001ffc3ffff8e0f838
  | 0, 6 => 0x1f81f801fe0007e07e007f8001f800001fe3c000071f07c7f00001c7c1f1fc000000007c70f1c700739cd83c71c01ce736
  | 0, 7 => 0xffe0000000000007ffffff800fffffffffffffff8007fff800fffffe0001fffff8000000000001ffe0000000007ff8000000
  | 0, 8 => 0xf0e38ff8c6327c380380318010ffffe003e0e03f81f8e0f838ffe07e07fe01c3ffff8e0f8380fe07e003e003ffffffffffff
  | 0, 9 => 0xf0000007c1f1fc000071f07c7f0000007c001c3c01c01ce7360f1c700739cd83c01c01ce006f0e00ff8c6327ff80381ff807
  | 0, 10 => 0xffe07e07fe01fff80001ff800ffe070073801bff8000000000001ffe00000000001f8000000000001fffe0000000001ff800
  | 0, 11 => 0x1f8007fffe3ff81ffffffff00007ff801fe3ff81f8fff83fffffffffffffffffe07e007f8ffe3fffffe33ffffff81fffff
  | 0, 12 => 0xf1c700739cd83c71c000e0300ffffe38060e3c38e3fe318c90fe38e383e0e0038e38e0180800e0000000003fffff81fffff
  | 0, 13 => 0xfe000383e0003f80000000000f1ffe00380c0007ff8000000000001fffe000000000e0f800001f81f801fe0007e00e00038
  | 0, 14 => 0xffe0000000003c07fff1f07c7fffffff8fe3e43fffffffffff0fe001c7c1f1c3fffffffffff0ffffe383e0e03ffff8000000
  | 0, 15 => 0xf00001c0c1f1fc000070300c1fffffe3ffe0ffc07e00ff003ffffffe383ffffc00000e0ffc7fffffe383e0ffffffffffffff
  | 1, 0 => 0xf0e381f800323c3800000000000038e0000003c00007e318c1000001f8c6003c00e07e300c9000381f801fe0000e07e000c8
  | 1, 1 => 0xffe38fffffffc3c0e381ce736f0fffffffffffc3f1c01ce736f0e3fffffe33fc3ffffe31ffff0e38ff8c6327c38007e31800
  | 1, 2 => 0xfffffff8fe3e7fc71c703e0f1ffe3fffffe33c3c0fc7fce0ceffe3fff8fe327ffffffe31fff0f1c71f8c7cdbffffffe318f9
  | 1, 3 => 0xf00000739cd80000071f07c7001c700739cd80000001c070600000000000000000000000000000000700000000000000700
  | 1, 4 => 0x1c01f801fe03c70001ce736001c000001cc0000000000000001c00000000000000000000000e38e3f07c3bc000001c07c7
  | 1, 5 => 0x1c000701cd80070000007300000000701c1bc3f038031f31001f800001fe03c71c0000736
  | 1, 6 => 0x1c000739cd80070001ce7300000000739c180000001ce000f0e38e07383243c01c01ce0060f00000739cd80000001ce000
  | 1, 7 => 0x1c700739c180071c01ce000001c700701cd80071c0000730001c700701c1bc3f1c7e318c9001c700000000000000000000
  | 1, 8 => 0xf000007380003c70001c07360f1c000001cc03c00000000000f00000701c183c0e3fe318c90f00000739cd83c0000000000
  | 1, 9 => 0xf1c7e07ffcdc3c7ff81ce7ff0f1c700739cd83c71c01ce0000f1c700001cc03c71c00000000f1c000739cc03c00001ce706
  | 1, 10 => 0xffc7e073fcdbfffff81ce7ff0f1ffe0739cd83c7fc01ce7fe0ffffe0739cfbfff1c7ffffff0f1fffffffffc3c7ff81ce736
  | 1, 11 => 0xffc700739cd83ffff8e0f8380f1ffe0739cd83ffff8fcf838fffc7e07ffcdc3c71f81ce736fffc7e07fe01c3c71c01fff36
  | 1, 12 => 0xfe07fc03ff03c000070007c7000001f801fe00000070007c00000000000000000000000000000001c0000003ffff8fcff3e
  | 1, 13 => 0x71f07c0000001c7c1c183fffff1f0038000001c7c000000000000000000000000000000000071c07c6
  | 1, 14 => 0x1c001f000000001c070600000000000003f8000e0f838f0000007c001fc000000007c7001fffffffffc000000000000
  | 1, 15 => 0xf00001c001f03c000001c0706f01ffe383e0e3c000000007c7f0000000000000000071f0706000001c7c00000000071c07c6
  | 2, 0 => 0xf00001fffff1fc00007fffffff00001c7c1f1fc000071f0000f00001c001f03c000001c0706f000000000003c000071f0000
  | 2, 1 => 0xf00001c7fff1fffffff1f07fffffffe0001fffff8007fffffff00001fffff1fc00007ff07fff0e001ffc7f3fc07fffffffff
  | 2, 2 => 0xf1c700739cd80070070007f0f0e38fffc7f3fc380071f07c7f0e38ff8c6327c00007ff1fc7ffe07fc7fff1fff81f81ff807
  | 2, 3 => 0xf1c700739cd83c71c01ce736000001c7f8003c070071f07f7f00001c7c1f1fc000071f07c70f1c71c739fd83c71c01ce736
  | 2, 4 => 0xf1c700739cd83c71c01ce736001c700000003c000071fe7c7f00001c7c1f1fc000071f07c70000000739c183c71c71fe736
  | 2, 5 => 0xff1c71c7f9fdffc00071f07c7ff1c700739cdbfc0000000000f01c71c7c1f1fc000071f07c7
  | 2, 6 => 0xffff8007fe01c007e000000000000000000000000007e007c0001c01f801cc3ff81ffe00007000001f801fe0000007e00000
  | 2, 7 => 0x1c000001cc000000000000000007e07fe01c000007e007f80000000000000007e07e00000001f81c001f00007e00000730
  | 2, 8 => 0x1f81f800000007e00000730001f800000000000007e007c0001c01f801cc0000007e00000001c01c001fc00000070007c0
  | 2, 9 => 0x1ffff801fe3fffe07ffffffffe001ffffffc007fffffffff001ffff801fe0007e3fe31ff9001ffff801ffc007e07e007f8
  | 2, 10 => 0xf0ff8ff8c6324007e07e31ff80ffffff83ffe03ffff8e0f838001ffff801fe03fffffe0f838fffffff801ffffffff80007ff
  | 2, 11 => 0xf1c700739cd8000007fce000001f81ff01ff8007e07e007f8001f81f801fe3c3fe3fe31ff9f0e38ff8c6324007e3fe007f8
  | 2, 12 => 0xf1ff00739cd83c71c01ce736001ff00000000007e07fce7f8001f81f801fe0007e07e007f80f1c71ff39cd83c71c01ce736
  | 2, 13 => 0x1ffc00003c7fc7fce7fe0f1ff00739cd83c7e07e007f80f1c700739cd83c0000000000001ff1f801fe0007e07e007f8
  | 2, 14 => 0x1f800000000007e07ff07f8001f81f801fe0007e07e007f8f00001ffc1f1fc000071f07c7f00001c7c1f1c0000001c0706
  | 2, 15 => 0xf01f81f801fe3c000071f07c7f000000000000007e07e007f8001f81f801fe3c07e071f07c7f00001c7c1f1c007e001c0736
  | 3, 0 => 0xff1ff1fff9ffc007fc7e007f80f1ff00739cdbc00007ffe7c7f01f81ffc1fffc00007ff07c7
  | 3, 1 => 0x738000007ff80007ff0000000000000000007e00000000001c7c00000000001ce000ffe0000001ffc007fffffffff
  | 3, 2 => 0xffe001ffffffc007fffffffff000001fffe000000007e000000000000738000000000000000000001f8000000000071f0000
  | 3, 3 => 0xf0e38ff8c63243ffffffff8380ffffe383e0e03ffff8e0f838ffe07ffffe01fff81f81ff807ffe07e07fe01fff8007ffffff
  | 3, 4 => 0x1c700000000007007ffff30000001fffe000000007ffff06000001fffe000000007fff800f0e38ffffe327c38e3fe318c9
  | 3, 5 => 0xf1c700739cd83c0007fff8000f1c700739cd83c0000000000001c71fffe000000007fff8000f1c700739cd83c71c01ce736
  | 3, 6 => 0xf00001c7c1f1fc000071f07c70000000739c18000000000000000001fffff00000007fff800000001fffe0003c71c7ffff36
  | 3, 7 => 0xf00001c7c1f1fc00000000000000001ffffc18000007fff800000001fffe000000007fff800f00001ffc1f1fc000071fe7c7
  | 3, 8 => 0xf1c700739cdbc00007ffffc7f00001fffe003c000071f07c7f000000000003c00007fff800f00001ffc1f1fc000071fe7c7
  | 3, 9 => 0x1f81f801fe0000000000000001f81fffe000000007fff800001f81f801fe0007e07e007f8001f800000003fc71c7fffff7
  | 3, 10 => 0x1f81f801fe03c7fc7fffffe0f1c700739cd8007fc7e007f80f1ff00739cd8007e07fffff8001f81f801fe0000007fff800
  | 3, 11 => 0x1f800000000000000000000001c700000000000007ffffff0000000000003c07e07fffffff00001fffff1fc000071f07c7
  | 3, 12 => 0xfffffe07fe01fff81f81ff807fffffe0001ffffffff80007ff001fffffffffc007ff80000000000000000000000000000000
  | 3, 13 => 0x1ffe0000000007ff8000000001ffe0701c18007ff8000000f0fffff8c6327c38e3fe318c90ffffe383e0e03ffff8e0f838
  | 3, 14 => 0xf1c700739cd83c71c01ce7360f00000000000007ff81ce706001ffe0738000007ff8000000001ffe0701cd8007ff8000730
  | 3, 15 => 0xf1ffe0739cd83c7ff81ce0000f1ffe0001cc03c7ff80000000f1c700739cd83c00001ce0000f1ff00739cd83c7e00000730
  | 4, 0 => 0xf01ffe0000003c000071f07c7f00001c7c1f1fc00000000000001fffc7c0000007ff8000000001fffc001f00007ff8000000
  | 4, 1 => 0x1f81f801fe00071c00007300000000000000000000000000001ffff800000007ff8000000ff1fffc7f9fdfc07fff1f07c7
  | 4, 2 => 0x1ffff800000007ff8000730001ffe0000000007ff8000000001f81f801fe0000007e00000001f81f801fe0007fc7e007f8
  | 4, 3 => 0x1fffe000000000000000f01fffffc1fffc000071f07c70f1fffff39ff83c7ff81ce7360f1c700739cd8007fffe007f8
  | 4, 4 => 0xf00001fffff1fc000071f07c70f1fffffffcd83c7ff81ce7360f1c700739cd8007ffffff800001ffe0000000000007fff800
  | 4, 5 => 0xffe0000000000007ffffffff8001ffff801fe0007ff8000000000001fffe000007e07e007f80000000000003c07fffffffc7
  | 4, 6 => 0xffe0000701c1bff8000000000ffe38ff8c6327fffff8e0f838ffe000383e003ff81f81ff807fffffe0001fffff8007ffffff
  | 4, 7 => 0xffe001c001f03ff8000000000fffc700739cdbfff1c0000000ffe0000738003ff8000000000fffc000001cc3ff8000000000
  | 4, 8 => 0xffff800000003ff8007e00000ffe0000000003fff1c71fe7f7ffe001c7c1f1fff8000000000ffe001c7c0003ff8000000000
  | 4, 9 => 0xfffc71ffffcdbff8007fff800ffe001f800003ff80001ce000ffe0000000003fffe07ff07fffffff1ff39ffbfffe07e007f8
  | 4, 10 => 0xfffffff801fe3ffffff1f07c7fffffe0739cdbfffff8e0f838fffffe0000003fffe07fffff8ffe001fffff1fff8000000000
  | 4, 11 => 0x3fffffffff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc304b18c4800061a410841000924591a440002490606810000036025200c001249242353000492000090c000001242110
  | 0, 1 => 0x3324920001bbccc80012425bc33200000012b00036db6d6b53000db6925290c0024936d6910000d80d908d4000124b0d0343
  | 0, 2 => 0x1700004d294d181861ec318c9606001208422019a490e0f838066000282c0e15500d81bd8075540004dac451550000129004
  | 0, 3 => 0x77600124a52b1112497fff9104440016dac44088b607e427f822200169096e1c4124f1f07c771000145816105c30c13ce736
  | 0, 4 => 0xab24800000a377016812900799807e025201e66136800024799805a000001dddb6dfffffff776db7b6f7bbddd8005b6b5bc
  | 0, 5 => 0x1b1450000189b838a2c8210c9a0a38e9042326828a280000c96af24920842a03bc920a0b0383bb24800012b02aedb0606838
  | 0, 6 => 0x2236816909fe088fe036427f82236800001ba3c4124d1607c7b10492c341f1ec412480006c71f14504d29cd86c71c12c6736
  | 0, 7 => 0xfff24924a52b3335b6db6b353bbbffedb5bffeeeedb36d6dbcbbb6da0001bbeeec9200004ac889ffe925290e225b68000243
  | 0, 8 => 0xc0c18e90c61070300380318010ef26c00360a03b81b0a0f8385dc06c04b60103325b060f8100cc06c0036003ffdb6db6b7ff
  | 0, 9 => 0xf1049206c1b1f44124b1f0347d1001206c001c7c01c13ce5361d0c704f38c587401c018c006e0e00f20c6227570038139805
  | 0, 10 => 0xddc07e06f601f7701b01bd804ddc07806b401b770120129004888dfe925290e2201f8094803444924dffe4411100901bd800
  | 0, 11 => 0x6676a406f7ba3ff81fdbffdbfaaa07f6b5b6ef7f81f8bbf83fddcdfedffed5f77372376b354ddc1fe96f611f7713f81bda47
  | 0, 12 => 0x1f18604d394d038618020e0300af34c30060a1838c34c2188806e30c382e0e0038c30c0180800e2082004023ffdbf81bdeef
  | 0, 13 => 0xefb6c383e0e03bc9208090280e9b6c183a0c0226db04048004449257dbe440112490e0f810223b0179096e008ec00e02038
  | 0, 14 => 0x7ff24924a52b1e66db5564d846efb6d38be2e03bfffbedfb7b0ef6dae364dac3bedb1e4f9380efb6c383e0e03bedb0c0d828
  | 0, 15 => 0xf1049380c1b1f80020e0300c1dffb7e3efe0ff4cec48fb203fbffffe383fbfed536d8e0fed79ffb7e383e0fdffedb5f6fdbc
  | 1, 0 => 0xe0e389b08432383882482108880838e904210781061ec318c1404105b0c6003808e0ec300c9222381f9097e0808e06c000c8
  | 1, 1 => 0xf7e38ffdef7f65e0e3b75ad75e0efbffbdef6f83b8e5ae739ae0e3bfb2d632f839e7ec31acbe0e38fb0c6327838c36c31888
  | 1, 2 => 0xeefbefb8fe3e7b8638e23e0f1fde3ffb6f633cf48fc6d8c0ceece3efb0f6327efdf7ec31eef5b5555b0c789babcf3ec318e9
  | 1, 3 => 0x1704104f29cd844124b1d0747110c304f19c584410411c070611000004010100010400802020000004700400001001040700
  | 1, 4 => 0x223c016909ee05c700134a734021c004909cc0084000000420001c00000080000200124211011e71c7707c3ac412491c07c7
  | 1, 5 => 0x400000420000002080084000131c104f09cd84c7001342734110c104f09c5b0b7039273f31223e804909fe06c7141242736
  | 1, 6 => 0x171c304f39cd81870813ce730150c304f39c585420813ce514a4aaaa4f387647421c13ce1161708204f394d01020813ce110
  | 1, 7 => 0x1d1c704f39c583071c13ce3121b1c704f19cd82871c12c6732191c704711c19a1f1c48a528a081c700210808204100000000
  | 1, 8 => 0x1f18604f394d07c71413ca7361f1c404d29cd07c610134a5341f14504721c987c471a518c651f10404d294d07c4100108424
  | 1, 9 => 0x1f1c764f7bcdc7c73c93ce7771f1c704f39cd87c71c13ce7361f1c704f39cd87c71c018c6261f1c604f39cd07c71c13ce736
  | 1, 10 => 0x1fdc7c4f3fcdafefbe93ce7ff9f9efa4f39ddcfcfbc13ce7fe1fbe784f39cf9fdf1c5bef7be1f1df6df7bddc7c77db7def77
  | 1, 11 => 0x1ffe786f3dcf87fedb0f0fc3c1f9f7c5f3bcd83bedb1fcf938dfdc7e4fffcde7e71f93def37dddc7e06f681d7d71d13fff36
  | 1, 12 => 0x2cc4edc137f02c4124f0407c7222481e909fe08012070407c02000010001200001202000240000001c1004007ffdf1fcff3e
  | 1, 13 => 0x80000000000018012071f07c0510411c7c1c192ac9271f0128400001c7c04010000041200000000008240000c412471c07c6
  | 1, 14 => 0xa00493c341f0e44124b1d0747910492864191e19924aa9b27bd1049286c091ec4124a0906c7800db6db5ad4e00124a090243
  | 1, 15 => 0xf10481c581f13c410451e0786f109251c9b253c4124c1206c7f10001048121344124f1f0747c00493c7c0d0ec4124f1d07c7
  | 2, 0 => 0xf10db7dfdbf5fc4124f3f27d7f10493c7c1f1fc4124f1f07c7f10493c7c1f1fc4124f1f07c7f1049386c1b1fc400071f0584
  | 2, 1 => 0xf544b7c7f7f1feedb6f1f07efbbb6da8241bbfdd924fbfb7fff54493efedf5fcc924fbf27fff16493e7c5f3fc436df7f6fd7
  | 2, 2 => 0x1f1cf0cf39dd88872072427f0f1e79ff7c7f3fc79a6f9f17cfe0e79fb2c6b2fc5165fdf1fc7fdc4ffc7f7f1f7713fa1bda47
  | 2, 3 => 0x5f1c714fb9cd87c71c33de736440821cff8443cc724f3f27f7f31493c7c1f9fc4324f3f27d73f1cf1cf39fd8fc71c53ce7b6
  | 2, 4 => 0x9f1cf2cf79dde7c71c13ce736881cf2825090fd432cf3fe7d7f50493c7e1f1fc432cf1f47c7950cb2cf79d5d7c71c73fe736
  | 2, 5 => 0x12000000002402400000ff1cf3cff9fdffc534f1f87e7ff1c714fb9edbfc41041284a4f91cf3c7d1f1fe4534f1f07c7
  | 2, 6 => 0x555f8094a4910007e024002400012000000000803607e427d0021d01f909cc266256fe42117222901f9096e0002407e42110
  | 2, 7 => 0x223e016909ee088e805a425b822323722532ac88c805a425b822320120012a0007e07e42350201f81d101f00087e03642770
  | 2, 8 => 0x223f81f909fe088fe07e427f8223f81b001ba088fe07e427f8223f01f909ee088ec07e425b8223e81e909fe088da078407e8
  | 2, 9 => 0xaabfdbf909fedddfe07f6b7fc7772016dad6f088fedfed6ffb223fb7fb5bfec88fe1fe52ff9223f93f909fec88fe07e427f8
  | 2, 10 => 0xe0ff8fb0c6b2589fe17e73ff82effedf93ffe0bbedb4e0fcb82abfedf91bfe03bedb7e4f938bbbfdbf909ffeeedb6c8006ef
  | 2, 11 => 0x1f1d70df39cd8102487fce110333f91ff09ff8ccfe07f427fc223f91fb09feb8bfe3fe73ff9e2f38fb0c73a68afe3fe52ff9
  | 2, 12 => 0x1f1ff0df39dd87c79c13ce736081ff0921090898fe87fce7f8263f81fd29fe088fe87ec67f81f1d71ff39cd87c71c5bce736
  | 2, 13 => 0x400901ffc8440fcffc7fce7fe3f3ff1ff39ff8fcff07f4a7fc3f3e716f39ef8fcc9049084ac2a3ff1fb19fe8a8ff07e427f8
  | 2, 14 => 0x801f92924090d88fe07ff27f8623f81fd89fe088fe07ed27f8f10d93ffc9f5fc4124f9f07c7f10d93d7c1f1e44364b7d2757
  | 2, 15 => 0xf33f81fd89ff3ccda4f9f07eff3320124812b288fe4fed27fba23f81f909fe3c47e4f5f07c7f11693c7c1f1e4c7e4b7d2777
  | 3, 0 => 0x9249252000000000000000ff3ff3fff9ffea8ffcfed67fb9f1ff2df79ddfd436cfffe7d7f33f93ffc9fffccfe4fff27ff
  | 3, 1 => 0x4448216fbc44111124c92924344400124a4000002497ed6910400925d7d24001024937de91033292492532b00036db6d6b53
  | 3, 2 => 0x7760016dad6f11136dffffb53444925fffe441112497fff910444925fffe441112496dbd800444901fdac4411100079f9100
  | 3, 3 => 0xe0ebafb2d63253bedb7fff9384efb6d3cbe0e03bedb2e9f838ddc97ffffe45f7701fc9bd807ddc97e96f601ddda497fffdbc
  | 3, 4 => 0x81d749252809197497ffff30465925ffff4c15534d7ffff16554925ffff4511134d7fffb12e4ebaffffe767938e3ed398c9
  | 3, 5 => 0x5f5d75ffffcd97d6597fffd345f5c716fbdcd97d41049294244c5d75fffec49316597fff9101f1d74df7bcd87c71c13ce736
  | 3, 6 => 0xf10db7d7d3f1fc4124f1f07c7950db6df7bd5e0036da494a43644da5fffff41912497fffd90444da5fffed417d75d7ffff36
  | 3, 7 => 0xf54493e7e5f1fd50004929484d54db7ffffd5f5536dfffff57c44db7fffed4f112497fff910f10db7ffdbf5fd436df7fefd7
  | 3, 8 => 0x9f1df6df7bddfd536dfffffd7f54db7fffff5fd536dfdfdfc7f54db7b6f7b1fd52497fffd94f54d93ffedf5fd532cfbff7d7
  | 3, 9 => 0x667f81fdadfe199c8049294a8445fa5fffed41116c97fff910223fa5fb5bfe088fe07e427f8001fa49252903fd77dffffff7
  | 3, 10 => 0xa23fb7fb5bfedfdffd7fffffe7f7e716fbdef8a8ffd7ed6ffa1f1ff4df7bdd999fe97fffff8667fa5fffffe199ec97fffdb8
  | 3, 11 => 0x889fc89000902225b6a090243889e78021080a2249212421108892480000003ddfedffffffff77fb7fffffffddda4f9f97ef
  | 3, 12 => 0xdddffe96f691f7749f81bd807bbbffe9253bbeeedb680006ef889ffedb5ad4e227ffa494a43889ffe925290e226db2494800
  | 3, 13 => 0x8a9ffe925398e227ffb6d6b53999ffed753d1e667ffa594e47e8ffffb2d6b2fa3cf3ec318c98efffeba7e9ee3bedb0e0f838
  | 3, 14 => 0x9f9efacf79dde7e79e13ce7369f92480421092767ffb7def578c9ffedf7ad4e327ffa59ca439b9ffedf5bdde2a7ffb6d6f73
  | 3, 15 => 0x9f9ffedf7bdde7e7ffb7def779f9ffedf7bdde7e7ffa59ce679f9f7cdf7bcda7e6db37ded349f9ff8df39dda7e7f2374a774
  | 4, 0 => 0xf99fff96d3b1fe67fff5f4fc7f996dbc7c1f1fe64924120484c89fffd7d2d0f227ffe5b4a43a89fffd353f0ea27ffe494ec3
  | 4, 1 => 0xaabfc9f909fe2aaf9e5ac67baaaba696b196e2aac9248004a8889ffffb5ad4e227ffec94a43ff9fffdffbfdfe67fff5f4fc7
  | 4, 2 => 0xaabffffb5bfeeaaffffed6ffbaabffffb5bfeeaafffec94eebaabfedfb5bfe2aaedb7ed6db8aabfdbfb49feeaaffe7ec67fa
  | 4, 3 => 0xccdb6dfffe443334924929000fbbfffffdbfffeedb6f9f07efbfbfffff7bffefefffffdefffbfbe796f39efaaaffffed6ffb
  | 4, 4 => 0xfddffffffff5ff75b6f9f97c7dfdfffffffddf7f7fffffff77dfde796fbdcdb337ffffffb53ccdfffb6f690f337ffffffb53
  | 4, 5 => 0xfff24924a52b3bbfffffffffbeefffffffffefbbfffedbdeebeefb6dffff6e3bbff27f6b7f8eef24924a52a3f77fffffffd7
  | 4, 6 => 0xfff65967a5ebbffd9649a96aefff3cfb4e73b7ffedb4f2fcbcfffb6d3cbf2f3ffc9fc9bdcaffff6db24a5bbfffc925b6b5bc
  | 4, 7 => 0xfff6c9e5a5fb3ffdb269296ecfffe796fbdefbfff9e49ad6aefffa696fbd6f3ffe9a49ad4acfffe496dadef3ffe925b6b5bc
  | 4, 8 => 0xffffc9b4a5bb3ffed27f6b5bcfffb49b4a52b3fffbefbff7fffff6dbe7e5fbfffdb6e9b96effff249e7e56b3ffc9269b94ac
  | 4, 9 => 0xffff7dffffefbffedb7fffdbcfffb6dffff6f3ffedb7fffdbcfffb6db6f72b3ffff6fffb7fffffff9ffbdffbffff27f6b7fc
  | 4, 10 => 0xfffffffffffffffffffdfdfefffffffffffffffffffefbfeffffffffb6f7bbfffffb7fffffcffffffffffffffffffedbdeef
  | 4, 11 => 0x3ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 601 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 601 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 1 600 = true)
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
private theorem wjoin_576_601 : ∀ i, 576 ≤ i → i < 601 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_601 : ∀ i, 384 ≤ i → i < 601 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_601
private theorem wjoin_0_601 : ∀ i, 0 ≤ i → i < 601 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_601
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 601 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_601 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 601 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 5 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := z4_b0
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
private theorem z5_c4 : span (Z 5) 13 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 141 → Z 5 i = true := span_ok z5_c4
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 141 → Z 5 i = true := range_split z5_m1_0 z5_b4
private theorem z5 : ∀ i, 0 ≤ i → i < 141 → Z 5 i = true := z5_m2_0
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
private theorem z6_c40 : span (Z 6) 4 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1284 → Z 6 i = true := span_ok z6_c40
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1284 → Z 6 i = true := range_split z6_m2_4 z6_b40
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1284 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1284 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 8 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 904 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 904 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 904 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 904 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 904 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744043641413632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043641413632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744043641413632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114094__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (13 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (13 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114094__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744043641413632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744043641413632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114094__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114094__k11

theorem PEqualNP.Outside.V_meta_114094__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279217299541542703110029312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114094__k11.Seven.upper, PEqualNP.Outside.V_meta_114094__k11.Seven.lower⟩
