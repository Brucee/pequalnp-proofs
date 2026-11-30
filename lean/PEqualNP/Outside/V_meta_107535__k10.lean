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

namespace PEqualNP.Outside.V_meta_107535__k10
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
  let x := ((w ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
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
def goal_63 : Nat := 0xfffcfffcfffca880fffcfffcfffca880fffcfffcfffca880fffcfffcfffca880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (2, 34), (3, 7), (3, 11), (3, 19), (3, 35), (4, 20), (4, 36), (5, 7), (5, 13), (5, 21), (5, 37), (6, 7), (6, 22), (6, 38), (8, 24), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 25), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 8, 8, 9, 9, 9, 9, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 16, 17, 17, 17, 32, 32, 32, 33, 33, 33, 48, 48, 48, 49, 49, 49]
def r2sG : List Nat := [18, 34, 7, 11, 19, 35, 20, 36, 7, 13, 21, 37, 7, 22, 38, 24, 40, 11, 13, 25, 41, 11, 26, 42, 13, 28, 44, 15, 30, 46, 18, 20, 24, 19, 21, 25, 34, 36, 40, 35, 37, 41, 50, 52, 56, 51, 53, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 9
  | 3 => 85
  | 4 => 689
  | 5 => 1381
  | 6 => 716
  | 7 => 48
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xafc01d7394d405c98239422d6d3a113852f8c48c3d43d9e11ee0655a1d931e5007074ebf
  | 3, 0 => 0xb1588863b0249d8fae1dce83adb4a766ab115fb7a64c4e1ca10f0266a0209ce49fd326b29a48eb349a039a4392a49ab3904747fc8bc20e5d8766462986984b24821c399d810de4e88040a1f57fa3bf5e7f8f106d7dd15a1479c04db177bfca41756df79571ae1219703f3d5167810bde6396ae4f622c58b661af82ae5f7386075aee721158390e2d57a217e05023b2eb41fba9b5410a05be3e697afa3b5a229a39213fda344b30442c0a4f7e2b04d06e2a22f3e223258874227cce122274471f1f2598d41f0ff16c18c944f918ad262318430b9215421f3c1387dffe124c86330c034974061b7a56060543fb05e5138805658698054423b503d2d8f600d4c823
  | 3, 1 => 0xf999c52bf70923dcf2aa0fb2ef4035b3eed70e96ed7e05ebebf3f37de8afc073e8390eb3e3e29591e3796e74e2b51db5d5f91013d415f8d3ccb38d22cc4a6605c5210abfc30c909bb602290fb5228fd9b3861f98
  | 4, 0 => 0x16d8af0616880ef3161db38e15d363ac159ed74814f135e31373adc11361a10f131dc953123d72881229af0f12114fc312093b501189f1ac117eb89a10cba47810a2d7e610885233106acc910fa0d1da0f9169bf0f77447d0f1b2c800e5c752f0e4b94d50e26cf2c0dee91e80d530ccc0d3f12230c6e10740c2bf5190af34a020a47c7fa0a27d7be09dfab01098b46e80957600f087a9a94081ff2530712977a062591a40620a13d06064d8205d0b83105c68b9a05be303f05471b28050bdefb043aff4c041a3b040415dedc040bf0df0391cce302835766025c6ce501d47b8701b90f2401879e0f017bd15c0179b040011fd3fc010359a600914c33008fb1c4
  | 4, 1 => 0x2fdca0522eb89daa2e98b2332e168e662dcec84b2db717622db0eb1f2da258e42d26e3082cf233ce2cf213f72ccddfb72cc3070c2c88ecda2bf4179c2b4aee092ad5c9ce2a3a04aa298908a12935e21928e6622b28dd869928adc1092801ed622710593326dfc09626a6e39525b620fd257edb3a25062b3124d19137247890ea24775dcb24670f5f243f85e623f2ca8823cc13d6239e2817235afd8822c8c49b21f02fbb21f0194221d73f4821975bc220e763cc20e00192208f558c204ed605204ecdc3202d23c21fbd681d1f2570631ef7b1bb1ec88af01d67813f1d47d0201bf738891b4943731adc7de319c7952519846f4e188ed4d51742b04616d98929
  | 4, 2 => 0x4579386a452c6ee344dff38e44213c3d441e1a2e43a1439e439be9d043993eb142b3f4a4424d409e424bcb94422daba541b218f44149fc7f410a05be40e18f5a40b81110402d1a6140243ff1400c8f083f691c253f66a9083f51cd203e3f61a23d8d705a3d5e498f3ca38ab53c892a8c3c87f4f43b24f1623b113a3c3ac2fcad3a0212f739bb266e398d09033914b784390cee9d387e2cdb387144323870070e3862f16d3859ba26382b7fd937d452e0379d0c8a36f7809736c961f0369bed37365478d2359bf7e9356b7e2434be475f342035a2340b612b340b41f733fc6cd4337d2b7532f97004326c67d43263410a3213f14230e72ede308839bf2fdedd1d
  | 4, 3 => 0x5980e3ff5895988f57f018375773d3b9575c22d056ef78c556b28aa0564cdc9855fd3b7955ef1e8a55b4cff954bc78c954a54267548d51fe548493e6545ac8da541c69965407df3b540193f253b25ee953723cbe52d1a4025212ea14516dcab6516c6cd1503d93b05025ed894f7edc5f4f7ced7d4f5199284f16f5b84ed243a34eae4f684e9df1124e2014c94dbac2354da40fbe4d6c96e54d487c3e4d2e70d24d20391c4cb9cbab4c3c7f004c15b1324b6a2f2a4b67769a4b52ba674b30062d4a767b6f4a558f1049d0b23c49af7e15499d01c448aadb624877958848319c254828b6a04775463c4770f2ed474431e0468768b54651384145bfdbb7457f8bf8
  | 4, 4 => 0x6fbb19636eedd7bf6ea52e986e341bd16e1e81346dbf4f416dacb4576d2f602f6c0e85766b5ca89d6b4f8a4a6b3243016ab9434e6a69b5966a501c3169e84f3e695c8362695a90d56941f28368eb4daf68b5d295680fb5656800dd2767f5515a67d0695167522972674e1a7867409a016712dd2566ea6ba966c3a6d566abf5ec662892616570cc73656658d0655fb37b64f68c5e645d7941640bd5b3631bee9662e35bf862df2ea262b9c2f2627239ad623d2efd61e2063c616d00a360e2ff3d601a18eb5feaf2205f6d40bc5f41ca225ef221635e56b7345dddfe095d7722225d4bd1e45d13cf895d02a99b5b5448e05b37fd985ad9a7af5acaf23f5a6a6e37
  | 4, 5 => 0x8c5ca15a8bcc6c4d8bc51ece8b9928e28b939df18b77f6408af08d3d88ff743587bb679c878209b1869a8cae86693cb1863ec4df861cc5e1850e7dcb84f524db849bbde6847038f98386033e8246308480e5350c8041e659801a561e7e47f0c67cdcebb57ca4cca57c958dfc7b95da347b5634457b4854a37ab29eb47a08fa40799ba9fc797c215679125e5578b615c2783d72aa77d8dc9977d79b6177bed80c776813d2772e8fb376c66b177664aea0756df7957565eff674b5a259749f92a5748426427476c9e9746b8d6674451508742858a2736fc167733990f37334d2d5730b7e5f7209960e71f7075870f2133d70ab5210701f71967018f8c170101ca8
  | 4, 6 => 0xa2f4273da253d66fa21bc1dda2193e7da2175053a1763214a1574f13a1488c93a12519b3a0f3600aa051c130a03496209fd49ff59fc00cff9f3a36ae9ec905c79ebb5ac79e55221f9cad34a49c8871d69c6bb3109c53187a9c240b639b174c169afbc1209ab07dd39a469b099a2f46d9990be9bc99094559987c75c49831689b9816535497f2d10097e679719776f5ce976f892996c74e6f96938721968ee1a09647c7669530256a93e6c72b93c254c09319e4e19292010a926b6d1b91ebff3291c674c8914f407490fa1de8905765f98fc3c2688f85a3b98f800f588f5a9b4b8f12cbc58eb378fb8e40a4b18de166688dd101958d1060158cecef648caadd82
  | 4, 7 => 0xbe3333b4bd3cd7d6bd29bf76bcd48ca5bca9fa71bc7642b2bbde416cbb0ea369babe112cbaaa5698ba54b776b94aca4cb8515f1ab83c5606b83a606fb7ba9ae9b6e57947b602290fb5b88bcbb59718c0b57886efb564fe04b4f15fbdb2b98849b270b930b2506af9b1eb3c5fb1e743dcb1e1ff2eb1904745b08e3b31b06babbdb02940f8afbc5311af60710aaf277708aee8bc81ae7868d7ae51c75fadd875d3ad617417ad19ce8bacc0d828ac6d7a87ac4507f8ab94eecaab8c0d74ab6221a3ab4943f9aaf6f11aa9864bdca8cd5e01a8cd2030a87e32e6a6ff59f0a6fc6dcea6f2cad7a689a3baa50774d7a4a215dda4007e7aa31d51a2a305f798a305309c
  | 4, 8 => 0xd5ac7e6ad5a5dcb6d57b37e6d55cbb79d51d1a46d4daee9fd4c94f8dd49f15b5d44c9b74d4069f19d3db2389d3bd82c7d371fc6cd2583b1bd21ed0bcd21d4fb2d1882cb6d14ecf82d13677bbd077bdcdd044212acf663184cf0f2beacf08e1b4ce2b85a1cd9249a4cce1f9a0ccb38d22cc4a6605cc448bb4cc0f6384ca6d689dca1ac392c92baf9cc9157941c8f548cec875bbdec85458fbc6d27dd1c5ccd589c5bbe521c595188fc5782f85c53c86b7c4a86a6ec395c8a3c35d2b7dc33aa667c2f1b544c2ed5bf0c2ec782cc296aa5cc286f917c2777148c1c6d95ec1690830c10cc467c0b21457bffd1ab9bfaa8aacbfa848e2bf324a11bee89cddbe942d44
  | 4, 9 => 0xed96367aecf741a5ece156ddec684459ebaf0ccdead54029eaa6195eea797fc1ea5af026e962965fe92da2c8e92797f5e90b533fe8390eb3e82a65e4e821c120e7f07d5fe7cbbdcbe7a6c63ce635bdbae54a8abfe531c66de5112282e4fc0e44e42ff5e8e409a6d3e3c8e509e2d7571fe1b92299e1a3ce80e108c6a8e07ec91ce0068ce4df741dccdf47d2f6df2c6ed5df0fbbeade789ff7ddc46bbbdd22539cdcc8f253dcc420fedca2ee36dc4d0ec6dc0587dfdbbd5b69db6a4b44db5340d8db29aca5da7c1cc9da5f93afd9b62c17d9699efcd930e72bd8a0aa43d8693705d862081ed79f871ed6d214a5d6d01f0ed6600346d65efa07d64aa0a6d5e5f376
  | 4, 10 => 0xffbe8df4ff559ae4fdf6f3d5fdc22d74fd6cf789fd2fc8bbfd0c255efbe9fdbcfbd4651ffb831a6efa7f21f6fa438694f992aa22f95ebd36f95cc79ff8b45d43f8abaa90f803bef4f8004153f7f25054f7a451baf73dd266f70918a9f6f7c6bdf6d5a28df6c2bc38f6b5cf65f69aee1ff676db65f5d22b61f564634ef3f7fac2f3b2d8e5f35ce59ef308eb1cf304665ef2e8f9fbf29953b3f267fb4ef1b3868af1377f62efc73ca5ef9c0cc7ef60a51aef2e673cee74c28cee6fc9abee011d14edff277d
  | 5, 0 => 0xc3031440c2bf5190c0402c60b4e414b0b41377b0b38ebe60ae3490d0ae15d080a870b2a0a857b820a4704b40a34983a09447f5108d010fd08b6079f088fc13e08896db007f028d407e37fc9079e4d4e0760470107526a450731718306fc084b06f103db06ac1f1606aa428206a973f70616e214060fee32055c00da053de0eb04e9c3db04c93f9d04c24e3a045dd3cc045a31c5043de320042f0b090420766a041a3b0404191b4d04031eb703ff85a003c84656033d4fa703347537031cc44e0276de4e02620266025a48b2023725c902118bdf01f6967501ddba8601bc0bc801bb348101977408018ed1b20172a7800131e6df010521f8009da5a0006e7ed5
  | 5, 1 => 0x17b577ad17a7d5b0178dd166177c84401768039c172c9edc172aa80116c8eae416c82cb91692fa0816880ef31682720415f978b815e5f69e15dd518d15d0311915c7d8c515a451af159ed748154d5ad415231f5a147ca2171466a88a144353ac143b6703141710ed13538b80134dc8f6133622cf131aabf7128f11a5128d22c312318cec11f642001190017e117eb89a11304a0f10db8f9d10b882e910b445041080a379107ccc2b1058b184103ea61810306e620fbbc7fc0f8cab2b0f4cb4460f25e6780eecabe10ee4c90c0ede149e0e9061de0e7a64700e62efad0e403b730e3524800e0ac4ba0d5989820d3f12230d3b5aa80ce0e7820c9b2fbc0c65614b
  | 5, 2 => 0x227d76022272e44c2251ff68220256a921f09a2a21ab74cc219a39b8216137c920ee334f20875768205c072a20535959202490512012dee1200f8ac52008661f2001fb171f6d41f31f2570631f01a0ae1e82ffdb1e647e261e6268451e2da6641e2b10ba1e077e8c1df746e11de9dcf51ddb27851dafa55a1d8e943d1d6f3fd21d3ef6a11d3d16731cc66daf1c95f3101c5e45b51c5cd7b21bddf2a61bc53cee1ba9fc091b69c04a1b4f7ed91af0bfdb1ad2b7661aaa504f1a436c201a3bbaf119ffae0b19c2bfe6199a174d19807552197777e0195d11de195ba19d195542db191cdc0d18ff53d018f9671f18eb143718a64f011834925a17ebbdb817ccae0f
  | 5, 3 => 0x2dd5d5a12dbd90d52db0eb1f2d7c113b2cf2aa932cf233ce2c96afce2c75d24b2c6ac61b2c5227c92bc607db2ba24e932b3cdfc92b1b9d922b0586a02ae539022ae09e972ac3db7f2ab81c322a7081c32a625eb82a5e4fbe29faa0ef29d6f61a29cad4fa298908a12988b0dc29771ba72938c7a728e6622b28dd869928bf09ed286fe8c12806c1a427e78b5827cd8929276dae8727581577271c0af92710593326f93fe626ad1efb267cf192264d06ca262c23dc25f96e6825e828e425d39f6425a98344259485e12589fa1725833dd225826ef3254d644324f23b82247d35e92448b459242390d3241148c5233aa57f232a4e3122d652cb22b8718f22aed9ec
  | 5, 4 => 0x3a3fc0653a3ec4f939dde25b3974e3e638cf294c3882791f38476a23383c03dd3812bc1737afc7eb378f25be375398c0371e309036f23068367ff6ad3649c63936371ec7361bb3a5360b8bb535bfd5a635073c9e34d8818634c529fb347bb53d345cd4d4343038db3419ca3533bb8756339ae0f833929b34337d2b7533452b7a33292e07331e418032cb4ea931fe0d0531d958be31c80aec318a2578317b0fe53172748f316ac36031445117312eb67a30cf848730cbe07c30b09f083058c06530361716300df89230051d002fdfaaf52fcc2af42faed6922f1662182f085c782f0819542ee77a162ebe62422e61a2d32e4278472e37ef9a2df5eb342df17858
  | 5, 5 => 0x46456a87458efe85455665ca454a8f0c453b827d44ba53b144b506c14485dff6447aaa5c44486f6a43bdff82439be9d0437b52ba433b7a2342ed265242b491f542b2d37042b138e2422daba5420634a641a4dc474186e9e1417e354b4158260c412307ce411328b240ff699f40bdd4ff40a62416402d1a61402178093fb501eb3f349da03f1e7a8f3ef916363ea32aee3e92d2183e66698b3e5889e93e338fbb3daf24e83d8d705a3d869cce3d5e498f3d36f8e03d192f863d1731533cd985f53cd014b13cc863823cb254ca3ca74af63c8c569c3b4da7f03b4051343b1828e53ae911df3ae7d0a73ad0183e3ab7da3c3aa4c1dc3a7849183a6bd6043a58cea6
  | 5, 6 => 0x513085ba50f19bae50d6f14a50d2440450c1ed0450a4256850800a0a506a53b75008c12c4ffd24aa4fe7b55a4fd23c924fbb12c84fb1818e4f7ced7d4f6cd6a04f4154d44ee154a84ed554144ebe2e2d4eac61344ea95e284ea3d3374e7036a84e5285e04e512ee64e11a42f4dfe27d04d7d38b54d6e67934d639f5d4d5420e14d2e70d24c0d19dc4c03c4384bec82464bd436384baabdac4b90b6124b8d87394b6a24814b13696c4b0864fc4ac380374a923ef749ec621149d7c696498a65ea497971f74955420c490ed8ba48ad95a04874d17548515098481eb31148055a2147e8a62f47abf32c4754b0c84733eea84710784846d2d65c469df156466710ac
  | 5, 7 => 0x5d02a99b5cd5b7dd5cc2d55c5cbe06f45c9cab435c1c1f025b8cab0a5b419de15b1656045b0f21b05b0306465af6aeb75ab43fc45a8653485a800ccd5a7fbe6f5a3c14835a257c725a1bce4f5a0e99e359d783b5599f16e65957fcac594d98db5948ee2a593a807b592e0344591381dd589b8d4e583a922b581edb6c57af135457a8b4d3577d8df857085dce56f6fc7156ef78c556d28a0656a483e45694a492564bdec5557ba26154fc347854d6aa0e54d02ab75485cacc5456073953e15d3953ae77b953adf65e539b2a7153995e7853679b3f532780d052d83cd95295d8ff5290449e5229f01e5212ea1451c8501851c3ae4151aa1af151a30aa95150d9f7
  | 5, 8 => 0x67ca0f0c679c1a4167804c4c675fccca675df18c6710b3c06696ce8a668961ee662d86e865e9b4f465a636e765342028652973c364e4460b64e4416864ac41246492a7cc6486675a6483295064737321646784596458c1d9642a4002640bd5b36403955063b4eea0639bd419639acebb63767e4c6361f6766344cb6662d042456269df11624a6bf46216db6261dda9f061d93b0d61d4dedf61ce541361cb900d619b7ecf6148920f61232c9861173217610d190d6075a6d6602dfa6c5fc5cf295fbd69ea5f98a71c5f7441c25f634dc05f5e014b5f3efd5b5eb7ca835e531c125e413ee85e170f2c5dc0b3195db4392e5d519fc95d3f7c1f5d2cf75e5d2a777a
  | 5, 9 => 0x74851f5874182bc57416719d740cf7b873f1ddcb737be1037376948673460a24734368da7270a6507262b4837237ac4e72324e4d7213fbba7207a96e71f8f1c771bd3f6f71406e9870e8ab1970bfaebd709b12a37094df4c7082273c7071a95d706b9f57702a03d17012e4167009e1466fe0c9726fcb9e526f7dafcd6f7c45676f5485ae6f3c2de76f278f0e6ec46c106ea524106e9c42ba6e7d73f96e769ed16e67fb316e4592766e0726606dd5bbff6d1f4a2a6ce6ed856c6a7bee6bdd55766b92ea856b8e682c6b336c1a6ae617c06aac56526a057d82696a55b7695a90d568eb4daf68d9236068bc4c5e6872f6a668507c8b684a039e68202489681ba716
  | 5, 10 => 0x8040e1bf80089b8e7fc70ff27f8677f87f4f7ded7f4f2cf87f2fe9737eff31c87e5b8dc87e4add167e01dd5a7dce46727dbf49fc7dba8bde7dac9b9b7d9137687d4d89227d2293997cd53f567c99da407c7fe10f7c2fa5b07c174de97bf8bb6e7bb4f0b37b531e637b270b8b7b0752b67af73ea47af52e3d7acea87f7ac4318f7a0b3e0b79771fe67970017078c8c11178b9d4da78a4588278779a7e7875334a786549db783b0c6f7801950377e4e29277da8b8a77d79b6177ba23c577ace71977366d5c76b9638a766b6d2c75dd5e1d75c9bd8f7580ee76756111bf755813367542c914750a9f4874fb71a574f2347474f0b27774e3419d74d7cad174d5d53a
  | 5, 11 => 0x8ee7445a8e83d7818db82d4d8da432e88d7d9de38d72c0518d6914b68d30baa38bc51ece8b9f4fab8aaccd1a89f8c8b489e2b31789b4c2f989430429892e0bdb891c0d6e88f682df88dd0acf88cc1a6788a54dd58832df7887eeb72c87b277288799548b87516d7e872a85ae8714933886e65e0d869606a0864adbad86165bf68601ea8a85ffbc4385e2fad385ac7c6885a6dfa285972e5d859703a08587a68e854069dd8537377884e6b96e84cf2fe484bd14758474fd3c84597ac28438d92a8435985f8415f5f483d53aa083d2338383c2499d837a04aa82e7c65482c72ebe824aad3f8215202f81f8d22381e036f781118e3080dd0d4b8073688f806a9d7e
  | 5, 12 => 0x994dfe5499489bd09941429c99393204990f3f6698ee0b2f98594b849831689b97eb23e597bd93f697af4afb97a270fe9799a5ed978f978397620dce973574c89716d45f9715fb7d96cdb80d968fe2fb961e937195e30e8195b45752958a9637956870619558998e952f0602952d84f89526b5549520f92894fd7ce994a7401194a0a44b949861fc94940f38945f04c893f6d05e93c254c093a674c59393f6899387f313934c574e9327bb3492f8097f92ecb53592879c6a921f6130921916fa91dbc8c391c674c89193c3f3910fad57910a1c8a90f4a3c290efb7f190eeb02790c98c1190bae7f590a27eea8fd360f18fc48c798fc3c2688f7396168f5a9b4b
  | 5, 13 => 0xa38efe62a37aaee1a34c049aa3357e5fa31d51a2a3001120a2f7460fa2845312a258083ca233d6a4a21bc1dda188d53da17d84f3a17bc44da15ced5da1149aa9a0f3600aa0e83659a06ba136a03288e29fd456449f5d440c9f58ff029f15bd259ea841489e9e640e9e8563ff9e7a808a9e6c80349e2b6f1b9df4c7519de53c8c9dc9d0299d8c520f9d7d37fe9d6fc8f59d4952e69d4811599d403e2e9d1e88fc9cc6615d9c979bf99c79d4429c53187a9bc7e3a09b95a2219b8883319b3736d99b3101139b2d097f9b1769d69af96a079ae9eb279aafbc649aa90d199a0c10a19a05d17c99e8dd0299e249eb99e05454998cfd439979b5ae9970388c996f2f4d
  | 5, 14 => 0xb2d771ebb2ac420db2426f8bb23e9c82b1e1ff2eb184f7d2b17ffef1b117e571b111525ab1108012b10f5cc3b0ca504cb0bc05b2b030db79b00776ebaff4b697aff18c23af8d2de0af846ec6af7fdf69aefd78e1aefa120daef261c1aebf4213ae37a86aade5756fadbdd836ac3dd80eac37cd3bac27d66cabec9695aba6a522aba085baab44c84fab3a9b2aab31f666ab2814e1aab6fb82aa8d4e33aa44e809aa31ab45aa1c622ba9b8f221a94ef65ca9435844a90ad132a8dadb28a8cd2030a8c8e164a8726a44a81af671a769ef78a7402b2ea719dc19a6d91a4fa6a9c46ca620f98fa606ad3ba5e78c65a500f4f5a4d755d0a46cdf88a41b95b6a4007e7a
  | 5, 15 => 0xbf75642fbf470330bf2582a5bf24448abefa3302bee609a0bee49a65beba4d39be934fb4be64f7e3be05c9c0bde5322abda1c7cdbd3dffe7bd2b268fbcfbd39dbcbad3a3bca2df68bc758593bc6ef27cbc6cfce5bc19a5d4bbc83510bb37606ebb13f43abaed8d9bbad96641ba380671ba07fc03b9e5d7d3b98710abb9607795b93e399fb9099595b9029165b8b723fbb8ac8d62b88bf5ccb8749894b82ac859b81fe851b7de4487b7d196bcb72dff9ab62b5cdbb6149ba4b5f92f41b5dd5a65b5d595b1b5b8baecb5a988f9b53ffe64b51444fbb4f3c0b6b4b8347db48dc51fb4687154b4230f20b405ea53b3c6a468b3a48d74b38e569bb3538f08b323c504
  | 5, 16 => 0xcbc9d849cbb6a14bcaf7e9facabd5f0aca2bda1bc91cb206c9194e74c91682c8c912310ac90bced1c8d6c0e0c8ce6585c8ada220c88c5e5dc857506ec84eb0c0c84e5589c8210877c81f4512c7f0881dc7e4b4fbc7d9aabec793a06fc78ebecdc74b3492c7261422c71c2625c6ec1857c6e33cc5c6e0ea3bc68ad237c6673053c65e3ff9c65d1178c595188fc5938cacc56ca22bc5160f5fc4e4b0cdc4d67a5ac4c07f35c473adebc43dfe9ac4300942c40a2d84c3e995eec395c8a3c37fb558c344aabac2cf8e29c2bd3f7bc2234408c20c895ac1a4054bc1995170c107291bc1037082c0d262bac0b21457c07d2ccfc00d0633c009e08fc003e921bfbc7f8c
  | 5, 17 => 0xd6d214a5d6d01f0ed6beeb76d691d3b1d63996b3d62dfe99d622d7e5d61aff2cd60a6fe8d539e455d5218509d49a26f2d48eede0d484b93fd47f56ddd46d0856d3c73859d3b30d2cd3988779d3923f06d37b01d7d2ed4bbbd2a19f05d28779c3d21c960ad2164718d2086eb0d1e94da7d1e777a8d1e05035d1b983a3d182e1a1d15bca1bd14ecf82d1370472d13677bbd0fec72ed0c82f42d077bdcdd05ca697d04f4769cff6a9bbcf7e45bacf3c2a5fce6a43fbce5d264ece2f1dd1ce2ef383ce2d2e4bce18b1b5cd94cf8ccd5a654acd4d26edcd380d04cd049e20ccfc1e45ccefe047ccbcaef6cc9b7c2ecc679555cc2951cecc22c925cc18f378cbd6fda2
  | 5, 18 => 0xe29091b2e25fbd7fe237c7d1e235a5a9e1f565bfe1a19ffce18b0ce5e1872a16e16d968be0d059afe077b685e0580566e0506808e03361d1e02b0a2ddfcaa878dfb2d70adf7db92fdf546f82df47d2f6df31e557df1887d8df13bd6adf076dcfde5e01a3de433bd0de32d08dddf9ab0cddf7b575ddee4a8cddecb329ddb9daa6dd7a362cdd660ed2dcc8f253dc94a494dc481029dc37866cdc0587dfdb932686db92231bdb6a4b44db63ffbbdafd87d0dabdc819da5f93afda52e58cda45ffc3d9e9be6fd9e8e44cd9b9b64bd9984439d92de8d4d8e398f2d8af0c8ed8997d34d87665e9d85e0e22d8037b0bd7a88288d79f5434d7806947d732f190d70c03f5
  | 5, 19 => 0xef992220ef365935eece5ca3ee02f8c3ed82a3a9ed1b1a45ed0e81d3ed00029aece57c22ec993de7ec991130ec1df1dfec03a5a3ebf69771ebedbbdfebbdf64febaf0ccdeb3426feeadb5951eabf106deaaeb217ea715d8cea6884baea208e79e9feed86e9eff5dce9bf30cce9185616e915fa30e8e88c12e8c198bae89dc5ffe81ab9f8e7e1c67de7ba5c23e7a7efa9e7a6c63ce788c630e7879311e77744a5e754bd06e74fbb2ce6dc491ce6b6c716e6ae5d5de66f695de66b32cee64759fde6295f0ee5fd60abe5d8f9e1e5c296c6e58ab7cbe5006501e5004e88e4c5bc9de3f088bae39f8ad2e32d1e46e3264d29e2d7571fe2cd9d63e2926ee8e291e1ab
  | 5, 20 => 0xfa4eb9e9fa4e3850fa2bfcc5fa17b375fa109062fa0e174cfa05543df966d040f964ae18f91d4dc3f90b21d7f8e36873f87bb36af86fef70f80ccd9ef7b1cf8af7306ae8f71b9671f71b773df6f7c6bdf6bd925af69aee1ff68d60bbf6483aa9f61e1f9cf609a54af6077344f60545d0f5aecff4f5a8e6cdf5989440f5737650f55a79e4f50128d5f4f52ef1f4dffeb7f475f638f4462c34f43b08f2f3f43cebf3986f05f38dfe05f3668edbf335b9bbf32330cff304665ef2ef1263f2ecd598f2e8f9fbf2d6a334f222c44af1c8d2f0f126c3acf126574cf0defd91f0c74ca8f0c12065f0b28e2af037184ef018a040f0026914f002493defeca372efde14fd
  | 5, 21 => 0xfff0a129ff995fd2ff982a3aff7150baff63f199ff06c9abfef0c762fee8feb7fed6f818fec42efdfe40892cfe3526a8fe216f82fe1f5d24fe0ee36ffdf889b6fde29ea7fdd331f3fdc28486fdc22d74fd8108acfd58677dfd476a02fccb5bb4fcb8c945fc9d3e49fc465edcfc24eccafc1491b0fbadad81fb7326b3fb3bb51ffb085fc7fb07196efb0411dcfab00132faa3af0a
  | 6, 0 => 0x16beacff16be2ba416aa0eae16a993be14ba503714b33fef13d2224a13b45aae137a88fd1318f67212518a1a11f189ee11ce637311bc967a11806bee1162bb26110e5d1610b882e9108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220f13f97e0ee46b7e0ec564e90e239eb20cfc97570cb26ec30c6db15d0c1f0e000bbdcae60b8506bb0b480cd10aeca3b10a4423ee09559fcd08e3a22f089f33cb084bb7c307ca88f70758a4b006fc084b06ac1f16068b88000625dab505fd5b9805c16e28053de0eb04971f270420766a040f9ee503ce0a4503b6595c03abed1301bc0bc80143c50100d2cec200bf5a2e009da5a00096d21400472e2600276699
  | 6, 1 => 0x2a9081922a7002102a0b016e29d6705329a703d02999973429771ba7293ab39028f9ea3a28b66c2d2844556e27f476ae27bc766a27a2dd1227935e962783a867274c26b8271c0af925e828e424de89592458c755243361de2427675d241d4e53241148c523e17732233e2fb222aed9ec2284770821d1e6b6217fbad6216b0287216351582151742e20c46e742061d50f2050636b20426ff6203d2ca4202490512012dee11fe5ed231fd30aa21fce3c3a1face0891e791ebb1e7053aa1e268b4a1dc4750a1d96888e1d2c03951c6143f41babc2941b4ac7711abf489a1ab8ea191aaa504f1a8c5d501a436c201a3bbaf119ffae0b190d08e2184038d517e01950
  | 6, 2 => 0x3e3740d13e1787fc3e0563833cb254ca3c87552c3beaf2b83bca0a203bb48dc83ba34ba43b4b41b53ae7d0a73aca590b3a9d52253a46a2a238ed93633882791f3800e7bd37f376e337ee932e3792b36f378f25be3728610b3726a6e3370213113686c9cc363df87f35428393347bb53d341f4bf83403e1f133cfe40333ab47e9337bd49d331a168c32f0feb832dbd398328c7aad3237c45431d4a156317830773155c7bc30cbe07c309eb20e308d52963058c065302f7f702ff722cb2fe17eef2f7ab1342f3f17542f1662182e5ce8c32d15b2c82d0fbf4b2cf7b5912c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2b2bdc5c2ada44522aac4f87
  | 6, 3 => 0x5597d1b054ebfe0954d31b0054a4cf1c547bb7485404d90853d9c15753cb1d3b52d4c1bf5283cb5c51940cc750c8629350b4682e507949fc5040efe94fe7b55a4eaf84f14dbd02604d7d38b54d5420e14cb694ec4c2c42b44c06b8254b4314be4afeec724a3abaf449f6935349f314bd49a63be64926913c490ff18948f3301948a738e648509f2348476cbe47df652a47cd49bb4769b00847262b3a46e268c9468a39f0458efe85455ae2854421c37643839dd5437ad2c4435117054318d0d442d74538425fb333425f623e42401eb9416bc30e40cf7f4240cad1fc40a16cae3fe5749c3faa0f863f904bf93f833b1f3f62a3893f3fdaf63f08f0b43eb6bc25
  | 6, 4 => 0x6c1b06786bdd55766bd916aa6ae617c06a7a24be69312ed5687028766820248967e78b16672bcafc6710b3c0665466ec6645b3a5662d86e866077b5565ea6b2765a636e765440bea64dbcf95648dba396424cfef6403955063f86b9f63ea6bc361ae995461959945617cb57a6148920f613ba4616104fc9760f571d2608d6d446059882c6058469f605073745fa7d13f5f634dc05ea5d7675e98b8775e3d3ec55e099f4d5db4392e5d1606c25cf912485cc2d55c5c9d32895c89eaf45c5e339a5c49674a5b43b6135b419de15acdc93c5aa9db335a9fccc95a2630c3592ec8b758f343c758c48c98589acb7d570f4bc156b6aa0b56a42bcf565c8c945637f07a
  | 6, 5 => 0x83cd53da837a04aa831d3b79831a15d582859975824aad3f823479d0822ee91d81e036f781752d298115ff068073688f806a9d7e804e352d800c08e37fcbeee97f29db1a7ed86a567e5b8dc87d483bb77c70acdb7c4e6ee57c12c6ab7bbcc2a87b3afd9f7b301d977b0752b67aee79cd7ae1cc027a3e34e07a3d3c98793b922178ed8fab78e5caf778a4588278247a4177e7452477c869c37778a69a7733446677161f9976d6d9ae75a50a60758f919874f23474740e83ec73cc3af8734110bf7213fbba720dae27720297077147ddb070bfaebd6fef03d36fbf39cf6f47baf06efccbdb6e7d73f96e67fb316d9d83796d2c97716ce6ed856ccdcd4e6c72d710
  | 6, 6 => 0x99cf20bc99af32d199a208f7998cfd439949cbf999330d2b99035f2a98c0fff49831b2f19794ee85978f8c23977d3d9c96d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df0192879c6a91dbc8c3910a1c8a9014d366900c538b8dfee5f78cd412cf8c2ce74c8c2983ba8bbdd7668b93e1088b5ee6068b5e8acf8b05b8c68af4ea418aa19b118a5dd6a789b7e9ab899b077d897243a6896d46be88b4684388a54dd587d0b47b879afef6879233e58783e331871a62ca86c74ee6868fea9e8654e00085ada5d585ac7c688583242f8533794e851cbea084b43a9184a986b6842f153a8402cd11
  | 6, 7 => 0xb6149ba4b4f3c0b6b4368c92b38e569bb1e1ff2eb01eb719b01037e0afa94676af2e2725aebe3915adeb8e97adbee75dad8192d2ad78ba00abf8c158abd1ce00abadfb45aba085baaaca9169aab824efaab6fb82a9578f43a9399454a8a51b5aa88483c4a659fc6ba5e78c65a547fd17a50cd2f3a49b422ba3bf3260a33b3f73a2daddbea28dee75a264a4c8a2421a9da228bd1ea2262c96a223f2b0a17d84f3a15ced5da1537116a1107369a0ca0feca0b493aaa05598a79fc1c1f49fa82ea49f58456f9f47bbb29f15bd259e7a808a9e0dbd169de53c8c9dcdfd5f9d6fc8f59cc9eb919c979bf99b13b0519afc5c499ab8b7ce99e8dd0299e249eb99e05454
  | 6, 8 => 0xcd974070cd5739facd44cd80cd1c1844cbc63ce5caf3b50fcaae8294c927175ac9202378c84eb0c0c7e4b4fbc77cd1d3c74e1866c73f404fc730abb0c71353fdc5475b0fc4edefccc4cc410ec465964ec4421c25c3eddf10c300d66fc216fef1c200fca8c1e72d5ec1d46443c11f18b5c0b49018c0913df2c0689cc3c0579f48c003e921bf569422be2a467dbdc03678bdb3e450bd3dffe7bd27e8bbbd1e4c92bd158983bc770586bc2d8309bc1b571dbb8024b6bb1d02e4baed8d9bbad96641ba07fc03b9cdc7a0b9586fefb917a88ab9099595b8bf053ab8b91c13b8b0067bb849224cb7f033fdb7604e59b756617ab74b3e38b74203acb676c421b645ef01
  | 6, 9 => 0xe5bf0f32e4bbaa12e4716d0fe394b4b1e3638e9fe35f1cd3e334c597e27d7739e235a5a9e1933521e117b3d2e1077c27e04f2be7deee27ecdeba314fde5fb41fde00f521dde2ecacddba8595ddb835e9dd53a166dcaa4c93dc657821dc3bf838dc37866cdc2d1153dbfb497ddbacb6aadb44c7a0db399693dafbf2fedab80af6d9984439d910e40ed8e11a0ad8e0665fd8d80e0bd8b486f5d8af0c8ed79f5434d62ae13dd594dbead541c232d5067746d4a036c4d3c8b82fd2cbfd42d29ce071d2816b69d209981dd1fce127d1e94da7d1b983a3d14559c6d077bdcdd04f4769d04b8feecfab6502cf764727cf3c2a5fcf14380ccf0c4b62ce5e7691cdf37e53
  | 6, 10 => 0xfa0265aef91bc0fbf8d00aecf7d55f41f78bea83f76d0a1af6a2d07af65560c0f62e76c6f50128d5f4e98e04f48b452bf4279901f304665ef2efe03bf2bf0bd8f226975ef2184e9af1d6487ef101ad9ef0e60ae7f0cdc61bf0c12065f03126f1f002dfd9f0026914efe92f21efa6e514ef860791eecf8610eece5ca3ee4d150fee2bd2d8edf56e48edc85178ed80b709ed50f575ed00029aec993de7ec8750edebf69771ebedbbdfebcf3f33eb82eee1eb59d70deaf7c09eeaddbe6feaaeb217e9bd5441e98d26d8e909a3aee8f85e2ae8e3d4aae8c198bae8b9b88ae8937318e7c27ad4e7a7efa9e7a6c63ce758e99fe64adac5e6295f0ee5e68811e5c8a6d5
  | 6, 11 => 0xffe9bb3bff63f199ff4e483bfcf7cf8afcee17a1fbdf5e92fbb9ef5afb579f69fac88b88fa9f5b04fa63ce06fa2bfcc5
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d79f5434d3c8b82fd077bdcdc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a606e7d73f9648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000555500000000000000000000000000000000000000000000000000000000000033330000000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000000000000000000000000000ff
  | 0, 1 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 2 => 0x555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 3 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 4 => 0xaa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffff0000
  | 0, 5 => 0xf000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa
  | 0, 6 => 0xff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f0
  | 0, 7 => 0xa0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00000000
  | 0, 8 => 0xf000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 9 => 0xf0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0fffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f00ff000f00ff00
  | 0, 10 => 0x2222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000222222222222aaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0fffff00000000
  | 0, 11 => 0x33003300ff00ff00000000000000000000000000000000000000000000000000330033003300ff00000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030f030f030f030f00000000000000000000000000000000000000000000000003030f0f03030f0f000000000000000000000000000000000000000000000000030303030f0f0f0f0000000000000000000000000000000000000000000000000303030303030f0f00000000000000000000000000000000000000000000000003030303030303030
  | 0, 12 => 0x33333333ffffffff000000000000000000000000000000000000000000000000333333333333ffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333333330000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000ffff000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300ff003300ff00
  | 0, 13 => 0x5500550055005500000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f003f003f003f0000000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff0000000000000000000000000000000000000000000000003333ffff00000000
  | 0, 14 => 0x5555ffff0000000000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555555555ffff00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005555555555550000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff00000000000000000000000000000000000000000000000000005555000055550000
  | 0, 15 => 0x888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff
  | 1, 0 => 0xa000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c00000000000000000000000000000000000000000000000088cc88cc88cc88cc0000000000000000000000000000000000000000000000008888aaaa8888aaaa00000000000000000000000000000000000000000000000088888888aaaaaaaa000000000000000000000000000000000000000000000000888888888888aaaa00000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888888880000
  | 1, 1 => 0xa0f0a0f0a0f0a0f0000000000000000000000000000000000000000000000000a0a0aaaaa0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0aaaaaaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a0a0a00000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000
  | 1, 2 => 0xaa00aa00aa00aaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a0a8a0a8a0a8a0000000000000000000000000000000000000000000000000a888a888a888a888
  | 1, 3 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa80aa80aa80aa80000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa
  | 1, 4 => 0xaaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa
  | 1, 5 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 1, 6 => 0xaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa88000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa8a8000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 1, 7 => 0xaabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff
  | 1, 8 => 0xafafafafaaaaaaaa000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000af00af00af00af00000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaffaaaa000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa
  | 1, 9 => 0xbbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbbbbbbbbbaaaa000000000000000000000000000000000000000000000000bbbbbbbbaaaaaaaa000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000bb00bb00bb00bb00000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafafafafafaaaa
  | 1, 10 => 0xcc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000
  | 1, 11 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000cccc0000ffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000
  | 1, 12 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 1, 13 => 0xccccccccccccffff000000000000000000000000000000000000000000000000ccccccccccccdddd000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ccccccccccccccc0000000000000000000000000000000000000000000000000cccccccccccccc88000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc8c8000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 1, 14 => 0xdddddddddddddddd000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffff00000000000000000000000000000000000000000000000000000000ccccccccffffffff
  | 1, 15 => 0xececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaeaeaaaaa000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 2, 0 => 0xeecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaeeaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececececcccc
  | 2, 1 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecceecccccc000000000000000000000000000000000000000000000000eecceecccccccccc
  | 2, 2 => 0xf000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa
  | 2, 3 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000ffff0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000f0000000
  | 2, 4 => 0xf0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 2, 5 => 0xf0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f5f5000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 2, 6 => 0xf5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f0000000000000000000000000000000000000000000000000f4f4f4f4f4f4f4f4000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0ffff00000000000000000000000000000000000000000000000000000000f0f0f0f0ffffffff
  | 2, 7 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f8f8f0f0000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0
  | 2, 8 => 0xfafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0faf0f0f0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaafaaaaaaa
  | 2, 9 => 0xfafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa
  | 2, 10 => 0xfcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfcccfccccccc000000000000000000000000000000000000000000000000fcccfcccfccca888000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa
  | 2, 11 => 0xfcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0fcf0f0f0000000000000000000000000000000000000000000000000fcf0fcf0fcf0a8a0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0
  | 2, 12 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0
  | 2, 13 => 0xfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfccc000000000000000000000000000000000000000000000000fcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcfca8a8000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc
  | 2, 14 => 0xff000000ffff0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefefeaaaa000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 2, 15 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00
  | 3, 0 => 0xff00ff00ff00ff55000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00fc00000000000000000000000000000000000000000000000000ff00ff00ff00fa00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00
  | 3, 1 => 0xff50ff50ff50ff50000000000000000000000000000000000000000000000000ff44ff44ff44ff44000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ffff00000000000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ffff
  | 3, 2 => 0xffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff88ff00000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000ff88ff00ff88ff00000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55
  | 3, 3 => 0xffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ff00
  | 3, 4 => 0xffc0ffc0ffc0aa80000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 3, 5 => 0xffccff00ff00ff00000000000000000000000000000000000000000000000000ffccfcccffccfccc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ff00
  | 3, 6 => 0xffccffccffc0ffc0000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffccaa88aa88000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccffc0ffccffc0000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 3, 7 => 0xffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccffc0000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccffccfccc000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccffccaa88000000000000000000000000000000000000000000000000ffccffccffcc0000
  | 3, 8 => 0xfff0fcf0fff0fcf0000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff0aaa0fff0aaa0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffeeaaaa000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa
  | 3, 9 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0aaa0aaa0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ffc0fff0ffc0000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00
  | 3, 10 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ffc0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0fff0fcf0000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0fff0aaa0000000000000000000000000000000000000000000000000fff0fff0fff00000000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0
  | 3, 11 => 0xfffcff00fffcff00000000000000000000000000000000000000000000000000fffcf0f0fffcf0f0000000000000000000000000000000000000000000000000fffcccccfffccccc000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafffaaaaa000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffaaaaafffaaaaa
  | 3, 12 => 0xfffcfffcfffcff00000000000000000000000000000000000000000000000000fffcfffcfffcf0f0000000000000000000000000000000000000000000000000fffcfffcfffccccc000000000000000000000000000000000000000000000000fffcfffcfffc0000000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcfffc00000000
  | 3, 13 => 0xffff0000ffffaaaa000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 3, 14 => 0xffff5555ffff0000000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000ffff0000ffffffff
  | 3, 15 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 4, 0 => 0xffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaaa0ffffaaa0000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8
  | 4, 1 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaafafaaaaa
  | 4, 2 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffffaaaa000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000
  | 4, 3 => 0xfffffafaffff0000000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000
  | 4, 4 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafaffffaaaa
  | 4, 5 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffff0000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffffaaaa000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa
  | 4, 6 => 0xffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff0000aaaa000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffffcffff0000
  | 4, 7 => 0xffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff33330000
  | 4, 8 => 0xffffffffaaa0aaa0000000000000000000000000000000000000000000000000ffffffffaa88aa88000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffffa000a000
  | 4, 9 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 4, 10 => 0xfffffffffafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeeaaaa000000000000000000000000000000000000000000000000ffffffffeeee0000
  | 4, 11 => 0xffffffffffaaaaaa000000000000000000000000000000000000000000000000ffffffffffaa0000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffcfc0000000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffffafaaaaa
  | 4, 12 => 0xffffffffffff00ff000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffffc0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffcc0000000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | 4, 13 => 0xffffffffffffa0a0000000000000000000000000000000000000000000000000ffffffffffffa000000000000000000000000000000000000000000000000000ffffffffffff8888000000000000000000000000000000000000000000000000ffffffffffff8800000000000000000000000000000000000000000000000000ffffffffffff8080000000000000000000000000000000000000000000000000ffffffffffff5555000000000000000000000000000000000000000000000000ffffffffffff3333000000000000000000000000000000000000000000000000ffffffffffff0f0f
  | 4, 14 => 0xffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffcc00000000000000000000000000000000000000000000000000ffffffffffffc0c0000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffffaaa0000000000000000000000000000000000000000000000000ffffffffffffaa88000000000000000000000000000000000000000000000000ffffffffffffaa00000000000000000000000000000000000000000000000000ffffffffffffa8a8
  | 4, 15 => 0xffffffffffffffcc000000000000000000000000000000000000000000000000ffffffffffffffaa000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffffcfc000000000000000000000000000000000000000000000000fffffffffffffafa000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffffffffeeee
  | 5, 0 => 0xfffffffffffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2666e55b3999d7550e756196b3999a75c0e66749563999a95ace666f95939d9b94b4e79748ed3
  | 3, 0, 0 => 0x999824b4e74999865512d49b9d73b4b74999c76f8b74999d05c0b749b5bc4b4b749bd865b0b74999d76b8b749ddbc4b5134999d7558904999ce6f8b74999b15c0b74999be4b4914999d73f4b74999864a4e749de746196d4
  | 3, 0, 1 => 0x999be5bcb7499a496f95b49998649ce949f5ba6892d4999be58cb74999be56cb74999d75589c49c5d33b4b74999d76ecb74999b94b4d949c5ba4b4b7499986564ed49de746f12d4999d76d4b749e9865b14e49d2666f95b4
  | 3, 0, 2 => 0x999be56c914999865c09a4999804aced4999d73b49049f67474ced4999be56c9b4999804b4eb4999a74b4ed49998649ce74999d7588b749f6746e92d49998449ced499a0b6f95b49e67475ced4999d2464ed49f5d3688ed4
  | 3, 0, 3 => 0x999bd5c0b74999ca5c0b749d26675d5649d2666a5704999d65c0b74999d76f8924999d75b8b749b1be4b4b74999a95c09249ea74754ed4999d75a0b74999be5a4b749da746f92d4999be5c09c4999a95c09a4999865acd44
  | 3, 0, 4 => 0x999b75c0b749b5865b4b749ea746196c4999804b4e7499a4975d56499a496a57049dd865b5134999915c0b749e9d5538ed4999d7558b74999a95c0b749bdd53b4b74999d75c09b49998049ced49ad865c0b74999d46f8b74
  | 3, 0, 5 => 0x999be4e0b749998049ce749d67461970499a0b75d56499a0b6a5704
  | 4, 0, 0 => 0x999864d8ed2dd6317b9be56cb7599a436192d3b5666619524b4b75999844b4ed2dd6666192d3b4195999be4b4d926d66682d8649ced59d2666192739d677999865b4b75999ba689864b56317b9d75589c5999e16192d2dd666975d33b4b75999804b5273b5674999cf4b4ed5
  | 4, 0, 1 => 0x9d2666b5864b56668ad784b4ed5999864b4ed24166693d8659cb75999cd67d863b5674999bc4b4ed5999864b4ed32166693dbc4b4b75926156192d3b56715fd2d3b4b75999b04b50d3b56666012d3b48b5999864b4ff2dd666619383b4b75999c957d2d2dd6317b9be58cb75
  | 4, 0, 2 => 0x99a1e6192d3b5666619583b4b75999b14b4ed2dd64d925ee6f92d5999864b4ed2b16666d92d440ed59d2666c12d3b5674999b46192d5999864b4ed299666925cd618ed59998655ced2dd63183e0b6f92d5999864b4ed26d6666192d2dc445999865992d2dd6749998659ced5
  | 4, 0, 3 => 0x999d746ced2dd666719863b4b7599a006192d3b5666711864b4ed5999865c0d42dd666925865b4ed5999ee6192739d666689804b4ed5999864b4ed1596746192d39cb05999ce618ed2dd6666192d3b43e58c5fa6f92d2dd6666192d3b4915999864b4e72dd66674da2618ed5
  | 4, 0, 4 => 0x9998649ce72dd6666195a3b4b75999ab6192d3b566673d2d3b4b759d2667252d3b5674999d54b4ed5999e2618ed2dd66661970490b75999a95c0d42dd6498c5ee6f95b599a206192d3b5631875c9520ed599a0b735863b56666512d3b4b75999d75592d2dd6666a5704b4b75
  | 4, 0, 5 => 0x99a13619612dd6666192d3d4b75999865a12d2dd67a6196a3b4b75999964b4ed2dd66693db64b4b7599a49619664b56667412d3b4b75999864b4b721566661970380b758c61361961435674999ba6192d59d26a6192d3b564e84d86584b75999df4b4ed2dd66682d865b4ed5
  | 4, 0, 6 => 0x9de666f12d2dd67d6897f4b4ed59998659ced2dd6666a12d3b4b75999864b4ed0356666b5864b4b7599a496192d39d6666192d454e75999bc4b4ed2dd6666192d454df58c60b7b9be56d6666193b3b4b758c6277199c3b5674999b64b4ed5999c7618ed2dd6666552d3b4965
  | 4, 0, 7 => 0x999865411f3b566682d865992d59d2666195b3b5666961864b4ed599a27718ed2dd666925c6618ed5999b04b4ed2dd66675ced2588b5999e34b4ed2dd6666d1864b4b75999d7558ed2dd666925865c0d45999a24b4ed2596666a5703b4b75999b96192d3b56666196e4b4b75
  | 4, 0, 8 => 0x99a4973d2d3b564987d864b4ed5999863b4b723d6317b9d7588b75999ef6192d3b566682d864b4e75999b0584ed2dd6666192d3b4b659d2666012d3b56668a9864b4ed58c61d82dc93b566663d2d3b4b75999864b4ed099674999d3618ed5999be6192d2496667212d3b4b75
  | 4, 0, 9 => 0x952497b9d73b5666618ed2dc305999865c92d3b566682dc6618ed599a1d6196c2dd6317b98649ce759ddb86192d2dd666795864b4b75999864b4ed265674999865592d599a0b6197035163189dad6712d58c1864b4ed2dd6666192d400b7595e0b6192d3b55e46192d3b4b75
  | 4, 0, 10 => 0x99a49619673b56666e9864b4b7599a276b52d2dd666925ad6192d5999be6052d2dd66661970480b75999b467d864b5666925bc4b4ed5999c94b4ed2dd6667552d3b4b75999865552d2dd666935be4b4b75999863b4b716d66685d864b4df5999863b4ca2dd6666192d3b4835
  | 4, 0, 11 => 0x99a1d6195f2dd6317b9be56c91599a496c12d3b5666925b46192d58c5ee61970269666691804b4ed5999b64b4ed2dd6666192d2dc4258c5ee75ced2416749998049ced5999be56cd92dd6666192d3b49c599a0b73d2d3b56666f9794b4b75002666f95b2dd2317b9be56c9b5
  | 4, 0, 12 => 0x8c5ee6a57026967d9d17f4b4ed5999864b50c3b567a755263b4b7599a0b6f12d3b5674999874b4ed5999804b4ed39d6668c5be56cb75999864e4ed2dd666725484b4ed595a1c619662dd65e82d864b4ed595a497b98659964b925ee619705999864b4ed301666619534b4b75
  | 4, 0, 13 => 0x99986601273b5666619273b48159998658ced2dd6666192d44c815999864b4f93b566675d7e3b4b75999865c12d26d6666195b3b4b75999d7464ed271674999864b8ed5999864b4ed2fd66682d8659ced599a0b6b5864b566684d865b4b75999c5618ed2dd6664b4ed32cb75
  | 4, 0, 14 => 0x999864b4ed2116667b98049ced5999863b4b70b96317f5d73b4b75999cd6d1862dd6746012d3b4b05999804b4ed2dd666754ed2dc8b5999864b4ed0fd66682db04b4ed599a036192d3b566682db46192d5999d3618ed2dd6666192d3b45559d266619293b56317b9be5c09c5
  | 4, 0, 15 => 0x95a497b9cf3b56667554e4b4ed5926296192d3b566689dba4b4b7599a496e9864b5666619564b4b75999994b4ed2596666192d3b4a4593e12619672dd66675d513b4b758c5ee6f9692dd666925c94b4ed5999864b4ed239666925d54b4ed5999863b4b71656666f16d3b4b75
  | 4, 1, 0 => 0x99a0b7252d3b566682dd54b4ed59998650ced2dd666618ed2dc2f5999a45f12d3b55864b4ed2dc205999864b5072dd6664b4ed2dc4759992d3b4c52dd6317b9d75a0b75999a44b4ed2596666492d3b4b75999864b4b70a966673d664b4b7599a496d92d3b5656871cf3b4b75
  | 4, 1, 1 => 0x99a0b6d92d3b567d6e12d3b4b759dd864b51339966675d86558b75999a9619702dd6669258656ced59998652d2d3b56666192d3b4af58c5ee6a570249679999d73b4b7599a0b6e9864b56666192d3b4a95999864b4ed30566675d56464b75999864b4ed331666601273b4b75
  | 4, 1, 2 => 0x8c5ee75dbe2496666192d3b404599a496012d3b567d5fd2d3b4b75999a54b4ed2dd666619273b4965995864b4ed2dd666619714b4ed5999864b4ed3196666f92d25881599a076192d3b566661d2d3b4b75999865bced2dd666951d73b4b7599a2774ced2dd666925d3618ed5
  | 4, 1, 3 => 0x99a0b6195b3b5666719ad618b759b5864b4e62dd66661970390b7599a49619564b5666619423b4b75999864a4ed2dd674999865b12d58c61382d8658566675d833b4b75999864b8ed2dd666811864b4ed5999ee75d562dd674999824b4ed5999ee6a5702dd6666192d3b4b55
  | 4, 1, 4 => 0x9d2666012d39d666799863b4b758c61d6195f52165c89dc63b4b75999864b4ed25d66695986598b7599a4b619702dd6317b9ca5c0b75999d76f9702dd66682dd3618ed599a516192d3b567d999ba4b4b75999d96192d3b5666705864b4ed5999974b4ed2dd64f849b64b4b75
  | 4, 1, 5 => 0x9d2666195f4b566682d865592d58c5ee601273b563184db04b50d599a166192d3b566666d864b4ed599a066192d3b564e84db04b4b75999864b5012056666192d3b4575975ee7359f3b56669817c4b4ed5002666192739d23189e0b718ed599a136f12d2dd66682d804b4ed5
  | 4, 1, 6 => 0x999c06192d3b5674999864b4eb59de746192d3996666192d420b75999866012d39d67d999d33b4b759f6495fd2d3b566664d2d3b4b759e2666192d39d666619702dc7c599a316192739d65d925ee734ed599a136c12d2dd6666192d2dc435999864b4ed2096664b4ed2dc5f5
  | 4, 1, 7 => 0x999864b4ed2b965d899cd3b4b75999865b12d2dd6666f95b4b4b75999864b4ed26967d82d7f4b4ed59d2666192b3b56666092d3b4b758c62782dad4b56666f92d384b75972276b52d2dd666959cf3b4b75999ee6012d39d6317b9d75c09b5999de618ed2dd666919864b4ed5
  | 4, 1, 8 => 0x999a26192d3b564f7b98659d1059da666f92d2dd666619564b49058c5ee75d562dd6666192d2dc2c5999864b4fd2dd6317b9a95c0b75999be4b4ea2dd666835865c0b759998656ced2456666f92d394b759d20a6192d3b56318760b6195f5999865952d3b56666192d3b4be5
  | 4, 1, 9 => 0x9e9865b1262dd666619353b4b75999865c0ed27166679d2d3b4b75999d7484ed2dd6666192d3b4cd59561d724ed2dd6666197046cb75999be4b4ed2716666192d3b4c25999865c08b2056666192d44ced5999804b4e72dd6666192d3eced5999864b4ed0a16666a52d3b49a5
  | 4, 1, 10 => 0x999864b4f62dd666619704a0b75999b659ced2dd6666b9864b4b759da746192d3b56666192d440ed58f1ee619702dd6664b4ed2dc5e59ea66754ed2dd6666193e4b4ed5999864b4e72596666192d3b412599a59619233b56317b9915c0b75999864b51538d6666195f4b4b75
  | 4, 1, 11 => 0x99a496196c4b56666192d3b48c59dd864b4e62dd6666195f5212d5999da6192d3b56668858647ced599a096192d3b56666f95b3b4b759ce666192d3b56666192d45481599a286192d3b5666865d73b4b75999865b0b722d6666196652d2d599986514ed22d666619693b4b75
  | 4, 1, 12 => 0x8c5ee6012d39d6666192d3b4bc5999864aced2dd67d7452d3b4b75999864b50d3b5666975cd3b4b759d2666f92d3656666196c5392d5926317b9d75596498c5ee6a57058c5f9619702dd666959d53b4b75999864b4ed249666671864b4ed5999864b4eb2dd66e6192d3b4b75
  | 4, 1, 13 => 0x9420b6192d3b5666749864b4ed599a496195f4b566661961434ed599a476192d3b56666612d3b4b7599a0b6196c4b56666192d3b49d5999b56192d2dd6666f92d2dc7d5975ee6d19f4b5666731864b4ed59b1864b4ed2dd6666fd864b4ed5999864b4ed23564f7b9b64b5105
  | 4, 1, 14 => 0x9d2666192d3b94009998049ced4999d86192d3b56667592d3b4b759d2486192d3b5666618ed2dc5a5999864b4ed28166673d4b4b4ed5999d7618ed24963182dee75d565999864b4ed31d63182dee6a57059d2666192d3b565d925ee6d12d58c5ee6dd702dd666851864b4ed5
  | 4, 1, 15 => 0x9ea74619263b567b9998649ced599a31601273b5674999d7464ed58c5ee6f9382dd666949864b4e35999bd4b4ed2dd6407b9d73b4b7599a0b6195f4b56667292d3b4b75999854b4ed2dd677925864b4e65999865cd2d3b567499986584ed59d2666a52d3b56666196d2dc815
  | 4, 2, 0 => 0x99a326192d3b563184e0b6c12d5959ee6196652d666619474b4ed5999864b5043b56666195e4b4b75976266d12d2dd6666012d3b4815999865b5133b56749998649ced5999864b52739d666751863b4b759ad864b4ed2dd66674dba618b75999864b5033b56746194d4b4ed5
  | 4, 2, 1 => 0x9dd865a92d2dd6317b9d75589058c5ee739be2dd6317b9b15c0b758c5ee6f92d2456317b9d73f4b75999a64b4ed2dd66675ced2dc87599a0f6f92d2dd6666f92d364b75999864b4ed3396666192d39c8b59de0b6192d399649829864b4ed5999bb6192d2dd6666192d428815
  | 4, 2, 2 => 0x999ac6192d2dd666619503b48b59d1864b4ed2c16666192d3b4b75999d74a8ed2dd6776196d398b75999864b4ed0796666195d4b4ed59ca666192d3b566675d2d3b49b59d1a16192d3b5400999d7558b74002666a5702dd2666192d3b0b7599986541273b56666f97d4b4b75
  | 4, 2, 3 => 0x9998649ced39d67a745863b4b75999864b4ee2dd6317b9d76b8b759d2666192d3a5666691784b4ed5999864b51339d6664b4ed2dc6b59992d3b4b71196666f9514b4b7599a3175d562dd6666197036cb7599a316a5702dd6666192d3b4b95999be4b4db2dd6666193f4b4ed5
  | 4, 2, 4 => 0x999ba4b4b7259666618ed2dc5c5999865212d3b56666f98656cb75999b36192d3b5670999864b4ed59f5ba5fd2d2dd6666192d3b4b359d266735863b5666775864b4b7599986584ed2dd6666a52d3b4b75999864b4ed09d6666192d3f8b758c60d82d865c16567b9cf52ced5
  | 4, 2, 5 => 0x9d18649ced2c16666192d2dc2b59998649ced2dd674999865b4ed5999ee6f95b2dd666975b44b4b7599a4f6196d2dd6666392d3b4b759e986498ed2dd666925be4b4d9593e497b98659d6666bd2d3b4b75999864b4ed0616317b9c76f8b75999d7464ed2dd6317b9d05c0b75
  | 4, 2, 6 => 0x9f5d35fced2dd6318660b75ced599a496192d3b56317b9d76d4b759d1864b5123b56666192d2dc415999864b4ed0f5674999844b4ed599986580ed2dd66675d253b4b75999864b4fa3b566667d864b4ed5999865ad2d3b56666192d424b75999bc4b4b72056666452d3b4b75
  | 4, 2, 7 => 0x9d266619664b56664b4ed2dc485999864b4ed3116799d1864b4ed5999865392d3b5666875c93b4b7599a1d754ed2dd66674ced2dc965999bc4b5133b567a999865b0b75999c6671863b5666619703509259bd86498ed2dd400999804b4e74999864b4b721966682dbe4b4d95
  | 4, 2, 8 => 0x9d666619702dd666959865b0b7599a0b6192d3b5674999864b4e7599a4975d193b5666619404b4ed599a5d6e92d2dd6558758657cb75999864e8ed2dd6666195048ced599a316012d39d6666193c3b48b599a086192d3b56664b4ed2dc60599a49619613b5666925a94b4ed5
  | 4, 2, 9 => 0x999b74b4ed2dd67a6194e498ed59d266719863b56666192d414ed599986510ed2dd674999865c0d45999cd618ed2dd66675d7a3b4b759fa666012d3b564f925ee6d92d59220b6192d3b56669258649ced58f5ee6f92d2dd66661967440ed59ea49619263b56666192d3a4b75
  | 4, 2, 10 => 0x9ea0b619263b566682dd7464ed5999865b4ed2dd6666192d3b49859d6746192d3b56666192c3b4b75999865892d2dd66697d864b4ed5999ad671864b56666194e49ced5999865c0e82dd6666192d3b4a7599a0b619613b566682da94b4ed59ddbc4b4e62dd6667556c4b4b75
  | 4, 2, 11 => 0x2666194e3b48b5
  | 5, 0, 0 => 0x8c5ee61970480b768c5ee6d19f6192d69dd864b4ed398b7699a626192d3b4b76999ee6194b4b4ed68f5ee6192d3b4b7699a496192d3b4816999864b4ed2dc6568c62e6192d3b4b769f5865fd2d3b4b769d2666192d3b4d469fa74999864b4ed6999864b5153b48169b6666192d3b4b768c5ee7252d3b4b768c5ee7552d3b4b76
  | 5, 0, 1 => 0x99a316196d3b4b76999864b4ed3a0b768c60b7b9cf4b4ed693dee6192d440e268c5ee6f9794b4b7699a3f6192d3b4b7600266925863b44d5999864b4ed2dc966002317b9be56cb759d2666192d474ed699a256192d3b4b76999864b4ed2dc366926317b98659ced68c5ee6e9864b4b768c6277b9ad4b4b76926317b9ad6192d6
  | 5, 0, 2 => 0x8c61d7b98657cb76926317b9b04b4ed6999a44b4ed2dc966999864b4ed2dc6f6999ee6192d3b40469d2666192d3b4746926317b9b46192d6975ee5ed2d3b4b769f5ee5fd2d3b4b768c5ee6d92d3b4b76925ee6194a4b4ed68c5ee6192d2dc426999864f52d3b4b76999865f12d3b4b768c5ee6f95b364b768c5ee6192d3b49c6
  | 5, 0, 3 => 0x9263187586474ed600266619664b4b75999f86192d3b4b7699a0b6192d3b49f69d2666192d49ced68c5ee619393b4b7699a136f9864b4b769d26675d864b4ed6999864b4ed2dc6968c5ee725484b4ed699a0b6192d3b417699a0b6192d3b41f68c61d70d863b4b768c5ee6192d3b4c0699a0b6192d3b43568c5ee619534b4b76
  | 5, 0, 4 => 0x8c60b7b98659ced69998652d2d3b4b769220b6192d3b49f6999864b4ed2dc4c699a1d619263b4b768c60b7b9ad6192d68c5ee715863b4b768c5ee4b4ed32cb76999864b4ed2dc1069f2666192d3b4b76971ee6b5864b4b76002666192d3b49b599a0b6192d3b48168c5ee6192d430ed6999864b50f3b4b769464e7b9864b4ed6
  | 5, 0, 5 => 0x999864b4ed2dc166999864b4ed2e8b7699a596192d3b4b76002666192d39cb758c5ee619633b4b7693dee6c9864b4b7699a4f6192d3b4b768c5ee6192d3e4ed69d2666192d3b48b68c5ee75d7e3b4b768c5ee619704b49b68c5ee6195b3b4b768c5ee75d193b49c6999b64b4ed388b760026682d863b44d58c5ee6192d3b4bf6
  | 5, 0, 6 => 0x99a067a5864b4ed6999864b4ed2dcaa60026661970350b75999864b4ed2dc0768c5ee6012d3b4b768c5ee6192d3b43f699a316192d3b49b6905ee6192d3b4b76999864b4ed2dc0469263b7b9864b4ed699a31619664b4b768c60b7b9b04b4ed68c6037b9864b4ed6999864b4ed2dc4568c60b7b9b46192d68c5ee74d863b4b76
  | 5, 0, 7 => 0x8c5ee6192d3b48e6999864b4ed2dc1168c61d82d86474ed695a1c619223b4b768c6266d1864b4b768c5ee6192d3b484699e666192d3b4b76999b86192d3b4b768c6016192d3b4b7695a497b986488ed600266719863b4b758c5ee735b4618b768c62c6192d3b4b769de74999864b4ed699a067b9864b4ed6999864b4ed2dc316
  | 5, 0, 8 => 0x8c5ee619564b4b768c5ee6652d3b4966999864b4ed2dc7868c60b6192d3b4b068c60f82d864b4ed68c5ee6192d3b4a46975ee67d7b4b4ed6999864b4ed2dc0b6999eb6192d3b4b768c5ee75d513b4b769d2666192d3b44d699a496192d3b465699a316192d39cb769999c619764b4ed6999865992d488b76926317b9c94b4ed6
  | 5, 0, 9 => 0x99a496197c4b4ed68c6136c12d374b7699a3161970350b76999865b12d498b7693dee6192d398b76999864b4ed020046999865412d3b48b6936497b9864b4ed6002666192d3b40c58c6276a92d3b4b7699a496192d3b4966999864b4ed2dc766999864b50b3b4b7699a5d6192d3b4b76999865fd2d3b4b76955ee6192d3b4b76
  | 5, 0, 10 => 0x8c5fe6192d3b4b76999864b4ed2dc3a60026673d2d3b4b758c60c6192d3b4b76002664b4b71943558c5ee6492d3b4b760012d3b4b70d40858c5fa6192d3b4b76976497b97b4b4ed699a1d619703b4b76999864b4ed2dc2468c5ee73d664b4b76926317b9b64b4ed699a31719863b4b76999a36192d3b4b768c62a899864b4ed6
  | 5, 0, 11 => 0x8c5ee619433b4b769998653d2d3b4b768c5ee618ed2dc2f68c5ee6917c4b4ed695a0b7b986488ed6999864b5213b4b769aa666192d3b4b76999865852d3b4b768c5ee6192d41cb768c5ee4b4ed2dc4768c5ee4b4ed314b76999864b4ed04c0d6999864b4ed350b768c5ee6912d3b49669a6666192d3b4b769fa666192d3b4b76
  | 5, 0, 12 => 0x999864b50d3b4dd68c61f6192d3b4b76999864b4ed2dc016999864b4ed344b768c5ee6192d3b4a968c5ee6192d3b4c168c5ee75d56464b768c5ee6192d3b4cc699a0b6192d3b4656955ee619484b4ed68c6126192d3b4b76999865912d3b4b768c60b7b9c94b4ed6999f26192d3b4b7699a066192d3b4b76999864b51d3b4b76
  | 5, 0, 13 => 0x8c5ee75d86558b768c5ee6a5865c0b7699a4f925864b4ed6999864b5243b4b76926317b98656ced69e9864b5263b4b768c5ee6194b4b4ed6002666f12d3b4b759d266619764b4ed699a0b6192d3b4966999a94b4ed350b7699a3173d2d3b4b768c5ee6192d3b4af6999d74b5193b4b76999864b4ed2dc746999be4b4ed364b76
  | 5, 0, 14 => 0x8c5ee6192d3b4c667b98a6192d3b4b76999865c12d2dc81699a196192d3b4b768c5ee6f92d2588168c6077b9864b4ed6952317b9d73b4b76999864b5273b4b76999ee6196c4b4b7600266619673b4b759760b7b97b4b4ed6999d76192d3b4b768c60b7b9b64b4ed6002666192d3b40d5002666b5864b4b7599a59925864b4ed6
  | 5, 0, 15 => 0x999864c92d3b4b76999864b4ed2dca36002666c12d3b4b75975ee7357b3b4b76999864b4ed2dc7a6002666d1864b4b75999865212d474ed6999864b4ed380b768c5ee6192d3b4046926317b9804b4ed68c5ee6952d3b4b76941ee6192d3b4b76999864cd2d3b4b76999864b4ed324b768c5ee619714b4ed6999cf4b5223b4b76
  | 5, 1, 0 => 0x999864b4ed2dc4e699a316192d3b40d699a316b5864b4b76999864b4ed2dc586999ee689864b4ed6999864b4ed2dc616999864b4ed2dc8b6975ee72d2d3b4b7699a646192d3b4b76002749992d3b43559d2666192d3b4dd6976265ed2d3b4b768c6047b9864b4ed699a316f12d3b4b76929ee6192d3b4b76999864c12d3b4b76
  | 5, 1, 1 => 0x8c5ee65d2d3b4b76999864b4f33b4b768c60b7b98656ced68c5ee719ad618b7699a5d925864b4ed6999ee6192d44ced699a275fd2d3b4b76999864b4ed2dcad699a496197f4b4ed6956497b9864b4ed68c5ee61970390b76926317b9865592d68c5ee619423b4b76925ee6192d3b4a8699a31619673b4b768c60b6192d3b49f6
  | 5, 1, 2 => 0x999ee6195f4b4b768c5ee75dbe5c0b76999865152d3b4b76999864b4ed2dcab6946317b9864b4ed699a316c12d3b4b76999864b4ed2dc4069de666192d3b4b76999956192d3b4b768c60b669864b4ed699a316d1864b4b768c5ee765864b4ed68c61d619263b4b76999865292d3b4b7600274999804b4ed599a4f82d864b4ed6
  | 5, 1, 3 => 0x1864b4ed0200458c5ee6192d3b457699a496192d474ed6982317b97c4b4ed6999864b4ed2dc15693dee6192d388b76999a06192d3b4b768c61d6195c3b4b767b9e06192d3b4b768c60b7b9804b4ed6999864b4ed2dc4d699a496192d3b4d469c6666192d3b4b76999c36192d3b4b7695a317b986598b7692e317b9865c0b76
  | 5, 1, 4 => 0x99a0b6197f4b4ed69560b7b9864b4ed68c5864b4ed2dc116999a26192d3b4b768c60b7b9865592d68c6167b9864b4ed692631849864b4ed6959ee61966488b768c5ee66d864b4ed68c6067b9864b4ed69d2057b9864b4ed69ee74999864b4ed69d2668c5804b4ed68c5ee6192d404816999864b4e62dc816999ee6192d440ed6
  | 5, 1, 5 => 0x8c61c6194b4b4ed69d2666192d3b4a86999ee6192d454816999864b5133b4b768c5864b4ed2e41168c6137b9b04b4b768c5ee6192d2dc436999864b4ed2dc4f6999864b51a3b4b76002667252d3b4b75999d7618ed2dc8b6002667552d3b4b7599a5d82d864b4ed68c5ee4b4ed2dc5f699a496192d3b4746002666192d3b4175
  | 5, 1, 6 => 0x9d2666192d498ed699a0b6192d3b4d46002666192d3b49c5999ee6192d3b4926999864b4ed2dc346999cd6192d3b4b768c5864b4ed2dc4a68c5ee64d2d3b4b76999ee671864b4ed6969ee6192d3b4b7699a3b6192d3b4b7699a2775d2d3b4b7699a4975d864b4ed6002666e9864b4b759ddee6192d398b768c5ee619702dc7c6
  | 5, 1, 7 => 0x99a496192d3b48b6999865d92d3b4b768c5ee6192d420b76901ee6192d3b4b7699a0b6192d474ed6999864b4ed2dc4b699a317252d3b4b7699a317552d3b4b768c5865dd2d3b4b76999865c12d3b4926999864b5133b4e66002666d92d3b4b7599a56619223b4b76939ee6192d434ed6999864b4ed2dc546999864b4ed2dc006
  | 5, 1, 8 => 0x95a317b9cf3b4b7699a316192d3b49c6999864b4ed2dc49699a4d6192d3b4b7699a0b6192d3b4746999865b52d3b4b768c5ee779863b4b7691a317b9864b4ed68c6296192d3b4b768c5ee701864b4ed699a316e9864b4b76999864b5103b4b769d2666192d464ed6999ee6192d434ed68c61282d864b4ed6959ee619643b4b76
  | 5, 1, 9 => 0x2666195b3b4b75002666192d1d065599a0b75d864b4ed6001864b4ed1d0085999864b5152dc8169de66925864b4ed69fe666192d3b4b76999866052d3b4b768c5864b4ed2dc62699a5d5ed2d3b4b769f6665fd2d3b4b7699a316d92d3b4b768c5ee6f92d384b76999864b5203b4b768c5f16192d3b4b769d266619504b4ed6
  | 5, 1, 10 => 0x999864b4ed2dc226999864b4ed2dc9268c5ee6196c4b4b7699a496192d3b44d699a456192d3b4b768c5ee6f95b4b4b768c5ee6192d3b49a69998656ced364b76999fc6192d3b4b769d266691864b4ed6959ee73d223b4b769999c6192d3b4b76002664b4ed2dc355999865e52d3b4b76999864b5233b4b76999864b4ed374b76
  | 5, 1, 11 => 0x999864b4ed2dc7368c5ee6f92d394b7692e497b9864b4ed69260a6192d3b4a8699a4f619704b4b76999864b5063b4b767b9864b4ed2dc686999864b4ed2f4b76999864b4ed2dc8768c5ee619654b4ed69d2667b9864b4ed69d2667a5864b4ed68c5ee6192d3b4be693e497b9864b4e260026674d863b4b758c5ee6192d3b4ae6
  | 5, 1, 12 => 0x99986584ed374b76999864b50d3b4b768c60b7e1864b4ed6999864b4ed370b768c5ee619564b49069d2666192d3b4e7694dee6192d3b4b768c5ee6192d2dc2c68c5ee6192d3f4b769d266619704b4ed6002666012d3b4b758c6136a9864b4b768c60d7b9865c0b76999ea6192d3b4b7699a0b6192d3b48b68c5ee6195b3b4916
  | 5, 1, 13 => 0x999865d52d3b4b768c5864b4ed378b769de6682d864b4ed68c5ee6197022c81600266619564b4b758c5ee6192d44ced699a3174d863b4b768c6275fd2d3b4b7695a1c6192d3b4b768c5ee6192d3b42868c5ee6a52d3b49a68c5ee689864b4ed6985ee6192d3b4b768c627671764b4ed699a316195b3b4b76926316192d3b4116
  | 5, 1, 14 => 0x9f66675d2d3b4b76999d16192d3b4b7699a0b6192d3b44d69ea74999864b4ed68c5ee6192d3b4cd68c5ee6197046cb768c5ee6f92d3b49c69ee666192d3b4b76911ee6192d3b4b7699a316012d3b4b76925ee679864b4ed6931ee6192d3b4b76999864b4ed2dca56999be4b4ed2dc9669d2317a9864b4ed6999864b4fc3b4b76
  | 5, 1, 15 => 0x2666912d3b496599a275d92d3b4b769d2666192d3b4b7699a49619764b4ed6999864b4ed2dc706966317b98648ced68c5ee6192d454e368c5ee6195f4b4b76999864b4ed2dc0f693e0b7b9864b4e268c5ee619353b4b768c5ee619703b49c6999864b4ed2dc526999864dd2d3b4b76999864b52a3b4b768c5ee75d213b4b76
  | 5, 2, 0 => 0x8c5ee6d9673b4b768c5ee6b9864b4b76999864b4f83b4b768c5ee6192d440ed68c6226192d3b4b768c60b6192d3b41169d2667b98649ced699a556192d3b4b76999be6192d364b7699a31619564b4b768c5ee6193e4b4ed6999864b4ed2dca86999896192d3b4b768c5ee6192d3b4126999864b4ed2dc94693e126192d3b4b76
  | 5, 2, 1 => 0x8c60b6192d42ced68c5ee619453b48b68c61d7251d3b4b769d2666192d3b4e668c5ee619693b4b769d26689d864b4ed69998b6192d3b4b768c5ee6192d3d8b769260a7b9864b4ed6999864b5263b4b76002667e1864b4ed5999c66192d3b4b769999d6192d3b4b7699a4f6192d398b76999865c12d350b769d26684d864b4ed6
  | 5, 2, 2 => 0x99a496192d48ced68c6217b98647ced699a496192d3b4dd699a2f6192d3b4b768c6097b9864b4ed68c5ee6f95b3b4b7699a316912d3b4966002666194b4b4ed58c5ee6192d4548169d266959864b4ed67b9864b4ed2dc776999ee6f92d364b76975ee6d17b4b4b768c6287b9864b4ed68c6197b9d73b4b768c5ee6196652d2d6
  | 5, 2, 3 => 0x999864b4ed354b769998d6192d3b4b7699a1b6192d3b4b76999864d12d3b4b76999864b4ed2dc9568c5ee6192d3b4926999996192d3b4b7699a336192d3b4b768c5ee671864b4ed6999865712d3b4b76999864b5193b4b76999ec6192d3b4b768c5ee6195f5212d69d2666192d3b408699a246192d3b4b76002669252d3b4355
  | 5, 2, 4 => 0x9d266619273b4b76976317b9cd3b4b7699a316194b4b4ed6939ee6192d3b4b76999864b4ed360b76002663b4b7134355999865d12d3b4b76002666192d3b40450027d5fd2d3b4b7599a497a9864b4ed698dee6192d3b4b76999864b5103b4e26999864b5013b4b76999864b4ed2dc7e6999865412d3b4b7699a0b619764b4ed6
  | 5, 2, 5 => 0x999ee619503b48b69d1ee6192d3b4b06999864b4ed2dc6d699a5d6f92d3b4b768c5ee6fd864b4ed68c5ee6192d3b48d6999ee6192d3b4b769260a6192d3b4b76999e96192d3b4b76999864b5253b4b768c5ee6192d3b4bc69a2666192d3b4b76999864b4ed368b76999a46192d3b4b76999865992d3b4b768c5ee6192d434ed6
  | 5, 2, 6 => 0x999864b4ed39cb76939ee619613b4b768c5ee6192d3b49d6999865c12d3b4b76999864b4ed37cb76926057b9864b4ed699a316192d3b40468c5ee6d5864b4b769998c6192d3b4b768c5ee6f92d2dc7d69f6315fd2d3b4b760026682d2d3b435599a0b6192d3b4dd69998652d2d488ed68c5ee731864b4ed6999a96192d3b4b76
  | 5, 2, 7 => 0x9de66619704b4b769998659d2d3b4b76999d7619193b4b769561d6192d3b4b769d266925864b4ed68c6147b9864b4ed6999864b4ed2588169d2666192d454ed68c62770d2d3b4b76926317b98657d2d6001864b4b71940858c5ee61961434ed6999864b5023b4b76921ee6192d3b4b768c61982d864b4ed691e317b9864b4ed6
  | 5, 2, 8 => 0x999be6192d2dc8160026a999864b4ed58f9ee6192d3b4b76999865c0ed350b768c5ee73d4b4b4ed68c5ee75d863b49269d2666192d3b403699986498ed2dc8b68e9ee6192d3b4b768c5fb6192d3b4b768c5ee6192d3b4c769d2317b9864b4ed6999b26192d3b4b7699a496192d3b4a86999ee619613b4b76999ee6a52d3b4b76
  | 5, 2, 9 => 0x999ee6192d3b4186999864b4ed2dc796999ee75d193b4b768c5ee761864b4ed6999864b4ed390b769ea666192d3b4b7699a496192d498ed68c5ee618ed2dc5a6999ee619484b4ed6999f66192d3b4b768c5ee6192d3b4a068c5864b51e3b4b76962557b9864b4ed600266819864b4ed5999864b4ed35cb76999886192d3b4b76
  | 5, 2, 10 => 0x999ee619273b4b768c612619673b4b7699a496192d464ed699a4f6192d388b76999865392d498ed699986540ed2dc8b69d1864b4ed2dcb06999865e12d3b4b769561d6191d3b4b769f674999864b4ed6999864b4ed2dc536002666192d3b47459d2666197b4b4ed699a426192d3b4b769e9ee619263b4b7693a136192d3b4b76
  | 5, 2, 11 => 0x99a0b6192d3b4a86999864b4f23b4b76999864b4ed2dc6e694a317b9864b4e369d26682d864b4ed699a49619504b4ed6999d7619703b4b7699a31819864b4ed699a136192d3b4b76999864bd2d3b4b769d2666192d3b4e268c60b7b98657d2d699a4b6192d3b4b768c5ee7292d3b4b76999864b4ed2dc646999d76f92d3b4b76
  | 5, 2, 12 => 0x999864b4ed2dcb1699a49691864b4ed699a0b6192d498ed699a116192d3b4b769d2317b98649ced6999864b4ed2dc08600274999864b4655002746192d3b408599a566192d3b4b7693a497b9864b4ed68c5ee6192d40ced68c6275d92d3b4b76999865e92d3b4b76999ee67d864b4ed6999864b4ed398b7699a276192d3b4b76
  | 5, 2, 13 => 0x8ca317b9864b4ed6999864f12d3b4b76999c26192d3b4b7699a497b9864b4ed68c5ee619474b4ed68c5ee6192d410ed699a497a5864b4ed68c5ee6195e4b4b76999865212d3b4b76999864b4ed2dc3369be666192d3b4b76999865c0ed2dc8b6999864b4ed2dc216959ee619263b4b7699a606192d3b4b769de666192d398b76
  | 5, 2, 14 => 0x999ad6192d3b4b7699a5b6192d3b4b768c5ee75ced2dc8768c60f7b9be4b4b768c5ee6f92d364b7699a0b6192d464ed699a49619704b4ed6975ee5fd2d3b4b76971ee671864b4ed6955ee7252d3b4b76999864b4ed2dc7c69ea6675d863b4b76999864b4ed2dc18699a1c6192d3b4b768c5ee6192d4288169999e6192d3b4b76
  | 5, 2, 15 => 0x8c6186192d3b4b7699a0a6192d3b4b769999f6192d3b4b76999864b51f3b4b768c5ee6f97d4b4b7693a0b7b9864b4ed6999864b4ed2dc096999b46192d3b4b76002666196c4b4b75999c6619763b4b7699a0b619504b4ed6999ba6197f4b4b768c5ee6992d3b4b76999ee6194e4b4ed6926487b9864b4ed68e1ee6192d3b4b76
  | 5, 3, 0 => 0x999864b5153b4b7600266689864b4ed593dee61967388b76999864b4ed2dc75699a0b7b9864b4ed699a0b7a5864b4ed6a02666192d3b4b769d2667b9864b4e76999864b4ed2dc89699a5675d863b4b768c5ee75d2d3b49b69ea66925864b4ed6999c94b51d3b4b76002317b9d7558b7599a0b691864b4ed6002317b9a95c0b75
  | 5, 3, 1 => 0x9220b7b9864b4ed68c5ee6b1864b4b767b9864c52d3b4b768c5ee619503b48b6999864b4ed2dc036002666192d44ced5999864b4ed384b76999864b4ed2dc1b68c5ee6192d3b4b7699a0b619704b4ed699a0b6192d3b4df6959ee6194b488ed699a316196c4b4b7699a496192d3b4b768c5ee6192d3b41e68c5ee6195d4b4ed6
  | 5, 3, 2 => 0x8c5ee6f9514b4b76999864b4ed2dc7268c5ee6197036cb76999865392d3b4b76002668ed864b4ed599a266192d3b4b76999864b4ed30cb7699a4984d864b4ed68c5ee6192d3b4b967b9864b4ed2f01d68c5ee6f92d36cb768c5ee6193f4b4ed67b9864b4ed2dc5068c5864b4ed0440d6999ee735863b4b76999864b5183b4b76
  | 5, 3, 3 => 0x999864b4f73b4b76999d36197f3b4b768c60b7a9864b4ed699a0d6192d3b4b769263189d764b4ed699a31689864b4ed68c6136192d434dd6002666195f4b4b758c5ee691784b4ed69998656d2d3b4b768c5ee4b4ed2dc6b699a496192d3b4e6699a4989d864b4ed600266618ed1d04d593a136192d374b768c6126d92d3b4b76
  | 5, 3, 4 => 0x9ea6682d864b4ed6999d76192d3b49c6999864b4ed2dc05699a136192d374b7699a316192d44ced68c5ee775864b4b7699a496192d3b4086999d36192d3b4b76999864b4ed394b769f6666192d3b4b768c5ee619613b4b768c5ee6a52d3b4b76999865ed2d3b4b7699a56925864b4ed68c5ee6192d3b42768c5ee6192d3f8b76
  | 5, 3, 5 => 0x9d2666192d39cb768c5ee618ed2dc5c699a056192d3b4b768c5ee619484b4ed699a376192d3b4b7699a026192d3b4b7699a4f6f9864b4b769da666192d3b4b768c5ee6f98656cb76999864b4ed388b768c5ee6cd864b4ed6002666192d440ed5999ee6196d3b4b76999864b4ed2dc29699a60925864b4ed6999864b4ed3a8b76
  | 5, 3, 6 => 0x2666192d45481599a1382d864b4ed6999ba6192d3b4b768c5ee6392d3b4b76926317b9be4b4d968c5ee6bd2d3b4b7699a316195f4b4b768c5ee6192d3b41869d2666f9864b4ed6999864b4ed2dc0e699a0b619784b4ed68c5ee75d193b4b76999864b4ed22c816999865192d3b4b76999ad619764b4b7699a0b6192d3b4b76
  | 5, 3, 7 => 0x8c5ee6452d3b4b7699a316192d440ed6972275d92d3b4b76999ff6192d3b4b7600266671864b4ed599a0b6192d3b4e6699a2782d864b4ed68c5ee6192d2dc2b68c5ee619273b4b7699a2b6192d3b4b76002776192d398b75976317b9b44b4b76002666192d2dc6559220b6192d3b4b76001864b4ed2dc085999864b51b3b4b76
  | 5, 3, 8 => 0x999864b4ed2dc6a6999865a92d3b4b7699a316192d454816999864b4ed2dc6c68c5ee619603b4b768c5ee75d253b4b768c5ee6192d3e8ed68f1ee6192d3b4b7699a176192d3b4b7699a0b6192d3b40868c5ee67d864b4ed6925ee6192d3b4b0699a5682d864b4ed68c62782d764b4ed6999864b4ed2dc3c6002666192d3b4925
  | 5, 3, 9 => 0x8c61c6192d3b4b76999ee6192d3b49b68c5ee6192d2dc8668c60b7b9be4b4d9699a316192d3b4926926317b9864b4ed6999b04b4ed374b7699a31671864b4ed6999ee619664b4b7699a396192d3b4b769d266875864b4ed69d2666192d3b41369de316192d398b7699a496192d454ed6999864b5283b4b76002666192d434ed5
  | 5, 3, 10 => 0x8c5ee6192d3b4c468c5f96192d3b4b76999ee6192d39cb76999864b4ed2dcb2699a4e6192d3b4b768d9ee6192d3b4b7699a356192d3b4b768c5ee6194e4b4ed6999864b4ed2dc7f68c61d7b9c93b4b76999865b4ed398b768c5ee7199c618ed68c5ee61970350926999864b4ed2dcb469999f6197b4b4ed693dee6d92d388b76
  | 5, 3, 11 => 0x8c5ee6193a3b4b768c5ee6195048ced695dee6192d3b4b768c5ee6193c3b48b600274999864b4ed58c6087b9864b4ed68c5ee4b4ed2dc6069f666925864b4ed6926317b986584ed699a0b829864b4ed6926317b9a94b4ed6999864b5143b4b7699a496197b4b4ed699a0b6192d47ced68c5ee4b4ed2dc48699a316192d434ed6
  | 5, 3, 12 => 0x99a526192d3b4b76999864b4ed2dc806926317b9d7464ed69997f4b4ed2dc96699a4982d864b4ed6971ee6192d3b4b76999864b4ed358b76999ee719863b4b7699a0b6192d454ed6999864b50a3b4b76999864b4ed340b7699a496192d3b4e26999ee61970350b768c60a6192d3b4b769d2666192d3b4b069d2666192d3b4d96
  | 5, 3, 13 => 0x999864b4ed2dc7d69d2668c5864b4ed6999864b4ed2dc9e68c5864b4ed2dc32600266925864b4655002496192d3b40858c5ee61967440ed6999864b4ed2dc676999864b4ed2dc9b6999864b4ed2588b6999cf6192d3b4b76999865592d3b4b7699a486192d3b4b768c60b7b9864b4ed69d2317b9864b4e76999864b4ed2dc3b6
  | 5, 3, 14 => 0x8c61d6195f474b768c5ee6192d3b4a769f66682d864b4ed68c60b7b986584ed68c60b7b9a94b4ed699a0b6197b4b4ed6999864b4f03b4b768c5f36192d3b4b768c5ee6dd2d3b4b768c6266192d3b4b767b9864b4ed2dc1d6999864b4ed2dc1c68c5ee735863b4b768c5ee75d7a3b4b76926317b98649ced6999865312d3b4b76
  | 5, 3, 15 => 0x999864b50e3b4b76999865352d3b4b7693dee619644b4b7699a0b6192d3b4e268c5ee619624b4b769ea66619263b4b7697e317b9864b4ed6999864b4ed2dc8a68c5ee6b59c6192d699a13619704b4b7600266618b71944d5001863b4b71340859d2666192d488ed6999be6192d3b4b76999ee73d2d3b4b76999864b4ed2dc886
  | 5, 4, 0 => 0x999864b4ed2dc7b692631871864b4ed6979ee6192d3b4b7699a236192d3b4b76999864b4ed2dc516999f46192d3b4b76999cb6192d3b4b768c60b7b9d7464ed69de666f9864b4b768c5ee6196d3b4b76002749998649ced58c5ee6192d3b4986999cd6197b3b4b7699a0b815864b4ed68c6136192d374b76999bc6192d3b4b76
  | 5, 4, 1 => 0x8c61361961374b76999b06192d3b4b76002666f92d364b758c5ee6192d3b41968c5ee6f92d3649b6999ee6f12d3b4b768c60b7b98649ced68d1ee6192d3b4b7699a2b82d864b4ed6999d74b4ed2dc966952497b9864b4ed68c5ee785864b4b760026682d864b46550020b6192d3b408500249829864b4ed5999864b4ed2dc636
  | 5, 4, 2 => 0x999864b4ed2dc3769e274999864b4ed6939ee6c12d3b4b768c627719763b4b76999864b4ed2dc1369d2668c58649ced69d2666192d3b4356999ee619673b4b768c5ee619363b4b7690e317b9864b4ed68c5ee619524b4b76999ee6192d3b40d6999ee6b5864b4b76972276192d3b4b76999864b4ed2dc0c67b9864b4ed074186
  | 5, 4, 3 => 0x99a5d5fd2d3b4b76999ee6c12d3b4b76999ee6d1864b4b7692631829864b4ed69d2666192d3b49f6999864b5173b4b76999864b4ed2dc2568c5ee6c12d434ed69d2666192d3b41f693e126192d388b768c5ee6192d3fcb768c5ee619383b4b7699a1782d864b4ed699a56619263b4b768c5ee7255f4b4b7699a1d6192d3b4b76
  | 5, 4, 4 => 0x8c61c82d864b4ed699a136192d398b76999a16192d3b4b7699a49921864b4ed68c62667d864b4ed68c62b7b9784b4ed699a52925864b4ed6999864b51c3b4b768c5ee6192d3b490699a316f92d364b7693e317b98659cb768c5ee7359f618ed69d266619804b4ed6972497b9864b4ed69d2666192d3b48168c616849864b4ed6
  | 5, 4, 5 => 0x8c5ee6192d3b4a6600266619503b48b5926317b9cd618ed6002746192d3b4b058c5ee619573b4b76999864b4ed2dc5d6002666192d3b4b75999864b4ed2dc6668c5ee6192d3b49b699a1d6191d3b4b768c5ee6192d2dc4468c5ee619664b4b7600274999863b44d59ea66619703b4b76999d54b5263b4b767b9864b4ed2ecb76
  | 5, 4, 6 => 0x999864b4ed2dc0d68c61e7b9864b4ed68c5ee619583b4b76999e86192d3b4b768c5ee6c52d3b4b76999ed6192d3b4b768c5ee6192d3b4ac68c5ee6d92d440ed692631899864b4ed6999f06192d3b4b76925ee6192d3b41d6999864b4ed2dcb06999864b4ed2dc39699a0f6192d3b4b76999864b4ed364b769d2667b9804b4ed6
  | 5, 4, 7 => 0x266619613b4b75002666a52d3b4b7599a1d75d863b4b76999865f52d3b4b76999c96192d3b4b768c5ee6192d3b4566999864b4ed348b768c60b829864b4ed6999d56192d3b4b768c5ee739863b4b768c5ee6192d3b43e68c5ee6192d3b49168c5ee6192d39cb7699a276f92d3b4b76999864b4ed2dc1a699a496f9864b4ed6
  | 5, 4, 8 => 0x8c5ee6a5704b4b768c5ee75d1b3b4b7699a216192d3b4b768c5ee719863b4b768c6007b9864b4ed68c5ee711864b4ed68c5ee61970350b768c6136195c4b4b7699a31619503b48b69d2316192d3b4b0699a56619703b4b76999865f92d3b4b7699a316192d3b4b769720b7b9864b4ed69263184d864b4dd6999bc4b4ed398b76
  | 5, 4, 9 => 0x8c62682d864b4ed682dee6192d3b41d60027a619263b4b758c60b7b9cd618ed6999b66192d3b4b76999864b5223b4b76002666192d3b4185999ee7252d3b4b76999a26197f4b4ed60026675d193b4b75999ee7552d3b4b7699a5d75d2d3b4b7699a2d6192d3b4b7600266619484b4ed58c5ee75d564b4b768c6276b5764b4b76
  | 5, 4, 10 => 0x925ee6192d43ced699a49875864b4ed6999864b4ed2dc23600266619273b4b7599a1a6192d3b4b76999aa6192d3b4b7699a496192d3b41368c5ee6a570350b769d2666012d3b4b76999864b4ed36cb76999ee6e9864b4b7699a31619613b4b7699a316a52d3b4b768c5fd6192d3b4b768c6207b9864b4ed699a496192d3b40c6
  | 5, 4, 11 => 0x8c61382d864b4dd6975ee6c92d3b4b76999864b4ed38cb768c5ee73d2d3b4b76955ee6195f4b4b76999ee6d92d3b4b76999865052d3b4b7699a31619484b4ed68c626735863b4b768c60d82d864b4ed68c5ee789863b4b768c5ee61970490b7697e5c7b9864b4ed6999ee6192d3b49c6999865452d3b4b7699a0b6f9864b4ed6
  | 5, 4, 12 => 0x999864b4ed2dc356999864b5123b4b768c5ee7412d3b4b768c60b619464b4ed69d2666192d3b49668c5ee6192d2dc8568c5ee61970380b76959ee72d863b4b769ea31619263b4b768c5ee77d2d3b4b7699a316192d3b41869d2666192d3b46560026667d864b4ed58c5ee6ad864b4ed6999864b4ed2e0b7699a3175d193b4b76
  | 5, 4, 13 => 0x8c5f56192d3b4b768c5ee71d863b4b76999864b4ed2dc176999864b4ed2dc1f600266925864b4ed58c5ee6552d3b49668c6137b986584b768c5ee6192d3d4b768c61c619664b4b768c5ee619684b4b768c5ee6592d3b4b769e2666192d3b4b7693e317b9b64b4b7699a31619273b4b76926317b9865992d6999864b4f43b4b76
  | 5, 4, 14 => 0x2666194e4b4ed5999ee6195b3b4b7699a1d82d864b4ed6999866012d3b4b76999864b4ed2dc81699a0b6192d3b41369998657d2d474b768c5ee6f12d3b4b7699a3167d864b4ed68c5ee6192d454df6999864b4ef3b4b7699a496192d3b4b06002666192d3b403599a496192d3b4d96999864b4ed2dc9f6999db6192d3b4b76
  | 5, 4, 15 => 0x8c5ee6a5703b4b769d2316192d3b49f699a498c5864b4ed69f6666f92d3b4b76999ee74d863b4b769e6666192d3b4b76999864b4ed2dc9c600266618ed2dc4d58c5864b4ed2dc7168c5ee619673b4b769999a6192d3b4b76999865592d464b76999865b12d3b4b768c5ee6192d3b40d68c5ee6b5864b4b76926317b9864b4e76
  | 5, 5, 0 => 0x274999864b4e7599a316194e4b4ed69d26693d864b4ed68c60b7b9865992d6962317b9864b4ed699a546192d3b4b768c6277b9c63b4b76926317b9c6618ed68c5ee6c12d3b4b768c5ee75ced2588b68c5ee78d2d3b4b76999ee6012d3b4b768c5ee6d1864b4b768c5ee75d563b4b768c6126192d440ed6926317b9865c0d46
  | 5, 5, 1 => 0x8c60e6192d3b4b768c61d6191d3b4b76999ee619564b4b76999864b5163b4b7699a0b6192d3b4b0699a0b6192d3b4d96999865252d3b4b76999864b4ed34cb768c5ee6f9864b49267b9864b4ed2dc38699a496192d488ed6999864b4ed07c1868c6136192d398b760026682d864b4ed58c5ee7212d3b4b768c5ee6195047ced6
  | 5, 5, 2 => 0x8c5ef7b9864b4ed68c60b7b9864b4e768c5ee6c1613b4b7600266735863b4b75999864b5113b4b760024882d864b4ed59d2317b9804b4ed6999906192d3b4b768c6156192d3b4b768c62a7b9864b4ed6999b46197b4b4b768c620871864b4ed6999a46192d3b49669998659ced388b769998660d2d3b4b768c5ee63d2d3b4b76
  | 5, 5, 3 => 0x8c5f76192d3b4b768c61c73d2d3b4b7699a3182d864b4ed6999864b4ed2dc0a69d2668c5864b4e76999864b4ed2dca26999be6192d3b49b699a496192d3b4e36926317b9cf4b4ed6999864b4ed2dc93699a5c6192d3b4b768c5864b4ed2dca168c5ee618ed2dc8f69998657d2d3b4b76002664b4ed1d03557b9864b4f13b4b76
  | 5, 5, 4 => 0x99a496192d3b4356999be619704b4b768c5ee618ed2dc306999864b4ed2dc0268c5ee619724b4ed699a2182d864b4ed68c60b7b9c6618ed69d266975864b4ed69d2666197f4b4ed68c5ee6192d3b49968c60b7b9865c0d46999ee6912d3b49669d1ee6192d3b4a86971ee719863b4b7699a106192d3b4b76999864b4ed2dc146
  | 5, 5, 5 => 0x99a126192d3b4b76999864b4ed2dc1d68c61d61948474ed699a496192d3b41f699a0b6192d488ed6999864b4ed2dc0668c6177b9864b4df68c5ee618ed328b7699a31735863b4b76999864b4ed33cb76976266192d3b4b769d6666192d3b4b768c5ee6192d3b48369223182d864b4ed6002666196d3b4b75999864b4ed2dc2d6
  | 5, 5, 6 => 0x99a496192d3b49f6936317b9be4b4b768c5ee618ed2dc5b68c5dc6192d3b4b76959ee619223b4b76
  | 6, 0, 0 => 0x8c60b7b9864b4ed351c008c5ee6192d3b49c68c5ee735864b4ed2ddc00999864b4ed2dc9668ee317b9864b4ed2dde3189dee75d2d3b4b77926317b9d76192d3b5e667b9864b5193b4b77002666192d3b4b7195a317b9864b4ed2dc4f7001ee4b4ed2dc3504da317b9864b51a3b4b77002317b9c94b4ed2dda317b9d7618ed2dc8b79763182dee6192d3b5e498c5ee6192d3b4747
  | 6, 0, 1 => 0x936317b9864b4ed2dde3182dee6192d3b474799a316192d3b4b7259e667b9a46192d3b4b778c5ee6192d440ed2dde498c5ee6192d3b48b799a316192d3b4b7195e317b9865d92d3b4b778c60b7b9864b51d3b5e317b9864b4ed2dc4b78c5ee619704b4ed249c00975ee5ed2d3b4b76002317b9b64b4ed2dda568c5ee619223b4b77999ee619504b4ed2dde317b9864b4ed2dc547
  | 6, 0, 2 => 0x8c5ee671864b4ed2ddc0099a4f6192d3b4b76002317b92d3b4b70d5a317b9865e52d3b4b778c5ee6192d48ced2dde317b9864b4ed374b77002317b98656ced2dd8008c5ee6192d1d06568c60b7b9d76192d3b5e317b9864b5152dc817999ee619704b4ed2dde5d8c5ee5ed2d3b4b778c5ee6192d480ed2ddc008c5864b4ed2dc1f6999ee7a5864b4ed2dde317b9864b4ed2dc497
  | 6, 0, 3 => 0x8c5ee619613b4dd2dde317b9864b50d3b4b779ea667b9864b4ed2dde317b9864b4ed370b778c5ee7a9864b4ed2dde3182dee6192d3b48b793e317b9865c12d2dde317b9864b5063b4b778c5ee6192d3b4bd2dde317b9864b4ed2dc8778c5ee6192d3b4b7089e317b9864b4ed2dc927926317b9864b4ed135e458c5ee6192d3b4b778c5ee6195b3b4d92dde317f1ee6192d3b4b77
  | 6, 0, 4 => 0x8c5ee6192d3b4b7149e317b9864dd2d3b4b778c60b7b9864b4ed135e6684dee6192d3b4b778c5ee6192d3b4b7295e317b9be4b4ed2dc9678c5ee6192d3f0ed2dde317b9865d52d3b4b7700266975864b4ed2dda3189d865d92d3b4b77002666197f4b4ed2dd800955ee6192d3b4b76002317b9865592d2dd800999ee6192d3b4746002316192d3b41f061a6693e316192d3b4b77
  | 6, 0, 5 => 0x956317b9864b4ed2dde317b9be6192d364b778c5ee6192d3b4b72a1e317b9896192d3b4b7799a567b9864b4ed2dde3184d864b4ed374b778c5ee6192d3b4b7251c00999864b4ed350b76002317b9a44b4ed259a3189dee5d92d3b4b779d2317b9864b4ed2dde498c5ee619764b4ed78c5ee6192d3b4b71c1e667b9864b4ed398b7799a277b9864b4ed2dde317b9864b4ed2dc0f7
  | 6, 0, 6 => 0x99a316192d3b4d42ddc008c5ee6194b4b4ed6002666192d3b4b71d1a317b98b6192d3b4b778c5ee6192d498ed2ddc008c5f87b9864b4ed68c5ee719864b4ed2dde317b99d6192d3b4b7700231849864b4ed2dd800926316192d3b41f68c5ee619704b4d42ddc00999864b51d3b4b768c5ee6192d3e0ed2dde66976316192d3b4b77999ee6192d3b4b7021e668c5865fd2d3b4b77
  | 6, 0, 7 => 0x8c61b7b9864b4ed2dde317b9864d12d3b4b77971ee619764b4ed2dde668c5864b51d3b4b778c5ee665864b4ed2dde338c5ee6192d3b4b770026675d864b4ed2dd8008c5863b4b71341f68c5ee6195c4b4ed2dde317b9864b5193b4b778c5ee7b1864b4ed2dde31891ee6192d3b4b77002498c5ee4b4ed0d5a498c5ee6192d48ced7926317b9864b4ed375e318bdee6192d3b4b77
  | 6, 0, 8 => 0x8c5ee619664b4ed2ddc008c60b6192d3b41f6002666192d3b4b722d8007b9864b4ed1d0136002317b8ed2dc4d0d5a668c5864b4ed2dc747001864b4ed2dc13045a317b9865d12d3b4b77926317b9ea6192d3b5e317b9864b5103b4e278c5ee6192d404ed2dde317b9864b4ed2dc7e78c5ee619504b4ed2dde3182dee619764b4ed78c5ee6192d3b4d52dde317b98d6192d3b4b77
  | 6, 0, 9 => 0x8c5ee631864b4ed2ddc008c60b7b92d3b43568c60b7b9864b4ed375e317b98652d2d488ed78c5ee6a5864b4ed2dde317b9864b4ed2dc6d7976317b9be4b4ed2dde317b9e96192d3b4b778c5ee6192d494ed2ddc00925ee6192d3b4a8699a3175d864b4ed2dde66925ee6192d3b4b770023182d864b4ed27da317b9864b4ed368b778c5ee691864b4ed2dde667b9864b5153b4b77
  | 6, 0, 10 => 0x8c5ee6c9864b4ed2dde498c5ee6192d3b4a879f6667b9864b4ed2dde667b9865ed2d3b4b77002666192d3b4b7135a317b98659d2d3b4b778c5ee75d86464ed2dde74926317b9864b4ed78c5ee6192d3b496205e668c5864b4ed2dc8b78c5ee6192d408ed2ddc009de666192d3b4b768c5864b4ed2dc13045c006192d3b4b707c1d68c5ee619704b4ed2dde317b9864b4ed37cb77
  | 6, 0, 11 => 0x8c5ee6192d3b4b714dc008c5ee6192d3b474690a317b9864b4ed2ddc008c5864b4ed2dc1168c5ee6192d3b4b71e5e6682dee6192d3b4b778c5ee6192d3b4e42dde7a8c5ee6192d3b4b779de668c5864b4ed2dde317d9ee6192d3b4b7700231819ee6192d3b5a317b9864b4ed35cb77999ee6192d3b4e22dde317b9be6192d2dc8178c5ee619703b4d42ddc0093dee6192d388b76
  | 6, 0, 12 => 0x8c5ee6192d3b4b71b9e748c60b7b9864b4ed7926317b9865412d3b5e317b9d7619703b4b778c6137b9864b4ed2dde4b8c5ee6192d3b4b778c60a6192d3b4b72a1e317b9d76f92d3b4b77926317b9864b5193b5e4f8c5ee6192d388b778c61d6192d474ed2ddc00999ee6192d2dc656001ee6192d3b4b7021a317b986540ed2dc8b78c5ee619784b4ed2dde668c5864b4ed2dc4d7
  | 6, 0, 13 => 0x926317b9e96192d3b5e317b9865212d3b4b778c5ee6192d3b4b70cde317b9865c0ed2dc8b78c5ee6192d3b4b7085e608c5ee6192d3b4b77926317b9a46192d3b5e31845ee6192d3b4b778c5ee6192d3b4b7021c00999865d92d3b4b7695a317b9864b4ed2dde317b9865e92d3b4b778c5ee6192d3b4e62dde3189dee6192d3b4b778c60b7b9864b4ed2a1e317b9864b4f23b4b77
  | 6, 0, 14 => 0x8c5ee719865d8ed2dde3182dee619504b4ed7000009992d3b4b70d5400999864b4ed374b7699a31619764b4ed2dde317b9ad6192d3b4b7796e317b9864b4ed2dde3182dee6192d464ed7926317b9865c12d3b5e317b9864b4ed2dc7c78c5ee6192d3b4b7061e567b9864b5223b4b778c61c7b9864b4ed2dde317b99e6192d3b4b778c5ee6193c4b4ed2dde317b9c26192d3b4b77
  | 6, 0, 15 => 0x926317b9864b4ed2dde317b9864b5153b4b77001ee6192d2dc6504d80099a314b4ed2dc35699a316192d3b4dd2dde3182dee7a5864b4ed78c5ee6192d3b4b7225e568c5ee75d863b4b778c5ee7252d474ed2dde3182dee691864b4ed78c60a7b9864b4ed2dde317b99f6192d3b4b778c5ee6192d47ced2dde317b9864b4ed2dc0978c5ee6d1864b4ed2ddc009d2667b9864b4ed6
  | 6, 1, 0 => 0x8c60d7b9864b4ed2dde667b9be6192d3b4b77002317b98657d2d2dda317b98656d2d3b4b779263189dee6192d3b5c008c5ee618ed1d04d68c5ee6192d3b4b71c9c008ee317b9864b4ed68c6267b9864b4ed2dde317b9864b4ed30cb779263184dee6192d3b5e7499a317b9864b4ed78c5ee6192d3b4e12dde317b9864b4ed2dc1b78c60b7b9865c12d3b5e3182dee6192d3b4df7
  | 6, 1, 1 => 0x8de317b9864b4ed2dde31809ee6192d3b4b7793e317b9be6192d2dde317b9864b4ed388b77002317b9864b5103b5a317b9864b4ed2dc297982498c5ee6192d3b5e317b9d76192d3b49c78c6137b9864b4dd2ddc00999864b4ed2dca868c5ee6192d3b4e52dde7d8c5ee6192d3b4b7700274999864b4ed2dda317b9865ed2d3b4b7795a498c5ee6192d3b5e317b9864b4f73b4b77
  | 6, 1, 2 => 0x2666192d464ed2dda318adee6192d3b4b7799a316192d3b4b72a1c008c5ee6192d2dc6568c5ee6192d46ced2ddc008c5ee6192d4548168c61382dee6192d3b5e7499a316192d3b4b778c5ee6192d3b4b7039e3182dee619784b4ed78c5ee6192d3b48b205c00999864b5263b4b768c5ee619464b4ed2dde317b9ad619764b4b778c60b7b9864b4ed2dde31815ee6192d3b4b77
  | 6, 1, 3 => 0x926317b9864b5153b5c008c5ee6192d434ed68c5ee6192d3b4b71a9c00939ee6192d3b4b768c5ee6192d3b4b71b1e3185dee6192d3b4b7799a316192d498ed2ddc00999865412d3b4b7695a3182dee6192d3b5e317b9864b4ed2dc3c7002317b9864b4ed249a66875ee6192d3b4b778c5ff7b9864b4ed2ddc008c5ee671864b4ed68c62782dee6192d3b5e667b9864b4ed2dc137
  | 6, 1, 4 => 0x2487b9864b4ed2dda4e8c5ee6192d3b4b778d6317b9864b4ed2dde317b9864b4ed2dc7f700266619704b4ed2dda667b9864b4ed2dcb07999ee6192d3b4d92dde668c5865412d3b4b778c5ee67d865ed2d3b5c00999ee6192d3b4b76002667a5864b4ed2dda317b9b04b4ed374b778e6317b9864b4ed2ddc00999a46192d3b4b7699a316192d464ed2dde557b9864b51d3b4b77
  | 6, 1, 5 => 0x8c5ee6192d3b4b70ede528c5ee6192d3b4b770027a999864b4ed2dda498c60b7b9864b4ed799a31619704b4ed2dde317b9864b4ed358b778c60b7b9864b5153b5e317b9864b50a3b4b778c5ee6192d3b4d02dde498c5ee6192d3b4e2799a317b9864b4ed2dde668c5e96192d3b4b77002748c5ee6192d3b5a668c5a46192d3b4b77926317b9865ed2d3b5e3182dee6192d47ced7
  | 6, 1, 6 => 0x8c60b7b9865ed2d3b5e317b9864b4f03b4b770026684d864b4ed2dda317b9864b4ed2dc1c78c5ee6194c4b4ed2dde317b9864b4ed2dc7d78c5ee6192d3b4b7279c00926317b9864b46568c5ee6192d3b4b719de317b9864b4ed2dc9b700000999864b4ed1d16317b9864b4ed2588b78c5ee73d864b4ed2dde317b9865592d3b4b77999ee6192d488ed2dde488c5ee6192d3b4b77
  | 6, 1, 7 => 0x1ee6192d3b4b704d800999864b4ed2dc0868c5ee735865eced2dde3182e057b9864b4ed78c5ee6192d438ed2ddc0099a566192d3b4b768c60b7b9864b4ed389c0099a316192d3b47460023189d764b4ed2dda3184dee619704b4b77002317b9862dc65135800999864b4ed398b760026689d864b4ed2dda317b9be6192d3b4b778c5ee6192d3b4b7221e7a99a316192d3b4b77
  | 6, 1, 8 => 0x99a316192d3b4e62dde668c6276192d3b4b778c5ee75d2d3b4b7259c008c60b7b9864b4656999ee6192d3b4b727de317b9864b4ed2dc6378c5ee6192d3b4b71ede667b9864b4ed2dc1f700266925ee6192d3b5a668c6136192d3b4b778c6237b9864b4ed2dde317b9864b4ed2dc5178c5f47b9864b4ed2dde317b9cb6192d3b4b77999ee6192d3b4b70d5e31899865ed2d3b4b77
  | 6, 1, 9 => 0x8c5ee6192d3b4b7095e3185e0b7b9864b4ed7002338c5864b4ed2dda31875ee6192d3b4b778c5ee6192d3b4b70ddc00999ee618ed2dc4d68c5ee6192d3b4b704de668c5864b4ed2dc087921ee6192d3b4b727dc008c52d3b4b70d41f68c5ee6192d3b4b7031e6695a316192d3b4b778c5ee6c1864b4ed2dde667b9864b4ed2dc817002317b9be4b4d92dda318ae0b7b9864b4ed7
  | 6, 1, 10 => 0x8c5ee6192d3b4b72c1e317b9864b4ed2dc3978c60f7b9864b4ed2dde317b9864b4ed364b77002317b986540ed22da317b9864b4ed2dc5d7002317b9864b4ed2dda31875ee6191d3b4b7700266925864b4ed2dd800999864b5153b4b760026682dee6192d3b5a52926317b9864b4ed78c5ee6192d470ed2ddc007c1ee6192d3b4b7699a498c5ee6192d3b5e317b9864b5173b4b77
  | 6, 1, 11 => 0x8c61d7b9d7618ed2dde66926316192d3b4b778c5ee6197d4b4ed2ddc00999865ed2d3b4b768c5ee725864b4ed2dde317b9864b4ed348b7799a316192d454ed2dde4f7b9864b4ed388b7799a3182dee6192d3b5e3189dee6f92d3b4b778c5ee6192d3b4b7069e498c5ee6f9864b4ed78c5ee6192d3b4b7035e317b9e86192d3b4b778c5ee7b5864b4ed2dde317c1ee6192d3b4b77
  | 6, 1, 12 => 0x8c5ee6d9864b4ed2dde317b9864b5223b4b77002317b9864b4ed0618008c5ee75d193b4b76976317b9d74b4ed2ddc0099a0b6192d3b4b768c62d7b9864b4ed2ddc008c5ee619484b4ed68c6217b9864b4ed2ddc00999864b4ed388b7695a317b9865c0ed2ddc00925ee6192d3b41368c5ee6197e4b4ed2ddc009f6666192d3b4b76002317b986584ed2dd8008c5ee6a52d3b4b76
  | 6, 1, 13 => 0x8c60b7b9be6192d3b5e498c61d7b9864b4ed78c5ee6192d3b4b708de31869ee6192d3b4b778c5ee6a9864b4ed2dde667b9864b4ed2dc967926317b9864b4ed04dc00002666192d2dc655000006192d3b4b70216317b9864b4ed36cb779f6668c5864b4ed2dde498c5ee6192d3b40c799a316197b4b4ed2ddc007b9863b4b7134136999ee6192d3b4b7195e5d7b9865ed2d3b4b77
  | 6, 1, 14 => 0x8c5ee76d864b4ed2ddc008c61c6192d3b4b768c5ee6192d3b4b705de317b9864b4ed2dc1f7002498c5ee6192d3b5a317b9864b4f43b4b778c5ee6192d3b4b70d5c0099a316192d2dc656002316192d3b4b702180082dee6192d3b4136002317b99f6192d3b5a317b9864b4ed38cb7799a3182d864b4ed2dde317b9865052d3b4b7799a316192d3b4e22dde317b9865452d3b4b77
  | 6, 1, 15 => 0x23182dee6192d3b5800971ee6192d3b4b76952317b9864b4ed2ddc008c60a6192d3b4b76000009d2666192d3b56317b9864b4ed2dc9c7002317b9863b4b7135a317b99a6192d3b4b778c5ee619564b5192dde6693dee6192d3b4b778c61d82dee6192d3b5e317b9864b4ed2dc8178c60b7b9864b4ed04de317b98657d2d474b77926317b9864b4ed365e317b9864b4ed2dc9f7
  | 6, 2, 0 => 0x2317b9cd618ed2dda317b9864b5113b4b778c5ee641864b4ed2dde317b9b46197b4b4b770027499a316192d3b5a317b9a46192d3b49678c5ee619673b4e22dde66975ee6192d3b4b77999ee6197f4b4ed2dde317b9864b5163b4b778c61c6192d488ed2dde3182dee6192d3b4d978c5ee619494b4ed2ddc008c5864b4ed1d01f6926317b9864b5223b5e317b9864b4ed07c187
  | 6, 2, 1 => 0x23184d864b4dd2dda318860b7b9864b4ed7999ee6192d3b4d42dde31841ee6192d3b4b778c5ee6192d3b4b7051c00999be6192d3b4b768c5ee6192d3b4b7029e317b9864b4ed2dca278c5ee6f9864b4ed26de498c5ee6192d3b4e378c5ee6192d3b4b724de5c8c5ee6192d3b4b778c5ee6195f4b4ed2ddc008c5ee4b4ed1d035600231899864b4ed2dd8007b9864b4ed2dc1d6
  | 6, 2, 2 => 0x98a317b9864b4ed2dde498c5ee6192d3b48178c5ee6192d3b4b7195e668c5be6192d3b4b778c5ee6192d454ed205e667b9864b4ed2dc747926317b9864b4ed27de31849ee6192d3b4b778c5ee6192d3b4b7075e498c5ee6192d3b41f78c60b7b9864b5223b5e317b9864b4ed33cb77999ee6192d474ed2dde317b9864b4ed2dc2d7926317b9864b4ed0d5e317b9be619704b4b77
  | 6, 2, 3 => 0x8c5ee6192d3b4b71a5e3182dee6192d3b41778c60b7b9864b4ed07de667b9864b4ed2dc8b78c60b7b9864b4ed0d5e317b9a44b4ed2dc9678c5ee6192d3b4b71bde317b9864f52d3b4b778c5ee6197c4b4ed2ddc0099a1d6192d3b4b76002666192d3b4b704da667b9d76192d3b4b778fe317b9864b4ed2ddc00926317b9863b44d68c5ee6192d3b4b7259e31895ee6192d3b4b77
  | 6, 2, 4 => 0x9de667b9864b4ed2dddee6192d3b4b707c1d78c5ee6194b4b4ed2ddc00999864b4ed2dcb06002666192d3b4d92dda317b9864b4ed2dc10700000999864b4ed2dd4008c5ee6192d3b49b68c60b7b9864b4ed205e317b9864b50f3b4b7799a31875864b4ed2ddc008c5ee619664b4b768c5f87b9864b4ed2dde668c5864b4ed2dc1378c60b7b9864b4ed27de3184dee6f9864b4b77
  | 6, 2, 5 => 0x2317b9c6618ed2dda668c5864b4ed2dcb0799a316192d3b4d92dde317b9864b4ed2dc3178c6067b9e96192d3b5e317b9864b4ed2dcaa7002317b9865c0d42dd80099a316192d3b4b768c5ee6192d3b4b7115e667b9864b4ed2dc4d78c5ee6192d3b4b7059e317b9864b4ed2e8b77966317b9864b4ed2dde4f8c5ee6192d3b4b778c5ee6d92d3b4e22ddc008c60b7b9863b44d6
  | 6, 2, 6 => 0x8c5ee6192d3b4b71d9e317b9864b50b3b4b77976317b9864b4ed2ddc008c5864b4b71941f68c5ee6197f4b4ed2dde317b9864b4ed2dc7878c5ee6192d3b4b702dc007b9864b4ed04c0d6002666192d488ed2dda317b9eb6192d3b4b77926317b9864b4ed195e497b9864b4ed2dca878c5ee671865d92d3b5e3182d864b4ed2dc9f78c5ee619664b5222dde317b9864b4ed2dc117
  | 6, 2, 7 => 0x8c5ee6192d474ed2dde317b9864b5213b4b778c5ee619614b4ed2dde667b9865d92d3b4b778c5ee6192d3b413035e668c5864b5223b4b778c5ee6192d3b4d42dde317b9864b4ed2dc3a7002317b9cf4b4ed2dd8008c5ee4b4b71943568c61d7b9865c0ed2dde317b9864b4ed2dc247926317b9865f12d3b5e317b9865412d3b48b7002317b9864b4ed031a498c5ee6192d3b4967
  | 6, 2, 8 => 0x8c60b7b9864b4ed259e317b9a94b4ed350b778c5ee75d2d464ed2dde317b9864b4ed2dc7478c5ee6f92d3b4d92ddc00999864b4ed2dc9f68c5ee6192d434ed375e317b9864b4ed344b77939ee6192d3b4dd2ddc00999864b4ed2dc1f60000099a496192d3b563182dee6192d3b46578c5ee619644b4ed2ddc00999864b4ed2dc3568c5f27b9864b4ed2dde31819ee6192d3b4b77
  | 6, 2, 9 => 0x8c5ee6192d3b4c92dde317b9cf4b5223b4b778c5ee619704b4b7205e31865ee6192d3b4b7799a316192d3b4b70d5c0000266618ed2dc4d5002317b98659ced2dda317b9d76192d3b4b77002317b9864b4ed0358008c5ee6b5864b4b76966498c5ee6192d3b5c00999ee4b4ed2dc356999ee6192d3b4dd2dde4f926317b9864b4ed78c5ee6192d490ed2ddc00999864b4ed2dc816
  | 6, 2, 10 => 0x8c5ee6192d3b4b722de648c5ee6192d3b4b7799a316192d3b4b7205e317b9864c12d3b4b778c5ee619324b4ed2dde317b9864b4ed2dca37002317b9b04b4ed2dda31849864b4ed388b778c5ee6192d3b4b71e9c008c5ee6d1864b4b7699a316192d3b4b727de317b9865212d474ed78c5ee6192d3b4e02dde668c5864b4ed2dc1f700266926316192d3b5a317b9864cd2d3b4b77
  | 6, 2, 11 => 0x8c5ee70d864b4ed2dde317b9865152d3b4b778c5ee6192d3b4b72ade317b9864b4ed2dc4079de317b9864b4ed2dde317b9956192d3b4b778c5ee6194a4b4ed2dde4f8c60b7b9864b4ed78c5ee6192d3cced2ddc008c61d6191d3b4b76976498c5ee6192d3b5e317b9864b4ed2dcad7002668c5863b4b71358000026682d864b4ed58c5ee6192d3b4b7161e317b9864b4ed2dc617
  | 6, 2, 12 => 0x2317b9864b4ed05d800959ee619223b4b76999ee6192d498ed2ddc006192d3b4b707c136926317b9864b51d3b5e317b9864b4ed2dc157999ee6192d3b4b72a1e317b9a06192d3b4b779d2667b9864b4ed2dde317b9864b4ed2dc4d7926317b9864b4ed351c0099a3182d864b4ed6
  | 7, 0, 0 => 0x926317b9864b4ed2dde317b9864b5153b4b7795a317b9864b4ed2dde3189dee6192d3b4b778c6137b9864b4ed2ddc008c5ee6192d3b47468c5ee619704b4ed2dde317b9e96192d3b4b778c5ee691864b4ed2dde317b9865412d3b4b778c5ee6192d464ed2dde317b9864b4ed2dca87002317b92d3b4b70d5a317b9864b4ed374b77002316192d3b4b707da317b9865d92d3b4b77
  | 7, 0, 1 => 0x8c5ee6192d3b4b707dc00926317b9864b4ed68c5ee6192d3b4b70d5e317b9864b5223b4b778c5ee6192d3b4d92ddc008c5ee6192d3b4b768c61d7b9864b4ed2dde317b9864b4ed2dc137001ee6192d3b4b704da317b9be6192d3b4b7799a317b9864b4ed2ddc00999ee6192d3b4b76002317b9864b4b7195a3182dee6192d3b4b778c5ee6192d3b4e22dde317b9865ed2d3b4b77
  | 7, 0, 2 => 0x8c5ee6192d3b4b7135e317b9864b4ed2dc8b78c5ee75d864b4ed2dde317b9864b4ed2dc7478c5ee6192d474ed2dde317b9864b4ed350b77976317b9864b4ed2ddc0099a316192d3b4b7693e317b9864b4ed2ddc00002666192d3b4b758c5ee6192d3b4b7259e317b9864b4ed2dc6570023182dee6192d3b58008c5ee618ed2dc4d68c5ee6192d3b4b7205e317b9864b4ed2dc9f7
  | 8, 0, 0 => 0x8c5ee6192d3b4b76
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fff800000003f007fc0000038e0703f0000001e0f3c00003fe1f0c30000071f8fc0000000ff803f000000007fff
  | 0, 1 => 0x3f007fc0000038e0703f000e001e0f3c0001ffe1f0c3000fc71f8fc0000fc0ff803f000fc0007fff00003fffffff
  | 0, 2 => 0x703fe1f0c303f0071f8fc003f000ff803f03f000007fff000fffffffff000fc01e0f3c000fc000000000003fff8000
  | 0, 3 => 0x3f03fffffff03f0001e0f3c03f00000000000003fff800000003f007fc0000038e0703f038e001e0f3c0380001e0f3c
  | 0, 4 => 0xe38e001e0f3ce38e001e0f3ce38e00000f3c1c71c00070c3ffffc0000fc0ffffc000003f03ffffffffff03ffc0000000
  | 0, 5 => 0x3f007fc000003f007fc0000000007fc0000038e0703f000038e0703f000038e0703f00000000703fe38e001e0f3c
  | 0, 6 => 0xffffffffffffffffffffffffffffc0007fffffffc0000000fff000000000fc0fc0000000fc0fc000000000003f007fc0
  | 0, 7 => 0xe38e001e0f3ce38e001e0f3ce38e001e0f3ce38e001e003c1c71c0e18003ffffc01f8000fffffffffffffff000000000
  | 0, 8 => 0x3fff800000003fff8000000000ff8000000000e0703f000038e0703f000038e0703f000038e0703f000000e0003f
  | 0, 9 => 0xffffffffffffffffffffffffffffc0ff803fffffc0000000fff000000000fc0fc0000000fc0fc000000000003fff8000
  | 0, 10 => 0xe38e001e0f3ce38e001e0f3ce38e001e0f3ce38e001e0f001c71c70180c0ffffc0fffffffffffffffffffff000000000
  | 0, 11 => 0x3fff800000003fff80000000071f8000000007007fc000003f007fc000003f007fc000003f007fc0000007000fc0
  | 0, 12 => 0xffffffffffffffffffffffffffffc71f8fc0ffffc0000000fff000000000fc0fc0000000fc0fc000000000003fff8000
  | 0, 13 => 0x3fe1800000003f0070c0000038e07003ffffc7ff8fff000007ff8000ffffc71ffffffffffffffffffff000000000
  | 0, 14 => 0x1ff0000000001c7fffffffff1c71ffffffff1c71ffe1f0c31c71c00000001c70000000001c0fc00000001c01c0000000
  | 0, 15 => 0xffffffffffc3fffffffff0ffffffffe1ffff1ff1ffffffff
  | 1, 0 => 0xe0003f00000000703f0380001e0f3c000e001e0f3c0000001e0f3c00000000003c000000000000
  | 1, 1 => 0x7fc00380001e0f3c000e001e0f3c0000001e0f3c000000000f00000000000000000000000000000000000000
  | 1, 2 => 0x1e0f3c0000001e0000000000000000000000000000000000000000000000000f3c000000000f0000000000003c
  | 1, 3 => 0xe00e00000000e000000000000000001e0f3c0000001e0f000000001e003c0000001e00000380001e0f3c000e001e0f3c
  | 1, 4 => 0xe00e001e0f00e00e001e003ce00e001e0000e00e00000f3ce00e00000f00e00e0000003ce00fc0000000e00e001e0f3c
  | 1, 5 => 0xe380001e0f00e380001e003ce380001e0000e38000000f3ce38000000f00e3800000003ce380001e0f3ce38000000000
  | 1, 6 => 0xe38e001e0f3ce38e001e0f00e38e001e003ce38e001e0000e38e00000f3ce38e00000f00e38e0000003ce38e00000000
  | 1, 7 => 0xffffc01e0ffcffffc01e0f3fe3fe3fffffffe3fe001e0f3ce3f000000000e38fffffffffe38fc01e0f3ce38e3fffffff
  | 1, 8 => 0xfffe001e0f3cff8fc01e0f3c000000ff8000ffffc01f8f3cffffc01e7fffffffc01e0f3cfffe001e0f3cff8fc01e0f3c
  | 1, 9 => 0xffffc71f8ffcffffc01e0f3cfffe001e0f3cff8fc01e0f3c0000071f8000000007000fc0ffffc0ff8f3fffffc01e0f3c
  | 1, 10 => 0x3800703c000038007000000000000000000000000000000000000000000038000000
  | 1, 11 => 0x3c000fc0000000000000000000000000000000000038e07000000038e0003c000038e00000000000000000
  | 1, 12 => 0x3c000000000000000038e0000000003800700000000000003c000000000000000038e00000000038007000
  | 1, 13 => 0x3fffffff00003fe1f0ff000038e0703f000038e07000000038e0003c000038e0000000003800703c000038007000
  | 1, 14 => 0x1c71ffe1f0ff00003fe1f03f00003fe070fffffff8fff03ffffff8e07fff03f03fffffff03f000000000000fffffffff
  | 1, 15 => 0x38e0703f000038e0703f000038e0703fe38e381e7f3ce38e001e0f3ce38e001e0f3ce38e001e0f3c000038007f00
  | 2, 0 => 0x38e0703fe38e38fe0f3ce38e001e0f3ce38e001e0f3ce38e001e0f3c000038fe0000000038e07f3f000038e0703f
  | 2, 1 => 0xe38000000000e00e38e0703fe38e001e0f3ce38e001e0f3ce00e00000000000038fe703f000038e0703f000038e0703f
  | 2, 2 => 0xe38e38fe7f3fe38e38e0703fe38e001e0f3ce38e00000000e38038e0703fe38e001e0f3c
  | 2, 3 => 0xf00000fc000000000000000000000000000000000003f00700000003f000f0000003f000000000000000000
  | 2, 4 => 0xf0000000000000000003f000000000038007000000000000f0000000000000000003f000000000038007000
  | 2, 5 => 0x3fffffff00003fe1ffc300003f007fc000003f00700000003f000f0000003f000000000038007f00000038007000
  | 2, 6 => 0x1c71ffe1ffc300003fe1ffc000003fe07fc3ffffff1fffc0ffffff007fff03f03fffffff03f000000000000fffffffff
  | 2, 7 => 0xe38e001e0f3ce38e001e0f3c00003f1e000000003f007ffc00003f007fc000003f007fc000003f007fc000003f007fc0
  | 2, 8 => 0xe38e001e0f3ce00e0000000000003f1e7fc000003f007fc000003f007fc000003f007fc0e38e3f1e0f3ce38e001e0f3c
  | 2, 9 => 0xe38e3f007fc0e38e001e0f3ce38e00000000e3803f007fc0e38e001e0f3ce38000000000e00e3f007fc0e38e001e0f3c
  | 2, 10 => 0x3f007fc000003fe0703f000038e0703f00000000003c000038e0703f000038e0703f00003fe00000e38e3f1e7ffc
  | 2, 11 => 0x38e0703f000038e0703f000000000f3c00000000000000003fe07fc000003f007fc0000000000f0000003f007fc0
  | 2, 12 => 0x3f007fc0000038e0703f000000000f3c00000000000000003fe07fc000003fe0703f00003f007fc000003f007fc0
  | 2, 13 => 0x3fe07fc000003fe0703f00003f007fc0000038e0703f000000000f3c00000000000000003fe07fc000003fe0703f
  | 2, 14 => 0xfc0000000000000000000000000000000e38e3ffe7fffe38e001e0f3ce38e001e0f3ce38e001e0f3c00003fe07fff
  | 2, 15 => 0x3f000000000038e000000000001e000000000000000000003f000000000038e000000000001e0000
  | 3, 0 => 0x3ffff0c300003fff800000003fe0000000003f1e000000003f000000000038fe0000000038e000000000001e0000
  | 3, 1 => 0x3ffff0c000003ffff003ffffffff8fc0ffffffff803f03f03fffffff03f000000000000fffffffff00003fffffff
  | 3, 2 => 0x3fff800000003fff800000003fff803c00003fff800000003fff800000003fff800000003fff80001c71fffff0c3
  | 3, 3 => 0xe38e001e0f3ce38000000000e00e3fff8000e38e001e0f3ce38e001e0f3ce00e0000000000003fff8f0000003fff8000
  | 3, 4 => 0x1e000000003fff800000003fff8000e38e3fff8f3ce38e3fff8000e38e001e0f3ce38e00000000e3803fff8000
  | 3, 5 => 0x3fff800000003fe0703f000038e0703f000038e0703f0000001e003c00000000000000003ffff00000003fff8000
  | 3, 6 => 0x3ffff00000003fff800000003fe0703f000038e0703f0000001e003c00000000000000003ffff00000003fff8000
  | 3, 7 => 0xe38e001e0f3c00003ffff03f00003ffff00000003fff800000003fe0703f000038e0703f0000001e003c000000000000
  | 3, 8 => 0x3fe07fc000003f007fc000003f007fc00000001e0f00000000000000e38e3fffff3fe38e001e0f3ce38e001e0f3c
  | 3, 9 => 0x3fff800000003fe07fc000003f007fc00000001e0f0000000000000000003ffff00000003fff800000003fff8000
  | 3, 10 => 0x3fffffc000003ffff00000003fff800000003fe07fc000003f007fc00000001e0f0000000000000000003ffff000
  | 3, 11 => 0x3fff800000003f007fc0000038e0703f000000000000e38e3ffffffce38e001e0f3ce38e001e0f3ce38e001e0f3c
  | 3, 12 => 0x3fff800000003f007fc0000038e0703f00000000000000003fff800000003f007fc0000038e0703f000000000000
  | 3, 13 => 0xfc0fc01e0f3cfc0fc0000000fc0000000000fc0000000000fc0000000000fc0e00000000fc000000000000003fffffff
  | 3, 14 => 0xfc7fc0000000ffffc71f8fc0ffffc0000000ffffc0ff803fffffc0000000ffffc0007fffffffc0000000fc0fffffffff
  | 3, 15 => 0xfc0fc0000f00fc0fc0000000fc0fc0000000fc0fc000003cfc0fc0000000fc0fc0000000fc0fc0000000fc7fffe1f0c3
  | 4, 0 => 0xff8e001e0f3cff8e001e0f3cff8000000000fc0fc01e0f00fc0fc01e003cfc0fc01e0000fc0fc0000000fc0fc0000f3c
  | 4, 1 => 0xfc0ff8e00000fc0fc0000000fc0ff8007000fc0fc0000000ff8fc01e0f3cff8fc0000000ff8e001e0f3cff8e001e0f3c
  | 4, 2 => 0xff8ff8fe7f3fff8fc01e0f3cff8fc0000000ff8e001e0f3cfc0ff8e0703ffc0fc0000000fc0038e0703ffc0000000000
  | 4, 3 => 0xff8fc0000000ff8e001e0f3cfc0fff007fc0fc0fc0000000fc003f007fc0fc0000000000fc0fff000000fc0fc0000000
  | 4, 4 => 0xfc0fffff8000fc0fc0000000fc003fff8000fc0000000000fc0fffe07ffffc0fc0000000ff8fff1e7ffcff8fc01e0f3c
  | 4, 5 => 0xfc0fffffffc0fc0fc0000000fc0ffffff03ffc0fc0000000ff8fffff8f3cff8fc01e0f3cff8fc0000000ff8e001e0f3c
  | 4, 6 => 0xffffc0ff803fffffc0000000ffffc0007fffffffc0000000fff03ffffffffff0001e0f3cfff000000000fc0fc0000000
  | 4, 7 => 0xfff00000003cfff000000000fff000000000fff000000000fff1ffe1f0c3fff1c0000000ffffc71f8fc0ffffc0000000
  | 4, 8 => 0xfff0001e0f00fff0001e003cfff0001e0000fff000000000fff000000f3cfff000000f00fff000000000fff000000000
  | 4, 9 => 0xfff038e0703ffff000000000fff038e00000fff000000000fff038007000fff000000000fffe001e0f3cfffe00000000
  | 4, 10 => 0xfffe00000000fff03f007fc0fff000000000fff03f000000fff000000000fffe38fe7f3ffffe001e0f3cfffe00000000
  | 4, 11 => 0xfffe001e0f3cfffe00000000fff03fff8000fff000000000fff03fe07ffffff000000000fffe3f1e7ffcfffe001e0f3c
  | 4, 12 => 0xffffc0007fffffffc0000000fff000000000fff03fffffc0fff000000000fff03ffff03ffff000000000fffe3fff8f3c
  | 4, 13 => 0xffffc0000f00ffffc0000000ffffc000003cffffc0000000ffffc0000000ffffffe1f0c3ffffc71f8fc0ffffc0ff803f
  | 4, 14 => 0xfffff8e0703ffffff8e00000fffff8007000ffffc01e0f3cffffc01e0f00ffffc01e003cffffc01e0000ffffc0000f3c
  | 4, 15 => 0xfffffffff03fffffffff8f3cffffffff8000ffffffe07fffffffff1e7ffcffffff007fc0ffffff000000fffff8fe7f3f
  | 5, 0 => 0xffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x926020800000904130400000822110c00000926130c000000000000000001040200000000220008000000001104
  | 0, 1 => 0x49b04374400025862311d000e092e171c0001d240a041000d830c8640000b406a80190006c000355500000926130c
  | 0, 2 => 0x7024814082036005150a8002d000b3002a01b0000059a6000fdb6eb75d000fdb6eb75d000fd248a45100091b6e8208
  | 0, 3 => 0x3f02db75bae03f02db75bae03f0249148a202402db7020801202d045b84009028a2512e038e093e1f3c038009361b2c
  | 0, 4 => 0x618e092e1f3c618609261f3c618600001d340c30c00060c3492480000cc024924000003303ffffffffff03fff6d9ecf3
  | 0, 5 => 0x49249b047fc4492489047fc4492480007dc4249268a2713f24925862713f24924822713f249240007137638609361f3c
  | 0, 6 => 0x6dbfdb6effff6db6c9267fff6db6c0007df76db6c0006cf36db0000048a26c0fd248a4516c06c00024514924ad047fc4
  | 0, 7 => 0xa38a093e1b3ca28e093e173ca28a093e133ca28a003a0038145140c180039249001980006ff6edb77fff6ff0249148a2
  | 0, 8 => 0x92491bff8208924909ff8208924900fb8008249240e2713f249268e2513f249258e2313f249248e2113f249240e2003b
  | 0, 9 => 0xb6dfdbffb77fb6db49ff933fb6db40fb803bb6db40d98033b6d000910022b40fd248a451b40b4048801192492dff8208
  | 0, 10 => 0xc38c093e1f2cc30e093e1f1cc30c093e1f0cc30c011c0e001861860180c0ffffc0fbfdffb7fb6dffdbbfb7f0249148a2
  | 0, 11 => 0x92491f7f820892490f3f82089249071d8200492487047fc44924af045fc449249f043fc449248f041fc4492487040ec0
  | 0, 12 => 0xdb6fdf7fbfdddb6d8f3f9fccdb6d871d8ec0db6d86198cc0db6004110880d80fd248a451d80d8208844092492fbf8208
  | 0, 13 => 0x104136c180000820b60060c0041070c06003ffffc7ff8efb924907ff8208ffffc71dfff7dbfdafbfdfeedbf0249148a2
  | 0, 14 => 0x1ff0249148a21c7fffeff7df1c71ffe7f3cf1c71f6c1e0c31c71f6c1e0c31c70248140821c0fd248a4511c01d240a041
  | 0, 15 => 0x208000000020200200000010000008220008000008001104df7df7ddeec3befbf6fbe0fb7df7f6c1fdf71ff1fff7fbef
  | 1, 0 => 0x9040200249248e2113f24924822713f238209361b3c208e092e173c20820926133c20820822113c208200000030
  | 1, 1 => 0x492489047fc4438409361f2c410e092e1f1c410409261f0c410409041f04410400000c00410000000800400400000400
  | 1, 2 => 0x8208093e130c8208093e0208820800180000820000100000800800080000618609261f3c410409261f0c20820926133c
  | 1, 3 => 0xe00e00080410e00000000000e38e093e1f3cc30c093e1f0ca28a093e133c8208093e130c8388093e1b2c820e093e171c
  | 1, 4 => 0xe30e093e1f1ce28e093e173ce20e093e0618e18e092e1f3ce10e090c1f14e08e082a153ce00fd248a451e00e092e171c
  | 1, 5 => 0xe38c093e1f2ce38a093e1b3ce388093e0a28e38609361f3ce38409141f24e3820832193ce38009361b2ce38000100820
  | 1, 6 => 0xe38e093e1f3ce38e093e1f3ce38e093e1f3ce38e093e0e38e38e093e1f3ce38e091c1f34e38e083a1d3ce38e00180c30
  | 1, 7 => 0xebae893e1ffce79e493e1f3fe3fe2dbf5fbee3fe2dbf5fbee3f0249148a2e38fdb7ebf7de38fdb7ebf7de38e093e1f3c
  | 1, 8 => 0xf7de09bf1f3ef78f497e9f3d924909ff8208f3cf093f9f3cefbec93e7fffefbec93e7fffefbe093e5fbeef8ec93e3f7d
  | 1, 9 => 0xfbef8f3f9ffcfbef8f3f9ffcfbee0d3f1fbcfb8f8b3e9f7c92490f3f820849248f041fc4f7df49ff9f3ff7df49ff9f3f
  | 1, 10 => 0x2080000000001040000020823822713c000038007104000030006000000020004000000010002000000038000000
  | 1, 11 => 0x24825862313d240fd248a451240250402011240000000000000038e2710c208238e2113c000038e20008000030c00000
  | 1, 12 => 0x249278e2713f249270c06033249038e2402a249038807126249228a2513e249020804022240278e22019240278407115
  | 1, 13 => 0x249279e6733f249278e2713f249278e2713f249278e2713f249278e2713f249278e2603b249278e2713f249278c07137
  | 1, 14 => 0x3cf3fee3f1ff34d37ee3f13f2cb2fee271ffb6db78fbf13f6db6f8e27dff27f27df77bbf27f0249148a2249ffbeef77f
  | 1, 15 => 0x659278e2793f649678e2753f249279e6733fe38e393e7f3ce38e393e7f3ce38e293e5f3ce38e193e3f3c410439047f04
  | 2, 0 => 0xa49a78ea713fe38e39fe1f3ce38e39fe1f3ce38e29be1f3ce38e197e1f3c820839fe0208659679e67f3f659678e27d3f
  | 2, 1 => 0xe79020904822e49e78ea753fe78e597e3f3de78e093e1f3ce40e50482411a69a79fe733fa69a78fa713fa69278f2713f
  | 2, 2 => 0x24000000000012000000e79e79fe7f3fe79e78fa7d3fe79e79fe7f3fe79e70d86c33e79278f2793fe79e29be5f3e
  | 2, 3 => 0x49049b043f44480fd248a45148049200244048000000000000003f04730441043f041f0400003f040200000036000000
  | 2, 4 => 0x4924bf047fc44924b6006cc049203f044a8049203c00798449242d045f844920240048804804bf0426404804ba007544
  | 2, 5 => 0x4924bf267fcc4924bf047fc44924bf047fc44924bf047fc44924bf047fc44924bf046ec04924bf047fc44924be007dc4
  | 2, 6 => 0x5d75ffc5ffc75965bfc5ffc44d34ffc47fc7db6dbf1dffc46db6ff047ff74bf4bfb77fee4bf0249148a2492fff6effdd
  | 2, 7 => 0xe38e2d3e1f3ce38e1b3e1f3c82083f3e020869a6bf267ffc69a6bf047ff469a4bf047fe46926bf047fd44924bf267fcc
  | 2, 8 => 0xeb8e093e1f3ce80e92082450cb2cbf3e7fcccb2cbf1c7fc4cb24bf147fc4c92cbf0c7fc4e38e3f3e1f3ce38e3f3e1f3c
  | 2, 9 => 0xebaebf1c7ff4ebaebf3e7ffcebaeb6186cf0eba4bf147fe4ebae2d3e5fbceba0241048a0e92ebf0c7fd4eb8e9b3e3f7c
  | 2, 10 => 0x4924bf447fc424927fe6733f24927ee2713f24927fe6733f24927ce2713f24927ae2713f00003fe60208ebaebf3e7ffc
  | 2, 11 => 0x6c96fae2757f6c9278e2713f6d86db663f7d6c06d24024514924bfe67fcc4924bfc47fc44924bfe67fcc4924bf847fc4
  | 2, 12 => 0x6db4bf847fe66db27ce279bf6db62da65fbe6db0248048a26d26ffe67fdd6c96ffe6777f6d26ff447fd56d24bf047fc4
  | 2, 13 => 0x6db6ffe67fff6db6ffe67fff6db6ffc47ff76db6fee27dff6db6ffe67fff6db6f6c06cf36db4bfe67fee6db27fe67bbf
  | 2, 14 => 0x900fd248a451900912488000900000000000efbefffe7fffefbefffe7fffefbe2dbe5fbeef8edb7e3f7d6db6ffe67fff
  | 2, 15 => 0x924936d9800092403f95020092403cf3000892482dbf020892402491000090093f4c820090093aea800892091b7e8208
  | 3, 0 => 0x92493fff820892493fff820892493fff820892493fff820892493fdd820092493fff820892493efb800892493fff8208
  | 3, 1 => 0x9a69bfffe2c896597fffe20bdb6dbfff8ec8b6db7fff823b93f93fffdbae93f0249148a2924fffffb75d92493fff930c
  | 3, 2 => 0xd3493fff8a08d24d3fff8608b2cb3fff933cb2cb3fff8238b2c93fff8228b24b3fff821892493fff930c9e79ffffe2cb
  | 3, 3 => 0xf3ce2dbf1f3cf3c024910820f24f3fff8618f38f1b7e9f3cf38e093e1f3cf00f12488410d34d3fff9f0cd34d3fff8e08
  | 3, 4 => 0x92493ffff30c92493fffc20892493fffa208f3cf3fff9f3cf3cf3fff8e38f3cf3fff9f3cf3cf36d98c30f3c93fff8a28
  | 3, 5 => 0xb6493fff8208b49b7feef33fb49b7aeaf13fb49278e2713fb68b5b7eb33db40b5248a01192493ffff30c92493fffe208
  | 3, 6 => 0xb6d93ffff32eb6d93fffc22ab6d27ff7733fb6d27cf3713fb6da2dbf533eb6d024914022b64b7ffff31db64b7fffa219
  | 3, 7 => 0xf78f5b7ebf3db6db7ffff33fb6db7ffff33fb6db7fffe23bb6db7ffff33fb6db7efbf13fb6db7ffff33fb6db76d9e033
  | 3, 8 => 0xd92dbfeeffccd92dbf4cffc4d924bf047fc4db0d9b7ebf4cd80d9248a440f7df7fffff3ff7df7fffff3ff7de2dbf5f3e
  | 3, 9 => 0xdb693fffca88db64bff77fccdb64bf957fc4db6c2dbf5f8cdb6024914880da4dbffff74cda4dbfffa648da493fff8208
  | 3, 10 => 0xdb6dbfffffccdb6dbfffffccdb6dbfffeec8db6dbfffffccdb6dbfddffc4db6dbfffffccdb6db6d9ecc0db693ffffb8c
  | 3, 11 => 0xfe4fffffa659fd2fff4cffd5fc9ffaeaf57ffc0fd248a451fbefbffffffcfbefbffffffcfbee2dbf5fbcfb8f9b7ebf7c
  | 3, 12 => 0xffffffffeefbffffffddfff7fffffefbfdfffffff6d9ecf3fff93fffcaaafff4bf957fe6fff27cf379bffff0249148a2
  | 3, 13 => 0xfc0fdb6eb75dfc0fd248a451fc0912488000fc0492002440fc0250402011fc0e00080410fc0000000000ffffffffffff
  | 3, 14 => 0xfc7ff6c9e4d3ff6fd75daed1ff6fd659acd1fedfd2fba47bfedfd2d9a473fdbfd248fdf7fdbfd248ecf3fc0fdb6eb75d
  | 3, 15 => 0xfd0fdb4cbf55fd0fd248ac51fc0fdb4ca651fc8fda6ab57dfc8fd248a471fc0fda6aa459fc0fda48b555fc7ff6c9e4d3
  | 4, 0 => 0xff8e597e3f3dff8e093e1f3cff8000100820ff0fdb7ebf5dfe8fdb7eb77dfe0fdb7ea659fe0fd258a451fd8fdb6ebf7d
  | 4, 1 => 0xfc0ffaeaa459fc0ff2c8a451fc0ffa48f555fc0ff248e451ff8fdb7ebf7dff8fd258ac71ff8f1b7e9f3cff8e9b3e3f7c
  | 4, 2 => 0xff9ffbfeff7fff9ffbfeff7fff9ff2d8ec73ff9e29be5f3efc9ffaeaf57ffc9ff2c8e473fc9278e2713ffc9020804022
  | 4, 3 => 0xffaff658ecf1ffae2d3e5fbcfd2fff4cffd5fd2ff648ecd1fd24bf047fc4fd2024004880fc0fff4ca651fc0ff648a451
  | 4, 4 => 0xfe4fffffa659fe4ff6d9a451fe493fff8208fe4024910000fdbfffeefffffdbff6c8ecf3ffafff7efffdffafff7efffd
  | 4, 5 => 0xff6fffffffddff6ff6d9ecd1fedffffff77ffedff6d9e473ffcfffffbf7dffcfffffbf7dffcff6d9ac71ffce2dbf1f3c
  | 4, 6 => 0xfffb64fbc8bbfffb64d9c8b3fff6e4917df7fff6e4916cf3fff02db75baefff02db75baefff0249148a2fffff6d9ecf3
  | 4, 7 => 0xfff22cb359befff2249148b2fff02cb348aafff02c9159a6fff1f6d1e8e3fff1f6d1e8e3fffda79dcee2fffda699cce2
  | 4, 8 => 0xfffc2dbf5faefffa2dbf5bbefff82dbf4aaafff8249948a2fff62db75fbefff42d955fa6fff424914ca2fff02d954aa2
  | 4, 9 => 0xfff27cf379bffff274d168b3fff03cf348aafff034d148a2fff03c9179a6fff0349168a2fffe2dbf5fbefffe24994cb2
  | 4, 10 => 0xfffeb6996cf2fff4bf957fe6fff4b6916ce2fff03f954aa2fff0369148a2fffe7dff7fbffffe7dff7fbffffe74d96cb3
  | 4, 11 => 0xffff3fffdfbeffff36d9ccb2fff93fffcaaafff936d9c8a2fff6fff77ffffff6f6d16cf3fffebfbf7ffefffebfbf7ffe
  | 4, 12 => 0xfffff6d9fdf7fffff6d9ecf3fffff6d9ecf3fffdbfffffeefffdb6d9ece2fffb7ffffbbffffb76d9e8b3ffff3fffdfbe
  | 4, 13 => 0xffffffddfff7ffffffddeef3fffffefbfdfffffffefbecfbfffffed9fdf7fffff6d9ecf3fffff7ddeef3fffff6fbecfb
  | 4, 14 => 0xfffffefbfdfffffffefbecfbfffffed9fdf7ffffffffffffffffffffffffffffffffffffffffffffeefbffffffffffff
  | 4, 15 => 0xffffffffffffffffffffffffffffffffeefbffffffffffffffffffffffffffffffddfff7ffffffddeef3ffffffffffff
  | 5, 0 => 0xffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 641 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 641 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 641 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 641 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_c0 : span (Z 2) 9 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 32 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok z3_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c2 : span (Z 3) 21 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 85 → Z 3 i = true := span_ok z3_c2
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 85 → Z 3 i = true := range_split z3_m0_0 z3_b2
private theorem z3 : ∀ i, 0 ≤ i → i < 85 → Z 3 i = true := z3_m1_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 32 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok z4_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c3 : span (Z 4) 32 96 = true := by decide +kernel
private theorem z4_b3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok z4_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c4 : span (Z 4) 32 128 = true := by decide +kernel
private theorem z4_b4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok z4_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c5 : span (Z 4) 32 160 = true := by decide +kernel
private theorem z4_b5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok z4_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c6 : span (Z 4) 32 192 = true := by decide +kernel
private theorem z4_b6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok z4_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c7 : span (Z 4) 32 224 = true := by decide +kernel
private theorem z4_b7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok z4_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c8 : span (Z 4) 32 256 = true := by decide +kernel
private theorem z4_b8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok z4_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c9 : span (Z 4) 32 288 = true := by decide +kernel
private theorem z4_b9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok z4_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c10 : span (Z 4) 32 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok z4_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c11 : span (Z 4) 32 352 = true := by decide +kernel
private theorem z4_b11 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok z4_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c12 : span (Z 4) 32 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok z4_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c13 : span (Z 4) 32 416 = true := by decide +kernel
private theorem z4_b13 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok z4_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c14 : span (Z 4) 32 448 = true := by decide +kernel
private theorem z4_b14 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok z4_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c15 : span (Z 4) 32 480 = true := by decide +kernel
private theorem z4_b15 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok z4_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c16 : span (Z 4) 32 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok z4_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c17 : span (Z 4) 32 544 = true := by decide +kernel
private theorem z4_b17 : ∀ i, 544 ≤ i → i < 576 → Z 4 i = true := span_ok z4_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c18 : span (Z 4) 32 576 = true := by decide +kernel
private theorem z4_b18 : ∀ i, 576 ≤ i → i < 608 → Z 4 i = true := span_ok z4_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c19 : span (Z 4) 32 608 = true := by decide +kernel
private theorem z4_b19 : ∀ i, 608 ≤ i → i < 640 → Z 4 i = true := span_ok z4_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c20 : span (Z 4) 32 640 = true := by decide +kernel
private theorem z4_b20 : ∀ i, 640 ≤ i → i < 672 → Z 4 i = true := span_ok z4_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c21 : span (Z 4) 17 672 = true := by decide +kernel
private theorem z4_b21 : ∀ i, 672 ≤ i → i < 689 → Z 4 i = true := span_ok z4_c21
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 4 i = true := range_split z4_b16 z4_b17
private theorem z4_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 4 i = true := range_split z4_b18 z4_b19
private theorem z4_m0_10 : ∀ i, 640 ≤ i → i < 689 → Z 4 i = true := range_split z4_b20 z4_b21
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 689 → Z 4 i = true := range_split z4_m1_4 z4_m0_10
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 689 → Z 4 i = true := range_split z4_m3_0 z4_m2_2
private theorem z4 : ∀ i, 0 ≤ i → i < 689 → Z 4 i = true := z4_m4_0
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
private theorem z5_c8 : span (Z 5) 32 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok z5_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c9 : span (Z 5) 32 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok z5_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c10 : span (Z 5) 32 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok z5_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c11 : span (Z 5) 32 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok z5_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c12 : span (Z 5) 32 384 = true := by decide +kernel
private theorem z5_b12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok z5_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c13 : span (Z 5) 32 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok z5_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c14 : span (Z 5) 32 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 480 → Z 5 i = true := span_ok z5_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c15 : span (Z 5) 32 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 512 → Z 5 i = true := span_ok z5_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c16 : span (Z 5) 32 512 = true := by decide +kernel
private theorem z5_b16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok z5_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c17 : span (Z 5) 32 544 = true := by decide +kernel
private theorem z5_b17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok z5_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c18 : span (Z 5) 32 576 = true := by decide +kernel
private theorem z5_b18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok z5_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c19 : span (Z 5) 32 608 = true := by decide +kernel
private theorem z5_b19 : ∀ i, 608 ≤ i → i < 640 → Z 5 i = true := span_ok z5_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c20 : span (Z 5) 32 640 = true := by decide +kernel
private theorem z5_b20 : ∀ i, 640 ≤ i → i < 672 → Z 5 i = true := span_ok z5_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c21 : span (Z 5) 32 672 = true := by decide +kernel
private theorem z5_b21 : ∀ i, 672 ≤ i → i < 704 → Z 5 i = true := span_ok z5_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c22 : span (Z 5) 32 704 = true := by decide +kernel
private theorem z5_b22 : ∀ i, 704 ≤ i → i < 736 → Z 5 i = true := span_ok z5_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c23 : span (Z 5) 32 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok z5_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c24 : span (Z 5) 32 768 = true := by decide +kernel
private theorem z5_b24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok z5_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c25 : span (Z 5) 32 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok z5_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c26 : span (Z 5) 32 832 = true := by decide +kernel
private theorem z5_b26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok z5_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c27 : span (Z 5) 32 864 = true := by decide +kernel
private theorem z5_b27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok z5_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c28 : span (Z 5) 32 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok z5_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c29 : span (Z 5) 32 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 960 → Z 5 i = true := span_ok z5_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c30 : span (Z 5) 32 960 = true := by decide +kernel
private theorem z5_b30 : ∀ i, 960 ≤ i → i < 992 → Z 5 i = true := span_ok z5_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c31 : span (Z 5) 32 992 = true := by decide +kernel
private theorem z5_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 5 i = true := span_ok z5_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c32 : span (Z 5) 32 1024 = true := by decide +kernel
private theorem z5_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 5 i = true := span_ok z5_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c33 : span (Z 5) 32 1056 = true := by decide +kernel
private theorem z5_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 5 i = true := span_ok z5_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c34 : span (Z 5) 32 1088 = true := by decide +kernel
private theorem z5_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 5 i = true := span_ok z5_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c35 : span (Z 5) 32 1120 = true := by decide +kernel
private theorem z5_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 5 i = true := span_ok z5_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c36 : span (Z 5) 32 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 5 i = true := span_ok z5_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c37 : span (Z 5) 32 1184 = true := by decide +kernel
private theorem z5_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 5 i = true := span_ok z5_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c38 : span (Z 5) 32 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 5 i = true := span_ok z5_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c39 : span (Z 5) 32 1248 = true := by decide +kernel
private theorem z5_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 5 i = true := span_ok z5_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c40 : span (Z 5) 32 1280 = true := by decide +kernel
private theorem z5_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 5 i = true := span_ok z5_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c41 : span (Z 5) 32 1312 = true := by decide +kernel
private theorem z5_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 5 i = true := span_ok z5_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c42 : span (Z 5) 32 1344 = true := by decide +kernel
private theorem z5_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 5 i = true := span_ok z5_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c43 : span (Z 5) 5 1376 = true := by decide +kernel
private theorem z5_b43 : ∀ i, 1376 ≤ i → i < 1381 → Z 5 i = true := span_ok z5_c43
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 5 i = true := range_split z5_b18 z5_b19
private theorem z5_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 5 i = true := range_split z5_b20 z5_b21
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 5 i = true := range_split z5_b26 z5_b27
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 5 i = true := range_split z5_b28 z5_b29
private theorem z5_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 5 i = true := range_split z5_b30 z5_b31
private theorem z5_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 5 i = true := range_split z5_b32 z5_b33
private theorem z5_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 5 i = true := range_split z5_b34 z5_b35
private theorem z5_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 5 i = true := range_split z5_b36 z5_b37
private theorem z5_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 5 i = true := range_split z5_b38 z5_b39
private theorem z5_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 5 i = true := range_split z5_b40 z5_b41
private theorem z5_m0_21 : ∀ i, 1344 ≤ i → i < 1381 → Z 5 i = true := range_split z5_b42 z5_b43
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m0_18 z5_m0_19
private theorem z5_m1_10 : ∀ i, 1280 ≤ i → i < 1381 → Z 5 i = true := range_split z5_m0_20 z5_m0_21
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1381 → Z 5 i = true := range_split z5_m2_4 z5_m1_10
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1381 → Z 5 i = true := range_split z5_m4_0 z5_m3_2
private theorem z5 : ∀ i, 0 ≤ i → i < 1381 → Z 5 i = true := z5_m5_0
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
private theorem z6_c22 : span (Z 6) 12 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 716 → Z 6 i = true := span_ok z6_c22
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 716 → Z 6 i = true := range_split z6_m0_10 z6_b22
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 716 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 716 → Z 6 i = true := range_split z6_m3_0 z6_m2_2
private theorem z6 : ∀ i, 0 ≤ i → i < 716 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 16 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := z7_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 1 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok z8_c0
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_b0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_full : Lower dom_63 roots_63 goal_63 9 := S_full.noCircuit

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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18445899635894298752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894298752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18445899635894298752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107535__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18445899635894298752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18445899635894298752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107535__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107535__k10

theorem PEqualNP.Outside.V_meta_107535__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674331453169908180668383232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107535__k10.Seven.upper, PEqualNP.Outside.V_meta_107535__k10.Seven.lower⟩
