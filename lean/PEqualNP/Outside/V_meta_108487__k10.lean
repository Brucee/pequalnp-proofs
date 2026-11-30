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

namespace PEqualNP.Outside.V_meta_108487__k10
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
def goal_63 : Nat := 0xfffffffafffcf000fffffffafffcf000fffffffafffcf000fffffffafffcf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 20), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (32, 33), (32, 36), (32, 40), (32, 48), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 16, 16, 17, 17, 17, 17, 32, 32, 32, 32, 34, 34, 34, 34]
def r2sG : List Nat := [33, 18, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 20, 24, 48, 19, 21, 25, 49, 33, 36, 40, 48, 35, 38, 42, 50]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 34
  | 3 => 318
  | 4 => 1273
  | 5 => 1947
  | 6 => 941
  | 7 => 51
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf71252a3f2c5c5b4ed8275c6eaf650f6e2ac3f7ad9bd15fcd7ca8c17d19a82f5ce54c2f5ce4f4a67cd7485dec4e90b4fc4435c10bcf8872aafe27afca4f5981d976ecc4984ef18b977b5fadd6617a61c614b6784579ec314527bf83f526edd1c457dda4d413d8ed53889a9e5209e9d16188ba6441594120414596b4f0b02058c0a6f2e3a082610e5
  | 3, 0 => 0x2a1906e5298f55ac2840b3132838f2f22806f230277d54e02768e40a26787b1123f074a5229b43242269670c221b518e21ad845820cf7fb61fcc84121f090faa1ef3155c1ee895d81e4dd2e91e26b4e91de5fb2a1b53f2191ad94fb51a93da9c19ebcfa519b1553b18e786ea18d453b11714111515e063e81598fa5814e6f19e14a39a4814276dd913a9ab18133cacfa12a364111172c8611129490810e26d841085e6380ee2e21c0c22dc0b0c027dc20bae158d0b6833600af7812c0a4fdf9d0a07644c09fa071b0952173608b7621e086d8926083b3139078ae2f5074c460207430fa5071726d105a826ea051751ac0476f6c1039fbfc7029cc42300ed7a59
  | 3, 1 => 0x5b597eb35aea41d75abd92a75a9a379c5a51142e58c523d356ce5e2955fa2f3752eca6f352af88f2503321d0502e4c414fc358644facb8794ef0a4424e7eb7d34e77ddd04e6f5f574de8bff64dc084634d3539e74c9a72a04b96eed44a2dd7114a27e0f04a1f6a6d499cdba148efd80b4876d26c4766a5c3474a61e546bbc55a469212c644d6cf3144a7fa1f437cd49b4323a00441aef8cc4133d8f740ff92d8402e533f4020235d3f1d4c0d3c5eb3123c3e60653ac630233912e6ec3904883437a7b83236d9f49c35c81820354497923491afe7331023d7323af2f2302cbe482fff6b702fe087db2eea40ba2ce62fdd2c8455532aeacb7b2a4efee32a20b12d
  | 3, 2 => 0x92a31da091fc9fc99164f83b914add29905f4f9f8fcee8408f6b1a828e69309e8d65eb9a8d2ff14b8cf7cfe58c7bae008acff0458aaadd9388a312b9882cb2a687fc721187944f0d87700fde86ff5d1b8627751d8582d95e8431772a83fb5a0683add7f98323f8767fcd1e457f6aae2e7decd66d7d5d5fb37c60e3c87abb5460792a093c78ac0b3a7858fa7d77f616df77ae56307732dbc776d9c47374fec2d372cfb2646fa806db6dd2a70e6d584ff76bbcc8756b36438669b7313c6980d35968425d0d681dc0f36757a0df64048202636397e763103b65630f4f9c627e064f6268c61061212f685f6100985ecfb8d45e33bf205e2fc0045de672e55d05b996
  | 3, 3 => 0xcd7f6380cd43d75ecc91c09dca7bff40ca7afc59ca78784dc9f8e53dc9a75576c892525ec5bbe62fc47d4e91c2324d13bf48a6b9beef4a36bda025abbd8d7fe5bd09a627bc670f42bad223e1bac4be7bbaa02261b8f1ae39b78b7ab4b77768eab6a1234cb689d37eb52fc631b50a2621b4eb277eb4c0ae37b27c6555af5a780caec95070aea3f9ebae3e07ddad5bd135ad5176d8ac5715aeac57093babc5d3c9aac92f35aa1d7431a8d8d6b0a7e9a706a5705f7fa4e6dc6fa4dd882da401bd8ea22be98b9da263f29c7e552b9b9584f29b679ef89a02767e99f3605b98b831d397f897e297c93c849759309f96a7aafb94ade9b79378ed19933249f292d615ec
  | 3, 4 => 0xff6516ddff504445fe205161fda98fc6fc5bed47fc402cd7fa96c25bf8fb1e19f8b2dba9f8869157f82786ecf78e8489f76dc1d9f71a7a33f5f504d5f25fc258f1d34d8bf1043ff0f016bb80efbb715bef97084deec060d3ee189e5aedea46d1ed85c708ec9202d2e9a7666ae95f5c2be9499410e9237dd5e898b5e6e80a6458e73539d0e578b6e6e3aed25ce1a5150adeb7927add210507dd064b97dceccae1dcde4c0edc190fc3dacfe59ada3e01ead9f4d916d98c5f1fd9345b7ed8fd5c60d8ac7821d8a4474ad734d700d5e5fe2ad4a38d9cd45093e5d44d6253d3ee6108d27260b3d092ed62cfab7ebfcf644829ceeca936ce123ad2
  | 4, 0 => 0xc1211fd0c045a9e0bd979c70bd85d3a0bbcbba10bb96cbc0b9f4cec0b8707b20b7ea2a00b7bd8bd0b765e420b4f8bc00ae691c30aa790eb0a705bc50a6d7e070a6cd4cd0a498ed10a40ed2f09db8dff09b8b9b609a2480c098012db0970db1408dea64008c7491308ad806d08339263082f48cf08282ddb08236d60080c5f5307e7047707b82f65079cf4800787c6cf073b6af8071cf9ce067ecd6705f09b1505a826ea05487f550547e7c8052eafbb05133cd5046d0e1604440e3d0437bd99041e6e7003b1fd87038383ae03614a6e0352f1cd02fcfb7302d548cf0290414d026a706001a053e1016e18cd00da57b700d7bd1a004af4560022b480000c2dc5
  | 4, 1 => 0x190d465718fbeba218c10a8c1814264217da70851736616e171e4c7316b799a3167ce1e41645652216355afd15fa426f159a1e62156558e61523be9d14e97b3a148f66cd1483cb3414616412144a1c85144518e31437e4d0140eeee813a00de4138b3fbb13886ece137abb8d12d38daa12b6d5f212700d30126fc72711f9257911edefb9118eed191137d56711282bf1110c81bc1105c03a1101e7c310a92b671090691510306bae100ae11f0fdfbf430fb098780f9a9b160f8adb620f6f0ee40f3a3e0f0f07d7450eef54830edb1e640e87bbe40e7f82b20e3702290db47b670daeeb810d786e810d0999a60cecce6f0cc7b5450cbc65c60cad10e70c4956eb
  | 4, 2 => 0x27fc06fa2720479526bdff9926a1ee7d267ef4ae267806a82670a537266b53a42644b96925b2c24e259c2a8e257edb3a255f08be254b5cac253d623d24ad80c32416b17623a6a168234d0aa022d30a8822c0239222aa0061225419d722348385222b0f7f22269bcc221b518e21ff2cce21dfee1a210bef4220e0019220bb03121fc31d6c1f7899361f487fb41f084c9f1ea2208a1e5fc9061e1b0f021dd2d4711dcdc7ed1dbfce541db088921d072a3d1cf129281ca7805f1c8c2e361c873d2f1c53c4f31c2b873e1bff68491b6edf471b0c2e1e1afc54701ade978a1abad3051a894daf1a8632581a6832431a2571f719c795251954a8391943d8a419157810
  | 4, 3 => 0x3284473e32812fd1326c67d4325ac40c320d2b7331f33ef931bcd8623182d394312ea742312799db3117db2530ec399c30a8d3cc3032c26c302cbe4830291bfa301c8a5b2f6089592f2d895d2f196c1e2eea40ba2edc30342e9e869e2e4964322e34c3e22dc686f92d8d8c732d5366e22d377d802d34397c2cd8707d2ccc34ee2cba1ce42c7d9b822bfb39952ba5b3842b718e242b5c35722b5292532b4f43f92b321ca02b2df6392b0c4bb32af091b12acf28262ace57442aadf4732a201bad2a194e1029dcaded29998841298f8b46298f55ac297dd4942942e7f52920198b28d0d93328a6cf17289f9cc9285a97e02838f2f2281514c72814a22627fcff45
  | 4, 4 => 0x40744283406d94f9405aa1b34047b856403620a0402eebcc3fa0d7f33f7dd1b93f70e6c73f691b4b3e7e6ac03e425dda3dfc4e3a3deac3013de0f0bf3dcb89a63dc9053b3d862e0b3d2ed5913d1d00853d12534b3c9cb2633c05cbd13b376d603b0adc883aa5dea439a3c316399663af398f056739024f2a38cf26403865eb7837e277243792982f37396b7636cd448436a0466f365e9f58362986e9362677cd3611d72135e7b2ec35a34ec335634ef63562f6bf354c0f593534ec983501acf234f5ce2434e4ef5334d0e68234b3ed5033e0351a338ed256338e9054337118dc336a92a63365aa76332003f3330f842032eb0e9032db85ac32c0b95832a5cbeb
  | 4, 5 => 0x4bb6d0324b5936a54b4ff71e4b44a49b4ae9db3b4adf39954ad2a0214a879aa74a7e77b84a3c63704a013e4a49ff0f9249cb89f548bca0c948ba17b148b6ea8848af748548a490d048924e6e4828d31f481e6506480d04fd47c0ce9147aa27f247a808904770f2ed4766a5c3475058bf46f5b25a46eb106b46c276f846c025d146a5157a468ff8604620553f461bb0d345ef5d3245d8329c45ae470a4579140f456eb572455fb319454ea1a445318d284519598e45010b8744f5a0464471fa224469100c4467a0ef4461b7b944618b1144599ffc44525e274444aae643abda9b438b98f8438a413d431923ef42f3c153425985bd4251db9041f872b640a4ec79
  | 4, 6 => 0x56dabce756b6daf456a6a9f7564c4c0456427f385624398656217bb7560e285a55f52b4f559c4f1855488c675526ebc8552097f05510068b5508107a54e79d9754a84ecb5369a126532ac62e532a12ec52ec5fb552d9476552ca7d345213f3eb51d983d451d53a4c51cad13451c6d07f51bc55bd5172b486512e625350f82d7150dc763350c16c7350b7e211505542555018e9c94fe9295e4fb4b1e34f9a60e14eeda6614ebdd1934eba5e574ea33c984e9c48574e8e3c2a4de771824dd499e84db29d914d93effb4d7dad714d7ab0874d716fb84d5b6c734d5009324d0cbfb94d0801414ccf069c4c7a99b44c75a75a4c218ae04c0a7d254c035c684bc625bc
  | 4, 7 => 0x62dc74a362d473516266c4d1625c16aa61ef5f4761e0bba761d76a68613e78b761384a9761212f686113493961095d9e60edbeaa60ab5001608ab4bc607f05bf5eefb7cf5eb2edc75e5ed8365e577bcc5de672e55dd1ed2e5d83efc45cfa93435ced70405cecc0725ce551e85cc528ee5c9a741c5c7e9d965c4ecf1a5c306ba75bc96f4e5bc867195b207ceb5b20133e5b0f90b95aea0b065ab5edfa5aa69d465aa655be5a98e9285a6a6e375a6965e55a3eb9b659ba5ad959b7e04159aa269e599af033596f17c75955438159462b295927943b58e2103a588194b0586aa45a58684b64585c06b3581e88ec57ffd75957d9d9a8579bcef4575b33035720fc46
  | 4, 8 => 0x7139ceda710559f770da09d57066633e7028948b700d18096fc1f9736f7b10956f7723a46f674af46f673e816f3252cb6e40e1936e3e2dfd6e3b15156e1090c56e0a6d276dd2a70e6d4cf3226d0e64c96cd918e96cae4d156c758ab66c2b55fe6c20c6ad6b9fca8d6b9db0906b62a1ae6b56f85e6b3a24966af9dc4c6ac06fce6a881bdc6999159969873eaf69436d276908b33b68d7fbf368b5060f68835fbe6880fbd9681b0f9e67f711b567e0be3d678b5f736702f1d066c422b2668dc124662ce61865e6adbf65ce2afd65bca930658cbc30654c635d65426d0f6527f66e64f1cc7364de842164700c1b6466d1c56458c1af63fcf9de63cba4e963282d65
  | 4, 9 => 0x7d92040b7d4a2a1e7d0a0e487c7371197c6a0aea7c53ff687c2195a57c1e0e4b7c01e37f7b70612e7afcb4757aec8c037ac8feeb7abbe16c7abb54607ab3afb37a9baffa7a21cc0379b48a0e799a08c4798881047938959b78d59bc678ba1c0d7852356a783c6d6277fe660177ecc2ef77d0e37d77bed80c77bd437877abfcaf77aba6b07785f77676c66b1776b7c81276a221f576959fd9762a9d0e761d45ba75f1e48575c332fa7565eff67558f76d755725c574fa3d7574ef5d8774897ef374451508741e78d073bdb0ac738cddec738725687381e2d4737b9eb47373288c736613a972de3ec372cfb26472c2620f72c215c572784c56714e3d23714b9a9d
  | 4, 10 => 0x8bcc6c4d8b5cccc28b2d1a2d8b0f98e28ab74a9f8a9137288a6d66ce89cddc8189bb5ad5899d165b894b84098905837288adfaeb886b49f2885175ac87f4d49d87def6e487d90bee87d3e2dc87c40e3087647d8f870955588700b38986f4b4ac86f37a56869a8cae864c635e85f0279c85e48a7d85b0bbc88588b2a784cbea678400855a83fb5a0683a480f6836103fd834fc77483039d9b82c041328292c9a5828489fe825b45ab8259d863825889be8210f31a81ea3f9c81e2eac7811638448104ae048030d4877ff93af97fe2d7dc7fcd1e457fba8d6d7f844db07f7744887f241d157efb61f07ef378a07e0612dc7dd4f3c17dd1f09a7db057a77d95652d
  | 4, 11 => 0x9a61a37399a06c4c998ee48c994d4f17984476e69804e56697cce12997a3035c97518bf297327cb996dcf06896ca473a96c56d8596a0bd1696938721967b59b49656ab8996486a72962da3a1961cac6b960c954295ff2bd895841bfe956a4dd195353bb2952a52439471d3c993fbd6ff93a1e83e93799f94934d37cc93257a4092e4a24b92e2b18092b94ea092aaab0092a9b70d92a31da09278e4a191a744729159ab459124f40590a9058f90829990906b451d905eac7090347cc2903116d29023046690183c8c8f61484b8f50cdb08f28c78f8f253b658edd9a928ea5b2728e1c71ac8de3a0ef8c3d17618c1a4aeb8bf64fc58be06e7a8bce25ef8bcd9262
  | 4, 12 => 0xa79aba6da77a501fa7785e3da7285b48a7129f6fa7071711a6e8f51aa6bb0a37a6b975a3a6760e7ca5edac8ea5c80c7ea5a5e5c6a586cb7ca555cd78a5415381a520f424a51bdccca51977e5a4f34e9fa47d24e2a4703be0a43ad1aba3f32028a3dbf447a3addd16a39e8fc8a39806eaa38cbafea2e5a5b3a2e232e2a2808e3ca22be98ba1c7c7c0a17ded96a1453ef0a087b6a1a047ccc8a0313a4d9fd63c009f936a3d9f50d3879f2945099f1946309e7dc63d9e544d439e3ba8d19dd854229d8d59df9d86dea89d14d6b79d07d0019d069f529c677a889c1063a29b40618b9b39fa6b9b1e43979a9219cd9a90b4ee9a7a711a9a737f369a71ba109a6a6f72
  | 4, 13 => 0xb3490140b30f4221b2fcb785b2a73d93b2076e7fb206a5c8b1ffcfc6b1ee6733b1c44bf8b1627fcab15e62d1b0fa7c17b088fd18b01de4b4af5ac5cdaf47845faf3a5957af113d6daefb8eecaec95070ae99bc42ae664e11ae5b6c12adbc569eada80679ad58d6f5ad17d84ead09215cacb992ffac7bf50aac33b31bac1a0a43ac035a76abde3033abcce891abc6a3ceabc5d3c9abb0528caba578eeab897ad1ab606279ab5b25a9ab3f1031aa87f783aa6caec2aa5ba511aa492058aa099ca8a978e46da9537ff2a94ac580a92e2e09a92863e0a901278fa8d96c9fa89b2c37a884b32fa8759609a86c812ca84ebb61a7f85594a7f2ca03a7e9a706a7ca71b8
  | 4, 14 => 0xbfb04e2bbf6c228dbf1a97a1bf19ca81be9aeb72be72e73fbe24f9babda025abbd6939a9bcebf885bcc6d318bc89ab81bc4f8156bc3423dbbc26bc1bbc218d5abbedafd2bbd9883bbbd2d941bb8392bdbb3e579bbb37bc32bb2b3975bb24a71fbb141c4bbac777e7babd19cebabc7f27ba7bf324ba59223bba2aaf79ba1c737eb9a5ac40b98fdea4b96998f9b9459b4bb93f584cb8de5538b88dfd89b7e83418b7d344b1b7d063b9b7caa2e2b75ddc39b70fc3a3b702a280b6d01507b6cd6ec4b6cbd10db6ba16f5b67db366b679833db6058fd9b5c97788b596ebedb53b34eeb5088364b4cce851b4876461b469c852b38a308bb37ca997b34ff0b9b34c0751
  | 4, 15 => 0xcbfd5201cbbb26e1cbabdc76cb810e4bcb682cd1cb4b667fcaf38a42ca5344ebca3bd16fca2d18c8c98bd692c90843acc892525ec88e4fd3c87c0c72c82059b0c7ce1594c7966713c7950bd8c7872c07c74f9255c70e5748c70a1da4c6e5818ac69a9eb5c63ea91ec62eaee4c623fd4cc5b56d41c5af04ecc54a7784c53f153ac50ed296c4c7bc12c4c50d96c4a36d62c4854785c4804e29c45106bcc3a53f9ac3a4f350c3304710c306cbf0c2fd5d39c2f49a6ec2e19824c2b4ead5c21169bac1e7b20ac1e5ed9fc1c6d95ec1bf7276c17de911c15fb63dc15df2b3c121bb45c115e03fc0e5194bc0e147c6c0ca0cd5c0578af4c0222e86c02107babff60bee
  | 4, 16 => 0xda24465bda1ca26ad9cb16e8d96e85c6d9367085d8946111d887bb2cd82cf90ad7fd7d08d7fbaac2d7d1066ad7996a11d78f07aed7553ebdd71a21bad6ed4915d6e7b07fd6c1ae56d6bdd776d6b9e05ed69d2c66d692eab6d6749068d6530a75d64ce240d63a96c9d5ffcbd9d5e5f376d5ae661fd52c4c15d4a7bccad482fda7d4702bdad4687f21d411bb37d3ef80cad35b4396d32b11d7d319c920d30e3939d306a4a5d29ea017d262fb67d1f31762d1e1d7ded151a5fad14831f4d12156a3d0672b3bd041711bcfe33589cfb9e8c5cfaed4dfced996d5cebb7106ceb4ce25ce8a7d2ace112de3cdfde975cdf96dabcdd18667cd9c326bcd37dafcccd0baff
  | 4, 17 => 0xe61ffd6ce5c4b47de5a812dee5a42626e5840566e56c5befe52b86d4e50c44c0e48df66ce44698f0e439e0dbe412f099e3f742f5e3dd593fe3d5d57be37b298ae2fcf34ee2abf4cbe25418a5e242b469e2067c1ee1fd4f8ae1f8cb1ee1f77c01e1dcf179e15e082fe1593470e1554205e103a0aae0d4a1dde0ceffc1e05e3c98e05a94fce012cc1ce00ba51adff32258df667c55df6102aadf5e37fbdf40f1c6df39113cdf303d6adec61852deb856d4de4aabd2de435409ddfb9bfeddf09c44ddb7e206dd8d5afddd4d24c0dd3240c4dd113a1cdcfc04ebdcdb5a4bdcb888c9db6afdc9db24039cdb0d9476dacfe59adac2d5f9da9f5ebada9df9f5da2e6194
  | 4, 18 => 0xf4166616f40b04c1f37eda2ef35d8cf6f2f4bb6af2ebd51bf2e1a475f2db9c81f2db0d1df29c61d0f2477bf1f23b6476f1fbcf52f1e01108f1ddca4ff1d41ea2f1ced1d0f1377f62f11417d8f0ee8d0af0daceabf04ccdc2f020b292f016bb80efe1fd8aefc63f00efac1578ef948a99ef908292ef64dacbeee3bbe0ee8248baee532970ee1860d4ee16c9cced1970afed03361eecfe1334ecbb0cafec479fe7ebe79a4eebce34f0ebbef9e8eb834289eb492838eb22ee46ead3f5fcea7ca2d2ea0bab09ea04c615e9f0e3ace9a344c9e9574a26e8afbeb4e82a6c22e7fd894ae7e02c3ce7cbbdcbe762e5a9e72ef8b5e7142148e713533ce710812ce6fe1044
  | 4, 19 => 0xffcf17a1ff6389a9ff4cce5bff2f51e0ff26e594fe2965b4fe205161fe0dc089fdf1d89bfddaf408fdcadb2ffdc97851fdc7cb94fd4b152bfd30968bfd0543ecfcf3676ffcf1bc5dfcb91d3bfcb11270fca98159fca74fd1fc92d0b7fc5e9816fc5bed47fc35ea75fbdd8668fab7ed78fa8a2599fa74c8c1fa446047f9cd55c1f9a4bd1cf9587394f9186ffbf8ffd4cff8fb1e19f8844c2ff7deb3a3f7d40cfdf7af70e3f7989a7cf76f2179f73e51e7f726a342f6b5127af69bda0df692993ef626e86cf5feba57f5a671b1f596d0e0f53e6d23f4e8d2f5f491a3e2f46ee2a9f4517bb7
  | 5, 0 => 0x84de90c084b23b0081d99ed081140cd07777566073d06f2071e4940071141d507034b7f06fc084b06c73e9906b688fe06aa428206a973f7067c6af705d1bf9105c3a1420599da480566f29004d91b3504c24e3a04acf974045a31c5043ae68004312c2e04062e7104031eb703f7a40b03dd169d03bc4e1f035d80dc03521989033d4fa70334753703326ded02fc949b02b9028c028e06ff027e83de0276de4e026b538b0268e32c02620266025e5084025da04a025a327d0243a4f00214881901fd356401bb348101b052b50184224c0170127f01050fb400cd2517009da5a0008ce49600847360006e7ed5002b2f39001a779b0015ce6400151d2800094a57
  | 5, 1 => 0x10c2d2d710befd2310b4450410979547107ccc2b105afeac1045747f10391c470ff1f60f0fdfbf430fce385e0f3e842d0e86f1a20e7a64700e696beb0e67f23c0e62efad0e54d9e10e205aa30e12aed70dd5ef0e0d5efca40d5989820d3b0df90ce0e7820cd73ee60cd73c8e0be956c10be8a15b0be3ffc30bca147b0bbfb28e0bbcbba10b8e07950b8a651c0b7c4e350b4418b50b3908650b38ebe60b0e6bfb0af843b20ad103d70aa790eb0a9ed4870a857b820a608e050a27df5f0a1f10470a01bf0109fb45b109ef464309ad15400970db14095cae8a094735c209447f5109308a8508df58de08d010fd08ad806d088fc13e08896db00883171b0864c5f2
  | 5, 2 => 0x1903006a18d2fb2418cdf4fa18bf92aa18b965df18297e2a17febdff17f8e33f17b577ad178dd166177c84401768039c1757713a172c9edc16f4bd9116c9d90416c82cb9169ef70d16827204167e16f31669472d1667598a1658483c163a483215f6507715dab27a15c7d8c51584d33a14d9ca70147ca217146d490c144353ac143d2eea13b9537c13b8d22113b5ed1a13a43a3b1388ab8e13886ece134dc8f613416f15131023e812e4520812e25bb912d70c3e12c4e72912ab0920128f11a5128d22c3125c166f123aa32011f9257911e3c7fe11e323be11cf2752119f0514119e07e2119940c8119239ac11912a051101e7c310db8f9d10ce1ec310ca00bc
  | 5, 3 => 0x20d2bab320ccd70c208757682059322c202873352012dee1200fae58200ac8892001fb171ffca32d1ff5872e1fea49071fddb2491fc37ff61faaa9621f06bf6b1f01a0ae1ee20ad31ea91a451e87e4731e647e261e61c7a21e5f21ae1de9dcf51de439c61dbf14f11d9998ed1d6f3fd21d6b01561d5365df1d3d16731d3b81df1d2a2b4e1d137f341d0767461cf129281cab25791c7071301c6133741c5e45b51c37c9811c3606791c2f2ca31c0d2a561c01cdd81bff68491bc0da631b8c8f6f1b69c04a1b2ebe321b2b50241aea0eee1ade1e521abd19731a3bbaf119ffae0b19b20ce319a1ae5419807552195ba19d1939724f191cdc0d190f85b21904cbc7
  | 5, 4 => 0x282b004c27f2470127d6c82527b20afd279cba0a2748a479272fd5b8271c0af926d00eb3266b53a4266a0530262c23dc25d5c2eb25b112aa259485e125826ef3257bfd9a256c4bf0254b5cac254a09ad2535c53a25095c8a250324b124f23b8224f0f0ed24de853524b43e20247d35e9246957322445db7c242390d3241df83e2418bf8f23fcbb1023b3cb3f23a8f4ed2399e48a239104242375690e236fe341232b7e05232a4e3122ff1e5d22f16bd822e474b722d30a88228e2dfd228ca02c227d76022271b7132253b8b02251ff68223f0fc422094a8b220256a921f09a2a21d7c2c721971085215217a720f75b5a20f3f92320ee334f20edb7c720e6c00d
  | 5, 5 => 0x30cbe07c30ca8a8030a56afb309c702a30843acc307907823058c065301c68132feba5352f927d0e2f8916c12f7d3f242f7c77152f6f14e72f085c782ef354fa2eb1c6d72e72d6f42e672da42e61a2d32e34c3e22df5eb342df173052dd3b0c72dd0a5142d8d8c732d7c113b2d6fecbc2d5221432d34397c2cf1c9482ce1e39a2c8a426a2c534b512bce28e12bc607db2bc438932b9d786a2b321ca02b0586a02b023bcf2ae1dd422ae09e972acd76532a9e4c0a2a5e4fbe2a278cf72a25a1182a2216da2a10d2a929faa0ef29f7843a29e923dd29acad442988b0dc297ec3c1297dd494292ebfe9291e187f29136dc028e4c13a28b2c6c82881dc022854df61
  | 5, 6 => 0x39f1ce6839d5d0ac39c3d61839a3c3163996b170398166223976ffb9390ae77138e1f44f38d3a2fb3882791f387ed2f338675b0b383c03dd382840ff37866f113763829b375667b036f3933a36dce18836d9973036a75b37369cb8c63663ed773600768435dbd3b535bdf355355c5a49355a3f8f352d5a78350a92f03501acf234e4838434a705f63460a2d1345bcfe3344a042034439272343038db33bb875633a982f9339ae0f83386b12333788fd333452b7a333af1de33292e07331d4d4f326f4f60326f47aa31fe0d0531f27f7e31f109a731e189b731d6a61031cde364317ab6093174cb8a3146f4573110ba4430f51e9230db577330db0b2930cf8487
  | 5, 7 => 0x43b9e73843a0fb97438696ef433b7a2342adb757429c56e942976a31425589024251db904234525b41f2aa7641eccbc241ea3649417e354b417b7bfb4158260c41567aee411328b241095a6740d68f3240af250440a70fbb407579414075203a401611e0400e0bca3ffe55203fd38e2c3f7734563f6d5bb43f446f073f349da03e66698b3e5889e93e5049883ddade863dcb89a63d9d43143d3880113d36f8e03cc863823cb0bb203c8c569c3c56390a3c42916b3c0eb80e3bebdee63beae5fe3b9222443b4742ce3b1828e53b122e793b0d862d3b025a653ae911df3ae7d0a73ae588ec3ad0183e3aa243643a3ec4f93a3566e03a14cbfd3a10cac63a0d2d5f
  | 5, 8 => 0x4c6c3c6a4c3ec0f34c280b0b4c1e72c64bdf93bd4bd88e9d4bc1fa4c4bbb687a4b3e7ce04b31b3d74b2aa5824b1d9a554b0509e34affe19c4ae856074a93c7734a923ef74a718d064a0f327d49e920b249aa6efd497971f74968567a4910922648ee458948d5c2c748d2b01348b6ea8848a490d04864be7f4863e41a481eb31148092e6f47faf9c947e8a62f47dc1fad479c8220479bd697477548e0476695b34764796d475281cd4705726646eaf10146e501f346c37d57469df156468fb7484656d159462fc52f46073f5145aa01d4456a0da945638bb5455c568f455665ca454a8f0c45178d90450ccd3d45071e4344f5a04644b6de48447fdc7344525e27
  | 5, 9 => 0x53624b25534caf2b533a95055326827b532091b552e012ef52d9476552d83cd952a66e2a529fba645295d8ff5292782d5290449e52163a015205b3f851ed9e0351e7ed3f51e6a48651d53b5d51d064c851c8501851c3ae415196acff518c985250f3d63550de9aaa50d3f4f250d2440450c3a06450800a0a5076c93b5015f2ff4ffc954d4fe0b0b34fd014534fcc27374f7b00dd4f73099e4f6cd6a04f5a5bb44f5564574f4d4ca74f4337e44edf59054ed554144e9c48574e7fb2404e7f65f64e6a39784e11a42f4def34be4dd467a74daaa6cf4d9404604d6d785c4d69bcbb4d41bcf34d3086114d0801414cf91bfc4cf69ca44cf454444ccff76b4c90df3d
  | 5, 10 => 0x5c306ba75bf149865b910ae75b419de15b2f8bbf5b0f21b05ae49c8c5aaef6eb5a82c9205a7fbe6f5a6ee2675a6d8e545a54636f5a4a35135a45250c59e31041599f16e65997d906598f40cb59832ea55948ee2a5948d5da5930efa1592e0344592ce1b159261f81591381dd58f09608585a52f1581293d2580ac76058067aaf57ada84e57a42fd65785ace65782090f576df88e5766447b572ec58a5707b0a456e40b6456dca13856bf066156972dc45694a49256864f1c564bdec55624398655e5d68d55bae046557ba2615545d1d354da236d54d6aa0e54d02ab75485cacc546fa0ed546e3248544699055439d29a53dab76053d75fce53b15088539b2a71
  | 5, 11 => 0x661fff7e65ae72dd65a6801c654c635d65342028652973c365188ae4650d81cb6508d43a64e4416864dfbe9564c09e266498d6086486675a6476deda646784596466d1c5643bdc2a6403955063a6eec563767e4c6361f6766344cb666334d23062d0424562ab79106294f66f6269df1162697a54622b0fb76216db6261e2753e61cb900d61acde4761a4fa82608aa5d4606cdbc56051c1e8603d4ddc6038f6f2601c48fc6017fc025ff654bb5fdd857d5fd956625fb310f05f98a71c5f3efd5b5efd949a5e4a2fb15e31aa595e1deb845e1791f25e0bf0ba5df0df425df0184f5deb3b935dc0b3195d83efc45cdead0a5ca277bc5c88489d5c74714a5c712aef
  | 5, 12 => 0x6ebd60ee6ea7c7856ea524106e7097bf6e67fb316dee67e16ddd1ae26dd068d16db550806da0bd8b6d7ce4086d69410b6d622dac6d4c7bb36d1de6496d14a57a6d070c426cba84516c8919b36c73f9c46c18dd1c6be9a1e56bdd55766b912da86b8e682c6b56f85e6b3c3e996b31090a6b0ef0bb6b00f3086af9dc4c6ae811116ae617c06ae2d1656a9ec9ab6a8d10fd6a2f0b3369df993269af61e9699d925469463536691dcad6690203f568d7fbf368d60ea468d3848068bc4c5e68b61b0c685fd68b6810f1656806c50167e8ff2067e0be3d67bd8293679aee0e67804c4c674c24b8672575146702f1d066d0fe6c668e8b6d667ef5c866484b3c662d86e8
  | 5, 13 => 0x771adf5076a6f2ed76a622e176a06804766b6d2c766634a8764699047630cf677603333475f1e48575ec3a1575e3984675d6bc9675c9bd8f75c5bc7375c13fc475b15e1c756cde63750ac3d8750a9f4874d3254174d30c5974c31040747d759a7461430f744b848d741b0b34740cf7b873c6f5a373b3107373aa2f2d738a315a736e9081734368da72de3ec372b10dd0729fb0dd727e8ec5726786877237ac4e7207a96e71eaf3d271bef8dc71a325ef715731eb71406e987123d0a3710c5ad170fa76c870d54a977098afc67094df4c707d2cc37071a95d70622a80703d8e66703d8d157026107b6ff6330b6fde726c6fc4e85e6f8b87216f2b76596f0854a4
  | 5, 14 => 0x80b0176b8088678d804f83a1803226f5800ed15f7fbed1a37fb6138e7f49554f7f17fb6c7eff31c87ed7a67c7e7cbed17e70d0a87e6daab77e47f9557de77ad37dd7ad2d7dd1f09a7dce46727dc4c1257dc42c327d72073c7d4a2a1e7d48dbaa7cd6dda47c6735be7c4f8d927c3def1e7c1be95c7c0f114a7bee8a7e7bbda2687bb4f0b37b77141a7b6dc8d17af13ac27ae098ff7ab3afb37a33a75f7a3223ef7a16977a79f27d9f79e4883279da817f79aad1ef799a99557995a453798b14017988810479715e36792eadd87928344579124d89790b64a878f2c9db78ef740f78c8c11178456df8781caf97781c71267810c32377c33c6177a01c5577461450
  | 5, 15 => 0x87b2772887ad0bd38799548b87957ccb8783f3ff87613c02875f9e6c87516d7e8700b38986f4177c86bd123586b574e086b3b80a86a9da79868aded186431393864227428613ef0485e9caac85d3b55585b2fb5585b2a79685a6dfa285972e5d8589e3818587a68e857160bf853821a185219f0085164c9d8510885e84f622e5848e1e578474fd3c845e68fa8441b93e8432e63a8431f08b83f54e9183ea810e83db0d0e83d6559883d20c9b83b2c971836edaab836103fd833fd516831ffd5a82cb632782b1dc98824462748210f31a81f8d22381e036f78188e41a81831c85812577bc811c92cd80f7d47480dfe25880d92cfd80d625bd80d5da4680c7fa57
  | 5, 16 => 0x9127a47790f4a3c290be98c490a217fc90829990908033569008da148ffae1398fd048e28f867e048f846af88f6a9b5e8f4780bc8f1b5b5b8f142e2d8ef934e88ee7445a8ed5888d8ecb5c278eaf431b8e944cba8e5fd7478e24b6c48e03bf888dfc2aed8df89ed98dde4ad78dddc97c8dd2bd148dcc13488dc931968d7d9de38d72c0518d54e05c8d38df1c8d2560e58d1134728ce0feb48c7c4eab8c6e553a8c17a3398bebacde8bdadf358bcca44d8bcb64678ba2c4018b70a3758b4211188b05d77089e2b31789b3d9188950959a892531f68921a23c88d06a0888cc1a6788a54dd5887b31b5885aacca88598c838842795f883f776687ef90be87bb5834
  | 5, 17 => 0x9a6137be9a0a3a4a99ee509c99e7ba2f99e249eb99d686b99970388c996f2f4d9941429c992f0a04992b6b7b9910011f98dbcb5d9868164898594b8498426761980dc08497eb23e597e40c4c97cce12997a4d0c1979dde0e979724659796d86c97620dce974f65e99716d45f970ee74596dcf06896ad5675969ade589629fe669616d9eb9601fc7395f5585f95e9fbce95aed55d95a1d794958a8d7f956870619562b9fe954033c795353bb29533171e952d84f89526b55494f5fefd949861fc945f04c8944b4dba939094e29387f3139383c3909309496b92f8097f92c6568292c07c2892b72fbd92a320f0928174859277672691d02bb991c45f669171fda3
  | 5, 18 => 0xa37fa95fa3711472a365d58ea34c049aa347b6b8a2f7c798a2b4e32ba2845312a2822732a279d6bca25f8e54a24ff7a7a2494682a22be5fda1bb5144a1b428dca16185b5a137a7d3a0c89a53a0c4ea2fa0bb2b07a0b35caaa0a730b5a055e729a055767a9fd60a059fc4c4d59f5d440c9f56bd9e9f4a8e769f23639b9f15bd259e9d4fb59e96ae629e7e13369e7b330f9e7a808a9e45bb0e9e30e5659de4668c9ddbf9879dc023059dae2f3b9d7d37fe9d6fc8f59d686a899d4932ce9d2edf449d07d0019d03f6a79ced5fe09cb254ca9c64f7779c63a1369c4d33159c42622f9b3daacc9b0878569af6e1a49af1a6d19aefcbe29adba4889aafbc649a657403
  | 5, 19 => 0xabc22377abaf4031aba578eeaba085baab96558dab3aa168ab3a9b2aab326613ab31f666ab22ff09ab19a095ab170898aaef81dbaad9f96aaac1c22eaab98ddaaa109c90a9c271cda8f5715da8dcee9ba8cc747da8bb79a0a8a6cc2ba897ce4fa88be59ca88a08e4a8860ce2a850ef07a83fa4ada83a0b21a81003a9a80e7fb4a7f17b8fa7b51e29a7b2cb6ca7769140a742aeaba7402b2ea719dc19a716c0a3a7071711a6d91a4fa6cf8c91a6c37636a6bf8ecba6b33699a69dbdd1a688a08aa6821a40a640d54ca636f103a6343ad1a62f72fba5e78c65a534271ba51cb025a5106beca4d755d0a4a41de6a490e4fca46cdf88a4638188a3a91f7ba39e8fc8
  | 5, 20 => 0xb6149ba4b5ed0261b5dab86eb5c86647b5bed7d7b5ad79c7b5ac9716b58fea87b582f3f3b53725d4b5058be7b4f3c0b6b46aa33fb451b142b3a3c63eb38e569bb32fdeccb30f4221b305c69ab2f301d6b2d771ebb2ce3ec6b2ac420db2a3dd4cb287d80db2539140b1d4294db197cf92b19242abb19214f4b184f7d2b17ffef1b1143695b0fce107b0b3f24bb025cf52b0101bebb00776ebafe7dc87afa195d5af379a10af2c5468aef5f4e9aebf4213aebb03ceae761a3eae71654cae2a8a69adfd30f1ade5756fadb1b80dad84b975ad7dd02fad6b137ead468816ad0ef62bad0ade5daccb79afacc5852fac9a9a26ac7be725ac3dd80eabe6bf91abde3033
  | 5, 21 => 0xbd539bc1bd1e8435bce07baabcd9fba7bcc563c1bcbad3a3bcb08486bc7a805dbc71a72fbc6ef27cbc51f8d3bc4af4cebc03baedbbfb204bbbf3e96cbbb39964bb7f30e1bb2b3975bb185cc9bb0ab1c1baf6df54baeee8e9baed8d9bbae3974dbae1668cbaca07d4baa96c26baa33badba9a709cba806fdfba6335bcba5b6c0cba49bcefba2380fdba0da534ba07fc03b9e5d7d3b9d86bedb9cd3d68b9cb3344b99a8280b90c68b8b8de5538b8d98466b8b723fbb8b6a6f7b8ad7f39b8a0601eb88b60e6b8509e1fb84ea269b8450184b80183a2b7e9bb8ab7caa2e2b7bdb280b7b2ee1cb755253db7324e02b6bc5bf7b6ad5c5db6a93dfeb6915068b680262a
  | 5, 22 => 0xc709aed7c6e0ea3bc6e03e77c6bdb236c6b6768ac65fd4c7c65e3ff9c5a8609ec5a0bc33c59c8622c5938cacc5769d1cc54c2219c53f153ac535ef32c51fb6b8c4fb1a9ec4f8b4ddc4f08e1ec4bce472c4914adcc4573584c4300942c42b522dc3de076dc3d57869c38a6b81c35112d8c324740bc288d0d5c28568a4c25d03a1c23e2853c237e3f0c21fe8aec1e9a112c1d2035ac1c6e78bc19962dac183ea12c14aebd3c107291bc0ca83e9c09ecd2bc08107a9c05ef8b4c059da27c058edbcc03451a2c009e08fc005eb9fc003e921c0039cb5bfd040cabfcef5f8bf6c228dbf2582a5befa3302bebda37ebe934fb4be6944fcbe4b8b82be251f1ebd62c6a2
  | 5, 23 => 0xd00ca78ecfd61482cfa1da8dcf9b9ebccf7e45bacf62b904cf412155cf3c2a5fcf2cc568cf257720cf15ba3dcefd3637cefad4beced23c30ceb4ce25ce496112ce2d2e4bce23d683ce1ddb30cdadd34bcd7c4423cd4d26edcd380d04cd1ac15cccc8eefcccb76f88cc679555cc3a7a0ecc0b9be1cbf93cb1cb50eaf2cb386321cb269dc3cb222afccabd5f0aca91e6edca6ad76fca3d6618ca1aeb06ca118b63c9acd26ac948329bc91682c8c8ff8727c8ff4eb1c8e55ee7c8d6c0e0c8bb6365c857506ec83e61f9c83b68bac83637e1c81f4512c7f3b449c7f0881dc7d02735c7af3e81c7958e36c7838ac0c76f8becc7491233c74178a5c71c2625c70a1da4
  | 5, 24 => 0xd6322a42d6306b5ad61aff2cd612f2ced60d5102d5f365e9d5f2bbd5d5c70b38d5b2fa9ed59a6537d581b7a4d5620d4dd5218509d503671cd4d3708ad4cd5e99d4a66e56d48eede0d468a389d4687f21d4686ee3d452e7afd3c3ff33d3bcd061d3b30d2cd3988779d3915d2ed36cc114d36b7282d31cc598d306a4a5d3011eefd2ed4bbbd2ce36d3d2b277e3d2a19f05d28e64c0d276c3c5d25e0e47d2534c70d24a7355d227e44cd201972cd1eb53aad1d8f235d1c2bfe3d1919cf5d18fd6add18fb7f8d18ed988d179b597d17608e7d14c29d2d1348cf6d133460bd102c2cfd0fec72ed0dd1eb3d0c35eacd031ba1ed02c32dad01d21abd01c1e58d0147dcf
  | 5, 25 => 0xdd7c1569dd7a362cdd793310dd568adadcfe8480dcc9f9a2dcbb6653dc94a494dc711ea0dc4128e6dc02bc22dbf491e5dbf39e8adbd1ba1fdb8c67d2dafe01e9dae18d5ddab52c12da85435ada7b5f73da76f003da54d56cda45ffc3da447ca2da2e3b0cd9fc28ebd9ebb406d9c707d9d9bcaa44d9b34793d99fdf10d9984439d960ce75d937cfa8d90ccebbd8e8d10dd8d3c869d8b54c6dd8af0c8ed8997d34d88fc1ded884918bd87ce972d86e62a1d86760ffd849b591d833f3e3d8323b7ed8150faad7fd7d08d7d1066ad7b0afd5d794942dd794007ad78b69dad7806947d7766248d75cce08d75a51cbd70111fbd6c76f17d6ad860dd6a5d842d64774e7
  | 5, 26 => 0xe524a7eee513c088e50f6214e50916fee5006501e5004e88e4d0671ae4c5bc9de4bd2151e43357ffe3cbb7b2e3abbd46e39f8ad2e37aaf6be360b4e7e3489015e3451700e33fb3c4e2fcf34ee2f94ad3e2da49ffe2cf14f5e2b9b5afe29091b2e24f79efe235a5a9e1f565bfe1c8b963e1bf96cce1ab8acce190c29ee16d968be16c138ce15e17c1e157e5fce150b729e148ad8ce14811d1e12b4448e11ef245e0d4a1dde0cf635ee0c2f5c5e09fe3e7e05874dde0580566e03dd0ede02f6c14e0015e6ee0001163dfe28320df662fe0df3a4f4ddf31e557df23893adf1f2740de83eaa5de4f2529de10776fddee4a8cddecb329ddce8d1adda1c69fdd88b0f3
  | 5, 27 => 0xed186046ed03361eecf0a546ece57c22ecc4a838ec73f0c1ec48cb62ec2b8227ebedbbdfebd4db2cebc83150eba9efd5eb856dbeeb76b288eb735b7feb60b92eeb492838eb480bf6eb2ee120eb0b780fead0603ceaca97baeaa112ceea2489b5ea1b90f0ea18acbfea04092de9eff5dce996a2c7e9843c26e981f76ae957ad7ee952b5fae90ef0dde8cb6ff4e8b1101ce8afbeb4e8ac5fd4e83b3bdfe8067cc0e7fc3844e7e02c3ce7934fefe7879311e77744a5e754bd06e74fbb2ce6fe4692e6dc491ce6bca0b4e6a3e1f4e68f825fe6742d63e66d6b0ae64a2fcde5f304a7e5f0f680e5ef71d7e5c42ea4e5c296c6e5b45f07e59f57d4e58e1995e52b86d4
  | 5, 28 => 0xf51b0d51f503743ff50128d5f4fd2ad1f491a3e2f486daccf43f6d31f42acc85f4289207f428106bf3fdc3b5f3dafe7ff3c85c41f3c398d9f397c0b6f38dfe05f38566fef3521ca4f31aa256f2fe6c09f2ef1263f2ecd598f2ce4799f2b5422df2a9ca3cf29c61d0f22bff2af1e91563f1d70920f1c8d2f0f1963a35f176b2d8f1385405f0f24b23f0defd91f0cc9062f0c12065f0c0b67ef0bf849cf0b74cf0f047b2c6f0026914eff5aa1cefd67674efcc3f19efbaa1d7ef924ed6ef333455ef213ddbeeef3cb5eee8079beed05fdfee681411ee4a5c47ee484ac1ee37a30dee2db2ecee181b7aedb37799edaed38deda8a30ced9ca36ded65362eed1e99b2
  | 5, 29 => 0xfc662db1fc5b533efc545ee9fc35ea75fc24eccafc17f441fc0b271dfbb93a49fbb3a1b3fbb00253fb80e65efb7326b3fb3bb51ffb2cdf55fb07ce0cfb0411dcfaf6f7b6faefb676fac1ce00fa6c9fd7fa4e3850fa4803bdfa3df938fa2bfcc5fa268d32fa11661ef9c3f837f9ba6bfdf97d1e85f95062c4f923d1ecf91f1a54f8f2e134f88ed988f88a61d5f86510bbf83a78a0f80b67fef7e8d76ff7d40cfdf7a79a63f79a0181f76f2179f76dd305f71b9671f71b773df6d32e34f680f647f6782336f66d5357f664e418f6561caff6362078f630161df61e05bff609a54af60545d0f5f969a5f5b60131f5916517f573c287f55b3fc5f55a79e4f52c5680
  | 5, 30 => 0xffef6679ffe1985effdfc1dafface7a9ffa9ec47ff982a3aff8eb00bff63f199ff549f7cff5491eeff480ee4feed562efee8feb7fed381e8fe96b7e0fe7a96ddfe675092fe3526a8fe29f2fdfe08e54afdf889b6fde689cbfdc28486fd12f81efccb5bb4fc9f3aadfc976024
  | 6, 0 => 0x119e07e2117a6ebe1162bb26110e5d16108d6dfb107e9cd91073d4a31064562710550f1f0ff961120f1d4f220f13f97e0ee46b7e0ec4739d0e7799c10e239eb20dd5ef0e0d8bff020d5efca40cfc97570cee109c0cd73ee60cb26ec30c6db15d0c1f0e000bbdcae60b8506bb0b3298160b1211600aa790eb0a4423ee09252d2c08b8aa7408ad806d089f33cb084bb7c307ca88f707b7d8dc073a15cb06fc084b068b880005fd5b9805c16e2805963a6905314f5704d5ab2904971f27040f9ee503ce0a450298d1d7026b538b025ceb71022cc5a5021bc78501f2afb10170127f0143c501010f494e00d2cec200cd251700c6acbb00bf5a2e009da5a000472e26
  | 6, 1 => 0x23625cbf233e2fb2232a2f9123068a012286e1542284770821bdd8fa21929846216e0155216351582151742e20c46e74209774912061d50f2050636b20426ff6203d2ca42012dee1200fae581fe5ed231fd30aa21face0891e3fc1051e268b4a1e19c6431dc4750a1dc3efb01d96888e1d2c03951cbeb3591babc2941abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3bbaf119ffae0b19421b8b184038d517e6a14b17a1d4e0177ca586173d374316f4bd9116beacff16be2ba416a993be162b8936157dfcbb14ba503714b33fef143d2eea1418f1d313d3d5aa13d2224a13b45aae137a88fd1318f6721252c7fe12518a1a11f189ee11cf275211bc967a
  | 6, 2 => 0x328c7aad3237c454323001793222731331e189b7317830773155c7bc30cbe07c3058c06530426352302f7f702ff722cb2f7ab1342f3f17542eec600d2eb078632e672da42e5ce8c32e33539c2dd3b0c72d2b4a3a2d15b2c82c90bb082c7a8afd2c08f66c2bcf76f72b60b1d12b5a38e42b3059cf2b2bdc5c2ada44522aac4f872a9081922a7002102a55b8a42a25a1182a0b016e29c0cf4729a703d02999973429504b02293ab390292ebfe92901c84528f9ea3a28b66c2d2844556e27f476ae27b687b82783a867271c0af9265444e025d677f725c8794d255e3d8d255d20cc253d100a24de89592458c755243361de2427675d241d4e5323c76841237d110b
  | 6, 3 => 0x423d6f4542261df34203767241ea364941b38e97416bc30e40f7b01940cf7f4240cad1fc3faa0f863f904bf93f3fdaf63f08f0b43ef8d7bc3e3740d13e1787fc3e0563833d624ab33c9f70d03c97f3253c87552c3beae5fe3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3ab4eac63aa8c51f3a8189a33a46a2a239a3c31638f8099238ed93633882791f385989453800e7bd37f376e3375667b03747a33c373fe0343728610b3726a6e336e93c0f369cb8c63663ed773635668a3626a5f935c14f99359a0ff73542839335092c4e34ee3c5033efb1fa33cfe40333ab47e9337bd49d335c07e333476ffd33201ef3331a168c32fa1c9832f0feb832dbd398
  | 6, 4 => 0x52d4c1bf5283cb5c51faf40951cf165451940cc751554ac75153fc5351362ac950c8629350b4682e5096d816507949fc5076c93b506dc0425040efe94f7b00dd4eaf84f14e7fb2404e2b8c134e160cb64e0334ef4def34be4dbd02604cbbd8de4c94ff0a4c6f61cd4c2c42b44c06b8254bc1fa4c4b4314be4a9d762e4a3abaf449f6935349f314bd49aa6efd49a63be64964c3174926913c490ff18948f3301948a89de648509f2348476cbe47f8152347ce360e47cd49bb4769b00847262b3a46e95f6c46e268c9468a39f0467a5793455ae2854554486c45071e434421c37643839dd5437ad2c4435117054318d0d442d74538429c56e9425fb333425f623e
  | 6, 5 => 0x65b5203965440bea65188ae46508d43a648dba396424cfef6403955063f86b9f63cf922162ab791062a9da60626c9aee61f8bec461ae995461959945613ba4616104fc9760f571d260cdd88f608d6d446059882c6058469f6051c1e8605073746018af035fa7d13f5ecc520e5ea5d7675e6e6bde5e4e28745e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5c04c5af5b419de15acdc93c5ab5643b5a9fccc95a2630c359cc82f1598f40cb58f343c758e8093e58c48c985800af9356d2657456b6aa0b56a42bcf565c8c945637f07a561c13c355e5d68d55a748a75597d1b054ebfe0954d31b005404d90853d9c15753cb1d3b53b866f553a382e3
  | 6, 6 => 0x790f0c3278ed8fab78e5caf77826769478247a4177c869c377bc7acf7778a69a7733446677255e1c77161f9975e3984675a50a60758f91987580196f755bad6474cbf730738a315a734110bf72b5b2607246ca777235adef720dae277202970771dc8eb77189da4871819a927147ddb07094e46870008ce66fde726c6fbc80dc6efccbdb6e67fb316e1475e36dba8b396d9d83796d58b99b6d508f746d2c97716d15c5bb6c83f5186c72d7106bdd55766bd916aa6b61244d6b39c3ea6af728886ae617c06a7a24be6a56156d6a4240da6a154a5669312ed56903545568d3848068bfd64867e78b16673363ea672bcafc6645b3a5662d86e86628f90d66077b55
  | 6, 7 => 0x896d46be893bd29b88a54dd5887b31b58865dea087d0b47b879233e58783f3ff87271649871e73af871a62ca8700b389868fea9e865812738654e00085644ca08533794e851cbea085164c9d84b43a9184a986b684941f588432e63a8402cd1183cd53da83843cdf831d3b79831a15d582859975823ef064823479d081e036f781a360e58191497781752d298115ff0680d92cfd804f83a1804e352d800c08e37f49f9f97f29db1a7ed86a567eae52a37e20f2177df19bd27d934e117d483bb77ced3f907c8343cb7c70acdb7c4e6ee57c45ad7e7c26f14c7c12c6ab7bee8a7e7b6ccb7a7b3afd9f7b301d977ae1cc027a3e34e079a4473e793b9221793b0ec8
  | 6, 8 => 0x99cf20bc99a208f79949cbf9993a2a0899330d2b98c0fff498995e8e98758bd39831b2f19796d86c9794ee85978f8c23977fb57d96d76d9f96a2744c9616d9eb960124e295fd810195e9fbce95a13bcb9526ef1095267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df0192817485928085039274261d926bdd139242e69f90d6153c90829990901a8c9090127627900c538b8f634b518f4780bc8ee8e5178eab8a668e2d73338dc125a48d13ca228c2ce74c8c2983ba8c1022408c0f4c408bd40c478bbdd7668b9539878b5ee6068b5e8acf8af4ea418aba633689b7e9ab899b077d89917c1f
  | 6, 9 => 0xad4c29b9ad0ef62babd1ce00abadfb45aba085baaaca9169aab824efa98c50e3a9578f43a9399454a7fcc245a792c680a732e9f7a727e641a6b33699a66b02e7a659fc6ba60b22fda5e78c65a5499956a547fd17a50cd2f3a4ce7f55a49b422ba33b3f73a2daddbea264a4c8a2421a9da228bd1ea1b428dca19e916aa1537116a137a000a0fedbeda0da3fd3a06b3019a05598a79fb13b5a9fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e45bb0e9e0dbd169dcdfd5f9d9b20c29d6fc8f59d60278a9d4c0f8b9d3c54cf9d1529409ced5fe09cec116c9cd7c86e9cc9eb919ca69ca49c467e799c296cd39ac7edde9ab8b7ce9a8677eb99e249eb
  | 6, 10 => 0xc003e921bf8b44f0bf569422bf1e0518bdffebbcbdc03678bdbcc3dcbdb3e450bd27e8bbbd1e4c92bc7ede10bc67b668bc4af4cebc2f4f9abc2d8309bc1b571dbbe597f1bb8024b6bb1d02e4baed8d9bba6335bcba07fc03b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb8b0067bb7f033fdb7caa2e2b7b81514b7604e59b756617ab74b3e38b74203acb680262ab65a9a98b645ef01b6245d62b6149ba4b5eea7e8b5ed0261b5ae747bb5ac9716b53e2772b4f3c0b6b4368c92b41f1d39b3f83c3eb38e569bb193d19cb1679528b025cf52b01eb719b01037e0afa94676af455a95af3b66bcaf2e2725aebe3915adeb8e97adbee75dad8192d2ad78ba00
  | 6, 11 => 0xcffc5625cfab6502cf764727cf48df1fcf3c2a5fcf14380ccee2f620ce5e7691ce0cb97dcdf37e53cd974070cd5739facd44cd80ccae141fcc898f34cc576b08cc35c40ccbc63ce5cb685021cb54035dcb222afccafe545ccaf3b50fcadffcb6caae8294ca9f4341ca821623ca6dc8b2ca5cc39cca317b3bc927175ac9202378c8fa9c71c8bb6365c86faa3fc81ab465c756012ec74e1866c730abb0c71353fdc5d77093c5c14d79c5906acac5622e4dc55711b9c5475b0fc53ce369c51fb6b8c4cc410ec488a302c4421c25c3d6bdf5c33703dec216fef1c200fca8c1d46443c167c752c11f18b5c0913df2c09048bdc05c9a54c058edbcc0579f48c0162ac8
  | 6, 12 => 0xe27d7739e235a5a9e21f8cf5e1933521e17d8ef4e173b94ee16a1d4de148ad8ce117b3d2e1077c27e0015e6edf5125cddeee27ecde15aa77de00f521dde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb44c7a0db399693dafbf2fedab80af6daa1994bda86b7b4d9984439d94ee17bd8e0665fd8d80e0bd8d3399bd8b486f5d8af0c8ed78e28cad74d68bcd6abde67d62ae13dd5bfeeb8d57aeb5ed541c232d5067746d4d32304d4c31f21d4a036c4d4823c91d3c8b82fd3915d2ed36cc114d2b277e3d29ce071d295d5b1d2869fc0d228d5a5d1fce127d1e29dcad18fd6add14559c6d04b8feed0028e09
  | 6, 13 => 0xf1e91563f1b57346f101ad9ef0e60ae7f0cdc61bf0c12065f0ac8b34f08fac42f066946ef019a1fbf002dfd9f0026914efe7f471efa6e514ef860791ef0e13f6ee4d150fee2bd2d8edf56e48edc85178ed80b709ed7d2d17ecb4ad0aec8750edec2f8c84ec2db48eebedbbdfebdb381bebc83150eafad8feeaddbe6feac18f0aea351cafea18acbfe9c00856e9bd5441e942fe6fe924edcee909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e7c27ad4e7934fefe766eb92e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3ce87efe3b4f0e8e36a6108e3451700e344a98ee334c597e2da49ff
  | 6, 14 => 0xffe9bb3bffd2a1d6ffc22430ff63f199feae405dfe675092fe40c84dfd54fe89fd2be6b5fcf7cf8afbdf5e92fb579f69fa9f5b04fa5861d4fa2d8d55fa2bfcc5fa0a7bdbfa0265aef9ba6bfdf979ff51f91bc0fbf8dd09adf8d00aecf7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af6782336f65560c0f62e76c6f61e05bff5f969a5f566c459f5013eedf50128d5f48b452bf2efe03bf2e9132ef2bffb5af2bf0bd8f2a2b254f24db3b8f226975ef2184e9a
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb6149ba4b025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000000000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000c0c0c0c0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000cc00cc000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xffff000000000000000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 0, 2 => 0x55550000ffff0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aa000000aa00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 3 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa00000000
  | 0, 4 => 0xc000c000c000c000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff00
  | 0, 5 => 0xaa00aa000000000000000000000000000000000000000000000000000000000055005500ff00ff00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000044004400cc00cc000000000000000000000000000000000000000000000000003300ff003300ff0000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000002200aa002200aa000000000000000000000000000000000000000000000000000f000f000f000f
  | 0, 6 => 0xf000f000f000f000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 0, 7 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f0f0f0f0f0
  | 0, 8 => 0x3030f0f03030f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002020a0a02020a0a00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00cc00cc
  | 0, 9 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000050505050f0f0f0f0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000040404040c0c0c0c
  | 0, 10 => 0xf00ff000f00ff000000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c00000c0c0000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a
  | 0, 12 => 0x222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000000000000f0f0f0fffffffff
  | 0, 13 => 0x33330000333300000000000000000000000000000000000000000000000000003300ff003300ff0000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000003030f0f03030f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa
  | 0, 14 => 0x44444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff0000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000
  | 0, 15 => 0x555500005555000000000000000000000000000000000000000000000000000055005500ff00ff00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc00000000000000000000000000000000000000000000000044444444cccccccc
  | 1, 0 => 0x77777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff0000
  | 1, 1 => 0x88aa88aa88aa88aa0000000000000000000000000000000000000000000000008888aaaa8888aaaa00000000000000000000000000000000000000000000000088888888cccccccc00000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080
  | 1, 2 => 0xa0a0aaaaa0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088cc88cc88cc88cc
  | 1, 3 => 0xaa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a0a0a8a8a0a0000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa
  | 1, 4 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa00aa88aa00
  | 1, 5 => 0xaaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0
  | 1, 6 => 0xaaaaaaaaa8a8a0a0000000000000000000000000000000000000000000000000aaaaaaaaa8a80000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800
  | 1, 7 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa88aa00000000000000000000000000000000000000000000000000aaaaaaaaaa880000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8
  | 1, 8 => 0xaaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888
  | 1, 9 => 0xaaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaacccccccc000000000000000000000000000000000000000000000000aaaaaaaabbbbffff
  | 1, 10 => 0xafafafafafafafaf000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa
  | 1, 11 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa
  | 1, 12 => 0xcc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0c0c0cccccccc
  | 1, 13 => 0xcccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c
  | 1, 14 => 0xccccc000ccccc000000000000000000000000000000000000000000000000000ccccaaaaccccaaaa000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000cccc8800cccc8800000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c
  | 1, 15 => 0xcccccc88cccc0000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc8c8ccccc0c0000000000000000000000000000000000000000000000000ccccc8c8cccc0000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000
  | 2, 0 => 0xccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00cc00cc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc88cccccc00
  | 2, 1 => 0xccccccccfcfcfcfc000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 2, 2 => 0xccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccddddccccffff000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffccffcc
  | 2, 3 => 0xcfcfcfcfcccccccc000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffffcccccccc000000000000000000000000000000000000000000000000ccccffccccccffcc
  | 2, 4 => 0xeaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 2, 5 => 0xececccccececcccc000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000
  | 2, 6 => 0xeeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc
  | 2, 7 => 0xeeee0000cccc0000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000eecc0000eecc0000
  | 2, 8 => 0xeeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaeeccaa00000000000000000000000000000000000000000000000000eeeeaaaaececa0a0000000000000000000000000000000000000000000000000eeeeaaaacccc8888000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 2, 9 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeaacccccc00000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeeeaeaccccc0c0000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc
  | 2, 10 => 0xf0a0f0a0f000f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 2, 11 => 0xf0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0c0f000f0c0f000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0
  | 2, 12 => 0xf0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 2, 13 => 0xf0f0fafaf0f0fafa000000000000000000000000000000000000000000000000f0f0fafaf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0faf0f0f0fa000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0fcfcfcfc000000000000000000000000000000000000000000000000f0f0f0f0fcfcf0f0000000000000000000000000000000000000000000000000f0f0f0f0f0fcf0fc000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 2, 14 => 0xf5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0fcf0f0f0fcf0f0000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0faf0faf0f0f0f0000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 2, 15 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0
  | 3, 0 => 0xfafa0000f0f00000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faeafaaafaeafaaa000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000
  | 3, 1 => 0xfafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 3, 2 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaeaeaaaaa000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafac8c80000000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaaafafafaaa
  | 3, 3 => 0xfafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf8f0f0000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaf0f0f0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf8f8f0f0
  | 3, 4 => 0xfcccccccfccccccc000000000000000000000000000000000000000000000000fccc0000fccc0000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00f000fc00f000000000000000000000000000000000000000000000000000fafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa
  | 3, 5 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcecfcecfcccfccc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccf000fcccf000
  | 3, 6 => 0xfcfcececfcfcecec000000000000000000000000000000000000000000000000fcfcececfcfccccc000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfca8a8fcfc0000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc0000cccc0000
  | 3, 7 => 0xfcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00000000000000000000000000000000000000000000000000fcfcf8f8fcfcf8f8000000000000000000000000000000000000000000000000fcfcf8f8fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000fcfcf0f000000000
  | 3, 8 => 0xfcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcf8fcfcf0f0000000000000000000000000000000000000000000000000fcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcfcf0fcfcf0f0
  | 3, 9 => 0xfeccfeccfcccfccc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000feaafaaafeaafaaa000000000000000000000000000000000000000000000000fcfcfffffcfcffff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000
  | 3, 10 => 0xfefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefeaaaafcfc0000000000000000000000000000000000000000000000000000fefe0000fcfc0000000000000000000000000000000000000000000000000000fefcfefcfefcfefc000000000000000000000000000000000000000000000000fefcf0f0fefcf0f0000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fefafefaf0f0f0f0000000000000000000000000000000000000000000000000feccfeccfeccfecc
  | 3, 11 => 0xfefefafafefefafa000000000000000000000000000000000000000000000000fefefafafcfcf0f0000000000000000000000000000000000000000000000000fefefafaf0f0f0f0000000000000000000000000000000000000000000000000fefefafacccc0000000000000000000000000000000000000000000000000000fefefafaaaaaaaaa000000000000000000000000000000000000000000000000fefefafa00000000000000000000000000000000000000000000000000000000fefef0f0fcfcf0f0000000000000000000000000000000000000000000000000fefeccccfcfccccc
  | 3, 12 => 0xff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefcfcfcfc000000000000000000000000000000000000000000000000fefefefecccccccc
  | 3, 13 => 0xff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00cc000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000
  | 3, 14 => 0xff00ffaaff00ffaa000000000000000000000000000000000000000000000000ff00ffaaff00ff00000000000000000000000000000000000000000000000000ff00ff0aff00ff0a000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ffccffcc000000000000000000000000000000000000000000000000ff00ff00ffccff00000000000000000000000000000000000000000000000000ff00ff00ff0cff0c000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 3, 15 => 0xff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ff0cff00ff0cff00000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff0aff0aff00ff00000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 4, 0 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000ff88ff00ff88ff00
  | 4, 1 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000
  | 4, 2 => 0xffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaaeeaaaaaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaffaacc880000000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 4, 3 => 0xffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaffa8ff00000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaffa0ff00000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000ffaaffaaff88ff00000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 4, 4 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffffffff000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00
  | 4, 5 => 0xffccfcccffccfccc000000000000000000000000000000000000000000000000ffccf0c0ffccf0c0000000000000000000000000000000000000000000000000ffcceeccffcceecc000000000000000000000000000000000000000000000000ffcceeccffcccccc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffccaa88ffcc0000
  | 4, 6 => 0xffccffc0ffccffc0000000000000000000000000000000000000000000000000ffccffc0ffccff00000000000000000000000000000000000000000000000000ffccff88ffccff88000000000000000000000000000000000000000000000000ffccff88ffccff00000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffccff0000000000
  | 4, 7 => 0xffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccffcc0000000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccffc8ffccff00
  | 4, 8 => 0xffee0000ffcc0000000000000000000000000000000000000000000000000000ffecffecffecffec000000000000000000000000000000000000000000000000ffecff00ffecff00000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffeaffeaff00ff00000000000000000000000000000000000000000000000000ffccffffffccffff000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccff00
  | 4, 9 => 0xffeeffaaff00ff00000000000000000000000000000000000000000000000000ffeeffaacccc0000000000000000000000000000000000000000000000000000ffeeffaaaaaaaaaa000000000000000000000000000000000000000000000000ffeeffaa00000000000000000000000000000000000000000000000000000000ffeeff00ffccff00000000000000000000000000000000000000000000000000ffeeccccffcccccc000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffeeaaaaffcc0000
  | 4, 10 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffccffcc000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeeffaaffccff00
  | 4, 11 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0fcf0f0f0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ffa0fff0ff00000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0faf0fff0f0f0
  | 4, 12 => 0xfffafafafff0f0f0000000000000000000000000000000000000000000000000fffafafaf0f0f0f0000000000000000000000000000000000000000000000000fffaf0f0fff0f0f0000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0ffc0ff00
  | 4, 13 => 0xfffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffaffaafff0ff00000000000000000000000000000000000000000000000000fffaffaaff00ff00000000000000000000000000000000000000000000000000fffaff00fff0ff00000000000000000000000000000000000000000000000000fffafafafffafafa
  | 4, 14 => 0xfffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafff0fff0000000000000000000000000000000000000000000000000fffafffaffc8ff00000000000000000000000000000000000000000000000000fffafffaffaaffaa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafcf8f0f0000000000000000000000000000000000000000000000000fffafffafafafafa
  | 4, 15 => 0xfffcffa8fffcff00000000000000000000000000000000000000000000000000fffcff00fffcff00000000000000000000000000000000000000000000000000fffcff00ffccff00000000000000000000000000000000000000000000000000fffcfcfcfffcfcfc000000000000000000000000000000000000000000000000fffcfaf8fffcf0f0000000000000000000000000000000000000000000000000fffcf0f0fffcf0f0000000000000000000000000000000000000000000000000fffcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fffcccccfffccccc
  | 5, 0 => 0xfffcfffcfcfcfcfc000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcfff0fffcfff0000000000000000000000000000000000000000000000000fffcfff0ffccff00000000000000000000000000000000000000000000000000fffcfff0ff00ff00000000000000000000000000000000000000000000000000fffcfff0fcfcf0f0000000000000000000000000000000000000000000000000fffcfff0f0f0f0f0000000000000000000000000000000000000000000000000fffcffccfffcffcc
  | 5, 1 => 0xfffeffaafffeffaa000000000000000000000000000000000000000000000000fffeffaafffcff00000000000000000000000000000000000000000000000000fffeff00fffcff00000000000000000000000000000000000000000000000000fffefafafffefafa000000000000000000000000000000000000000000000000fffefafafffcf0f0000000000000000000000000000000000000000000000000fffef0f0fffcf0f0000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcffccffcc
  | 5, 2 => 0xfffefffefffcfffc000000000000000000000000000000000000000000000000fffefffeffccffcc000000000000000000000000000000000000000000000000fffefffefcfcfcfc000000000000000000000000000000000000000000000000fffefffafffefffa000000000000000000000000000000000000000000000000fffefffaffccff00000000000000000000000000000000000000000000000000fffefffaff00ff00000000000000000000000000000000000000000000000000fffefffafcfcf0f0000000000000000000000000000000000000000000000000fffefffaf0f0f0f0
  | 5, 3 => 0xffff0000fffc0000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000
  | 5, 4 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000ffff0a0affff0000000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ffff00aaffff0000000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 5, 5 => 0xffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 5, 6 => 0xffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaf0f0a0a0000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ffffaaaacccc0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 5, 7 => 0xffffaaaaffffa0a0000000000000000000000000000000000000000000000000ffffaaaaffffa000000000000000000000000000000000000000000000000000ffffaaaaffff8888000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffccaa88000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffaaaafcfca8a8
  | 5, 8 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffaaaaffffffff000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaa00
  | 5, 9 => 0xffffeaeaffffeaea000000000000000000000000000000000000000000000000ffffeaeaffff0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccffcccccc000000000000000000000000000000000000000000000000ffffccccfcfccccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000
  | 5, 10 => 0xfffff0a0fffff000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeaaffffeeaa000000000000000000000000000000000000000000000000ffffeeaaffff0000
  | 5, 11 => 0xfffff0f0fffff000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fffcf0f0000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000fffff0f000000000
  | 5, 12 => 0xfffffafaccccc8c8000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffffaaafffffaaa000000000000000000000000000000000000000000000000fffffaaafffff000000000000000000000000000000000000000000000000000fffffaaaffff0000000000000000000000000000000000000000000000000000fffffa00fffff000000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 5, 13 => 0xfffffafafffff0f0000000000000000000000000000000000000000000000000fffffafaffffaaaa000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffffafafefefafa000000000000000000000000000000000000000000000000fffffafafcfcf8f8000000000000000000000000000000000000000000000000fffffafafcfcf0f0000000000000000000000000000000000000000000000000fffffafafafafafa000000000000000000000000000000000000000000000000fffffafaf0f0f0f0
  | 5, 14 => 0xffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefcfcfcfc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcfcfcfcfc000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa
  | 5, 15 => 0xffffffaaaaaaaaaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00fffff000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00fffcff00000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000ffffff00ffccff00
  | 6, 0 => 0xffffffaaffffaaaa000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000ffffffaaffeeffaa000000000000000000000000000000000000000000000000ffffffaaffccff88000000000000000000000000000000000000000000000000ffffffaaffccff00000000000000000000000000000000000000000000000000ffffffaaffaaffaa000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ffffffaacccccc88
  | 6, 1 => 0xfffffff0ff00ff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffeeffccffcc000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffccffcc000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffffff00
  | 6, 2 => 0xffffffff00000000000000000000000000000000000000000000000000000000fffffffafffffffa000000000000000000000000000000000000000000000000fffffffaffff0000000000000000000000000000000000000000000000000000fffffffaff00ff00000000000000000000000000000000000000000000000000fffffffaf0f0f0f0000000000000000000000000000000000000000000000000fffffffa00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000
  | 6, 3 => 0xffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffffffff0c0c0000000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000ffffffff00cc0000000000000000000000000000000000000000000000000000ffffffff0000ffff
  | 6, 4 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff55555555
  | 6, 5 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 6, 6 => 0xffffffffecececec000000000000000000000000000000000000000000000000ffffffffecec0000000000000000000000000000000000000000000000000000ffffffffccccffff000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffccccc0c0000000000000000000000000000000000000000000000000ffffffffccccc000000000000000000000000000000000000000000000000000ffffffffcccc8888
  | 6, 7 => 0xfffffffff0f00000000000000000000000000000000000000000000000000000fffffffff0c0f000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeeaaaa000000000000000000000000000000000000000000000000ffffffffeecceecc000000000000000000000000000000000000000000000000ffffffffeecc0000
  | 6, 8 => 0xfffffffffcfc0000000000000000000000000000000000000000000000000000fffffffffcccfccc000000000000000000000000000000000000000000000000fffffffffcccf000000000000000000000000000000000000000000000000000fffffffffccc0000000000000000000000000000000000000000000000000000fffffffffc00f000000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0f000
  | 6, 9 => 0xffffffffffcc0000000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff00f000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffcfcf0f0000000000000000000000000000000000000000000000000fffffffffcfccccc
  | 6, 10 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fffffffffffcfffc000000000000000000000000000000000000000000000000fffffffffffc0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffccff00000000000000000000000000000000000000000000000000ffffffffffcccccc
  | 6, 11 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xd5ee88ccf17c228a3d3efd65cf17c227b3d06a0a4cf17bbe7e3d47065a0f49a82743c5efda2cf57b6e183d46a09c4f57be1973d1ee0860f57c0d683d5eea7c0f49bb5f03
  | 2, 0, 1 => 0xd37066ecf49a82723c5eefa34f47b821d3d06ed8ccf4fc21683d5f016ecf4dc19c23d06ed8e0f17c227a3d26a0a48f17bbe7f3d1eef7c0f4da82913c5ee0a38f4fbf59e3
  | 2, 0, 2 => 0xd46a09bcf51a82903
  | 3, 0, 0 => 0xc5ea0861d94c5efab80c34d46a0978c34d06de8ccc34c5eef7c1d54d5f34c05684cbea07c1de4d37155a10d4d5ee8905f04c5ea0a35974c5ebc8cd684d1ea0861684d5ef85a0aa4c5ea09c9bb4d06a09c9e04cbebc7c1bc4
  | 3, 0, 1 => 0xd06a07c1dc4cbf067c1684d5ef8885684d5f0dc05684d1ee0b05f04d5ef76ecc34c5ea0941974cfee086d0d4c5ea08cddd4d5ef8689684c5ea09ea184c5ebc8cdbb4d3ea07c19e4d36fb6ecc34cbea0865984c5ebc92d684
  | 3, 0, 2 => 0xc5f0889d684d5edbb05f04d5f007c1684cbebc7c1974d36fb700c34d0714a810d4d06ed7c1cb4c5ea0941de4d5eda8ccc34d26a0a0cc34d4b4dc19684d3ea0861684d5f047c1684d2b41a82724d36a09bced4d36a0a08c34
  | 3, 0, 3 => 0xc5ea08d1974c5ebc7c1bc4d26a0980c34d5f015a10d4c5ea08cd984d46a0849684d3734c19684cfee08ccc34c5f067c1c24d37065a0ff4d3efd9e8c34d5ef85a0c34d2efd65d0d4c5eed7c1bb4d06ed7c1e04d56fd5a0c34
  | 3, 0, 4 => 0xd5efa5a0c34c5ee398d0d4cd3157c1684cbea0861bb4c5edbaf1f04d2b41bb5f04c5ed6a14c34c5ea07c1de4d06de8610d4cc6d698cc34cbea0861684c5ebc8d1bc4d5f137c10d4cbea09d1684d56c17c1684c5ee09f9d74
  | 3, 0, 5 => 0xd5eb87c1684d5f015a0ed4d5ef8b05684c5efd9e8aa4c5f067c1bb4d26a07c1934d5eda8610d4d36a09be524d1ee09f8c34c5f068d1684d46a0931684cbed698cc34c5efd9ea494c5ee8a82334d26de7c0c34d36a09bdcb4
  | 3, 0, 6 => 0xd1ef0b81f04d06de8d8c34c5efd9e9a24cfee08610d4c5ed69d50d4c5eef9a50d4c5ea09be334cbea0941684d06a09ca414c5ebc8d1974d5ee8b49f04d3efd925684d5eecb6df04d37065a10d4c5ea0a42334d46a0841684
  | 3, 0, 7 => 0xcbea08cd974c5ebc7c1d94d5f34ba1f04d3efd689684c5ef8af1684d36fb65d0d4d2efd6710d4d1ebc7c1684d5edb7c0bf4c5efd9ea214c5ebc7c1de4d3efd5a0aa4d5eeb7c1684d06ed9c90d4cbebc861684d5edd7c0c34
  | 3, 0, 8 => 0xd5f0172d684d5f015a0f54d06ed905f04d37065a0ed4d46fb5a0c34c5ebc9fd684c5f0891d684d46a0974c34cbf01a81684c5efd9e8c34d3efd885684d5ef765d0d4cbea093d684c5ee0a3e7e4c5ea0861bb4c5ebc9e9f04
  | 3, 0, 9 => 0xc5ea0941bb4d5ef85a0bf4d1ea07c1984d5f015a1094c5eed8cd684c5efda327a4c5ea09f9974c5ee09f8aa4c5ea0941684d26a097cc34d3efd5a0c34c5eed8e1684d36a0a566f4c5f089610d4d3ebc7c1684c5ee09ad0d4
  | 3, 0, 10 => 0xc5f09bf67a4d1ee07c1d74d370672d684cbee0968c34cbebc7c1bb4d36a09be414c5ee09fa214c5ea08cd974c5efdb067a4cbebc8d1684cbebc7c1684c5ee09f9a24c5ebc861bb4d5f01ba10d4c5ed6a26764d5ee87c10d4
  | 3, 0, 11 => 0xc5ee09f8c34d2f085a10d4c5f01a81bb4d06a0a5a724d3efdb05684cf6a0a14c34d3706949684d26a07c1da4c5ea08cdde4c5ea093dbb4c5eef96d0d4cf6be98d0d4c5efdb74c34cbea07c1dd4c5ea092d974c5ea0a39684
  | 3, 0, 12 => 0xcbea07c1984d0734a82724c5ed79d50d4c5eed7c1bc4d3efd5a0bb4c5f068cd684d3713a810d4d5eb17c1bb4cf6bc98d0d4c5eef7c1b14d5ee87c0ed4d5edb7c0b24d3f09bf5684d46a0a04c34d5edbad5f04c5ebc941684
  | 3, 0, 13 => 0xc5ebc7c1bb4c5efd89d974d5ef8b6cc34d37069bd0d4c5ea0a2a184d5e9a7c1974d5ee77c1684c5ebc8d1684cf6a09d50d4d06a0a10c34d06a08cd914d5eb47c1684cbf03a81684d5f05be1684cbeeaa81f04c5ebc8cd974
  | 3, 0, 14 => 0xd07157c10d4d5ef85a0b24d0734bb5f04d5ee87c1cb4d5ee87c0f54d5ef8ad5684d5ef4ba1f04d06bc97d0d4c5f0895d0d4d5eb37c1684c5ee0b067e4d56e07c0c34cbee8a81f04d5f01905684d3ea0865684d16a098cc34
  | 3, 0, 15 => 0xc5eeaa81f04cbea0861974d06ed7c0fa4d4b4da826f4d1ea0875684d5ee87c1094cbefd95cc34d36a0939684cbea0865684cbea09bdf04d1ee07c0b64cbebc7c1984c5ea0a2df04c5efd99d0d4d06a09c90d4c5ee19d50d4
  | 3, 1, 0 => 0xd26a07c1914d3734a826f4c5ea0861bc4c5ef8a81974d0ea0a14c34cfaa0a14c34cbea09c9684d2efd6ecc34d1ea07c1974d3706905684d1ee07c0aa4cc2bc7c1684c5eef9690d4c5ee07c1d64cbea0865bb4c5f03a81684
  | 3, 1, 1 => 0xcbebc865684d3ea07c1974cbea09c5f04c5f088a1684c5edba82184d1ee0885f04d5edb7c0aa4d5e9a861684cbebc8cd684c5ea0a49bb4d1ee07c1a24d5ebb7c1684d06ed7c10d4d06a09c8ed4cf6a0a26764d36bc9750d4
  | 3, 1, 2 => 0xc5f089950d4c5ea0a4d684cbeed7c1684c5ef0b827e4d1ee07c0c34c5ebc9edf04d5eb18cd684d36a0841bb4c5f03af1684d5edb885f04c5eeaaf1f04c5eef7c1b24c5efd921684cbebd7c1684cfeef7c10d4d5edb7c1a24
  | 3, 1, 3 => 0xcbea08cd984c5ea0861de4cbea07c1974d06a09c9cb4d5edb7c0c34c5ee0861b14c5ea0a45f04d36a09bd0d4c5ebc861bc4c5ebc9f9684d5f145a10d4c5ea0865bb4d06ed7c0ed4d5f01b49684
  | 4, 0, 0 => 0xd2b41a81f0645717a824f5a0ed5d5f17b6df030d747b06a07c1685c5ebc961f0435717c1a6f7c10d5cf734a826330d72fa82217c1bb5cbea07c19843573fa821b5a10d5c5ee096a2143574bbf60b5a10d5c5ea08cd973b5717a82435a10d5d3717a826f435717a82505a0aa5
  | 4, 0, 1 => 0xc5f01a81683b5717be2c1a81685c5ebc7c1684fd717a82185a1095c5eed905f05a1717a82185a11a5d3efd7c16830d717a81f065c48500317af2335a1317b5a6372cc35cbf17a81f065d73da8263434aa5d46a07a56830d717af1f05a0f95c5edaa8218435717a82537c1975
  | 4, 0, 2 => 0xc5ec1a827a7c1717b89f05a10d5c5eaf7c197435717a82335a1425d5eda7c1a2435717ae2a07c1685cff34b81f030d717af1f05a0f45c5ea08cd6850d717a82186ecc35c5ebc7c168435717a82335e0c35d06a09c968435757ad1f05a10d5c5ea07c168529717bf69e5a0c35
  | 4, 0, 3 => 0xd472fa82215a1717af2345a10d5cfee07c10d2a974fbf6a05a0c35d06de7c10d30d717a82636010d5c5ee0968f930d717bb2dba81f05cbea07c1a2259717a82507c1685c5ea0a155630d717c06bc5a10d5c5ec9a82185a172fa81f05a0c35c5ea07d568435717a81f065d3c5
  | 4, 0, 4 => 0xd5eb17c1683b5717af1f06ed0d5c5ea07c1bb4dd757cd2f07c1685c5ea08cd680a5757b6a217c10d5d2f34bf56830d73fa81f065d0d5c5ea08cd6849d717a81f06a9975cbebc7c1682a9717a81f06ed415c5ebc8d1683d1717af1f05a0515c5ee8b4aa07c1717a820b7c1bb5
  | 4, 0, 5 => 0xcbea09816830d717b76a07c0c35c5ea08cd972a971786168434805ca6a086197435717a82417e9685cbea07c1bb30d717a81f15a0c35d2efd5a10d2a9717a822b861685d2b17a82185a1717b825a434c35c5ee09890d30d73da82636890d5c5ea07c16e435757a69f05a0bf5
  | 4, 0, 6 => 0xcbea07c18c5a1757a61f06ecc35cf6a098e21435757bd9f05a0c35c5ea08ea185a1750d2efd5a0c35c5ea08610d1f1717af2635590d5c5ea07c1dd435717a82417c1975c5ead7c197435717baea07c1685d5ef7ac96843574bbf568434b95d3741a8276435717a81f06ed475
  | 4, 0, 7 => 0xc5eed7c197435717a82345a0aa5d5ee8a81f043574da826d5a10d5c5ebc861cb5a173fa82335a0c35d3ec1a81f05a173daf9f05a10d5cbea08c96830d73fb81f06890d5cbea07c168065717a81f06ed2b5cbea098d5630d72fa82107c1685d5f0e7c10d30d749c5ea07c1a25
  | 4, 0, 8 => 0xcbea0946335a1717a821865d505c5ea07c1bb2a974dbed68434ba5cfee0885f043574bbf5a25a10d5c5ea09f9d75a1717a82185a0fe5d36a09750d2e9717b81f0720c35c5ed698cf730d752d36a0841685c5ee09698c435717a82335a0bc5c5ee08615c435717a81f0779975
  | 4, 0, 9 => 0xd2efd88568435734b32c17c1685c5ea0939f05a172fa81f0660ed5c66a07c16830d72fa81f06e8c35d5eb67c16843572faf2a07c1685cd317ba2a07c1717a826f8610d5c5ea09416830d72fa82117c1685d5eda7c10d30d717a82337c1975c5ea07c197545721a81f06ecc35
  | 4, 0, 10 => 0xc5ea08cd925a1741a82185850d5d32a08856843573da8263434c35cbede7c16830d717a82185a0345d0734a825f30d73daf1f05a10d5c5ebc7c16840174fa81f05a0bb500357be16830d357a71f05a0c35c5ef7a8197435717b32335a0c35cbecd7c1bb30d741a82726450d5
  | 4, 0, 11 => 0xc5efd791bb30d717a82335a0ce5c5ea07c16a30d717a820465d0d5c5ed07c168435740a8263434c35c5ea09d556435717a81f06eda25d26a07c16330d717a82185a00a5d5ee87c10d30d717bf65782d0d5d06ed7c168435717af1f05a0ed5cfee07c0f930d741a825f434aa5
  | 4, 0, 12 => 0xd2ebc7c168435717a82897c1975c5ea0906205a1717c1a417c168500317af1f06f133fb81f0434c35d5f17be16830d717a81f05a1455cbea08656843574dcd2a0841685cbea05a0c31b9741b79f03b4c3500357c0568435317b827e6c4c35c5ea07c1bb4cd717af1f05e50d5
  | 4, 0, 13 => 0xd26a07c16130d717b825a3b4c35cd2a07c19740d717af1f06eced5c5ed698d8143572fa81f064d685c5f01a81cb5a1717b827e7c0c35c5ea0885f06ed717c06a05a0f55c5ea07c19843572ba82335a0c35c5efda824165d717a82335a0b25cbebc7c16830d717a81f065d485
  | 4, 0, 14 => 0xc5ea07c1cb685757c5f015a10d5c5ebc975f0435741a825f6890d50032fa82185a1317a823365cc35cd317a826f7c1741b7ac17c10d5d2efd5a10d30d729a82335a0aa5c5ea07c1e165d717b06335a0a45d5f34af5f05a172fb06a07c1685c5ea07c1d565d72fac6a07c1685
  | 4, 0, 15 => 0xc5ed69da63435757ac5f05a0f55c5ee0b065a435717a82836ecc35cbefb7c16830d757ba6da7c10d5c5ed67c1cb68972fc26a07c1685c5ea0a5a725a172fa825d7c0c35d5f02bdd68435747a827e5a0c35c5ee0a827e30d717a826a5a10d500317a81f0779317a81f0774ed5
  | 4, 1, 0 => 0xc5ebc7c1681e1717b5a41885685c5ea080597435751c5ea0885685d06a097e21435717af2417c1975cbec1a81f06ed717af1684347e5cbea07c16813173fb81f06310d5c5efc9056830d717af25b5a10d5c5ee09f9cb30d734c5efd95cc35c5ea0999f0435757ac5f072d685
  | 4, 1, 1 => 0xc5eb2a82335a1741a81f067d0d5c5ea08cd681a1752d36fb5a0c35c5ea08d16830d717bc2e07c1b15d06a09ce5f435734c5ea0861975cbf17a82185a1752d36a0974c35c5ea07c1d865d72fb15f05a0c35c5ea089df065d722af1f05a10d5c5efd95d0d2a9717a8253861685
  | 4, 1, 2 => 0xcc2a07c1682a9734c5ea09c9685c5ea099618435717a82947c1bb5cbecdb05f05a1757cd2db7c0c35c5ebc7c1bb2a9717a82185a13c5c5eaf86168435747b81f05a0c35c5ea07c1bb30d745a81f05a0c35d5eda7c0ed30d717af2345a0aa5c5ea07c1974ed741a82417c1915
  | 4, 1, 3 => 0xc5ea0a155930d717c06e8a810d5c4aa07c168435717af1f05a1315cbea08cd6851d74ca8263434c35c5efd95da2435757b6ac17c10d5cf6a098ced30d751a81eb5a0c35cfea086168435717a82186a9685c5ebc7c1684c1741bb5f06450d5c5ebc7c1b15a1717ba2a07c10d5
  | 4, 1, 4 => 0xd3734a825d30d717bf6578850d5c5ebc7c1c45a1717a82107c1bb5c5edf7c1cb30d717a8241861685c5ead8616843574cbf568434c35c5ea07c1bb63174da826f5a10d5c5ea07ed6830d717b59f065d0d5d5eb17c168425741a825f434c35d5f34a81f065d717bbea07c1cb5
  | 4, 1, 5 => 0xc5ea08cd682e9734a826d7c1685d5ec9b05f05a173fb81f03b4c35d5eb4a81f05a1717a82977c1975c5ea099df0435717a82326ecc35cbea0865683b573db06a098d0d5d3734bed6830d717a81f06ec195c5ea09ea3330d757b6e9a7c0c35c5ea0946335a1717af2347c1685
  | 4, 1, 6 => 0xcbea07c1975a174da82105a10d5c5ebc7c1683d5757ba2c17c10d5cbea07c1ad30d74dbfaa05a10d5d5ee8ac5f0435717a81f0660ed5d36fb5a10d2a9741b79f0710c350034dc1968435357cd2b57c1685cbea07c1df5a1757b6df05a0c35d36a09750d2a9717a82186150d5
  | 4, 1, 7 => 0xc5ed698daa30d757cd2f75a0c35c5ea0946336ed757d2ac17c1685c5ea08cd682d5717a81f06892e5d2efd5a0ed30d717af1f06390d5c5ea07c16930d72fa82335a0aa5c5ea0a116830d717a81f065d435c5ebca82345a1717a8233645685c5ebc7c168455717af1f072d685
  | 4, 1, 8 => 0xd5ef75a10d2a9717af1f0785975c5ea07c1cd6ed6a08cd6830c735c5ea08ce185a1717a81f0729a25cbea07c1df6ed72fa81f0660c35c5ea07c197541717af2a07c1bb5c5ee09ddf030d717b5a335a0c35c5ea07c1c030d73fb82c17c10d5c5ea0845f06ed741b79f072cc35
  | 4, 1, 9 => 0xc5ea07c16851174bbf6c15a10d5cbea095df030d747b81f0434c35c5ee4b5a63435717b825a72cc35d5eb5a69f05a1717a82335a14d5c5ea0a3e7e5a1717af2577c10d5c5ea07c1b565d717a7df05a0c35c5ea09bdf043574dc5f065a10d5c5efd9ea4130d717af1f072cdf5
  | 4, 1, 10 => 0xcbea08cda25a1717a81f0779435cf6a07c1bb30d757a69f05a0b25d02a07c1a2435717bf657434c35d5eb47c16830d74dbeda25a10d5c5ee09b25a435717af1f06d9685d3ea08cd6830d717b5a63904c35c5ede7c1bb30d717a82195a10d5d36a0975a243572facea07c1685
  | 4, 1, 11 => 0xd36fb88568435717a82455a0c35c5ebc8d16830d741a82727c10d5c5edbad6a07c1717a821865d0d5d06eeb79f043572da82335a0c35d36a097621435717a82899d9565d06a09c9a2435717b6abc7c10d5d36a09c25d43574bc26fd5a10d5c5ebc94e185a173da8263434b35
  | 4, 1, 12 => 0xd5ef2b69f030d72fa8233885685cbea097d6830d717a81f06ec455d5f0f5a10d30d717a81f074cc35d4b17a81f065d717af1f05a1095cbea07c1680c174da82315a0c35d5ef768968435717af1f05a11a5d5f34ac9f05a1717a81bb30c6e5c5ebc97d6843572fb6aa07c0c35
  | 4, 1, 13 => 0xc5ec9af1f05a1717ac6a07c1bb5c96a086168435717a82755ed0d5d2ea07c1bb30d717a82185a1485cd317bb5f05a1717a8289861685c5ebda69f05a174fbf6415a0c35d06de97d0d30d717ba2a07c0ed5c5ea09ad68435717c21e55a10d5c5edba81f02c9717af1f06ecc35
  | 4, 1, 14 => 0xd06a097ced30d741cbea07c1a25cbea07c197435717a821878568500317a82186ed317ba2bc7c10d5c5ea09c968435757b69f072cc35c5f157c168435717bf6e0a24c35d5ef788568435734a82185a1035d5edb7c10d30d717a82015a1505c5ea083997435717b06a07c1bb5
  | 4, 1, 15 => 0xcf6a098dcb30d717b39f05a10d5c5ea07c1bb131757cd2f85a0c35ca6bc7c197435757a61f065d0d5d07107c10d30d72fa82197c1685cbea07c1682fd400c5efd9e8c34c5ebc8adf05a1717bedf06ecc35d2b17af1f05a1717bbebc7c1cb5d06a09890d30d717c26a07c1bb5
  | 4, 2, 0 => 0xc5ea089e185a1717af2335a10d5c5ea08cd684dd717a827e5a0aa5ca2a07c19743574dbed68434c35d36a0841683b5717af23a7c1685c5ebc7c10d1f1741b06a097d0d5d2717a81f077d74da825d434c35c5ebc906185a174ad06de7c0c35c5ea08cd68505717a823382d685
  | 4, 2, 1 => 0xc5ea0a09f030d717a82185a13b5cfee07c1cb30d717a81f95a10d5cbef0a81f05a1717a82335a1475c5ea0942335a1717aa9f065d0d5d06a09c90d30d717b5a8998cc35c5f05be2a05a172fa82335a0c35c5efd9f25730d734c5ea07c1975c5ef9b810d30d729a81f05a1435
  | 4, 2, 2 => 0xcbec77c16830d400d3efd5a0c34c5ea0905684d9717af1f065d505c5ea08cd684ad757b69f0424c35c5eed7c1683e9717c1a185a10d5cbee07c15c30d717a82498cd685c5ebc7c1683f9757a62335a0c35d5ef75a10d30d717a826f7c0ed5c5eb4a81f05a1757be29a5a0c35
  | 4, 2, 3 => 0xd5eb97c168435717a826965d0d5cbea07c1815a1717a82487c1685c5ea09f9a25a1757b6ac97c0c35c5efd9ea2730d717b81f075db15c5efd95ced30d717a829a7c1975c5ee7a81f05a1717a82336ed475c5ef0b825a43574bbf5cb5a0c35cbea08cdbb30d717a82195a0ed5
  | 4, 2, 4 => 0xd2efd95d0d30d717af1f06f1685c5ed686168435717af1f05a0345c5efb7c1c030d757b69f0434bf5c5ebc7c1683ed72fa82195a0c35c86a08cd6830d717a82335a0aa500317a82505a1357cd2a0861685c5ea0861973b5741bb5f06890d5c5ef8b6ea030d757cbec17c1685
  | 4, 2, 5 => 0xc5ea07c1bb65d717a824b5a0aa5d36a09761143572fa81f030c6c5c5ea0a5e185a1717af1f05a00a5c5ebc8619743572fa81f05a0b75c5ea07c1df6ed717af25a5a10d5c5efdb0657435717bf5e465d0d5d5ec1ad1f05a174fc5efd5a0c35c5ea09fa215a1741af1f05850d5
  | 4, 2, 6 => 0xc5ef4ba2a07c1717a82725a0ed5c5f09bf657435717acea07c1685cbea07c1682c5717a82336ecaa5d06eda81f0435717a81f072d725d1ea07c1d75a1717c19f05a0ff5d4ee07c10d30d72fa82767c1685c5f01a82415a172fb36335a0c35cbea09696830d74dbee115a10d5
  | 4, 2, 7 => 0xcc2b1a81f05a1717a8233689685cd317c19f05a174fbf6275a0c35c5ea0936335a1741c3ea0434c35d36bc7a568435717a824165ce65c5ef8ad6a05a1717a8240885685cbea07c1973b5717a821b5a10d5c5ea08616850d717a81f077968500357ba1f0435317bb5f05a10d5
  | 4, 2, 8 => 0xd36a0974ed30d717a8233609685d36a08596843572fa81f06ecb150032faf1f05a1327af1f05a10d5c5ea0861b55a1717be2a05a0b25d5eb1905f05a1749a81f06e0c35c5ea08cd684cd741a825f710c35c5ee8a81f072d717a82185a1505c5ee8a81f03d5717af2287c1685
  | 4, 2, 9 => 0xcbea07c168509400c5ea08cd974c5ea08cdbb689717a827e5a0c35c5ea07c17851d72fa81f05a1435c5ea07c1973e574dc3aa0434c35c5ebc8cd683b5741a825f72cc35d5ef85a10d30d72fa81f05e0c35c5ea08ce215a174dbed683b4c35d5f17ba1f0435717a81f0779bb5
  | 4, 2, 10 => 0xcfef0b81f043574dbeec15a10d5cbea07c16849d717a81f065cf45c5ea07c1bb0c1734c5ebc7c1975c5ea07c19743572fc5ebc7c1685d36c1a825d43574bbf62b5a0c35c5ea07c168519717a81f065d3f5c5ebc94df05a1741bb5f0434c35d1ee07c1b130d757b95f05a10d5
  | 4, 2, 11 => 0xd36fb9750d30d72fa81f065caa5c5ea094d683a5717a81f065c515d36a0a1e5d30d717af1f06f0f45cbec1a82335a1717af1f06f10d5c5ea09f9bb30d729af1f05a1505d4b17a82185a173da82636050d5d36a0841cb5a1717a8233885bb5c5ea097dbb30d757bdd683b4c35
  | 4, 2, 12 => 0xd36a08796843573da827698d0d5cfebc7c16843573da81f072da25cbea086168435717af1f06a9685c5ebd7c1683b5717a826f7c1cb5d1ee0a81f030d757bdec15a10d5d5edc7c10d30d717af1f05a13c5cbea07c168321741cd2a07c1915c5efd9850d30d717c22a094d685
  | 4, 2, 13 => 0xc5ebc8cd682a9717bf65772cc35ca6bc86168435757a62185a10d5c5ebc7c1b25a1400c5ee09f8c34cf6a0906215a174da826f7c10d5c5ea08cda225974bbf5683f8c35d36a094a105a1717a82335a0c35c5ea07c1de435747b81f072cc35c5ea07c1bb2fd717aa9f05a1505
  | 4, 2, 14 => 0xca2a086168435717bf64989d685c5ea0861cb65d757d06f07c10d5c5ea09416850d73fb81f0434b45cbea08016830d74da826f8850d5c5ebc905f05a1717a824b5a0c35d5ef95a10d30d717a82948cd685c5ea0932335a172fa81f05a0bc5c5ea57c168435717a82186ad685
  | 4, 2, 15 => 0xd5edba81f030d717af2b37c1685cbebc7c1682c5717aaa185a10d5d06de905f030d717bc2a07c1bb5cd317a82185a1717af1f06150d5c5eed7c1683b572fa82215a09d5c5ea08cdbb30d72fb6ea07c0c35c5ea07c1bc2a9717a826f949f05cfee09690d30d717a82005a1475
  | 4, 3, 0 => 0xc5ea09c9cb5a1717bf6275a0aa5c5ee07c1be30d717c19f05a10d5c5ec77c1bb30d717b825a904c35c5ea08cd68065717a8233841685d5e9a7c1682a9717c22a0905685d2b41a825f30d743a81f06ecc35c5ea07c17330d717a82185a1525c5f0881968435717a8233631685
  | 4, 3, 1 => 0x32fa81f0661317b6ea07c0aa5cbeb5a81f05a172fa81f05a0ce5cf6a07c197435757c5ec17c1bb5c5ea0a6a185a1717a81f06ed815d06a07c1b930d741b79f06490d5c5ebba81f05a1717b79f065d0d5c5ea07d968435717af2337c1685cbea07c1925a1717af2185a1505
  | 4, 3, 2 => 0xc5ea0885fc5a1717b82a0861cb5c5ea07c1bb2dd72fa81f05a0b25c5ea09456828174da825d72cc35c5ea08cdba30d717af22c7c1685d36a09bd0d30d717af2a08cd685c5ea07c1973b5734ca6bc7c1685c5ef7af16843572fa82235a0c35c5ea08ce115a1717a8272781685
  | 4, 3, 3 => 0xc5ed698d0d2a9717a81f07450d5cbec17c168291717bbea07c1e15c5ea07c1da6ed717af1f065d0d5c5ea09d9f06ed717b36336ecc35c5ea0969bb30d717a82185a02c5c5ec1a827e5a1755a81f05a0c35d5e9a7c1a25a172fbdea05a0c35d36fb72d6830d734c5ed698cc35
  | 4, 3, 4 => 0xd5eda905f030d72fc5ea07c1985cf6a098daa30d717a81f05c50d5d3ea09e9f030d72fa81f065cc35d5f4dc2568435717b7a335a0c35c5ea07c1bb2c5717a82186ed685d2ea07c197435717af2045a10d5d06e5a81f0435717bf62768968500357ad1f05a1317af1f065cf45
  | 4, 3, 5 => 0xc96bc7c168435741a81f06450d5c5ebc7c16852172fa82185a0ed500317af2345a1317bf67a5a0c35c5ea07c16850d717af2897c1685d5ef772d6830d751a82305a0c35c5efd95e2b30d717bf60a5a10d5d5e9a885f05a1736a81f05a0c35c5ea091e185a173da82335a0c35
  | 4, 3, 6 => 0xc5ebc7c1e15a1757c5eb47c1685d06df7c10d30d400c5ebc7c1bb4d36a09be10435717bedf065d0d5c5ea07c1e138974dcbea0885685cd2bc7c16840d717a81f06ed4b5d36a07a5bb30d717a81f0778ed5c5efd89e215a1717bf6bc905685c5edba81f068974dc4168434c35
  | 4, 3, 7 => 0xc5ea07c1971e1717b06a08cd685c5ea07c1bb509717ac6a08cd685cbeb2a81f05a1717b5a636890d5c5ea07c1bb50d74ba82335a0c35c5ea065d0d1f9717a81f073d975cbea07c1681a1717b6ea0885f05c5ebc8cd6830d717bf66895d0d5cf6a098e4130d717a81f072d2a5
  | 4, 3, 8 => 0xc5ebc7c1bc2a9717a82185a13f5c5ebc80568435717bf6775a0c35cfee0905f030d717bf6573f8c35c5ea0a15a430d747a81f05a0b65c5efc98d0d30d717bbdf05710d5c5ea07c1dc5a1717a81f06f0c35c5ea0861683e5717b35f065ced5c5ed37c1683d1717b85f065d0d5
  | 4, 3, 9 => 0xc5f067c1683b5717a81f0689745c5ec1a82336ed717a82335a04c5d5f52bf56830d757a69f05a0c35c5ea0861683d1717bee335a0c35cd317af2185a1757bdeda434c35c5ea086168435717c26a08cd685c5ebc89df05a1717a825d8ccc35c5ea07c1bb49d717b5a638850d5
  | 4, 3, 10 => 0xcbea07c1982c5717a82185a0515c5ea092a185a1717b35f05a1435c5ec58cd6830d717c52a05a10d5c5efd89d6830d717c22bc905685d5ef75a10930d757be1f05a0c35c5eed7c1cb5a174bbf6415a0c35c5ebc7c1684ed717b81f06c4aa5c5f01b4aa05a1731b59f05a0c35
  | 4, 3, 11 => 0xc5eed7c1e05a1717b6ea07c0c35cbea0945f05a1741b79f03e0c35c5ea07c1974c5757bdec95a0c35c5ea0861bb435400d06a09c90d4c5ea07c1de2a974da8261434c35c5ee07c18b43572fbe2a05a0c35c5ea07c1974c1717a81f06c5975cbea0861682a9717a81f06710d5
  | 4, 3, 12 => 0xd5ef75a10d2fd757b4ac17c1685d36fb8e96830d717b06777c1685d5ed2ac5f05a1717bf67a434c35c5ea0a566f7c1757c2ef75a0c35c5ee37c168435757c05f05a10d5d36a09763a30d72fa81f05a0ba5cfea07c1bb30d717a81f0759685d5ef8a816830d740b81f0434c35
  | 4, 3, 13 => 0xcbea07c1682d5741c5ea09c90d5c5ee07c1b1689717b7e63434c35d5f52b05f05a1717a82006ecc35d5edaac9f0435757cd2bc7c1685c5ebc7c1973b5747a81f05a0aa5c5ed786168435717a827a925f05d1b3da826330d72fa81f0645685c5ea07c1c465d757cc2c17c1685
  | 4, 3, 14 => 0xd3707bed6843572fa82187c1685c5ebca81f06f1717be2a05a0aa5c5ea07c168325717a89f05a10d5c5ea07c1cb65d717a81f065cf55cbed67c16830d757c06a05a10d5c5ea0885bb275741b79f0434b55c5ea07c96830d73da828998cc35d5ee87c168435717b5a63434c35
  | 4, 3, 15 => 0xc5ea07c1e065d757a79f05a0c35c5ebc7c16850d717a82797c0c35d12a07c16830d734c5f01a81685d5ec9ac9f05a1717ba2a0905f05c5ea09e9f02a9717b31f06ecc35c5ee0885f06c5717a82215a13950032fa82195a1317bf6dc434c35d06a07c1913b5717a81f0764aa5
  | 4, 4, 0 => 0xc5ebc7c1b55a1717a81f06ecce5c5ede8616843572fc5ea0865685d3ea0925f05a1741a825f904c35c5eef7c15d435717af1f05a1505c5ea08cd975a174fbf568434c35c5ea07c179541717a82336b4c35d06a09b5f0435747a81f0689685c5ea07c1bb649717a823377d685
  | 4, 4, 1 => 0xc5ebc7c1bc30d717a82185a0ed5caea07c1bb30d717a81f06ecb25c5ea094e1865d717a823377dbb5d5f015a10d30d717a82505a10d5d5f34b05f05a1757cd2b17c1685d1ea0885f05a1717be2a0689685c5ea088dbb30d73da82185a10d5c5ea086168401717a81f075dbb5
  | 4, 4, 2 => 0xca6a07c1bb2a972fa82335a0b15c5ea07c197425717be2a0885685cd328b05f05a1717a82578ccc35c5ec17c1bb291717a81f065d1a5c5f0dc06a05a1717a82365a0c35d5f4ab81f030d741a825f6490d5c5ea097d9743574da8241841685c5ea09e9f0689717bdea06ecc35
  | 4, 4, 3 => 0xc5f04a81f05a1717b26a07c1975cbea08616830d717a827a885f05d2ea086168435717af2185a0f45c5ea09f56830d741a81f06690d5c5ee07c1b130d72fa825e7c0c35c5ebc86168435717b825a6d4c35c5ed2af1f05a1757cd3097c1685c5ea08617943574fa81f05a0aa5
  | 4, 4, 4 => 0xc5efdb06275a174ba81f06710d5cbea082df05a1717b827e5a0c35c5f067c1cb5a1717b6aa08ccc35c5ea07c1df26574dc5ea0885bb5d5ec1a69f05a1717a826f905f05c5ea07c1de30d400d06ed7c10d4c5ea0861bb3b5717a8250861685d5efe7c168435752c5ebc7c1685
  | 4, 4, 5 => 0xc5ea07c1bb1a174dc19f05a10d5cbebc7c16843572fa81f05a1375c5ea08adf065d717bf657904c35d233fb81f030d74ac5ea07c1975d5ed97c16830d717bee185a10d5cf6d698d0d30d717a81f05a0f65c5ea097618435717a82335a0305c5ebc8396843572fa81f05a1415
  | 4, 4, 6 => 0xcbea07c16851d717a8241861975cbea0865682c572fa81f0655685c5f09bf6275a1753bf568434c35c5edbb06a07c1741c5eed7c10d5c5ed698ced30d717c02a07c1685d3ea07c1a25a1717a82636a0c35c5eb2a81f06ed747a81f05a0c35cbebc7c1683d17177c197434805
  | 4, 4, 7 => 0xd3ea0885f05a1717a81f0764c35c5f087916843572fa82147c1685c5ea07c16d43574dc1aa05a10d5c5ef8a816830d717c1a527c1685d0717a8233689717b36185a0ed5c5ea08cd97435717a82185a0785d06a0a225f30d738a81f05a0c35d370688568435717a823a7c1975
  | 4, 4, 8 => 0xc5ea09ca415a171ca81f05a0c35c5ea07c1973f974dbf168434c35cbea07c1bb51d734c5ebc7c1685d5f34ad1f05a1717a82818ccc35c5ea09e9f030d717b5ac198d0d5ceaa07c1682c5747a81f06ecc35c5ea093d68435717a82335a0bf5c5ebc7c1cb65d72fa81f05a12b5
  | 4, 4, 9 => 0xc5ede8d96830d741b79f0434aa5c5ea0945f06ed717a82185a1305cbea07c1682a9717a82186c5685cbea07c1985a1749cbea07c1a25d06a07c1cb645717bbdf061d0d5d0734b79f030d717b8280968c35c5f01a8168435717a82186ecaa5d36fb5a0fd30d72faadf05a0c35
  | 4, 4, 10 => 0xc5ea07c1973ed73fb81f06d4c35c5ebca69f05a174da825d904c35d06a07c1e0645717a81f076dbb5cfaa08cd6830d400d1ee07c0c34cd317b825a30d717a81f06ecba5c5ea0941683b5717c4ea07c10d5c5eed9c968435717a82185a1315c5ef0a82335a1721a81f05a1475
  | 4, 4, 11 => 0xc5ea096997435717a81f06ecb55c5ea0861c45a172fa81f06ecaa5c5ea07c168531717bf62e5a0c35c5ee09f90d30d717bf63e5a0c35cbecd7c16851d757ac5f05a10d5d37065a10d30d717b825a434aa5c5ee08cd5c30d717a81f065c345c5ea07c1bb64574dbee415a0c35
  | 4, 4, 12 => 0xd4717a82515a172fa81f0689685d1f17b81f030d757c5ec18cd685c5ea08cd815a16a07c1bb30c735c5ea0861f06ed72fa82127c1685c5ee0af1f072d757c06c15a10d5c5ed67c1bb30d757c06b15a10d5c5ea07c19702974fa81f05a0c35c5ebc861683b5717b829c7c0c35
  | 4, 4, 13 => 0xcbea0885f05a1717a827265d0d5c5efaa816830d717b82c17c1b15d36a07a597435717a827555d0d5c5efd9e9f030d717a82186390d5c5ebc7c1bb5a172fa81f05a1335cbefd7916830d400d36a09bd0d4d06de7c1a2435757bde415a0c35c5ea0861cb5a1717a82185a0f55
  | 4, 4, 14 => 0xc5ea095e18435717af2415a0e65cbea07c1bb689717a82768cd685d06de885f0435717af9f05a10d5d370684168435757cd2da7c0c35c5ea0861cb37d741a825f434b55c5ea0861e165d72faf1f05a0ed5c5ee0969a2435717a823330c6c5d06a08cd6130d400d5edb7c0c34
  | 4, 4, 15 => 0x317a8252861685c5ea08cd682c5757b69f0434aa5cb6a07c1bb30d717bf6a09e8c35cc6a07c16830d400cbea07c1974c9ea07c197435717a828c9e9f05
  | 5, 0, 0 => 0xd3717a82185a10d6c5f107c168434c36c5ea07c1895a10d6c5ea08cdf05a1476c5ea07c16830c0a6c5ea086197434c36c5ea09d9f05a10d6c5ea096968434c36cbea08cdf05a0c36c5ee0af1f05a10d6c5ea098968434c36003177c197434245c5ebc7c168434106c5ea07c1bb30c476cd317a82215a09d6c5ea07c168434b46
  | 5, 0, 1 => 0xc5ea08fdf05a0c36c5efda822b5a0c36d3ea089df05a0c36c5ea07c16852cf96c5ea07c1e96ecc36c5edab06a07c10d6cbee0a81f05a0c36c5ea07c1cb57cc36c5ea0905f05a0aa6c5ea07c168434b16c5ea08ea117c1686d06d8a81f0434c36c5ead7c168434aa6d4aa08e5f05a0c36c5ea086168434836cbea07c16830c106
  | 5, 0, 2 => 0xc5ea07c1bb40cc36c5ea08cde45a0c36c5ec1a81f05a11a6c5ea07c185434aa6c5ec1a825f5a10d6c5ea098d815590d6c5ea0905e75a0c36c5ea09be107c10d6d0717a81f0688ed600317a8197434415d5ef77c168434c36c5ea07c168434d86c5ea07c197434ed6c5ea07c1a25a13c6cbf17a82217c1686d36fba8168434c36
  | 5, 0, 3 => 0xc5f0aa81f05a0c36c5ea07c168464c36d4b4dc5ea0885686c5edba829a7c0c36c5ea086168434df6c5ea07c16852d0d6cd317a81f0649686c5ec1a81f06ecc36cfea07c1a25a10d6d36a07a568434c36c5ea07c1aa689686c5ea07c1683b4bf6ca6a07c1915a10d6c5ea07c16830c526c5ea07c1683ccc36c5ec1a81f05a1096
  | 5, 0, 4 => 0xc5ea0861685710d6c5edba81f05a0c36c5ebc7c168434e66003178cd6830c24500317af1f05a0f45d5ef7a8168434c36d5ef7a6168434c36c5ee0955f0434c36c5ec9b06a07c1686c5ea07c168434ac6c5ea07c168434d3600317af1f05a10d5c5ea07c1a95a0c36c5ee0a81f06d4c36c5ea0885f05a13c6c5ea09c968434c36
  | 5, 0, 5 => 0x341b79f0434c35c5ea0885f06a9686c5ea08cdf05a0aa6c5ea07c1683c8c36c5ea07c1c85a0c36c5ee8b06a07c10d6c5ea07c178434c36c5ea086168540aa6c5ea07c1cb689566c5ee8ac6a07c10d60032fa81f05a0c35c5ea07c1995a10d6c5ea09698c5a10d6cd317ad6a07c1686cd317a81f05a0ce6c5ebc7c168434bf6
  | 5, 0, 6 => 0xc5ea0959f0434c36d2b17b06a07c1686c5ea0906215a1566cbea07c1eb5a0c36cd317a81f05a0b26c5ea08cd683b4c36d2ea08adf05a0c36c5ea086168434826c5ea07c1685090d6c5ea0905f0689686c5ef0a81f05a0fc6cbea07c168398c36c5ea08ddf05a0c36c5ea07c16850d0d6cfea0885f05a10d6c5ea09da635590d6
  | 5, 0, 7 => 0xc5ef7a8168434aa6c5ea094df05a0c36c5ea07c16849d0d6c5ea07c1684e0c36c5ea098ded434c36cd317b05f05a0a46c5ebda81f05a10d6c5ea07c19761d0d6cbea07c16858cc3600317b825a434c35c5ed698d68434c36c5efda7568434c36c5ef0a81f05a0ed6c5ec1a822b7c1686cd317bdea05a0c36c5efd905e45a0c36
  | 5, 0, 8 => 0xc5ea0985f0434c36c5eed7c1a25a10d6c5ea0885ff5a10d600317a81f06ed475cd317a81f065cc36c5ea07c168434d06cbf17a81f05a0c36c5ee07c15c3b4c36c5ea0906217c1686c5ea07c1cb65d686d5f4da82215a10d6c5ea0821f05a10d60032fa81f06ecc35cd2a08e5f05a0c36cd329a81f05a0aa6c5ea098e185a10d6
  | 5, 0, 9 => 0xc5ea07c197434aa6c5ea08cdbb3b4c36c5ea08cd6851cc36c5ea07c1974349c6c5ea08cd683b0c36c5ec77c1683b4c3600317a82417c1975c5ec1a82335a10d6cf6a07c1815a10d6c5efdb8263434c36d0717b79f0434c36c5ea07c1d05a0c36c5ea09d5f065d0d6c5eb5a829a7c1686c5ea07c1cb5a0b86c5ec1a823a7c1686
  | 5, 0, 10 => 0xc5eaf7c168434c36d3734c5ea0885686c5ea09763a7c0c36c5ea0861f05a1506c5ea086168434966cbea07c168584c36c5ea07c1815a0ed6c5ea0a69f05a0b26c5ea08cdf0689686c5eb4a81f05a0c36d5eb2a61f05a10d6c5ea081168434aa6c5ea07c1835a10d6c5ea07c1684344e6c5ebc7c1685850d6c92a07c168434c36
  | 5, 0, 11 => 0xc5ea07c168520aa6c5ea09f9b15a0c36c5ea086168434ba6c5ea0a25f05a0aa6c5eeda81f05a10d6cbf17a81f06ecc36c5ea07c1cb494c36c5ea09060f5a0c36c5ea07c168434976c5ee0b05f05710d6d06de7c161434c36c5efb8e9f05a0c36c5ea07c1745a0c36c5ea07c1684348e6c5ea07c1684f0c36d5f17b05f05a0ed6
  | 5, 0, 12 => 0xc5efd89d68434c36c5ef7a81a25a10d6d4b17a81f05a0ba6cd317acaa07c1686cd2a07c16840caa6c5ea08ce217c1686cfea07c168434c36c5ea07c1aa5a0c36c5efda82415a0aa6c5ea095df072cc36c5ec17c168434bf6d36a0845e95a10d6c96a07c168434aa6d5e9a7c168434c36c5ea07c1683f4c36c5ec1a81f05a0fe6
  | 5, 0, 13 => 0xc5ea07e9f05a10d6c5ea07c1684b4c36c5ea0926277c168600357b69f0434c35c5ef2b6aa07c0c36c5ea07c1e15a0aa6c5ef37c1b15a0c36cd2a07c168424c36c5f0fa8168434c36c5ea07c0ed30c6c6c5ea07c1975590d6c5ea09f9f05a0c36d06a07c1613b4c3600317a81f06ecaa5d5f17a81f06ecc36c6b17a81f05a0c36
  | 5, 0, 14 => 0xc5ec47c168434c36c5ea0861684345f6c5ea07c1a265d0d6c5ea0905fe5a0c36c5ea080168434c36c5ee4a81f05a10d6c5ebc7c168434416c5ea097dc45a0c36c5ea07c1bb390c36c5ea08cd6830caa6c5ea07c1683b8c36c5f07bedf05a10d6c5ea09d9f05a0ed6c5f09a81f05a0fe6c5ecd8cd683b4c36c5ea0969683b4c36
  | 5, 0, 15 => 0xc5ea07c1df6ecc36c5ea08616855d0d6c5ea05a10d30c566cbea07c16830c416c5ea0871f05a10d6c5ea0885684349d6c5ea0905f05a0c36c5edaa81f072cc36c5ead7c168434c36c5ea07bd68434c36c5ef7a82215a10d6c5ea07c1cb5d8c36c5ebc7c168434246c5ea07c168434586c5edba81f0434c36c5ea07c1683b4b16
  | 5, 1, 0 => 0xc5ea07c185434c36c5ebc905f05a0aa6c5ea07c16846cc36c5ea07c10d30c386c5ea097dcb5a0c36c5ea08857c5a10d6c5ea0885ea5a10d6d06c1a81f05850d6cbea07c16830c246c5ef07c1885a10d6c5ea07c1cb5a0306c5ebc7c168434a46c5ec1a81f05a0346c5ea07c1684e8c36d4b17a81f05a0bd6c5ea0905f0688966
  | 5, 1, 1 => 0xd5f17b69f0434c36c5ec1a81f05a00a6c5ea080568434aa6c5ea09f9cb5a0c36d36a07a5683b4c36c5ea07c168434d96c5ea09d9f05610d6c5ea0885f065d0d6c5ea0a25f0689686c5ec1a825a5a10d6c5ea07c168434af6cbea07c16830ca46c5ebc7c1684348c60033da8263434c35c5ea0901f05a0c36c5ee07c1b15a0c36
  | 5, 1, 2 => 0xc5ea0951f05a0a16cd317be2a05a0c3600317af1f05a0ed5cd2a07c1a25a103600317af1f04345f5cd317a82185a0aa6c5ea07c168434c66c5ea098daa558c36c5ea0a61f065d0d6cbea07c16830c8c6c5ea07c16830c406c5ea07c168434da6cbea07c16830cb16c5ea089df05a0aa6cfea07c18c5a10d6c5efda8241689686
  | 5, 1, 3 => 0xc5ea08cda25a0c36c5ea0a26217c1686c5ea07c1783b4c36c5ea07c1684ecaa6d0717a81f072da26c5ea07c1cb65d0d60032fa81f030c5f5c5ea07c1925a10d6c5ea07c1cb594c3600317a81f06eda25c5ea0905f06ecc36c5ea07c168434be6c5ea07c16851c8c6c5ea08cd68558c36c5eed7c168434c36c5ea07c168434ab6
  | 5, 1, 4 => 0xc5ea07c1cb5a0bf6cd2a0885f05a1036cf717a8263434c36c5ea0905f0631686002a07c1bb30c105cd317a81f05a0ba6d36c1a81e95a10d6c5ea07c168508ed60033fb81f0434c35c5ea08cdf05a0c36c5ea0905684c8c36c5ea07c168544c36c5efda8241885686c5ea086168540c36c5ea07c16850ced6c5ea08cd6830c8a6
  | 5, 1, 5 => 0xcd717a81f05a0c36c5ea07c168548ba6c5ea07c168434cc6c5ea088d68434c36cd317a81f0645686c5ea0905f05a019600317a82217c1bb5c5ea07c1d75a10d6c5ea098e41558c36d2b17a81f05a0b86c5ea07c168434d66c5ea0906107c1686d3741a81f06890d6c5eb5a81f05a10d6c5ea0885684340d6c5ea07c168434ce6
  | 5, 1, 6 => 0xc5ea089df0689686c5ea0a62335a0c36c5ef7a8168434c36d36fb7a568434c360034bbf568434c35caea07c168434c36cd317a81f05a0b56c5ea07c168434b26c5ef8a829a5a0c3600317a81f0785975d36a0975e9434c36c5ea08a5f05a0c36c5ea07c16849ced60032fb06a07c1685c5ea08ce215a0c36c5ea0861e45a10d6
  | 5, 1, 7 => 0xca6a07c168434aa6c5ea08cdcb5a0c36cff17b81f0434c36c5ea07c168434a56c5ea07c19b5a10d6cd317a82187c1686c5ec17c168434a46cbea07c16830c066c5ec1a82335a0ed6d5f41b81f0434c36c5ea08cdf06ecc36cd317b59f05a0c36c5ec2a81f05a10d6cd317a81f05a0bd6d36a097168434c36c5ebc7c1685410d6
  | 5, 1, 8 => 0xc5ea09e9f05a0c36c5ea0906117c1686c5ea095e2b7c0c36c5ef0a81f072d686d5f4dbf568434c36c5ea07c197434c36c5ed67c168434aa6c5ef0a81f05a0f56c5ee0a81f06ecc36c5ea07c16854ca16c5ea0829f05a10d6c5ea07c1bb30c1060031786168434245d5f34a81f05a0aa6c5ea07c1973b4aa6c5ea07c184434c36
  | 5, 1, 9 => 0xc5ecda81f065d0d6c5ea086168434ed6c5ea07c1684f50d6cbf17b06a07c1686c5eb9a81f05a10d6c5ebc7c197434aa6c5ec181df05a10d6c5ea09b9f05a10d6d1b17a81f05a0c36c5ee07c166434c36cf6a07c1aa5a0c36c5ea089e217c1686d5f34b05f05a10d6c5ebca82417c1686c5ea081168434c36c5edab26a07c0c36
  | 5, 1, 10 => 0xd2aa07c1c35a0c36c5efda82415a0c36c5efda81f065d0d6c5ea09a2577c10d6cfea07c1683b4c36c5ea07c168520c36d3717a82215a10d6c5ea0a25f05a0c36d5f17bc1f05a10d6c5ea07c1683280a6c5ea0881f05a10d6d2f17bf568434c36a81f05a10d2a8816c5ea0a21f05a0c36c5ee07c1cb570c3600317a8253861685
  | 5, 1, 11 => 0xc5ebc7c168434716c5ea07c168424bf6c5ea07c1cb60568600317a81f06ecc35cf6a0905f05a0c36c5ec1a81f05a13c6c5f06885f05a10d6d4717a82335a0c36c5ea07c16850caa6d0717a81f065d0d6cd2a07c16840cc36c5f0981df05a10d6c5ec1ad2a07c1686c5ee07c1b1434c36c5ede905f05a0c36c5ee0a6df0434c36
  | 5, 1, 12 => 0xc5ea07c1e25a08c6d5f34a81f0689686d06a07c1c4584c3600317a82335a0825c5f06a81f05a10d6c5ea0801683b4c36c5ea0825f05a10d6c5eb2a81f05a10d6c5ea07c1bb398c36d62b1a81f05a10d6c5ea07c1a15a10d6c5ea07c168434686d5f17b05f072d686c5ea07c1e15a0c36d5f17b05f05a0f56c5ea07c1ce5a10d6
  | 5, 1, 13 => 0xc5ecda82335a0c36c5ea07c16830c536cbea07c16830c9d6c5ea07c168460c3600317ba2a07c10d5c5ea07c1b55a0aa6c5ea09ddf05a0c36d5f4db05f05a10d6cfec1a81f05a10d6c5ea0885683b49d6c5ec1a81f06a9686c5ebc7c1684349d6c5ed67c1a25a10d6c5ea07c168458c36cbea07c16830c716c5ea07c168540aa6
  | 5, 1, 14 => 0xc5ea0a2663558c36d1ea07c168434c36c5ed6885f05a10d6c5ea09d9f072d686c5ecc7c1683b4c36c5ea0969cb5a0c36c5efda82335a0c36c5efb7c1683f4c36c5ebc905f05a0c36d5f34a82217c1686d5f52a81f05a0c36d2b41c5ea07c1a26c5ea07c1b95a0c36d06a07c1cb584c36c5efc7c168434c36c5ede7c1925a10d6
  | 5, 1, 15 => 0xc5ea07c1925a0ed6c5ea09d6185a10d6d06a07c1a26450d6cbea07c16851d0d6cd317a82185a0c36c5ec1a82417c1686c5ea09b25a5a10d6d0717a82335a0c3600341a825f434c35c5eb1a82417c1686c5ea07c16830c506d6717a69f05a0c36c5ea089df05a0c36c5df05a10d30c5b6d2ea0905f05a0c36c5ea080568434c36
  | 5, 2, 0 => 0xc5ea07c1a25a1506cd317a820b7c1686cd31fa81f05a0c36c5ea07c16830c796c5ef8a8168434c36c5ea07c1bb584c36c5ea07c168450c36c5ea07c1684ecc36c8ea07c168434c36d36a07b568434c36c5ebca81f065d0d6c5ea086168434aa600317a82518cd685cbea07c16830c746c5ea0861684349c600317a8241861685
  | 5, 2, 1 => 0xc5ea07c1b5689686c5ea0945f05a10d6c5f067c168434c36c5ee5a81f05a10d6c5ea07c168458196c5ed1a81f05a10d6c5efb905f05a0c36c5ecaa81f05a0c36d4b17a81f05a0aa6c5ea07c197434956d36a07a5cb5a0c36c5f09a82417c1686c5ea07c1683e0c36c5ea07c1683b4ce6c5eccb05f05a10d6c5ea0976417c0c36
  | 5, 2, 2 => 0xc5ea0905683f8c36c5ea07c1683b4b26d272fa81f05a0c36d5f17b05f05a1096c5ea07c168434ba6d0717a825f434c36d2317a81f05a0c36ca717a81f065d0d6cd317af1f05a10d6cd317a81f05a1376c5ea0905f05a04c600317af1f072d6850034da82105a10d5c5ea07c19754d0d6c5ea088d683b4c36c5ea09e9f0434c36
  | 5, 2, 3 => 0xc5ea07c16830c336c5ea07f1f05a0c36c5ea07c1680d0306c5ea07c1cb30c1d6cd317a81f05a1476c5ea0885f05a1016c5ea07c1915a10d6c5ec1a82337c1686cd317a821a7c1686c5ea083968434aa6c5eefa81f05a10d6c5ea0885f05a1506c5ef7a81683b4c36d3aa0841f05a10d6cd32fa81f05a0c36caea07c1683b4c36
  | 5, 2, 4 => 0xd5f34a61f05a0c36d06a097d61434c36c5ea07c168434b56c5ea07c168440c36c5efda82895a0c36c5ea07c1684344f6c5ea088568434ba6ca6a07c1683b4aa6cbea07c168434aa6d1b3da81f05a0c3600317a81f065d505c5ea0861685590d6c5ec17c1683b4a46c5ea0861684342e6c5ea0885f06d5686c5ea07c168438c36
  | 5, 2, 5 => 0xc5ec1a82297c1686cd317a81f05a12b6c5f16a81f05a10d6d3717a82105a10d6c5ed67c168434c36c5ea0861a25a10d6c5ea07c168434bd6c5ea07c168478c36c5ea07c1bb30c416c5edca81f0434c36c5ea0831f05a10d6c5edf7c168434c36c5ea07c1c95a0c3600317a826f7c10d5d5f34a81f05a0c36c5ea07c1973b4c36
  | 5, 2, 6 => 0xc5ebc7c197434c36c5ea08cd6854cc36c5df05a10d30c636d4b17a81f0689686c5ecd89df05a0c36c5ec5a81f072cc36002a07c16830c065c5ea07c1684346a6c5ef7b06a05a10d6c5ea07c1975ed0d6c5ea07c1bb30c246ca6bc7c168434aa6d5e987c168434aa6a81f05a10d30c736c5ea0861f05a10d6c5ea07c1e965d0d6
  | 5, 2, 7 => 0xc5ef0b81f05710d6cbea0a69f05a0c36d3717a82215a0ed6c5ebc7c168434836c5ea07c197435036d3717af1f05a10d600317bf657434c35cf2a07c168434c36c5f06841f05a10d6c5ea07c1685350d6c5ea07c16830c366ca717a82335a0c36c5ea07c1684b0c36cd328a81f05a0c36c5ea07c168434b06c5ea07c1bb30ca46
  | 5, 2, 8 => 0xcd317a81f05a0aa6c5ea0a62185a10d6c5ea07c168434326c5ea07c18d5a10d6d372fa81f05a0c36c5ea087df05a10d6d3ea07c168434c36c5efd82de45a10d6ca2a07c168434aa6c5ec1a81f065d0d6c5ea07c1cb65caa6c5ea0886185a10d6c5ea07c1bb30c8c6c5efd89df05a0c36c5ea08cd683f8c36c5ec1aa5f05a10d6
  | 5, 2, 9 => 0xcbea07c1a25a10d6d2b41a81f0584c36c5eb2a81f05a0ed6c5ef9a8168434c36d3717a82115a10d6c5eaa7c168434aa6c5ea07c16830c016ceb2fa81f05a0c36d5ea0a69f05a0c36c5ea07c1683b4686d06a07c191434c36d4b17a82217c1686c5efd7b968434c36c5ea07c16850cc36d06de7c168434c3600317a821865d0d5
  | 5, 2, 10 => 0xc5ea07c1cb568c36c5ea08cde95a0c36c5ea07c168540c36c5ea0a15f05a0c36c9aa07c168434c36c5f02a81f05a10d6c5efda82275a0c36ca6a0841f05a10d6d0717bc2a07c10d6c5ea07c1683bcc36cb6a07c168434c36c5ec1a82897c1686c5ebc7c168434df6c5ea0861cb5a10d6c5ea0951f05a08c600317a81f065c715
  | 5, 2, 11 => 0x317b06a07c1bb5c5ebc7c168540aa6cbea07c1bb5a0c36c5ea07c1b55a0c36d5e987c1a25a10d6cd2c1a81f05a1036c5ebc7c1685710d6c5ea08cd68564c36c5ea07c168434d26c5ea098d60434c36c5ee096968434c36c5ed698d56434c36cbea07c16837cc36c5ea07c168404c36cfea07c1cb5a0c36c5efdb06a0905686
  | 5, 2, 12 => 0xc5ede7c1683e0c36c5ea0a69f05a0aa6c5f09bf6a0905686c5ebc7c168434826c5ea0905f065d686c5ea07c1cc5a0c36c5ea0905684dce66c5ec1a82335a0c36c5ed698df0434c36c5ea07c17d5a10d600317a82725a10d5cbea07c168570c36c5ea08cd6840cc36c5ea07c1bb5a1476cbea0885f05a10d6c5ea0885f06b1686
  | 5, 2, 13 => 0xc5ea07c168488c36c5ebc98df05a10d6c5ea0861683b4aa6cd317a82137c1686d5f34bf5f05a0c36cd317a81f0689686ccb17a81f05a0c36c5ea07c1d76c5686c5ea0885cb5a09d6cbea07c16830c826d5e98885f05a10d6c5ea0a15f06ecc36cbea07c16851ced6cbea07c168374c36c5ea08bdf05a0c36c5ec17c1684340f6
  | 5, 2, 14 => 0x34da825d434c35c5efd79168434aa6c5ea07c16854c8c6cbea098df05a0c36d36a08e9e95a0c36c5effa81f05a10d6c5ed6a8263434c36c5ee0a81f072caa6c5ea07c1c4649686c5ea086168434c36cc317a81f05a0c36c5ec17c1685010d6c5ed2a81f05a0c36c5ea07c16830c0c6c5ee09695c434c36cd317bf5e45a0c36
  | 5, 2, 15 => 0xc5ea095e417c0c36c5ecda82185a10d6caaa07c168434c360034dbed68434c35d5e9b7c168434c36c5ea07c1b5631686cd317a82217c1686c5ebc86168434aa6d4b17a81f05a0c36d5ef57c168434c36c5ea07c168434186c5ea07c1974348b6c5ea0945f05a0ed6c5ef0a81f05790d6c5ec1a82277c1686c5ebaa81f05a10d6
  | 5, 3, 0 => 0xc5ea07c1915a0ed6d0717a82767c10d6c5ea07c1905a10d6c5ec1a81f05a11460032fa82335a0c35c5efda82185a10d6c5ea07c16842cc36d5eda7c168434c36c5ebc7c168434966c5ea07c1cb64968600334c5ea07c1975c5ea07c1685050d6c5ea07c1bb5a0aa6c5ea07c1684688e6c5ea07c1683b4ba6c5ea082df05a10d6
  | 5, 3, 1 => 0xcbea07c168434c36c5ea07c1ac5a0c36c9f17a82215a10d6c5ea07c1683b4b56c5ea07c1cb5a0ce6cbea07c1683b4aa6c5ebc7c168434f46d0717a82185a10d6cbea07c16830c966d5f17a81f065d0d6cf6d67c168434c3600317a82335a1475c5ea083968434c36c5ea07c1684dd0d6d4ea07c168434c36c5ea0a69f0689686
  | 5, 3, 2 => 0xc5ea07c16830c0e6c5ebca81f05a1506c5edaa82417c0c36d3717bed68434c36c5ed67c1683b4c36d3717c26a05a10d6c5ea07c16851d0d6c5ea07c1a85a0c36d3717a825d434c3600357bdd68434c35c5ea0869f05a10d6c5eefaf1f05a10d6c5ea07c1d772d686c5ea090568398aa600317ad2a07c1685c5ea07c1bb30c716
  | 5, 3, 3 => 0xc5ea097e415a0c36c5efd791a25a10d6c5ea0925f05a10d6c5ef7a81cb5a0c36d5e987c168434c36c5ea07c168434226c5ea07c1cb5a0b26c5ea0905f05a0306c5ea09b5f05a10d6c5ee0a81f072da26c5ea0a6a217c1686c5ea0862105a10d6cf6a098d68434c36c5ea07c1bb30c9d6a81f05a0ed30c736c5ea0861f05a0ed6
  | 5, 3, 4 => 0xc5ea07c1bb689686ca6a07c1cb5a0aa6c5ed3af1f05a10d6ca6b1a81f05a10d6c5ebc861f05a10d6c5ea08f1f05a0c36c5ec17c1cb5a0a46c5ec17c1683d4a46c5ea07c1683388d6c5ea07c1684e4c36c5ea07c1c55a0c36c5ea07c1684ad0d6c5ebc7c1684345f6c5ea07c197434a36c5ea0a01f05a0c36cbf17a82335a0c36
  | 5, 3, 5 => 0xc5efd885e45a10d6c5efd95568434c3600317a82335a0aa5d2717a81f05a0c36d5f17a82335a0c36d5f17bdd68434c36c5ee0a82217c1cb6c5ea07c1bb51d0d6c5ed6b05f05a10d6c5ea07c1cb65cc36cbea07c16830c5f6c5ea07c1683e4aa6c5df05a0ed30c6f6cbea07c1bb434c36c5ea09056830c206d5f34b06a07c1686
  | 5, 3, 6 => 0xcb6a07c1683b4c36c5ea0905a25a0e66c5ef1a81f05a0c36c5eaa7c168434c36c5ebc7c1685750d6c5ea07c1684fcaa6c5ea08cd68390c36c5ea09d5f05a10d6cd317a81f0688966cbea07c1a25a0ed6d0717a82417c1a26cfee07c168434c36c5ea0905f065d0d6c5ea07c1bb30c746c5ea07c168470c36cd317a81f05a0c36
  | 5, 3, 7 => 0xc5ea07c168434a66c5ea07c1683d0aa6d3717a822172d686c5ea0905f05a0bf6c86a07c168434c36c5f08a82185a10d6d1ea07c1b15a0c36c5ea07c168548c36c5ee0a81f06c4c3600317a81f077dbb5cd317af1f05a0aa6c5ea07c168434aa6c5ebca82185a10d6c5ea097d925a10d6c5ea086168434e96c5ea0885f06ed686
  | 5, 3, 8 => 0x32fa81f05a0b15c5ea07c1684d90d6c5ea08616854d0d6c5ea07c1683c4c36cbea0885f05a0ed6d2717a81f06ecc36c5ea07c1bb690c36c5ea07c16845cc36c5ea0991f05a10d6c5ee07c1cb6c4c36c5ea07c1e165d686c5ea086168434956c5ea07c19a5a10d6c5ea07c168434b96cd317a82157c1686002a07c197434105
  | 5, 3, 9 => 0xcfee07c15c434c36c5ea07c17e5a10d6d5f17bf6415a0c36c5eb2a81f072d686c5ef7b6aa0434c3600317bb5f05a10d5c5ea0906215a0e66c5ea07c168434cb6c5ea07c1ce72d686c5ea07c1682a8516cd317a81f06ecc36ca717a82185a10d6c5ea08b9f05a0c36c5ea08f9f05a0c36c5ebc7c168540c36d4317a81f05a0c36
  | 5, 3, 10 => 0xc5ef8a81f05a0c3600317a82185a1505c5ec1a81f06d5686c5ebc7c1e45a10d6c5ea07c16844cc36cd317a81f063168600317a8233689685c5ea0906335a0c36c5ec1a81f05a1016cd317a81f05a0c06d4b17bf6a05a0c36c5ea07c1bb434aa6c5ec1a81f05a1506c5ea07c1a25a0f96c5ea0a69f05a0c36c5ea07c1684345c6
  | 5, 3, 11 => 0xcbf17a81f05a0b16c5ea084df05a10d6c5ea07c1a25a10d6c5ea07c1aa605686c5ea6a81f05a10d6cbea07c1e45a0c36c5ea0835f05a10d6c5ea0861683b4c36cd317a81f05a0196d5f17ac9f05a10d6c5ee0a81f065d0d6cd317a8263558c36c5ef0a82417c1686c5ea07c197434106cd317a82107c1686d5f34b05f05a0c36
  | 5, 3, 12 => 0xc5ea082df05a0ed6c5ebc86168434c36c5ea07c16830c3b600317a8233885685c5ea07c1684cd0d6c5efd79168434c36c5ee0905f0570c36c5ef7b26a05a0c36c5f09a81f05a1016d1ea07c1cb5a0c36c5ea07c16830c036c5ea0861e95a10d6c5ee0a81f072cc36c5ea098d56434aa6c5ea0885f05a0f96002a08cd6830c105
  | 5, 3, 13 => 0xc5ed2ac6a07c1686d06a07c166434c36c5ea07c1a25a0516c5ea09c1f05a10d6c5ea07c1bb5a0c36c5f0bbdea05a0c36c5f01a81f05a10d6c5ea086168435036c5ea0a225f5a0c36d3717a81f06ecc360032f7c16830c245c5ea07c16830c7a6c5ea07c168504ed600317a827e5a0c35c5ea07c1725a10d6c5ea07c1d25a10d6
  | 5, 3, 14 => 0xc5ea0905f0605686d2b17a81f05a0b26cd317a82117c1686ce717a81f05a0c3600317af168434415d0aa07c1915a10d6c5ea07c18a5a10d6c5ea07c1684d50d6c5ebc7c168434ed6c5ea07c1b45a0c36c5ea07c1684dced6c5ec1a82185a10d6cc317b06a07c1686c5ea0885f05a10d6c5ea0861cb5a0aa6c5ed2b06a07c1686
  | 5, 3, 15 => 0xd36a07b968434c360032fa816830c415d2ea082df05a10d6d4b17b06a07c1686cbea07c1683b4c36c5edaacaa07c10d6c5ea09cdf05a10d6cfea096968434c3600317a81f065d0d5c5ea07c1a25810d6cfea07c168434b46cd317af2a07c1686d5f17b06417c1686c5ea07c1bb6890d6cd317a81f0659686cd317a81f0651686
  | 5, 4, 0 => 0xd5e987c1683b4c36c5ea089168434c36c5ea07c1cb5a0ba6c5ea07c1bb37cc36c5ea0885f05a0516c5ea07c168434c5600317a82185a0715c5ec7a82415a0c36c5ea090568398c36c5ea07c16851ced6c5ee8a81f05a10d6c5ee0a82335a0c36c5ea07c197434e66c5ea07c1974344a6c5ea08cd6830c106c5ea07c168434696
  | 5, 4, 1 => 0xcbec1a81f05a10d6c5ea09da417c1686c5ebc7c168434176c5ea096a415a0c36cf734a81f05a0c36d06a097d68434c36c5ea07c1684aced6c5ea07c1685408b6c5ea07c1684f8c36d06a0905f0584c36c5ea07c1bb570c36c5ecda69f05a0c36c5ea07c1cb645686cd317b79f05a0c36c5ea0885f06ed0d6c5ea098da25590d6
  | 5, 4, 2 => 0xc5ed57c168434c36c5ea07c1bb51ced6c5ea0a79f05a0c36c5ea07c1bb374c36c5ea0905ed5a0c36d0717a81f06490d6c5ea0885684c90d6c5ec9acaa07c1686c5ede7c168434aa6c5ea07c1cb5a0b56cbea07c1bb3b4c36cbea07c16851cc36c5ea07c1be5a0c36c5ea07c1e165d0d6cbea07c1683b0c36c5ea0905ec5a0c36
  | 5, 4, 3 => 0xc5efdb82415a0c36d5ec1a61f05a10d6c5ea07c1e0645686d5eb1a81f05a10d600317a82335a0c35c5ea0861f072d686c5ea098e215590d6c5eab7c1683b4c36c5ea07c19d5a10d6c5ea07c16847cc36c5ed67c1cb5a0c36cf6a07c168434aa6c5ea07c1683e4c36a81f05a10d30c646c5ea07c1bb30c826c5ea07c16854cb26
  | 5, 4, 4 => 0xc5ea07c1a2434966c5ea07c1683d0c36cd317af1f05a0c36c5ea07c168434c36d36a0905e95a0c36c86a07c1683b4c36d06a07c1925850d6c5efdb81f072cc36c5ea07c1975850d6c5ea08edf05a0c36c5ea098df06ecc36c5ea07c1683b4aa6c5ea07c1684fcc36c5ea05a10d30c216c5ea08cd68398c36d06a07c165434c36
  | 5, 4, 5 => 0xcd317b06a07c1686c5ea07c168448c36c5ea07c1805a10d6c5ebc7c168434aa6cd317ac6a07c1686c5ea07c1bb3e4c36c5ea0861684348b6c5ea07c168434cd6c5ebc7c1684349c6c5ea094e185a10d600317af2417c1685c5ea07c179434aa6c5ea07c17f5a10d6a81f05a10d30c616d2f34a81f05a0c36c5ea08a9f05a0c36
  | 5, 4, 6 => 0xc5ea07c1683380a6c5ea0885e65a10d6cbea07c16830caa600334c5ea0861685c5ea07c1bb6e0c36c5ea0855f05a10d6c5ea07c1975a1506c5ea07c16830c516cbecd7c1683b4c36d2ea07c168434aa6c5ea0905a55a0c36c5ea07c168434ae600317a82336ecc35c5ebc7c1683d0aa6cd2c8a81f05a0c36c5f01a8168434c36
  | 5, 4, 7 => 0xc5ea07c168434986cd317a825d7c0c36c5ea07ddf05a10d6d5f17a82185a10d6c5ea07c1bb434c36cf6a07c1a25a10d6c5ea07c168434316c5ea07c1684bcc36c5ec1a65f05a10d6d2ea07c168434b96c5ea09bdf05a10d6d2b17b82a07c0c36c5ea07c1bb3b4aa6c5ede7c1a25a10d6c5ecd7c16851ced6c5ea07c1bb30c966
  | 5, 4, 8 => 0x317c19f05a10d5c5ea0885e85a10d6c5ea07c1a25a0ed6c5ea07c197434416c5ea07c168434c06c5ea0975f0434aa6cd317a81f05a04c6c5ea08cd68584c36c5ea07c1a25a0fc6c5ea07c1a2434b56d434ba81f05a0c36cd2cca81f05a0c36cd317bedf05a0c36cd2a07c16830c236c5ea09e1f05a0c36cd317c26a07c1686
  | 5, 4, 9 => 0xcf6a0885f05a10d6c5ea07c1684cced6c5efd791683b4c36c5ec1a829a7c1686c5ea098d56434c36c5ea0841f05a10d6c5ea07c197434246c5ecfa81f05a10d6c5ebc7c1685590d6c5ea09d97c5a10d6c5efea81f05a10d6d5eb17c168434c36c5ea07c18c5a10d6c5efd95d68434c36c5efb7c168434aa6c5ede885f05a10d6
  | 5, 4, 10 => 0xc5ea0905f060d686c5ea07c1974348c6c5ea07c168434ad6c5ea0905f065caa6c5ea07c1bb30c5f6c5ea0861975a10d6c5ea05a10d2a87e6c5ebc7c1a25a10d6c5ea086168434a36cbea07c168558c36c5ea07c1e25a09a6c5ea08c968434c3600317a81f04344a5c5ea07c197434a46c5ea08ce275a0c36c5ea07c168434196
  | 5, 4, 11 => 0xc5ea0885684f09d6c5ea07c16851c8a6c5ee0b06a07c1cb6d2efd79168434c36c5ea07c1bb688ed6c5ea07c1a25610d6c5ea0861cb5a0c36c5ea07c16830c356c8aa07c168434aa6cbea07c16830c8a6c5ecd7c1683b4aa6cbea07c1a25a0c36c5ed9a81f05a0c36c5ea07c1682a8786d2ea07c1a25a10d6c5ea0885f05a0ed6
  | 5, 4, 12 => 0xd2ea0885f05a10d6c5ea07c1945a10d6c5ea082df072d686c5ea08cd6830c416d2b17a81f05a0b56c5ea0845f05a10d6c5ea0946335a10d6c5ebc885f05a10d6d5f34a81f05a0bf6d5f41b05f05a10d6c5ed67c1683dcc36c5ea0906185a10d6c5efdb05e45a10d6c5ea07c16830c276c5ea0a26767c168600317a81f065ced5
  | 5, 4, 13 => 0xc5efd906275a0c36c5efb7c1a25a10d6c5ea08cd6830c246c5ebca81f05a0f46c5f08a81f05a10d6c5ea07c1ba434c36c5ea098d65434c36cbea0885f05a0c3600317af1f065d0d5c5ea07c1684a50d6c5ea0975f06890d6cfea0905f05a0c36c5ec1a81f06ed686c5ebca81f05a10d6c5ebca61f05a10d6c5ea07c1965a10d6
  | 5, 4, 14 => 0xcbec1a81f05a0ed6d06dea81f0434c36c5ebc7c1cb5a10d6c5ea07c1cb5a1376c5ea08cd6830ca46c5f09bf5e45a10d6c5ea07c1684b8c36cbea0a61f05a0c36c5ee0969f0434c36c5ee9a81f05a10d6cd2a07c168538c36d5f34b81f05a0c36c5ea07c1684344b6c5ea09f1f05a0c36002a086168434105c5ea0885f06eced6
  | 5, 4, 15 => 0xc5ea07c16851cf56d5b17a81f05a0c3600317a81f05a1435c5ede7c168434c36c5ea0976217c10d6cd317ad2a07c1686c5ea07c16830c926c5ea07c1684c0aa6c5ec1a82415a0e66c5ea07c1ca5a0c36c5ea07c1684341f6c5ea07c1b15a0aa6cbea07c1cb5a0c36c5ea07c1684343e6c5ea09c25d7c10d6c5ea08cd6830c8c6
  | 5, 5, 0 => 0xc5ea08c5f05a0c36c5ee0a825a434c36c5ea0809f05a1536c5ea07c18b5a10d6c5ea07c1684c4aa6c5ea0a25a55a0c36c5ea07c1975410d6cf6a07c168434c3600317a823330c5f5c5ecd7c1a25a0ed6c5ea07c1cb63cc36c5ea0906215a09d6c5efb885f05a10d6c5ea095e0b7c10d6c5ea07c1cb5a147600341a81f06450d5
  | 5, 5, 1 => 0xc5ea3a81f05a10d6c5ea07c1a23b4966d02a07c168434c36c5ea07c1683b4c36c5ea07c168434266c5ea05a10d30c576c5ea07c1cb5a12b6c5ee0a82185a10d6c5ea08616843410600317a81f030c475d36a097568434c36c5ea07c1a05a10d6c5ea07c1e46ecc36c5ea07c1683f0c36d5e987c1cb5a0c36c5f0c89df05a0c36
  | 5, 5, 2 => 0xd472fa81f05a0c3600317b06a08cd685d0717a81f06450d6cef17a81f05a0b26c5ea07c179434c36003177c1bb30c245c5ea07c1a25890d6cd317a81f05a0b86c5ebc7c1683b4aa6d3717a82765a10d6c5ec1a81f05a0f96c5ea07c1c45a0aa6c5ecd885f05a0ed6cd317a81f065d686c5eb7a81f05a10d6c5ea05a10d30c6e6
  | 5, 5, 3 => 0xc5ec1a81f05a10d6c5ea07c1cb5a0aa6c5ea07c1bd5a0c36c5ea07c1683d4aa6c5ea0919f05a0c36c5ed67c1815a10d6c5eb1a81f05a10d6c5ea07c168534fe6c5ea07c1b16896860032fa81f05a0825c5ea07c1cb4acdf6d2ea07c168434c36c5ea07c16848cc36c5ebc7c1683d0c36c5ea0905f0649686c5ebc7c168434c36
  | 5, 5, 4 => 0xcbecda81f05a0c36c5ea07c168410c36c5f01ac6a05a10d6c5ea07c197434716cf6a098d56434c36c5ea07c1a25a131600317a82185a10d5c5ea07c18e434aa6cd317a81f05a0c76c5ea07c168434916c5ea07c16830c596c5ea0a16335a0c36c5ea0905f05a0ce600317a81bb30c415c5ecdaf1f05a10d6c5ea07c1bb3b4c36
  | 5, 5, 5 => 0xc5ea0885f06c5686c5ec1a81f05a0516c5ea07c18c5a0ed6c5ea0975f0434c36c5ea098de8434c36c5ea0a1df05a0c36c5ea07c1684a90d6d06a07c161434b56cd317a82577c0c36c5ea086168434e6600357a69f05a0c35c5ea07c16830c1c6c5df05a10d30c3d6c5f01b06a05a10d6c5ea07c1e25a0e36c5efdaf1f05a10d6
  | 5, 5, 6 => 0xcf6a098df0434c3600317bf6275a0c35c5ea098d563b4c36c5ea07c1cb37caa6d5edaa81f0434c36c5ef7a82415a0c36c5efb7c168434c36c5ea0841f05a0ed6d5edaa61f0434c36c5ea07c1e165caa6c5ea07c1974349d6cbea07c168424c36cbefda81f05a0c36d0717af1f05a10d6c5f09a81f05a10d6c5ea0905f05a0b26
  | 5, 5, 7 => 0xca6a0905f05a0aa6d36a07a568434ba6c5ec1905f05a0a46c5ea07c1bb51cc36c5ea07c1bb3b0c36c5ee07c1b5570c36c5ea0885f05a1316d072fa81f05a0c36c5ea0a25f0568c36c5ec1a81f06ed0d6c5ea07c168414c36c5ea07c1684344c6c5ea07c1c4689686c5ea08c9683b4c36c5ea095df0434aa6c5ea07c1683b4196
  | 5, 5, 8 => 0xc5ea07c1a25a0f56d5ec1ac5f05a10d6d5f17a69f05a0c36c5ecd7c1683b4c36cd317b6aa07c0c36c5ea07c16830c786c5ea07c1a25dd0d600317b6ea07c0c35cd2a07c1c35a0c36c5ea07c1bf5a0c36c5ea07c1684343a6c5ea08ae0b7c1686c5ea0905f065cc36c5ea05a10d30c7e6d5e987c168424c36c5efd7a168434c36
  | 5, 5, 9 => 0xc5ea094e185a0aa6cd317a825f5a0c36c5ea07c1b05a0c36c5efd791cb5a0c36c5ea0946335a0ed6c5ea08cd6830c716d5ec9a81f05a0c36d5ec9a61f05a0c36cd317a81f05a0306c5ec1a82635590d6c5ea0885f0711686c5ea09c9915a10d6c5ea07c1df6ed686c5ea07c1a24340b6c5ea07c1681444c6c5ea07c1cb689686
  | 5, 5, 10 => 0xc5ea0885f05a0f56d5e987c168434bf6d5f17b81f072cc36c5ea07c1a24950d6c5ea097d68434aa6c5ea07c168434c26c5ea0a19f05a0c36c5ea08cd6830c9d6c5ea07c1ba3b4c36c5ec0a81f05a10d6c5ea0861685850d6c5ebca81f05a0ed6d3717a8241885686d5f41a81f06890d6c5ea0845f05a0ed6c5edaa81f0434aa6
  | 5, 5, 11 => 0xc5ec37c168434c36d2efd7c168434c36c5ea07c1bb30caa6d5f4aa81f05a0c36ccf17a81f05a0c36c5ea095df06890d6c5ecd7c1bb3b4c36c5ea07c1d45a0c36c5ea07c168424aa6c5ea07c168434b36c5ea07c1684341a6c5ea07c1cb688df6c5ea07c1e068968600317b5a63434c35c5ea07c168468aa6c5ea0885f072d686
  | 5, 5, 12 => 0xc5ea0969b55a0c36c5ede7c1683b4c36c5ea07c1684a10d6c5ea07c16854c9a6cbea08cd68434c36c5ea07c168434ca6c5efd95de4434c36c5ea07c16830c096c5ea07c168434c16d0734c5ea07c1a26cfee0a81f0434c36c5eb2a82417c1686c5f08af1f05a10d6cd317a81f065d0d6c5ea07c1a75a0c3600317a81f072d975
  | 5, 5, 13 => 0xc5ea095e217c10d6c5ea07c1684c4c36ca717af1f05a10d6c5ea08cd6830c746d32a07c168434c36c5ea0885f072cdf6cd317a81f05a0bf6c5ebc7c16854d0d6cf6a07c1683b4c36c5ea08d5f05a0c36c5ea08cd6851d0d6c5ec9a81f05a0aa6c5ebc7c168434956c5ea07c1685408c6c5ea07c1684c0c36c5ea07c1b15a0c36
  | 5, 5, 14 => 0xc5edeb05f05a10d6d2b17a81f05a0aa6c5ea05a0ed30c6e6c5ea094e187c1686c5ea086168434416c5efb845f05a10d6c5f09a81e65a10d6c5ea094a217c1686c5edaa81f06890d6cbf29a81f05a0c36c5ea0976117c10d6d2efda8168434c36cbea07c16854cc36c5ea07c1a24c4966c5ea0899f05a0c36c5eb4a81f05a10d6
  | 5, 5, 15 => 0xc5ea07c1a25a1096c5ea07c1df5a10d6c5ea07c1a25a11a6cf6c1a81f05a10d6c5ea07c16830c546c5ea07c1a65a0c36c5df05a10d2a8806c5ea07c1c45a0c36003177c168434175ca6a07c197434aa6c5ea07c1bb6c4c36c5ea097da25a10d6c5ea086168434246c5ea07c1bb558c3600317af1f05a1505c5ea08adf05a0aa6
  | 5, 6, 0 => 0xc5edaa82217c10d6c5ea0906185a0aa6c5ea07c197434836c5ea07c1bb30c8a6c5ea07c1bb688c36c5ecba81f05a0c36d3717a81f065d0d6c5ec1a81f05a0fc6c5ea07c1ad434c36c5ea07c16f5a10d6cd317a82335a0c36c5ef2a81f05a0c36c5ebc7c1683b4c36c5ea07c1b75a0c36d233fa81f05a0c36c5ea086168434a46
  | 5, 6, 1 => 0xd5e9d7c168434c36cd2a07c16840cb26c5ec1a81f05a0ed6c5ea07c168434b86c5ea08b5f05a0c36d4b17a81ec5a0c36c5ea08e9f05a0aa6d36f5a8168434c36c5eb1a81f05a0ed6c5ea07c10d2a87c6c5ea0861684348c6cd317bc2a07c1686c5ea08cd6830c2b6c5ebc7c1e95a10d6d2ea07c1683b4c36c5ea07c1975a10d6
  | 5, 6, 2 => 0xc5ea09ea417c0c36c5ea07c168428c36c5ea0885f05a11a600317a82185a0ed5c5ea07c1cb68896600317a82184345f5c5ea097e215a10d6cbea07c1e95a0c36c5ee6a81f05a10d6c5ea07c1ae434c36c5ea07c1cb5a0c36c5ea07c1683d4c36c5ec9a81f0689686c5ea08cd68434aa600357cd2c17c1685c5ea07c167434c36
  | 5, 6, 3 => 0xc5ea0905f05a0ba6c5ea07c1df6ed0d6c5ec1af1f05a10d6c5ea0885f06ecc36c5ea09ce5f5a10d6c5ebc7c1cb5a0aa6c5ed67c1aa5a0c36c5ef7acaa05a10d6c5ebcac5f05a10d6c5ea0859f05a10d6c5ea09b1f05a10d6c5ea07c18e434c36c5ea07c1684344d6cd317b81f0570c36c5ea0885f05a1096c5ebc7c168435036
  | 5, 6, 4 => 0xcbec1a81f05a0c3600317b81f06c4c3500317af2185a10d5c5ea07c168434c76c5ea07c168384c36c5ea0a61f06ecc36c5efb7c1683b4c36d2ec1a81f05a10d6c5ea07c19f5a10d6c5ee07c15c434aa6c5ef6a81f05a0c36c5f09a81f05a0ed6cbea07c16840cc36c5ea07c197434df6c5ea0975f03b4c36c5ea07c168434136
  | 5, 6, 5 => 0xc5ea07c1c66890d6c5ea07c1975710d6c5ec1a81f06eced6c5ea07c1683b44c6c5ea07c1683f8aa6c5ea08adf0689686c5ea07c1cb37cc36c5ecd7c1b15a0c36d2b17a81f0689686c5ea07c1e05a0c36d4b4da81e95a0c36c5ea07c1e165cc36c5ec1a81f06f5686c5ea0905f0645686c5f0ea81f0434c36c5ec9a82217c1686
  | 5, 6, 6 => 0xc5ec57c1683b4c36d3717a82335a0c36c5ea07c1684348f6c5ea0951f05a0ea6c5ea0905f05a0b56c5ee4b59f05a10d6c5efd8ade45a0c36c5ea07c197540aa6d5f34c5ec17c1686c5ea07c1684349f6c5ea07c1cb6ecc36cbea07c168434b16cd317a81f060568600317af1f05a0715c5ea07c16830c8d6c5ea095df0434c36
  | 5, 6, 7 => 0xc5ea08ae217c1686c5efbb05f05a10d6c5ea07c1cb631686d2b17a82217c1686c5ea0906187c1686c5ea08e9f0689686c5ea07c1b35a0c36c5ec1a825d7c10d6c5ea07c197434826c5ea0a025a5a0c36c5ed6905f05a0c36c5ea0905f05a0bd600317a816830c2b5d4717a81f05a0c36c5ea0949f05a0c36d06a097df0434c36
  | 5, 6, 8 => 0xc5edaa81f0434c36c5ea098df065d0d6c5ea094e185a0c36d0734a81f0584c36c5ef0b82a07c1cb6d5ed87c168434c36cf6a07c168434b36c5ea07c1cb5a0196c5ea098dcb558c36c5ea0841f072d686c5ea0861685410d6c5eac7c168434c36c5eeea81f05a10d6c5eed7c1915a10d6c5ea0946337c1686c5ea08cda25a10d6
  | 5, 6, 9 => 0xc5ea08cdbb5a0c36c5ea07c16830c5e6d3ea0905f05a0c36d36a0841f05a10d6c5ea07c168434306d3741a82215a10d6c5eb6a81f05a10d6c5ea07c16854ce3600347a81f05a0c35cd317a82767c1686c5ea07c1682a8346cd317a825a5a0c36c5ea0a1e5d7c0c36c5ea07c1cb590c36c9717a81f06890d6c5ea08cd6837cc36
  | 5, 6, 10 => 0xc5ea07c168424c36c5ea07c1a25a0fe60032fa81f05a1475c5ea096968434aa6c5ea07c168468c36cdf17a81f05a0c36c5ea08cd68570c36c5ecdb05f05a0ed6c5ea08ce215a10d6c5ea097d68434c36cfea07c1b55a0c36c5ee07c1a25710d6d06a07c161434aa6c5ea0862065a10d6c5ea08ea217c1686c5efb975f0434c36
  | 5, 6, 11 => 0x317a81684342e5d36a0886105a10d6c5ea0a71f05a0c36c5ea07c1683c0c36c5ea07c16830c906c5ea07c1cb3e4c36c5efd791683f8c36d06a0971f0434c36cbea08cd683b4c3600317a81f06ec825c5ea07c1682a80a6c5ee0a82897c0c36c5ea09f968434c36c5ea07c168544b56c5ea086197434aa6c5ea07c1a35a10d6
  | 5, 6, 12 => 0xc5ea080d68434c36c5ebca81f072d686c5ec9a81f05a0c36c5ee0885f05710d6c5ea07c16854cea6c5ebc7c1684348b6c5ea094a107c1686c5ea08cd6830c826c5ea0845f072d686c5ea08cd6830ca06c5ea0879f05a10d6c5ec17c1885a10d6c5ea08cd6851ced6c5ea07c197434966c5ea08cd68374c3600317be2a05a0c35
  | 5, 6, 13 => 0xc5f0ba81f05a0c36c5ea086168434716d5f34a81f05a0b26c5ea07c1683dcc3600334c5ebc7c1685c5ee8a81f0434c36c5ea07c1684d10d6c5ea0885f05a0fe6d1f17a81f05a0c3600317a827a7c0c35d0717a81f06890d6c5ecda81f06ecc36c5ea07c168484c36c5ede7c1c45a0c36c5ea07c1c75a0c36d3734a81e95a0c36
  | 5, 6, 14 => 0x317c06a05a10d5c5ec1a81f06c5686c5ea07c1a25a0346c5ea09be217c10d6c5ea07c168380c36d5f17af1f05a10d6cd317a81f0665686cbf17a81f05a1476c5ea07c1976450d6c5ea07c168434bf6c5ea085df05a10d6c5ea07c16854cf56c5efda81f06ecc36c5eefa81f065d0d6c5ea098e335a0c36d36a07a568434aa6
  | 5, 6, 15 => 0xcf6a07c1cb5a0c360032fa81f05a0aa5c9ea07c168434aa6c5df05a10d30c806d5f2fa81f05a0c36c5ea07c1df5a0ed6c5ea07c197434b56d06a07c1a25850d6c5ea08adf05a0c36c5ec1a82357c1686d2b17a81f05a0c36c5ede7c1cb5a0c36c5efd95df0434c36d0717a81f06ecc36c5ea0861684349d6c5ea07c168434d56
  | 5, 7, 0 => 0xc5ea08cd6830c966c5ea07c16b5a0c36cbea07c168390c36c5ea0861f065d0d6c5ea07c168468196c5ea09f2577c0c36c5ebfa81f05a10d6c5ea07c1a25a00a6c5ea07c1975a0ed6c5ea07c1974345f6c5ea0889f05a10d6c5ec1a81f05a1316c5ef0a81f05a0f96c5ea07c1ad3b4c36c5ea0969a25a10d6c5ea0909f05a0c36
  | 5, 7, 1 => 0xc5ebc7c168434a36d06a0885f05850d6c5efda8257434c36c5ea09a1f05a10d6c5ea08cd68434c36c5ee07c15c3e4c36c5ea07c1684342f6c5ea07c197434e26cd317af6a07c1686c5ea08e9f05a0c36c5ea0885f05a0346c5ea0946335a0c36c5ea07c10d30c7c6c5ea08cd683b4aa6c5ea07c1684990d6c5ea0906185a0c36
  | 5, 7, 2 => 0xd36a084168434c36c5ea07c168408c36c5ea094df05a0aa6c5ea0885f05a00a6c5ea096568434c36c5ea07c1a25790d6c5ea07c1df6eced6c5ea09060b7c1686c5ec1a81f06dd68600357ac5f05a10d5c5ea096a215a10d6c5ef0a81f05a10d6c5ebc7c1e55a10d6c5ec1a81f0711686c5ebc7c1975a10d6c5ea07c1bb30c996
  | 5, 7, 3 => 0xc5ec1a822d7c1686c5ee9b6aa07c10d6c5ee07c15c434c36d2ea07c1cb5a0c360034fa81f05a0c35c5ea07c168434cf6cd317a81f065caa6cbf17a81f05a0aa6c5ea07c1683a0c36c5f02bdea05a10d6c5ee07c160434c36c5ea07c168540b26c5ea07cdf05a0c36d36a07a5a25a10d6c5ebc7c1cb5a0c36a81f05a10d30c436
  | 5, 7, 4 => 0xc5ea07c1683f8c36d06a07c1915a10d6cbea07c1683b4b16c5ea07c10d30c1e6c5ea095df03b4c36c5ea09c9f05a10d6c5ec1a81f072d686c5f07a81f05a10d6c5eeeb79f05a10d6c5ec1a81f05a0f56c5eb1a81f072d686c5eb1a81f05a0f56c5ebc905f05a10d6c5ea0905f05a1376c5ec67c168434c36c5ea09c9a25a10d6
  | 5, 7, 5 => 0x2bc7c168434105d2b17a81f0590c36d36a0885e95a10d6c5ea0905f05a1476c5ea08f6215a10d6cd317a82185a10d6c5ea07c197540c3600317a821872d685c5ea07c168434116c5ea08cd6830c5f60032fa81f0689685cbea0905f05a0c36c5ec1a81f05a10a6c5ea08cdbb434c36ca6a07c168540aa6c5ea09ea277c0c36
  | 5, 7, 6 => 0xc5efb7c1cb5a0c36d5e98905f05a0c36c5ea07c168434c46c5f09a81f072d686c5ede97d68434c36c5f09a81f05a0f56cff34a81f05a0c36d5f17b05f05a10d6c5ea08cda25a0ed6c5ea0975f072cc36d5f17ac5f05a10d6c5ea07c1815a10d6c5ea09bdf0434c36c5ea07c1684f0aa6c5eaf7c168434aa6d5f34a69f05a0c36
  | 5, 7, 7 => 0xc5ea0905f05a12b6c5ea07c1aa5a0aa6c5ea07c1cb5a04c60032fa82217c1685c5ec1a82577c10d6c5ea07c1e465d0d6c5ea0911f05a10d6d3f17a81f05a0c36ca717a81f06ecc36c5ea07c16839cc36c5ea07c1c15a0c36c5ea07c1684349e6c5ec1a81f072cdf6c5ea0926417c1686c5ea07c1bb54cc36d2ea095df0434c36
  | 5, 7, 8 => 0xc5ea08ce215a0ed6c5ee07c18c5710d6c5ea097d683b4c36cbf17a81f0689686d5f17c25f05a10d6c5ea07c16830c346c5ed4a81f05a0f56d3741a8263434c36c5ea07c168430c36d36fb7c168434c36c5ea07c1683b4306ca317b05f05a10d6d36a0975f0434c36c5ea07c10d30c396c5edaa81f03b4c36cfea07c168434aa6
  | 5, 7, 9 => 0xca6a086168434aa6c5ea07c16843cc36c5ea08ce305a0c36cd317b6ea07c0c36c5ea07c1d0689686c5ea07c10d30c6c6c7717a81f05a0c36d06a07c161434c36c5ea07c17a5a1536d4b17a81f05a0b26c5ec1a81f06cd686
  | 6, 0, 0 => 0xc5efda82635a10d30df17a81f05a10d2a89c700317a82417c1682a9b17a81f05a15c3b4c37d5f17a82417c16830dc00c5ea088568434416c5ea0885f05a10d3b5c00c5ea07c16830c0a6c5ea07c168434c3181f17a81f06ed683b4c37002a05a10d30c41041800c5ea09d9f05a10d6cd317a81f05a0c32a9f17a81f05a158434c3700317a825a5a10d30db4dc5ec1a81f05a10d7
  | 6, 0, 1 => 0xcd317a81f05a15630dc0000317af1f05a10d5c5ea07c1e45a10d30df17b06a07c1685710d7c5ea07c168434c3175f17a82417c16830ca17c5ea07c1cb5a0c3275c00d36a07a568434c36d0717a81f05850d30df17a81f05a10d30c677c5ec1a81f05a10d37df17a81f05a0ed30c827c5ea07c1683b4dd30df17a81f072d6830c717c5ea0975f05a10d30df20c5ea07c168434c37
  | 6, 0, 2 => 0x334c5ea07c1682c9b17a81f068968434aa700317a82335a0ed30db17a81f05a15f434c370031fc5ea07c16830d800c5ea0905f0689686003177c168434c3091b57a82987c168434c37c5ea07c168434c3169f2ec5ea07c168434c37c5ec1a81f05a10d209f34c5ea07c1a25a0c37c5ea07c1685590d2a9c000032fa81f05a0c35c5ea07c16853d0d30df17a82637c1683b4c37
  | 6, 0, 3 => 0x317a8241885f05a1b34c5ea0a61f05a0c37c5eaba81f05a10d30df17a820b7c168434c3700317a8168434c3105b17a81f079d68434c37c5ea07c1685890d30df17a81f05a10d3b4c37002a0905f05a0c3041b34c5ea0885f05a0c3700317a81f05a0821c5b17b06a098df05a10d7c5ea07c16854cc3231f17a81f05a0ed30c96700317a81ff7c168435b4dc5ea07a568434c37
  | 6, 0, 4 => 0xc5ea07c1cb5a10d2a9f17a81f0689685590d7c5ea0a65f05a10d30df17b06a07c16843496700317a81f065d0d2a9b17a81f05a0c3104347c5ea0a61f05a10d2a9f34c5ea07c1cb5a0c37c5ea07c1684dd0d30df17a81f05a10d344c37c5ea07c168434c324df17a82217c168434aa7c5ea07c168434c30a1f17a81f05a10d30c9a70032fc5ea07c16830db27c5ea07c168434c37
  | 6, 0, 5 => 0xc5ea07c1e35a10d30df17bf5f079168434c37002a07c168434ce041b17a82217c1685590d70033fa81f05a10d30d800c5ea07c1aa5a0c36c5ea07c1e268968435c00c5df05a10d090196c5ee0a82417c16830df17a81f068968434e37c5ea0905f05a0c3041f17a81f05a0ed30c5f700317a81f05a13c30db17a81f06ed0d3b4c37c5ea07c16851d0d30df17a81f05a10d3b0c37
  | 6, 0, 6 => 0xc5ea07c168434c3271c00c5ea0885684349d600317a82417c16830db17bf6a079168434c37d6317a81f05a10d30df17a81f05a10d30c7f7c5ea0a61f068968435f17a81f05a10d30c0b700334c5ea07c168209b17a81f05a10d30c657d3717a81f072d6830df17a81f05dd68434c37c5ec1a81f05a10d17df17a82217c1a25a10d7c5ea07c168434c32a5f17a81f05a12b434c37
  | 6, 0, 7 => 0xc5ea07c1684345f131f17a81f072d6837cc37c5ea0a26417c16830df17a8298885f05a10d7c5ea07c1cb5a0c3119f17a81f05a125434c37c5ea0885f05a10d3a9f17a81f05a10d338107cd317b36a07c16830df3fc5ea07c168434c37c5ea0905f05a0e630df17a81f05a10d30caa7c5ea07c1cb68968435f17a81f47c168434c37d5f41a81f05a10d30df17b35f05a10d3b4c37
  | 6, 0, 8 => 0xd0717a81f05a10d2a9f17c46a07c168434c3700317a81f064968435b17a81f072dc35a0c37c5efda81f05a10d2a9f17a81f072d68570c37c5ea0885f072d68435f41cd317a81f05a0c37c5ea07c1e45a0ed30df17a81f87c168434c37c5ea07c1685990d30dc00c5ea9a81f05a10d6c5ea095df05a10d30df17a820f7c168434c37c5ecda81f05a10d2a9f34c5efda81f05a0c37
  | 6, 0, 9 => 0xc5edaa81f05a10d30df17a81f05d968434c37c5f0ca82417c16830dc00c5ea07c168434ce6d2ea07c1e45a10d30df17a81f05a13130c967c5ea0815f05a10d30df18c5ea07c168434c37003177c1683b4c3091800c5df0434c317c24600317a82337c16830db17a81f072d6830c827c5ea07c1b15a10d30df17a81f05a156434c37c5ea0a6df05a10d30df17bd6a07c168434c37
  | 6, 0, 10 => 0x317bdea05a10d30d800a81f05a10d208106c5ecda81f068968435c00c5ea07c168434b2600317a81683b4c3105800c5ea0434c317c416c5ea098df072d6830df17a81f078968434c37d2b34c5ea07c16830df17a82417c168584c37c5ea07c1684c50d30df17a81f05a10d30c8a7c5ea07c1a25a10d30df17b06a07c1e45a10d7c5ea07c168434e330df17a81fe7c168434c37
  | 6, 0, 11 => 0xc5ea0895f05a10d30df17a81f05a10d30c777c5ea07c1cb5a0c3259f41c5ea07c1a25a10d700317a81f065d0d30db17a82987c168434c37c5ea07c1685950d30dc00ca6a07c168434aa600317b05f05a10d291b17bf6a07c1a25a10d7c5ea07c168434ea30df17a82217c168434c37c5ea07c1c45a10d30dc00c5ec17c168434246c5ea0905f05a0c30a9f17a824189df05a0c37
  | 6, 0, 12 => 0xc5ea0905f05a0c3105f34ca717a81f05a0c37c5ea07c1684c90d30df17bf6a0885f05a10d7cd317a81f05a15330df17af2a07c168434aa7c5ea07c1cb5a10d30df17a81f05a10d3d4c37c5ea07f5f05a10d30df17a81f05a1473b4c37c5ea07c1683b4ec30dc00c5ea07c16843483600317b06a05a10d105b17b36a0885f05a10d7c5ec1a81f05a10d3b5f17a81f0649685850d7
  | 6, 0, 13 => 0xd3b17a82217c168435f17a81f072d0d37cc3700334a81f05a10330db17a82417c16830ca47c5ea08e5f05a10d30df29c5ea07c168434aa700317bf6a09056830db17a81f05a153434aa7c5ea0905f05a0c3091f17a81f071968434c37c5ea098df05590d30df41c5ea0885f05a10d70034dc5ea088568435800c5ea0a25f05a0c36c5ea07c168434aa255c00c5ea07c1684342d6
  | 6, 0, 14 => 0xc9717a81f05a10d30df17a81f05a0ed30caa7cd317a81f07a56830dc00c5ea0905f030c5f6c5ea07c168434c3215c00c5ea07c168540aa6c5ea07c1684350730df5ac5ea07c168434c37c5ea8a81f05a10d30dc00c5eb2a81f05a10d6c5ea07c168434e530df17a8221841f05a10d7c5ea07c1cb5a0c317df17a8254885f05a10d7c5ea0905f05a0c3231c0000317a81f06ecc35
  | 6, 0, 15 => 0xcf6a07c1685590d30dc00c5ea07c16830c2a6c5ea07c168435032a9c00c5ea089df05a0c36c5ea07c1a25a153435f17b36a07c168434c37cd317b06a07c16830df2cc5ea07c168434c37c5ebc7c168434c32a9f34c5ea07c16840cc37c5ee07c1685710d30df17a81f06890d30c967c5ea07c1e65a10d30df17a81f07a568434aa7c5ea07c168434c3199c00c5ea07c168434826
  | 6, 1, 0 => 0x317a81f05a0aa1c5b17b26a07c168434c37c5ea07c168434c3001f17a82217c16854d0d7d0717a81f05a10d30df17a81f05a1563b4c3700317a82185a10d2a9b17a81f07a168434c37c5ea07c1684350930df17bf6a07c168434c37c5ec1a81f05a10d2a9f17a81f05a11a434c37c5ea07c168434c31edc00c5ec1a82417c1686d6317b06a07c168435f29c5ea07c1a25a10d7
  | 6, 1, 1 => 0xc5ea07c168434c3065f41a81f05a161434c3700317a81f05a10d2e9b17b7aa07c168434c37c5ea07c1e968968435f17a82107c168434c37c5ea07c17a5a10d30df17a82547c168434c37c5ea07c1e472d6830df17a81f063168434c37c5ea07c168434c30fdf17a81f05a0ed30c8a7c5ea07c1a25a0ed30df17a81f05a10d30c257d3b17a81f05a10d30df29c5ea0885f05a10d7
  | 6, 1, 2 => 0xc5ea095df07910d30dc00d5f34a81f05a0c36c5ea0885f07a568435f17a82987c1683b4c37c5ea07c1a262168435c00c5ea07c168434b56c5ec1a81f068968435c00c5df072d6830c246c5ea0885f05a0ed30df17a81f068968435037c5ea08adf05a10d30df4ac5ea07c168434c3700317a81f064568435b17b06a07c1685590d7c5ea07c1684f0c3275f17a81f05a10d30c887
  | 6, 1, 3 => 0xc5ea0969685710d30df17b06a0885f05a10d7c5ea07c1cb5a0c3269f52c5ea0905f05a0c37c5ebca81f05a10d30dc00c5ea07c1a25a0716c5ea0905f05a0c31c5f17a82217c168435037c5ea0845f05a10d30df17a81f05a15e434c3700317a81cb5a0c3105b17a81f05a10d30c02700317a82187c168435b17a81f072d683b4c37c5ea08e9f05a10d30dc00c5ed67c168434c36
  | 6, 1, 4 => 0xc5f09a82217c168435f17a81f05a10d3f8c37c5ea07c168434c3075f17b06a07c1cb5a10d7c5ec1a81f05a10d3d5c00c5ea0885f05a071600334c5ea07c1682a9b57cd317a81f05a0c37ca717a81f05a10d30df17a81f05a153434c37002a07c16830c71041b17b06a0a61f05a10d7c5ea07c168434c3255f41c5ea098df0434c37c5ea0905f05a0c3275f17a81f05a10d2a88b7
  | 6, 1, 5 => 0xd6f17a81f05a10d30df17a81f07a568434c37c5ea07c1684910d30df17b16a07c168434c37003177c168468c3091800c5ea07c1b55a0c36c5ea07c1af5a10d30dc00c5ea07c1683b482600317a81f04348217db17a81f05a10d30c817c5ea09da637c168435c00c5ea07c168540c36c5efba81f05a10d30df3bcd317a81f05a0c37c5ea07c168434d430df57c5ea07c168434aa7
  | 6, 1, 6 => 0xc5ea08adf07916830df17b06a07c168434c37c5ea07c1cb5a0c32a9f17ac6a07c168434c37c7b17a81f05a10d30df17ac2a07c168434c3700334c5ea07c1a25a1b34c5ea0905f05a0c37c5efda81f05a0ed30df17a81f05a10d40cc37c5ea07c1975a10d2a9f17a81f05a10d30c347c5ea07c168434aa28dc00c5ea05a10d104306c5ecda81f05a0ed30df17a81f05a10d420c37
  | 6, 1, 7 => 0xc5ea07c1a25a10d125f17c26a07c168434c3700334c5ea0885f05a1800d4b17a81f05a0c3600317a81f05a0c31c5b17a81f05a15a434c3700317a81f05a153231b17b36c1a81f05a10d700334a81f05a0c3041800c5ea086168434c36c5ea0905f05a10d2a9f57c5ea07c1a25a10d7d0717a81f05a0ed30df17a81f05a10d30c0a7c5ec1a81f079968435f17a81f062168434c37
  | 6, 1, 8 => 0x32fa81f05a10d30db17a81f05a10d30c767c5f09bf6a07c168435f4dc5ea0905f05a0c37c5ea07c1684dd0d399f17b52a07c168434c37c5ea07c1cb6c56830dc00c5ea07c1684dd0d6c5ea07c1cb5a15630df41c5ec1a81f05a10d7d5f17a82217c168435f17a81f05a10d30c4c7c5eaea81f05a10d30dc00c5ea082df05a10d6002a07c168434aa041b17bf6c1a81f05a10d7
  | 6, 1, 9 => 0xc5ea0845f07a568435c00d5e987c168434c36cd317a81f05a10d2c9f17b82a07c168434aa7c5ea08cd68434ed30dc00c5ea07c16830c746c5ea07c168434aa041f1fc5ea07c168434c37c5ea0905f068968435f17a81f0789cb5a0c37cfea07c1685710d30dc00c5ea07c16851d0d6c5ea07c168434c31d5f34c5ee0a81f05a0c37c5ea07c1cb6896830df34c5ea07c16830c107
  | 6, 1, 10 => 0xcd317a81f05a0e630dc00cd317a81f05a0c36c5ec1a81f05a15e435c00c5ea07c1775a10d6c5ea0905f05a15c30df29c5ea07c1683b4c37cbf17a81f05a10d30df1bc5ea07c168434c37c5ea0906217c168435f17a81f05a1533b4c37c5ea0a61f072d6830df17a81f05a10d30c8b7002a07c1a25a10d041b17a82217c1cb5a0c3700317a81f05a12b435b17a82417c16837cc37
  | 6, 1, 11 => 0xc5ea098e417c16830df17a81f05a10d30c497cef17a81f05a10d30df17b82a07c1a25a10d7ca717b06a07c168435f17a81f05a10d390c37c5ea07c1a25a10d041f17b06a07c16854d0d7c5ea07c1684f10d30df17a81f05a10d398aa7c5ea07c168434dc30dc00c5ea07c168434aa6d5f17a81f05a10d30df57c5e987c168434c37c5ea0905f05a0c3209c00a82217c168434106
  | 6, 1, 12 => 0xc5ee0a82217c168435f17a82217c168434107c5ea07c1975a10d30df17a81f05a10d30c897c5ea07c16840ced30dc00c5ea07c16830c056c5ea07c168434c328dc00c5ea0a69f05a0c3600317a816830c410d1b17a81f05a10d30c727c5ea07c168434c3285f17a825f7c168434c37c5ea07c1aa5a10d30df34c5ea07c1ec5a0c37ca317a81f05a10d30df17a81f07a5683b4c37
  | 6, 1, 13 => 0xc5ea07c1685850d2a9f17a81f068968434e67c5ecda81f072d6830dc00c5ea07c0c31c45f600317b82a07c1cb30d800c5ea07c1a25a10d6c5ea0905f05a10d30df17a81f05a10d30c947cd317a81f05a16130df17b06a07c1e95a10d7c5ea07c1684450d30df17a82417c16830c96700317a81f072d68209b17b6aa0a61f0434c37c5ec1a81f05a0ed30df17a81f05a10d30c207
  | 6, 1, 14 => 0xc5ef3a81f05a10d30df17a81f05a10d30c62700317a82217c168435b17a9ea07c168434c37c5ea0971f05a10d30df17b26a0a61f05a0c3700317a81f06ed6830db17bedf07a568434c37002a07c168434c3041b17bf6a07c1cb5a0c37c5ea0975f07a50d30df17b06b1a81f05a10d7c5ea07c1685250d30dc00c5ea07c16830c466c5ec1a81f05a10d40dc00c5efd79168434c36
  | 6, 1, 15 => 0xc5ea08cdf05a10d30df34c5ea07c16830c41700317a82415a0e630d800c5ea07c16851ced6d3741a81f05a10d30df17c26c1a81f05a10d7d5f17bf5f05a10d30dc00cbea07c1683b4c36c5ea0905f05a0c317df17b82a07c1683e4c3700317b06a07c1681c580000317a81f065d0d5c5ea07c168434c31c1f17a82217c168434e67c5ea07c168434c321df41c5ea07c1cb5a0c37
  | 6, 2, 0 => 0xcd317a81f05a0c3231f17a81f05a10d2a8247c5ea07c1685550d30df17a81f05a10d30c307d2b17a81f072d6830df17a81f0689685850d7cd317a81f05a0c3291f17b52c1a81f05a10d7c5ea07c168434aa105f17b82a07c168434c37c5ea07c168434c3109f17a81f05a10d30c107cd317a81f05a0c3091c00c5d68434c3104246c5ea07c168434c301df17bc2a07c1a25a10d7
  | 6, 2, 1 => 0xc5ee0a81f05710d30dc00c5ea07c1683b4aa600317a81f05a0c31bdb41c5ea07c1a2434c3700317a81f0434aa17db57c5ea07c1683b4c37c5ea0885f05a161435c0000317a82335a0c35c5ea07c168434aa231c00cd317a81f030c5f6c5ea07c16856d0d30df17a828998df05a0c3700317a81f05a0f930db17a81f0605685590d7cbf17a81f05a0ed30df17a81f05a10d2a8a47
  | 6, 2, 2 => 0xc5ea07c1a25a10d105f17a829d7c168434c3700317af1f05a10d2a9b29c5ea07c1cb5a0c37c5ea0905f07916830df17a86a07c168434c37c5ea07c168434c32fdf17a81f05a10d30c447c5ea07c1cb5a15330df17b1ea07c168434c37c5ea07c168434e630df17a81f05a0ed390c3700317a81f06890d259b4dc5ea07c168434ba7c5ea07c168434c31b5c00c5ea07c168434c36
  | 6, 2, 3 => 0xc5ee0a82637c10d30df17a81f07b168434c37c5ea0969f05a10d30dc00c5e417c16830c246c5ea07c168434de30df34a81f05a10d40cc37c5ea07c1a25a10d291f17a82767c1a25a10d7d5f17b06a07c168435c00c5ea07c16830c516c5efda82415a10d30df17a81f05a10d30c1b7c5ea07c1a25a10d091f17a81f05a10d30c087c5ea0a25f05a10d30dc00cd317b06a07c1686
  | 6, 2, 4 => 0x317a81f063168435b17a82217c168434a47c5efdb81f05a10d30df17a8276885f05a10d700317a82415a0c3105800c5ea07c1a25a0ed6c5ea0905f05a0ed30dc00c5ea07c1a24345f6c5ef0a81f05a10d30df17a81f07a5cb5a0c37c5ea0885f05a10d091f17a81f05a150434aa7c5ea0885f05a10d105f17a81f07b568434c37c5ea07c1a25a10d231c00c5ea07c1bb434c36
  | 6, 2, 5 => 0xc5ea0886077c168435f17b06a07c1cb5a0c37c5ec1a81f05a0f530dc00a81f05a0ed30c106002a07c10d30c5f041b17a81f072d6840cc37d36a07c1e95a10d30df17a823d7c168434c37c5ea0885f05a10d231f17a81f05a161434c3700317a81f05a10d065800c5ea098d56434c3600317a82107c168435b4dc5ea098d68434c37c5f0ca81f05a10d30df4ad0717a81f05a0c37
  | 6, 2, 6 => 0x2c1a81f05a10d041b17a82337c1683b4c3700317a82117c168435b52cd317a81f05a0c37c5ea07c1684350630df57c5ec17c168434c37cd317a81f05a0c31c5f17a81f060568434c37c5ea07c1a55a10d30df17b06a0905f05a10d7c5ea07c168434c30a9f17b62a07c168434c37c5ea089df05a10d30dc00c5ea0885f05a0ed600317a82217c10d17db17a81f05a10d3acc37
  | 6, 2, 7 => 0xc5ea0905f05a0c32a9c00cf6a07c168434c36c5ea07c168434c3291f17a82767c168434c3700317b79f05a10d30db17a81f05a10d30c167c5ea07c168434c3091f17a81f05a10d2a89d7c5ea07c1684810d30df17a81f05a10d30c417c5ee0a81f05a0ed30df17a81f05a0ed30c107cd317a81f05a0c3275f17a81f05a10d2a871700317af2a07c168435b17bf6a07c1683f8c37
  | 6, 2, 8 => 0xc5ea07c1a25a10d275c00c5ebc7c168434c36c5ea07c1a25a10d1c5f17a81f05a0ed398c3700317a81f05a0ed30db17a81f05a10d30ca2700317a81f0434c317db17a82077c168434c3700317a81f05a10d205b52d3717a81f05a0c37c5ea07c1aa5a15630df57cd2a07c168434c37c5ee0b06a07c168435f17a81f05a10d30c8c7c5ec1a81f05a10d041f17a81f06d568570c37
  | 6, 2, 9 => 0xc5ec1a81f05a10d399f17a81f063d68434c37003177c16843482091800c5ea07c1bb3b4c36c5ea0885f05a10d1c5f17a81f05a10d090197cd317a81f05a10d2a9c00c5ec1a81f05a10d6c5ea07c1a25f168435c00c5ea07c1cb5a0aa6d5f17a81f072d6830dc00c5eb1a81f05a10d6c5ea0905f05a15630dc00d2ea07c168434c36cf717a81f05a10d30dc00c5ea07c0c317c516
  | 6, 2, 10 => 0xc5ea07c168584ed30df17a81f06d568434c3700317a816843482105800c5efb7c168434c3600317c26a07c168435800c5ea0975f0434c36c5ea07c1685410d30df17a81ff7c168434c37c5ea08e9f07a56830df17a82217c1684349d7cd317a81f05a0c32c9f57d36a07c168434c37c5ea07c1685510d30dc0000317a82185a10d5c5ea0905f06896830df17b79f05a161434c37
  | 6, 2, 11 => 0x317b35f05a0ed30db17a81f05a12b434df7c5ef0b06a07c168435f17a81f065d0d30caa7c5ea0a62417c16830df17b22a07c168434c37d3734c5ea07c16830df17a81f05a10d30c127c5ea07c168434c3011f17a81f05a10d30ca77c5ea0906217c16830df34c5ea07c16830c05700317a81f05a10d131b34c5ea0a69f05a0c37c5ea07c168434c326df4bc5ea07c168434c37
  | 6, 2, 12 => 0xc5ea07c168434c31c5f17a82418e5f05a0c37c5ea07c16854d0d231c00a81f072d6830c106cd317a81f05a0df30df17b32a07c168434c37c5ea07c168434c308df17b06a07c1685850d7d0b17a81f068968435f17a81f05a10d36cc37c5ea07c168434c30ddf34c5ea07c1a25a10d7c5ea07c168434aa20dc00c5ea07c1cb689686c5ea0905f072d6830df4dc5ea07c168434aa7
  | 6, 2, 13 => 0xcd317a81f05a0c3209c00c5ea07c1b15a0c36c5ea07c1683b4c3291f17a81f05a15c434aa7c5ea07c1683b4c3091f22c5ea07c168434c37c5ea07c168434c3275f17bdea07c168434c37c5ea07c1683b4c3105f34c5ea07c168570c37c5ea07c168434df2a9f57c5ea07c168424c37cd317a82217c168435f52c5ea07c168434c37c5ef3a81f072d6830dc00c5ea0885f072d686
  | 6, 2, 14 => 0xd5f17a81f05a10d2fdf17b06a07c168434417c5ee0a81f072d6830df17a81f05a10d2a882700317a81f05a13130db17a81f072d6830c107c5ea088568434c3275f34c5ea07c168590c37c5ea07c168434c31f5c00c5ea0905f05a0826d3717a81f068968435c00c5ea07f9f05a0c36c5ea07c1683b4c3231c00c5ea07c1765a0c36c5ea07c17c5a10d30df17a81f07a968434c37
  | 6, 2, 15 => 0xc5ea07c1a25a10d37df17a81f05a14e434c37d5f17b81f05a10d30df4dc5ea0885f05a10d700317a81f07116830db17aa6a07c168434c37c5ea098df05a10d2a9f17b06a07c168434a4700317a81f05a10d125b17b36a0905f05a0c37c5ea07c168434c31d1f17b06a07c168434167c5ec1a81f05a10d091c00c5ea07c0ed30c5f6cd317a82637c16830df17bdea0a6168434c37
  | 6, 3, 0 => 0xd0b17a81f05a10d30df17a81f05a10d2a8967cd317a81f05a10d30dc00c5ea07c1cb5a0c3600317a81f05a0f530d800c5ec1a81f05a0ed600317b06a07c10d17db17a82217c1684342d7c5ea07c1a25a15c435f34c5ea07c16830c967c5ea07c1925a10d30df41c5ea0905f05a0c3700317a81f065d68435b17a81f05a10d30c0d7c5ec1a81f05a10d231f17bf6a0905f05a0c37
  | 6, 3, 1 => 0xc5ea098df068968435f17a81f05a10d30c3c7c5eb2a82987c168435c00c5ea07c10d17c4c6c5ea07c168434c32c9c00c5ea07c1cb37cc36d6734c5ea07c16830df17a82217c1685710d7c5ea0a25f072d6830df17a81f05a10d30c557c5ea07c1a25a10d209f17a8254905f05a0c37c5ea07c168434c3055f17a81f05a10d338c37c5ea07c1cb5a0e630df17a82217c168434df7
  | 6, 3, 2 => 0xd3717a81f05a10d30dc00c5df05a0c31c4246c5ea0861f05a10d2a9f17a81f07b968434c37c5ea07c168434aa17df17a81f05a10d30c847c5ea07c168434c3015f17a829a7c168434c37ca6a07c168434c32a9f17a820b7c1e45a10d7c5ec17c168434c3291f17a81f071168584c37c5ea07c168434c303df34c5ea07c16830c5f7c5ea0885f05a10d209c00c5ea095df0434c36
  | 6, 3, 3 => 0xc5ea07c168434c3119c00c5ea097d68434c36ca717a82417c16830dc00c5ea05a0c31c4416d3717a82215a10d30df17a82417c16854cc37c5ea07c1683b4c31c5c00c5ea07c168434306c5ee0a81f072d0d30df17a81f05a10d30c2d700317b6aa07c10d30db17a81f072d68584c37c5ea07c1a25a10d259f17a8263885f05a10d7c5ea07c168434c320df17a81f05a140434c37
  | 6, 3, 4 => 0xc5ea07c168540c32a9c00c5ec9a81f05a0c36c5ea07c1c35a10d30df17a92a07c168434c37c5eb2a81f05a10d30df17a81f05a15c434c37c5ea07c1685810d30df17b59f05a156434c37c5ea07c1bb5a10d30df17a81f05a0ed30c9d7c5ea0885f05a10d259f17a81f0689915a10d700317a81f05a10930db17a81f072da55a0c37c5ea07c168434df30dc00c5ea07c168468c36
  | 6, 3, 5 => 0xc5ea07c1683b4c31d1c00c5ea07c168434bf6c5ef0b82a07c168435f17b06a07c1684349d7c5ea07c1cb5a0c3105f17a82417c1e95a0c37c5ea098d685590d30df17a81f05a10d30c827c5ea090568434e630df17a81f05a147434ed7cd317a81f07916830df17a81f05a10d374c37cbea07c168434ed30dc00d0717a81f06890d6c5ea07c1a25a10d17df17b06a07c168434717
  | 6, 3, 6 => 0xc5ea07c1755a10d30df17a81f05a10d35cc37c5ea097d685850d30df17a81f072d6830c8c7c5ed6a81f05a10d30df17b06a0905f05a0c3700334c5df05a0c3091b17a82637c168434c37c5ea0905f05a10330df17a82217c1684345f700317a822b7c16830db17a81f072d6830ca470034ac5ea07c16830db17a81f079168434aa7c5ea07c1685910d30df17a81f072d6830c247
  | 6, 3, 7 => 0x317bc2a07c168435800a81f05a0c30400a6c5ea07c16c5a10d30df17a81f05c168434c37c5ea07c168434c32a1c00c5ea08cd68434c36c5ea0905f05a15a30dc00cd317a816830c416cd317a81f05a0ed30dc00c5ea07c1cb30c5f6c5ea07c168434c3219c00c5ea08e9f05a0c36c5ea086168434c32a9f17a81f0631685710d7c5ea07c168434f930dc00c5df05a10d2a8246
  | 6, 3, 8 => 0xcd317b06a07c168435f17a81f05a11d434c3700317b06a07c1cb5a1800c5ec1a81f05a0f56c5ea07c1e468968435f4dc5efda8168434c3700317b81f05710d30db17a81f05a10d30cba7c5ea07c168434c31adc00c5ea05a10d2a8416c5ea07c168434ed2a9f17a81f05a10d30c6f7d0717b82a07c10d30df17a82217c1685610d7c5ea07c168434c3259f54c5ea07c168434c37
  | 6, 3, 9 => 0xd3717a81f05a0ed30df17a82217c1e45a10d700357c5ec17c168435b17a81f05a11a30c247c5ea0955f05a10d30dc00c5ea07c1815a10d6003177c1a25a10d091b17a81f061968434c37c5ea07c16830c10029f17a81f05a10d30cb57c5ea07c168434c3145f59c5ea07c168434c37c5ea0809f05a10d30df17a81f05a10d104307c5ea07c1915a10d30dc00c5ea07c1683f8c36
  | 6, 3, 10 => 0xc5ea07c168434166c5ea07c1683b4df30df41c5ea07c168434b5700341a81f05850d30db17a81f05a0c317c51700317a81f05a0c30d1800c5e217c16843424600317a81a25a10d105b17a81f068968434ed7001f05a10d30c24041b17a81f05a10d30c147c5ea0861f05a10d30df17a81f05a10d30c5f7
  | 7, 0, 0 => 0xc5ea07c16854d0d30df41c5ea07c168434c37c5efda81f05a10d30df17b36a07c168434c3700317a81f05a10d209b17a81f072d68434c37c5ea0a61f05a10d30df17a82217c168434c37c5ea07c1a25a10d30df17a81f05a156434c37c5ea07c168434c32a9c00c5ea0905f05a0c3600317a8168434c3105b17a81f05a10d3b4c37003177c168434c3091b17a81f079168434c37
  | 7, 0, 1 => 0xc5ea07c168434e630dc00c5ea07c168434c36c5ee0a81f05a10d30df17a81f05a10d30c10700317a82217c168435800a81f05a10d30c10600317a81f068968435b17a82417c168434c3700317a81f05a10d2a9b57c5ea07c168434c3700334c5ea07c16830d800c5ea07c16830c716c5ec1a81f05a10d30df17a81f05a10d40cc37c5ea07c1e95a10d30df29c5ea07c168434c37
  | 7, 0, 2 => 0xc5ea07c168434c3209f17a81f05a15c434c37c5ea07c168434df30df4dc5ea07c168434c37cd317a81f05a10d30dc00c5ea07c1cb5a0c36c5ea07c168434c3275f17a81f05a10d30c71700317b06a07c168435800c5ea07c1683b4c3600317a81f0434c317db17a81f05a10d30c8c7c5ea07c168434c3291f17a81f05a10d30c247c5ea07c168434c3105f17a81f05a161434c37
  | 7, 0, 3 => 0x317a81f05a10d30c5f7c5ea07c168434c3259f17a82637c168434c37
  | 8, 0, 0 => 0xc5ea07c168434c36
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
  | 0, 0 => 0xf1c71c7200fffffffff00ff03f03f100fffff000f0000fc0000e00ff000ffff0000000fc0e0000fffffff
  | 0, 1 => 0xff00000000000ffffc0e0000fff00000000fc0fffe0000000fff00000fc0fc0e0000000000000f0e38e38d
  | 0, 2 => 0xff00fffffffff001c71c720f0003f03f1ff00fff000f0000e38000dff00000ffff0000000e38d00fffffffff
  | 0, 3 => 0xe38fffd0000000fff00000000fff0f000fc0fc0ef000fc0fc0e00f0e38e38d0000e38e38d00000000000
  | 0, 4 => 0xf000000000e00f0000000dfffffffffffff00fffffffff0000000000000fffe38d0000fff00000000fff0000
  | 0, 5 => 0xffff000ffffff0f0001c72f000000fc0effff000ffff0fff00003f100f0000e38dffff000000f
  | 0, 6 => 0xfff0f000fc0fc0ef000fc0fc0ef000000fc0e0000000000000f0e38e38d00f0e38e38d00f0000e38d
  | 0, 7 => 0xff00000000000ff000e38d00ff000000000ff0000000f000000fffe00f0000fffd0000000fff00000000fff0
  | 0, 8 => 0xfffffff000f0fff03f000100f0e38000dfffffffffffff000000000fffffffffffffff000ffffff00000fc0e
  | 0, 9 => 0xf0e38e38d00f0e38e38d00f0e38e38d00f0e38000d00000000000fffffff000fff0f1c70002f000fc0000e
  | 0, 10 => 0xfff00000000fff00000000fff0000f000fc0fc0ef000fc0fc0ef000fc0fc0ef000fc0000e00000000000
  | 0, 11 => 0xfffffff000fff00fc0000eff00000000000ffe38000d00ff000000000ff0000000f000fff000e00f0fff000d
  | 0, 12 => 0xf003803810f0f0070070fffffffffffff00000000000ff0000000fffffffffffff000000000fffffffffff
  | 0, 13 => 0xff00000000000fff0000000003f00000000000fff0000000003f000f0e38038d00f0038e38d00f0e38e38d
  | 0, 14 => 0xf0001c01c02fffffff03ffffff03ffffffffffffffffff0000000000ffffffffff0fff03f03f10f000000000
  | 0, 15 => 0xf00000000000fff000000001c700000000000fff000000001c70f000fc01c0ef0001c0fc0ef000fc0fc0e
  | 1, 0 => 0xffff1ff1ff3fffffff1c7fffff1c7ffffff0fffffffffffffffffffff0f1c71c72ff00000000000ff0000000
  | 1, 1 => 0xf0e00e38d0000e38e38d0000fc0fc0e0000e00e00c00000000000000000000000000e0000000000000e000
  | 1, 2 => 0xe38e38d0000000e380000000000000000000000000000000000f000fc0e00e00f0e38e00df000e00fc0e
  | 1, 3 => 0xf0e38000d0000e38e38d0000e38000000000000000000000000000000e00e38c0000000e38000f0000e38d
  | 1, 4 => 0xf0e00e00c00f0e38000d00f0000e38d00f00000000000000000000000e38e3800000e38e00c0000e380000
  | 1, 5 => 0xe00000f0038038100f0e38000d00f0000e38d0000e38e38d0000000000000f0e38000000f0000e380
  | 1, 6 => 0xe380000000000000000000e38000000000000000000000000000e00e00c000000000000000e000000
  | 1, 7 => 0xf000000000000e38e3800000e38e00c0000e380000000000000000000e380000000000000000000e00e38c
  | 1, 8 => 0xffe3fe3fd00fffffe38f00ffe38ffff00f0fffffff00f0e38e38d00f0e38000000f0000e38000f0e00e00c
  | 1, 9 => 0xf0e38fffd00fffffffff00ffe38e38d00f0fffe38d00f0e38fffd00f0ff8ff8f0000fc0fc0e00fffffffff
  | 1, 10 => 0xfffffffe38f00ffe38e38d00f0fffe38dffffe38ffff00ffe38e38d00f0e38fffdfff0fffffff00f0fffe38d
  | 1, 11 => 0xfc000000000000000000000000000000000000fffe3fe3fd00ffe38e38d00f0e3fe38d00f0e38e3fd
  | 1, 12 => 0xfc0fc0e0000fc0000000000000000000000000000000e00fc0c0000000fc00f000000fc0e0000fc0fc0e
  | 1, 13 => 0xf000000fc0e0000fc0fc0e00000000000000000000000000fc0fc000000fc0e00c0000fc00000f000fc0000e
  | 1, 14 => 0xe38e38d0000e00e00c000000000000000e0000000000000e000f0001c01c02f000fc0000e
  | 1, 15 => 0xfc00000000000000000000e00fc0c0000000fc00000000000000000000fc0000000000000
  | 2, 0 => 0xf000000fc00f000e00e00cf000fc0000ef000000fc0ef00000000000000fc0fc000000fc0e00c0000fc00000
  | 2, 1 => 0xf000fc0fffef000ffffffff000fc0fc0ef000fc00000f000000fc00f000e00e00cf0000000000f000fc00000
  | 2, 2 => 0xf000fc0fffef000ff8ff8fff00fffffffff00fc7fc7eff00ffffc0fff00fc0fffff0ffffffffff000ffffc0e
  | 2, 3 => 0xff00fc0fc0ef000ffffc0efffffc0ffffff00fc0fc0ef000fc0fffeff00fffffffff00fc0fc0ef000ffffc0e
  | 2, 4 => 0xf0e38e38d00f0e38e38d0000000ff80ff0ffc7fc7eff00fc0fc0ef000fc7fc0ef000fc0fc7effffffffc0f
  | 2, 5 => 0xf000fc0fc0e0000000e38000000000000f000fc0fc0e00f0e38ff8d0000000fc0000f0e38e38d00000000000
  | 2, 6 => 0xf0ff8e38d0000fc0000000f0e38e38d0000000000000f0e38e38d0000ff80000f000fc0ff8ef000fc0fc0e
  | 2, 7 => 0xf000ff8ff8e00f0ff8ff8df000ff8fc0ef000fc0fc0ef000fc0fc0e0000e38000000000000000
  | 2, 8 => 0xf0e38e38d0000e3800000000000e3800000e00e00c0000000000000f0e38e38d0000000000000f00000000
  | 2, 9 => 0xf0f0e38e38df000000000000f0ff8e38d0000fc0000000f0e38ff8d0000000fc00f0f0fc0fc0ef000fc0fc0e
  | 2, 10 => 0xf0f0ff8ff8ff000ff8fc0ef000fc0ff8ef000fc0fc0e
  | 2, 11 => 0xfc000000000e3800000000000000000000000000000000000000000fc00000000000000000000e380
  | 2, 12 => 0xfc00000000000000000000e3800000000000000000000000
  | 2, 13 => 0xe38fffd0000000fff00000000fffd00fffffffff0000fc0fffe0000000fff00000000fffe0000000fff0
  | 2, 14 => 0xff0f1c7fff20fff03ffff1ffff000fffff000000fffe0000000fff000f0000fffd0000000fff0ff00fffffff
  | 2, 15 => 0xf0e38e38d0000000000000f0e38e38d0000e380000000000000000000e00fffc0000000fff00000000fff0
  | 3, 0 => 0xe38fff00000000fff00000000fff000f0e38ff8d00f0e38e38d00f0e38e38d00000000000
  | 3, 1 => 0xf0000fff00000000fff000f0e38ff8d00f0e38e38d0000000000000f0e38e38d0000000000000f00000000
  | 3, 2 => 0xfff000f0e38ff8d00f0e38e38d0000e00fc0c0000000000000f0e38e38d0000000000000f0e38e38d
  | 3, 3 => 0xf000000000000000fff00000e38fff00000000fff000f0e38e38d0000e3800000000e00fffc0000000fff0
  | 3, 4 => 0xf000fc0fc0e000000000000000fc000000000000000000fffffffff00f0e38fffd00f0000fff000f0e38e38d
  | 3, 5 => 0xfc0fff00000000fff00000000fff0f000fc0ff8ef000fc0fc0ef000fc0fc0ef000fc0fc0e00000000000
  | 3, 6 => 0xf000fc0ff8ef000fc0fc0ef000fc0fc0ef000fc0fc0e0000e00e38c000000000000000000000000000000000
  | 3, 7 => 0xf000fc0fc0e0000fc000000000e00fffc0000000fff00000000fff00000000fff00000000000000000000000
  | 3, 8 => 0xf000fc0fc0ef000000fff0f000fc0ff8ef000fc0fc0ef00000000000000000fff00000fc0fff00000000fff0
  | 3, 9 => 0xf000fc0fc0e00f0ff8e38d00f0e38e38dff00ffffffff000fc0fffef000000fff0f000fc0fc0ef0000000000
  | 3, 10 => 0xf0e38e38d0000000000000000000000f000ff8fffe0000000fff000f0ff8fffd0000000fff0f000ff8fc0e
  | 3, 11 => 0xf0e38fffd0000000fff00000000fff00000000000000f0e38e38d000000000000000000fff0f000fc0fc0e
  | 3, 12 => 0xfc000000000e380000000000000000000000000000000000000f0f0ff8fffff000fc0fffef000fc0fc0e
  | 3, 13 => 0xfc00000000000000000000e3800000000000000000000000000
  | 3, 14 => 0xfffe38d0000fff00000000fff000d00fffffffff0000ffffc0e0000fff00000000fff000e0000fff0000
  | 3, 15 => 0xff0ffff1c720ffffff03f1fffffff000ff000fff000e0000fff000000f0fff000d0000fff0000ff00fffffff
  | 4, 0 => 0xf00000000000000000000000fffe3800000fff00000000fff00000000fffe00c0000fff00000000fff0000
  | 4, 1 => 0xf0fff00000000fff000000f0e38e38d00f0ff8e38d00f0e38e38d0000000000000f0e38e38d00000000000
  | 4, 2 => 0xf0e38e38d0000000e38000f0ff8e38d00f0e38e38d0000fc0e00c0000000000000f0e38e38d00000000000
  | 4, 3 => 0xf0e38e38d00f000000000000fff00000000fffe3800000fff00000000fffe00c0000fff00000000fff0000
  | 4, 4 => 0xffffc000000fff00000000fff000000fffffffff00f0fffe38d00f0fff0000
  | 4, 5 => 0xf000fc0fc0e0000000fc00f000ff8fc0ef000fc0fc0ef000fc0fc0ef000fc0fc0e0000e38e00c00000000000
  | 4, 6 => 0xffffc000000fff00000000fffe00c0000fff00000000fff00000000fff00000000000000000000000000
  | 4, 7 => 0xf000fc0fc0ef0000000000f000fff0000f000fc0fc0ef000ff8fc0ef000fc0fc0ef00000000000000fff0000
  | 4, 8 => 0xf000fffff8e0000fff000000f0fffff8d0000fff0000ff00ffffffff000ffffc0ef000fff0000
  | 4, 9 => 0xfff00000000000000000f0e38e38d000000000000000fff0000f000fc0fc0e00f0e38e38d00000000000
  | 4, 10 => 0xfff00000000fff000000000000f0f0fffff8ff000ffffc0ef000fc0fc0e00f0fffe38d0000fff0000
  | 4, 11 => 0xfff00000000000fff00000000fff0000000000000000fff00000000fff00000000fff00000000000fff0
  | 4, 12 => 0xfff00000000fff00000000fff000f0e38e38d0000ffffff00000fff00000000000fff00000fff0000
  | 4, 13 => 0xfff000f0e38e38d0000000000000f0fffe38d0000fff00000000fff00000000fff000000f0e38fffd
  | 4, 14 => 0xf0ffffffd0000ffffff00000fff000000f0fffe38d0000fff00000000000fff000f0e38fffd
  | 4, 15 => 0xfff00000000fff00000000fff0000f000fc0fffe0000000fff00000000fff00000000fff0f000fc0fc0e
  | 5, 0 => 0xf000fc0fffef000fc0fc0e0000ffffff00000fff00000000fff00000000000fff00000000fff0f000ffffc0e
  | 5, 1 => 0xf0fffe38d0000fff00000000fff000000f0e38fffd0000000fff00000000fff0f000ffffffef000ffffc0e
  | 5, 2 => 0xf000ffffffef000ffffc0ef000fc0fffe00f0ffffffd0000fff00000000fff00000000000fff00000000fff0
  | 5, 3 => 0xf0000000000000000000
  | 5, 4 => 0xfffffff000f00ffe38000d00ff0000000ffff000ffff00ff000e38d00ff000000000fffffffff00ff0000000
  | 5, 5 => 0xff000000000ff000e38000ff000000000ff000000000ffe00e00c00ff0000000ffff1c71c720fff03f03f1
  | 5, 6 => 0xf0e38e38d0000000e38000f0e38e38d0000e00e00c0000000000000f0e38e38d0000000000000ffe380000
  | 5, 7 => 0xff000e38000ff000000000ffe00e00c00ff00000000000e38e00c00f0e38e38d0000e3800000000e00e38c
  | 5, 8 => 0xfffc0000000ff000000000ff000fc0000ff000000000ff000000000fffffffff00ffe38e38d00ffe380000
  | 5, 9 => 0xffe38ff8d00ff0000000f0fffc0fc0ef0ff0000000f000fc0fc0ef000fc0fc0ef000fc0fc0ef0000000000
  | 5, 10 => 0xff000000000ff000000000ff0000000f0ffff8ff8ff0fffc0fc0ef000fc0fc0e00ffff8e38d00ff0000000
  | 5, 11 => 0xff000000000ff00000000000000fff00000000fff00000000fff00000000fff00000000fc0000000000000
  | 5, 12 => 0xe00fc0c00f0e38e38d0000000000000ffe38e38d00ff000000000ff000000000ff000000000ff000fff0
  | 5, 13 => 0xff000fff000ffe38e38d00ff000000000f0e38fffd0000e00fffc0000000fff000f0e38fffd0000000fff0
  | 5, 14 => 0xfff00000000fc0000000000000000f000fc0fffef0fffc0fffef000fc0fffef000fc0fc0e00ffe38fffd
  | 5, 15 => 0xf0e38e38d0000000000000fffff000000ff000000000ff00000000000fff00000000fff00000000fff0000
  | 6, 0 => 0xffe38e38d00ff000000000f0fffe38d0000fffe00c0000fff000000f0fffe38d0000fff00000000fc0e00c
  | 6, 1 => 0xfff00000000000fff0f000ffffc0ef0ffffffc0ef000ffffc0ef000fc0fc0e00fffffe38d00fffff0000
  | 6, 2 => 0xff00000000000ffffffffd00ff00000000000fff00000000000fff00000000000000ffffffff000ff0000000
  | 6, 3 => 0xffff03f03f1fffffff000fff00fc0000eff000000000ffff000ffffff00000fc0eff000000000ff00fffffff
  | 6, 4 => 0xff00e380000ff000000000ff00000e380ff000000000ff000000000ff00e00e00cff000000000ff0f1c71c72
  | 6, 5 => 0xff000000000ff00fc00000ff000000000ff00000fc00ff000000000ff000000000fff0e38e38dfff00000000
  | 6, 6 => 0xff00fc0ff8eff000000000ff00fffffffff00fc0fc0eff00fc00000ff00000fc00ff000000000ff00e00e00c
  | 6, 7 => 0xff000000000ff000000000ff000000000ff000000000fff0ff8ff8ffff0e38e38dff00ff8fc0eff000000000
  | 6, 8 => 0xff000000000ff00fc0fc0eff000000000ff000000000ff000000000fff0e38fffdff00000fff0ff000000000
  | 6, 9 => 0xff000000000fff0fffe38dff00fff0000ff000000000ff000000000ff00fc0fffeff00000fff0ff00fc0fc0e
  | 6, 10 => 0xffff0000000ff00ffffffeff000000000ff00ffffff0ff000000000ff00ffffc0eff00fff0000ff00fc0fc0e
  | 6, 11 => 0xfffffff0000ffff000fff0fffffc0fc0effffe38e38d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x70c30c32006625b25b0006601b01b00055492000600114800006003300049260011000480600002492490
  | 0, 1 => 0x77492492600556db6c9600446db249000336c96db600222496db000116c06c060011480480600706186184
  | 0, 2 => 0x660034d34d066001451450070002d02d15500924000911008200009330000092491100000820900776db6db6
  | 0, 3 => 0x3300a69b6d92222249fff02200249b6d07011fc0fc0e7000b40b4081170e38e38d1100a28a28911008208209
  | 0, 4 => 0x9011000000e1190000000d7777fffffff7700b6db6d9770092492495500b6da6994444fff24904400b6d2490
  | 0, 5 => 0x11800008209aa3b0005966aa0b0001862a01100058063baa00093690baa000036111a000083099999000000f
  | 0, 6 => 0x2222000db60f011b40fc0eb0116c0fc0eb011000d80e8011000480611b0a28e38d11f0618e38d11b0000c30d
  | 0, 7 => 0xbb88000924999bb000cb2f88ff492492688bb0004926b233000db6e33b2000db6d2222249fff02222249fff0
  | 0, 8 => 0x5dcc93600090dcc036000111c08300009ffbbb6dffffff889249249bbff6dbffffbbbb000db6fbb99000da4f
  | 0, 9 => 0x11f0c30c30d11d0e38a28d11f0e38618d11d0c30000d11808200009cc5d5960006cc0d1860002c0115800006
  | 0, 10 => 0x4444fff24904444fff24904444db60000f011d80d80ef011fc0b40ed011fc06c0ed011d80000e80114800006
  | 0, 11 => 0xdddddb6000fdd99da4000fdd88924000999ddcb2000f88ff492492688dd4920006d455db6000e55d4db6000d
  | 0, 12 => 0x1e003803810e0e0070070ffffdb6db6fff88924924988ff4924926ffddfffb6dfff889249249ddfffff6dbf
  | 0, 13 => 0x8ee01201204444b7f2490044403f00902222249b7f0022200903f011f0c38038d11f0038c38d11e0a38a389
  | 0, 14 => 0xe0011c01c02dfffdbf03ffbfff03fdbff7feeb7fb7f97f8892492490fff6ff6ff70fee03f03f10f880240241
  | 0, 15 => 0x880f082082244447df249044041c7041022222497df022020411c70f011dc01c0ef0111c0dc0ee0117c07c06
  | 1, 0 => 0xefef1ff1ff3ffdfdf71c7fffbf1c7df7fff0fbefbefbee7f7df7df6ee0f1c71c72ee081041040887f4924926
  | 1, 1 => 0x11b0e00e30d1110e28e28d1011ec0ec0e1010e00e00c10008008008001040040040000e0020000000200e000
  | 1, 2 => 0x1120a28e3890020208e380000000082000020000410000002082080d011f80e00e11d0e30e00db011e00f80e
  | 1, 3 => 0x11d0e38208d1140e38a2890040e38208000008200000004041000001030e08e38c0030608e38411b0208e38d
  | 1, 4 => 0x10f0e10e10c11f0c30410d11f0410c30d00f04104104008000000000060e38e3801050e38e08c0050e386084
  | 1, 5 => 0x1180a20e20911e0838838911d0c30820d11b0820c30d1180a28a2891180820820900f0e38618400f0618e384
  | 1, 6 => 0x11b0e28e38d11b0c20c30d11a0a28e38911a0820c3091180a28a2891190e20e20d1190c20c20d1180e20a209
  | 1, 7 => 0x11f0c30c30d11e0e38e38911d0e38e28d11d0e38e28d11d0c30c20d11c0e38a28911c0c30820911b0e28e38d
  | 1, 8 => 0x11f6e3be3bd11f5ebae38f11f3e38ebaf11f0e79e79d11f0e38e38d11f0e38e38d11f0e38e38d11f0e30e30d
  | 1, 9 => 0x33f0e79f7dd11f7efbefbf11f7ebaebaf11f4efbe79d11f2e79efbd11f1ef8ef8f1191ee0ee0f11f6e7be7bd
  | 1, 10 => 0xddfdfbee38f99fdebae38f55f4fbee38dbbfbe38fbef99fbe38ebaf33f2e38fbed77f0f7df7dd55f0f7de79d
  | 1, 11 => 0x2000240fc002000000900000000004800000024024001ffee3fe3fd19fee3ae3ad15f4e3fe39d13f2e39e3fd
  | 1, 12 => 0x4011fc06c064000fc0240040009000000000048000003010e40fc0c3000a40fc08b011240fc0e20116c0fc06
  | 1, 13 => 0xb011480d80e80116c06c0680114804806800000000006000fc0fc005010fc0e40c5000fc0a408d011fc0240e
  | 1, 14 => 0x80116c06c069111ea8ea8f9011e80e80e9011c80c80e8011e8068068011680e806e0115c05c06d011d80480e
  | 1, 15 => 0xd011d80c80ec011fc06c06c011d804806b011ec0fc0eb011ec0fc0eb011c80d80ea0116c0fc06a011480d806
  | 2, 0 => 0xf000b40fc08f010f00f00cf011d80900ef011900d80ef0009009008e011fc0fc06d011fc0ec0ed011fc0ec0e
  | 2, 1 => 0xf033fc9fdbef011fc9fc9ef011fc0fc0ef011fc0fc0ef011fc0fc0ef011f80f80ef011d80d80ef000fc0b408
  | 2, 2 => 0xf211fc9fedef111fe8fe8ff611fcdfcdef611fc5fc5ef511fe4fc0ff311fc0fe4ff077fdbfdbef055fdbfc9e
  | 2, 3 => 0xfd99fe4fc0ff455ff6fc0efbbbfc0ff6ffb99fc0fe4ff233fc0ff6ef711fedfedff711fe4fe4ff411fedfc9e
  | 2, 4 => 0x11f0e38eb8d11f0e78e78d2020248ff80fe1ffc7fc7efe19fc4fc4ef415fc7fc1ef213fc1fc7efdddff6fc0f
  | 2, 5 => 0xf031fc0fd0e8031688eb8680314804906f011fc8fc8e31f0e78ff8d3180a60fe0931f0e38f38d31808209209
  | 2, 6 => 0x51f0ff8e78d5180fe0a60951f0f38e38d5180920820911f0eb8e38d4040ff82480f031fc8ff8ef011fc0fe0e
  | 2, 7 => 0x80914804806f071ff8ff8e71f0ff8ff8df051ff8fc8ef011fe0fc0ef051fd0fc0e8051eb8688680514904806
  | 2, 8 => 0x91f1eb8eb8f91d1eb8ea8f91b1ea8eb8f9191ea0ea0f9191ca0ca0f91f0e38e38d9180820820980f14904906
  | 2, 9 => 0xf1f0f38f38df1809209209d1f1ff8ef8fd191fe0ee0fb1f1ef8ff8fb191ee0fe0ff0f1fd0fd0ef091fc0fc0e
  | 2, 10 => 0x249a690000024924900000000000000000000000f1f1ff8ff8ff1d1ff8fe8ff1b1fe8ff8ff191fe0fe0f
  | 2, 11 => 0x2022240fd200022208eba00022000cb2000220004920000000000002000249fc9000002496c900020249e790
  | 2, 12 => 0x2222249fff02222000db602200249b6d02200240fe402200000da402220208f3c02200000924000222496db0
  | 2, 13 => 0x3322a69fff93322a69fff93322249fff922776dbfff622336c9fff622336c9fff62233249fff62222249fff0
  | 2, 14 => 0xee2f3cffff22fee27ffff1bbbb249ffffb233249fffea233249fff633b2249fffd33a2249fff97722b6dfff9
  | 2, 15 => 0x11f0e38e38d1180820820911f0e38e38d0040e7924900000a6924903232e49fffc3222a49fff82232649fff4
  | 3, 0 => 0xa200049202262e79fff02222a69fff02262659fff031f0e79ff9d11f0e79ef9d11f0e79e79d1180a69a699
  | 3, 1 => 0x22f2659fff422a2249fff031f2e78ffad11f2e38ebad11a2820cb2911f0e38e38d1180820820900f24104924
  | 3, 2 => 0x33a2a69fff933f0e78ffcd33f0e38fbcd3390e60fe4d3390c20da4d33f0e38f3cd3380820924911f2e79efbd
  | 3, 3 => 0x33f2c30db6d33f2e79fffd33e2e79fff933e2e79fff933f0e79f7dd33c0e79b6d933b2e69fffd33b2e69fffd
  | 3, 4 => 0xf011fc0fc0e801148048064000fc9249000006c9249033f7efbffff33f2e79fffd33f2e79fffd33f2e38fbed
  | 3, 5 => 0x6222fc9fff06222b49fff022226c9fff0f031fc9ff9ef011fc9fe9ef011fc9fc9ef011fc0fc0e80116c96c96
  | 3, 6 => 0xf033fc8ffaef033fc0ff2ef033fc0fd2ef011fc0fc0e9033e88ebae9033c80cb2e8033480492680114804806
  | 3, 7 => 0xf033fc9fdbec033fc96db6b233ec9fffeb233ec9fffea2336c9fff6a222249fff0a211480da46a2000009240
  | 3, 8 => 0xf211fc9fedef222b49fff8f231fc8ffcef211fc0fe4ef2009009248f233fc9fffee233fc9fff6e233fc9fff6
  | 3, 9 => 0xf011fe9fc9e51f0ff9e79d11f0ef9e79df733fedfffff233fc9fffef233fc9fffef233fc0ff6ef233d80db6e
  | 3, 10 => 0x91f3eb8ebaf91b3ca0cb2f80b34804926f273ff9fffea2736d9fff673f2ff9fffd73a2b69fff9f051ff9fc9e
  | 3, 11 => 0xb3f3ef9ffffb3b3ee9ffffb3a2a69fff9b391ca0da4fb3f0e38f3cdb3808209249a2b36c9fff6f0b3fc0fd2e
  | 3, 12 => 0x4044fd224000044eba20800044cb200000044492000000000000000f3f3ff9fffff3b3fe9fffff391fe0fe4f
  | 3, 13 => 0x4444fff24904444db600004400b6d24904400fe424004400da400004440f3c20804400924000000446db2490
  | 3, 14 => 0x5544fffa6995544fffa6995544fff24994477fff6db64455fff6c964455fff6c964455fff24964444fff2490
  | 3, 15 => 0xee4ffff3cf24feefff27f1ddddfff249fd455fff249ec455fff249655d4fff249d55c4fff24997744fffb6d9
  | 4, 0 => 0xf4492410400c449200004464fffe7904444fffa6904464fff65905454fffe49c5444fffa4984454fff6494
  | 4, 1 => 0x44f4fff659444c4fff249011f4efbe79d51f4ffae78d11f4ebae38d11c4cb2820911f0e38e38d11808208209
  | 4, 2 => 0x55f0f7de79d55a0b6de79955f0ffce78d55f0fbce38d5590fe4e60d5590da4c20d55f0f3ce38d55809248209
  | 4, 3 => 0x55f4fbee38d55f4db6c30d55f4fffe79d55e4fffe79955e4fffe79955d4fffe69d55d4fffe69d55c4fffa699
  | 4, 4 => 0x80554924806801148048066444ffffc906444fffb4904444fff6c9055f7fffefbf55f4fffe79d55f4fffe79d
  | 4, 5 => 0xf055fdbfc9ea0556dbfc96f055ffafc8ef055ff2fc0ef055fd2fc0ef011fc0fc0e9055ebae88e9055cb2c80e
  | 4, 6 => 0xe455ffffc96e455ffffc96d455fffec9ed455fffec9ec455fff6c96c444fff2490c411da44806c4009240000
  | 4, 7 => 0xf455ff6fc0ef455db6d80ef444fffb498f411fedfc9ef451ffcfc8ef411fe4fc0ef4009249008f455ffffc9e
  | 4, 8 => 0x80d54924806f475fffff9ec475fff6d9675f4fffff9d75c4fffb699f755ffffedff455ffffc9ef455ffffc9e
  | 4, 9 => 0xd5c4fffa699d591da4ca0fd5f0f3ce38dd5809248209c4d5fff6c96f0d5fd2fc0e91f5ebaeb8f91d5cb2ca0f
  | 4, 10 => 0x22666dbfff02222249fff000664924920f5f5fffff9ff5d5ffffe9ff591fe4fe0fd5f5fffef9fd5d5fffee9f
  | 4, 11 => 0x6644fffb6d06622fedfff06622b6dfff0660092492404466fffefb04466fff6db04444fff24902266efbfff0
  | 4, 12 => 0x33e6efbfff933a2a69fff922e66dbfff011f6ebaebad6666ffffff06666ffffff06666ffffff06644ffffed0
  | 4, 13 => 0x77a2b6dfff977f0f3cf3cd7780924924955f6fffefbd55e6fffefb955c4fffa69944e6fff6db033f6efbfffd
  | 4, 14 => 0x8077492492677f6ffffffd77e6ffffff977d4ffffedd77f4ffff7dd77c4fffb6d977b2fedfffd77f2f7dfffd
  | 4, 15 => 0xd477fffefbec477fff6db6c455fff6c96f277fdbfffeb277efbfffea2776dbfff6a2336c9fff6f077fd2fd2e
  | 5, 0 => 0xf633fedfffef611fe4fe4ee677ffffff6e655ffffed6e644fffb6d0e633fedfff6e622b6dfff0f477ffffdbe
  | 5, 1 => 0xd5f7fffefbfd5f7fffefbfc4f7fff6db6b3f7efbffffb3f7efbffffa2f76dbfff6f677ffffffef655ffffede
  | 5, 2 => 0xf7f7ffffffff7d5ffffedff7b3fedfffff7f7ffffffff7d5ffffedff7c4fffb6d9f7b3fedfffff7a2b6dfff9
  | 5, 3 => 0x88ff492492688dd492480688cc492000088bb480492688aa00049208899480480688f8410410488880000000
  | 5, 4 => 0xddffdb6492f99ffcb2492f99ffcb2492fbbff492db6f99ff492cb2f99ff492cb2f88ff6db6db688ff4924926
  | 5, 5 => 0x88ffcb2492688ff69aeba688ff492cb2688ff69a69a698ffe92e92e98ffc92c92eeeff5d75d768fff4bf4bf7
  | 5, 6 => 0x99fae38ebad99aaa28eba999f9eb8eb8f9999ea0ea0f9999ca0ca0f99f8e38e38d9988820820988ffeba69a6
  | 5, 7 => 0x99ffebaebaf99ffebaebaf99ffeb2eb2f99ffcb2cb2f99ddebaea8f99fcebae38d99ccebaa28999bbea8ebaf
  | 5, 8 => 0xc8fffd26d26c8ffd924926a8ff6d2fd26a8ff492d92688ff6d26d2699ffefbefbf99ffebaebaf99ffebaebaf
  | 5, 9 => 0xb9ffefaffafb9ffcb2db2ff8fffd2fd2ef8ffd92d92ef8ddfd2fc0ef8bbfc0fd2ef899fc0fc0ef8889009008
  | 5, 10 => 0x88ff6dbefb688ff6db6db688ff4924926f9ffffaffaff9ffff2ff2ff999fe0fe0fd9ffffaefafd9ffdb2cb2f
  | 5, 11 => 0xaaff6dbfff6aaff492db66aaff6dbfff6aaee6dbfff0aabb6c9fff6aaaa249fff0aa996c0fe46aa880009240
  | 5, 12 => 0xbb99ee0fe4fbbf8e38f3cdbb88820924999ffefbefbf99ffefbefbf99ffcb2cb2f88ffefb6db6aaff6dbfff6
  | 5, 13 => 0xbbffefbffffbbffebafbefbbffcb2db6fbbfbef9ffffbbbbee9ffffbbbbee9ffffbbfae79fffdbbaaa69fff9
  | 5, 14 => 0xccccfff2490cc99fe46c06cc889240000fbbbfe9fffffafffdbfffefabbfc9fffefa99fc0fe4ebbffefbffff
  | 5, 15 => 0xddf8f3ce38ddd889248209ccfffff6db6ccfffff6db6ccffdb64926ccfffff6db6cceefff6db0ccddfff6c96
  | 6, 0 => 0xddfffbeebafddffdb6cb2fddfdfffef9fddddfffee9fddddfffee9fddfcfffe79dddccfffa699dd99fe4ee0f
  | 6, 1 => 0xeeccfffb6d0eeaab6dfff0fdddffffe9ffcffffffdbefcddffffc9efc99fe4fc0eddfffffefbfddfffffefbf
  | 6, 2 => 0xff889249249fffffffffffffffdb6db6fffccfffb6d9ffaab6dfff9ff889249249eeffffffff6eeffdb6db66
  | 6, 3 => 0xffee93f93f9ffdddb6924fff99da4924fff99da4924fffbb924db6fff99924da4fff99924da4fff88b6db6d9
  | 6, 4 => 0xffc8f3cb2c9ffc8d349249ffa8b2cf3c9ffa8924d349ff88b2cb2c9ff98f24f24dff98d24d24dff8f9e79e7b
  | 6, 5 => 0xff99da4da4fff88fe4b649ff88da49249ff88b64fe49ff88924da49ff88b64b649fff8f3cf3cdfff8d34d34d
  | 6, 6 => 0xffb9fecffcfffb9da4db4fff99fedfedfff99fe4fe4fff99fe4fe4fff99fe4fe4fff99fe4fe4fff99fa4fa4f
  | 6, 7 => 0xffaa924db69ff88b6dfed9ff88b6db6d9ff889249249fff9ffcffcffff9fbcfbcfffd9ffcfecfffd9db4da4f
  | 6, 8 => 0xffbbda4db6fff99fedfedfff99fedfedfff99da4da4fff88fedb6d9fffaf7dfffdffaab6dfff9ffaab6dfff9
  | 6, 9 => 0xffdddb6da4ffffcffff7ddffccfffb6d9ffccfffb6d9ffccdb69249ffbbfedffffffbbfedffffffbbfe4ff6f
  | 6, 10 => 0xffffdb6db6ffffffffffffffffdb6db6fffeeffffff9ffeedb6db69ffddffffedfffddffffedfffddff6fe4f
  | 6, 11 => 0xffffffffffffffffffffffffffff6ff6ffffffbefbef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 860 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 860 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 860 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 860 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 32 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 32 → Z 2 i = true := span_ok z2_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_c1 : span (Z 2) 2 32 = true := by decide +kernel
private theorem z2_b1 : ∀ i, 32 ≤ i → i < 34 → Z 2 i = true := span_ok z2_c1
private theorem z2_m0_0 : ∀ i, 0 ≤ i → i < 34 → Z 2 i = true := range_split z2_b0 z2_b1
private theorem z2 : ∀ i, 0 ≤ i → i < 34 → Z 2 i = true := z2_m0_0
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
private theorem z3_c2 : span (Z 3) 32 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok z3_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c3 : span (Z 3) 32 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok z3_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c4 : span (Z 3) 32 128 = true := by decide +kernel
private theorem z3_b4 : ∀ i, 128 ≤ i → i < 160 → Z 3 i = true := span_ok z3_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c5 : span (Z 3) 32 160 = true := by decide +kernel
private theorem z3_b5 : ∀ i, 160 ≤ i → i < 192 → Z 3 i = true := span_ok z3_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c6 : span (Z 3) 32 192 = true := by decide +kernel
private theorem z3_b6 : ∀ i, 192 ≤ i → i < 224 → Z 3 i = true := span_ok z3_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c7 : span (Z 3) 32 224 = true := by decide +kernel
private theorem z3_b7 : ∀ i, 224 ≤ i → i < 256 → Z 3 i = true := span_ok z3_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c8 : span (Z 3) 32 256 = true := by decide +kernel
private theorem z3_b8 : ∀ i, 256 ≤ i → i < 288 → Z 3 i = true := span_ok z3_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c9 : span (Z 3) 30 288 = true := by decide +kernel
private theorem z3_b9 : ∀ i, 288 ≤ i → i < 318 → Z 3 i = true := span_ok z3_c9
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 3 i = true := range_split z3_b4 z3_b5
private theorem z3_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 3 i = true := range_split z3_b6 z3_b7
private theorem z3_m0_4 : ∀ i, 256 ≤ i → i < 318 → Z 3 i = true := range_split z3_b8 z3_b9
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 3 i = true := range_split z3_m0_2 z3_m0_3
private theorem z3_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 3 i = true := range_split z3_m1_0 z3_m1_1
private theorem z3_m3_0 : ∀ i, 0 ≤ i → i < 318 → Z 3 i = true := range_split z3_m2_0 z3_m0_4
private theorem z3 : ∀ i, 0 ≤ i → i < 318 → Z 3 i = true := z3_m3_0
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
private theorem z4_c21 : span (Z 4) 32 672 = true := by decide +kernel
private theorem z4_b21 : ∀ i, 672 ≤ i → i < 704 → Z 4 i = true := span_ok z4_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c22 : span (Z 4) 32 704 = true := by decide +kernel
private theorem z4_b22 : ∀ i, 704 ≤ i → i < 736 → Z 4 i = true := span_ok z4_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c23 : span (Z 4) 32 736 = true := by decide +kernel
private theorem z4_b23 : ∀ i, 736 ≤ i → i < 768 → Z 4 i = true := span_ok z4_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c24 : span (Z 4) 32 768 = true := by decide +kernel
private theorem z4_b24 : ∀ i, 768 ≤ i → i < 800 → Z 4 i = true := span_ok z4_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c25 : span (Z 4) 32 800 = true := by decide +kernel
private theorem z4_b25 : ∀ i, 800 ≤ i → i < 832 → Z 4 i = true := span_ok z4_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c26 : span (Z 4) 32 832 = true := by decide +kernel
private theorem z4_b26 : ∀ i, 832 ≤ i → i < 864 → Z 4 i = true := span_ok z4_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c27 : span (Z 4) 32 864 = true := by decide +kernel
private theorem z4_b27 : ∀ i, 864 ≤ i → i < 896 → Z 4 i = true := span_ok z4_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c28 : span (Z 4) 32 896 = true := by decide +kernel
private theorem z4_b28 : ∀ i, 896 ≤ i → i < 928 → Z 4 i = true := span_ok z4_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c29 : span (Z 4) 32 928 = true := by decide +kernel
private theorem z4_b29 : ∀ i, 928 ≤ i → i < 960 → Z 4 i = true := span_ok z4_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c30 : span (Z 4) 32 960 = true := by decide +kernel
private theorem z4_b30 : ∀ i, 960 ≤ i → i < 992 → Z 4 i = true := span_ok z4_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c31 : span (Z 4) 32 992 = true := by decide +kernel
private theorem z4_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 4 i = true := span_ok z4_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c32 : span (Z 4) 32 1024 = true := by decide +kernel
private theorem z4_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 4 i = true := span_ok z4_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c33 : span (Z 4) 32 1056 = true := by decide +kernel
private theorem z4_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 4 i = true := span_ok z4_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c34 : span (Z 4) 32 1088 = true := by decide +kernel
private theorem z4_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 4 i = true := span_ok z4_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c35 : span (Z 4) 32 1120 = true := by decide +kernel
private theorem z4_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 4 i = true := span_ok z4_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c36 : span (Z 4) 32 1152 = true := by decide +kernel
private theorem z4_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 4 i = true := span_ok z4_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c37 : span (Z 4) 32 1184 = true := by decide +kernel
private theorem z4_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 4 i = true := span_ok z4_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c38 : span (Z 4) 32 1216 = true := by decide +kernel
private theorem z4_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 4 i = true := span_ok z4_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c39 : span (Z 4) 25 1248 = true := by decide +kernel
private theorem z4_b39 : ∀ i, 1248 ≤ i → i < 1273 → Z 4 i = true := span_ok z4_c39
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
private theorem z4_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 4 i = true := range_split z4_b20 z4_b21
private theorem z4_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 4 i = true := range_split z4_b22 z4_b23
private theorem z4_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 4 i = true := range_split z4_b24 z4_b25
private theorem z4_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 4 i = true := range_split z4_b26 z4_b27
private theorem z4_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 4 i = true := range_split z4_b28 z4_b29
private theorem z4_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 4 i = true := range_split z4_b30 z4_b31
private theorem z4_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 4 i = true := range_split z4_b32 z4_b33
private theorem z4_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 4 i = true := range_split z4_b34 z4_b35
private theorem z4_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 4 i = true := range_split z4_b36 z4_b37
private theorem z4_m0_19 : ∀ i, 1216 ≤ i → i < 1273 → Z 4 i = true := range_split z4_b38 z4_b39
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 4 i = true := range_split z4_m0_10 z4_m0_11
private theorem z4_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 4 i = true := range_split z4_m0_12 z4_m0_13
private theorem z4_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m0_14 z4_m0_15
private theorem z4_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 4 i = true := range_split z4_m0_16 z4_m0_17
private theorem z4_m1_9 : ∀ i, 1152 ≤ i → i < 1273 → Z 4 i = true := range_split z4_m0_18 z4_m0_19
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 4 i = true := range_split z4_m1_4 z4_m1_5
private theorem z4_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m1_6 z4_m1_7
private theorem z4_m2_4 : ∀ i, 1024 ≤ i → i < 1273 → Z 4 i = true := range_split z4_m1_8 z4_m1_9
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m2_2 z4_m2_3
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m3_0 z4_m3_1
private theorem z4_m5_0 : ∀ i, 0 ≤ i → i < 1273 → Z 4 i = true := range_split z4_m4_0 z4_m2_4
private theorem z4 : ∀ i, 0 ≤ i → i < 1273 → Z 4 i = true := z4_m5_0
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
private theorem z5_c43 : span (Z 5) 32 1376 = true := by decide +kernel
private theorem z5_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 5 i = true := span_ok z5_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c44 : span (Z 5) 32 1408 = true := by decide +kernel
private theorem z5_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 5 i = true := span_ok z5_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c45 : span (Z 5) 32 1440 = true := by decide +kernel
private theorem z5_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 5 i = true := span_ok z5_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c46 : span (Z 5) 32 1472 = true := by decide +kernel
private theorem z5_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 5 i = true := span_ok z5_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c47 : span (Z 5) 32 1504 = true := by decide +kernel
private theorem z5_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 5 i = true := span_ok z5_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c48 : span (Z 5) 32 1536 = true := by decide +kernel
private theorem z5_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 5 i = true := span_ok z5_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c49 : span (Z 5) 32 1568 = true := by decide +kernel
private theorem z5_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 5 i = true := span_ok z5_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c50 : span (Z 5) 32 1600 = true := by decide +kernel
private theorem z5_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 5 i = true := span_ok z5_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c51 : span (Z 5) 32 1632 = true := by decide +kernel
private theorem z5_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 5 i = true := span_ok z5_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c52 : span (Z 5) 32 1664 = true := by decide +kernel
private theorem z5_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 5 i = true := span_ok z5_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c53 : span (Z 5) 32 1696 = true := by decide +kernel
private theorem z5_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 5 i = true := span_ok z5_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c54 : span (Z 5) 32 1728 = true := by decide +kernel
private theorem z5_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 5 i = true := span_ok z5_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c55 : span (Z 5) 32 1760 = true := by decide +kernel
private theorem z5_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 5 i = true := span_ok z5_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c56 : span (Z 5) 32 1792 = true := by decide +kernel
private theorem z5_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 5 i = true := span_ok z5_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c57 : span (Z 5) 32 1824 = true := by decide +kernel
private theorem z5_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 5 i = true := span_ok z5_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c58 : span (Z 5) 32 1856 = true := by decide +kernel
private theorem z5_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 5 i = true := span_ok z5_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c59 : span (Z 5) 32 1888 = true := by decide +kernel
private theorem z5_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 5 i = true := span_ok z5_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c60 : span (Z 5) 27 1920 = true := by decide +kernel
private theorem z5_b60 : ∀ i, 1920 ≤ i → i < 1947 → Z 5 i = true := span_ok z5_c60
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
private theorem z5_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 5 i = true := range_split z5_b42 z5_b43
private theorem z5_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 5 i = true := range_split z5_b44 z5_b45
private theorem z5_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 5 i = true := range_split z5_b46 z5_b47
private theorem z5_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 5 i = true := range_split z5_b48 z5_b49
private theorem z5_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 5 i = true := range_split z5_b50 z5_b51
private theorem z5_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 5 i = true := range_split z5_b52 z5_b53
private theorem z5_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 5 i = true := range_split z5_b54 z5_b55
private theorem z5_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 5 i = true := range_split z5_b56 z5_b57
private theorem z5_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 5 i = true := range_split z5_b58 z5_b59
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
private theorem z5_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 5 i = true := range_split z5_m0_20 z5_m0_21
private theorem z5_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m0_22 z5_m0_23
private theorem z5_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 5 i = true := range_split z5_m0_24 z5_m0_25
private theorem z5_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 5 i = true := range_split z5_m0_26 z5_m0_27
private theorem z5_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 5 i = true := range_split z5_m0_28 z5_m0_29
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 5 i = true := range_split z5_m1_12 z5_m1_13
private theorem z5_m2_7 : ∀ i, 1792 ≤ i → i < 1947 → Z 5 i = true := range_split z5_m1_14 z5_b60
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m3_3 : ∀ i, 1536 ≤ i → i < 1947 → Z 5 i = true := range_split z5_m2_6 z5_m2_7
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 1947 → Z 5 i = true := range_split z5_m3_2 z5_m3_3
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1947 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5 : ∀ i, 0 ≤ i → i < 1947 → Z 5 i = true := z5_m5_0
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
private theorem z6_c29 : span (Z 6) 13 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 941 → Z 6 i = true := span_ok z6_c29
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
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 941 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 941 → Z 6 i = true := range_split z6_m1_6 z6_m0_14
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 941 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 941 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 941 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 19 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 51 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 51 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 51 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744052234514432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744052234514432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744052234514432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108487__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744052234514432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744052234514432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108487__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108487__k10

theorem PEqualNP.Outside.V_meta_108487__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524793948556730349662200922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108487__k10.Seven.upper, PEqualNP.Outside.V_meta_108487__k10.Seven.lower⟩
