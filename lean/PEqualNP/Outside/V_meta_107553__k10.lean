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

namespace PEqualNP.Outside.V_meta_107553__k10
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
def goal_63 : Nat := 0xfffef000f0000000fffef000f0000000fffef000f0000000fffef000f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (33, 49), (34, 50), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 48]
def r2sG : List Nat := [28, 44, 29, 45, 30, 46, 31, 47, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 49, 50, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 59, 49, 50, 52, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 45
  | 3 => 336
  | 4 => 1452
  | 5 => 2717
  | 6 => 1094
  | 7 => 54
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf8034dfdf3304867f1afb60af14f8ce0f11fa27febf5fe29e0d27a11de2c1714d077612ac9b66283bc40bc74b9be9890b97eec1cb4f9036daa06e17aa90e8210a0faf9b6a018ec2f8f45a8197f9cd1b079643b1e78d0ec7276eae5e472ff1a3272cfbc506ca8169f6b26fbc66a055439619e96135dfcbed45295323251b9e27e405ef1e936ce5253355a0938320323ec308c25312d4429c126c1d1841e94d19718e109a5082042ab07139a4c018299590133729e
  | 3, 0 => 0x3f00afe23e2968da3d6a296e3c5fc5153b95b5213af6010a3ac801573a02ce8c39f0caef39ed91a039a7200f38a360723685214d364a6c8d35e2238135c0dbf135a8fdd43598a5203567aba831eee10f2fd8b8712ef252d52df924ce2aeba3c82abcad032825f7b5256338742544b5f02365c3ee218d09522148b53d2078f16f20346dfd1fe33e8f1f5efef51f20b5861c1b86481af1c7161833540f17cd87b717c332e6171aebdd1576f26d152625fa14fc650f135c78a1129da15a11c8319811b00e100f98a2d10e369f470d5bf6de0babebd30b435dab0a503bff0a4d8cd7099224f4097e247d078bbc7f051796ea041c065b0390a9ee0305d3d00139808b
  | 3, 1 => 0x674c91d66742af8a66edda08660ef02064c5a5bd6468ab48630ce466625f04ac623174ff607934d86074ea21605fcfe95fc9a7ac5f6e25e05e1645175deb78ef5cab12835971cb955931725a590153b1589277105890e368580e978a57c19aab56b3ea955684d978566636bc562d130e554b407254537c82545010495416a50352896fca527e5e255240e02e523d62774f8f69bc4f4043014e4417894de95a0b4d2b7bb54c3484fe4bdbcfe44aa370904a61eb5c4a5412b2485a735a47d6ed3847d0b1b94709c74f46dd714d44f55c0343f8639b43108dd94238614b41eb7c594142eaa6413d18ca410c3c3a40a077823ff0014f3f892e6c3f5c5d433f2c72e2
  | 3, 2 => 0x9bb7f0f49ba0c9ec9b1ba29c9950291996d6d457945fb655936fc99c933edc1492b98cd5929001ec90dd3d76903659668e7dfa598dc13bd08d8b1c398cd621638c3def198c1ed7728bfac8078bf339cf8b0445e58a6fa3af88d142f588652de18766950484e8961384db22b684d87eb784a224828462410d83e22cae839e64e583834aec800ff44f7ef834f67e235f267cd875057cd3a2937ca608747b50fa247b1c81d87affb42f7ad5369a7a58bc047a44a8cd799becda78aa8ada763d2a6d754bc342751583d1738713c7716ee9bc7091fb4770599add6f39f2576e6e80ca6e4504006e01da726c230a12691b157e6910faab68cf2faa67df8723679eeb72
  | 3, 3 => 0xc23b7334c1d72103c1bdbb84c19701f4c10bea95c0bbc2fac0108844bf48eefdbebf517dbe9434b1be8efe41be14314ebe0b84f6bdc9659dbd99b975bc5e89e4bb0174f8b9ef80b4b933cc29b92101e8b812249cb6f950f5b66ade61b5be36b6b581476cb5488f64b2d4eed2b2ab141bb151b804b11af985b109f493b0c93e3fafe4822eaf0c8872af08a708af03c87ead5a091fad2c7972ac94e77bac098f37ab4e87b6aa25221ba9073fb6a8d43f97a7bfca7ea54777e7a48d1079a43c8ec5a4157aefa3c1ad93a3b107f6a1613b2fa0faf9b6a0a20295a0767bfc9fc6b2e19fba4bc59e796f329e6de1109e4961039df14f659d3b1d5d9cc56a959bfc4007
  | 3, 4 => 0xf2f92dbcf1089936f0e41d24ef107f62ef07ca19ee938e59edb30c8ced19b575ed057f61eced1f93ec0b465febf5fe29eba7029ceb8a1cdaeaf0d1fee8b5d94ae89b1064e8596a64e80eb6fae7b64be1e660a8b0e42329eee25fbe2ee24579b2dcf2dadddaf49990daa34cf0da6888ddd9ccf5add8e1261ad8bc4043d7b39e13d797920bd77dfb7ed7492008d6fa1144d6f5cc7ad6180143d5e69a6fd50663a3d4e668d9d463afead2ef1f02d2a5b0f6d21ae93dd1167b82d0a6173ecfa37c99cea8bcb0ce774691ce6f12ebcda9a213cd4eb8b9cb852d8ecb6910f0cb3da6c5caf484e1cacf1852cacb26f8ca71fd01c7710b81c6b93670c4f7b647c4ab4abc
  | 3, 5 => 0xff9ab5c0fde28f92fdc90487fd29d629fcf9da65fb4e483afb25dba0fa8c5c49fa6fe930f9fa5790f9073f76f6ea6fdcf6367364f520268ef3af19d1f31d9490
  | 4, 0 => 0xa175462098b587309718905096d3389093c1772091ceacc0902d9c70877b5df08236d60080183ed07fb50f707fae28b07ed0ae507b03214079cf48007891e07077b9a0f07785dea0748dac3072dd24b0723d262071b0b4906b7580e0692779706736021066d45ee0614de5005c95ac60590981c058efa43058c185605613f3d053d2c09052b468404e1af3104bcc70504ab29a60407098603ef8ecb03c8ee4f0394f2be03555fc70349d0b0030e261a02f111da02ccf52a02be8238027da32102557ad00254576e022b583c01ed1c2201b3f2b001a1f4ad018e2d09018ad8a50181a989017b2a4d0122fbbe00eb8a7000a10bec007c54ae00601ef90052fe24
  | 4, 1 => 0x175ef4cc171270f5170a0ac61700851116d4a96716915c181576f26d15726ef0156655c1155103bc1542ef8714a7104f14a2360b14661c5014115d5413e5d8d513a3aac513a1438613315fc4131e425f12e99af012dcff0612c7a7151295ff1d1243627c11eca84311d88eef1165313d114a27ff111598ea1105c03a10db2c9810d7a05910d123a510cce5211098068b107f67c31036926c1027a05f100ac18f0fe0ab4d0fb371de0f086b320ebe0c530ea49ce70e9a018f0e669d3b0e00de190d67a7cb0d55bf600c9bcea40bf6c5410bf2ced20beeae7f0b9ecea10b7bd8bd0b765e420afa17e40ae8effc0ae19f6e0acdb91d0a9119770a67153f0a285146
  | 4, 2 => 0x24ab8dd1249fc656248c9a202484499924743c8d242d3dee2399901d238c78ab235284fc226510382249b8ef22300c6522227fd521e1ac7721d694a521b08e00217a626a215b2dfa215aa34421394d8b2137e34e212f2492211ea5f620fb9f59209fde3f209bbbb72079b3851fe7a92a1fcacef91fc611111fa8801d1f81c0cc1f5706bc1f487fb41f30dd981f1abc971ee99d161ea1ac0b1e8eaabe1d3308ff1caa710f1c9e88d41c6103031c4d9b3f1c03cbf81b3ffbcd1b363be81b230d8b1a8a69231a89088f1a809cda1a2cd06b19fec55519dab0891994a13e1975e153190540c718e6568a18b3db3418a9f9a31811da2917eb9cc217cab98417741f9a
  | 4, 3 => 0x3090e469306c8e9130680685305fe348305a6f452fbfd0fb2f7414a32ef8c5682ecf63bc2eccfd132ec4d1b62e1d2e1a2de0b7282da3bb5d2d405aea2d2de4652d27f2822cdc4f402c81c51f2c7687cf2c4dbb712c3644192c2c16fa2be64dc52b4f4fd42b24bc362abbf0ae2a9195202a81371f2a58f1502a31fc6c29d68fcd298ddd17295d498c2947f67d2920198b291d4eae28fbdfc128edbf1d28e80a1e28ca18812885c46c280cdc3e27ffc1d527d9c61027b46f6126d6f92126c910a626b8429426b52b6f26a35389268c7a192670a537262471b62619956426053dc12602412e25d1279025c103ce25803e27255e27c425332d30252a3d0f24aca924
  | 4, 4 => 0x3a0349543a02ce8c399e08ee3952ce093948d80439380fac38b0b1f2388ffde33849afa83824e4ea38112dff38001d3737db673a37bf619737bc82533733676b36d9a0a336c4220036c2a9ad36b06951366b1f663668baec3634e8db36266be53606780135d607e035c6986c35b01a33359a496b356025e93559bc32354f9e22351b6da4350aa24334e88b9f34a47c05348a7f45346d79133441b458343cc56b33e0375533df84e433cf035133c934e733b2857533b219233398e6dd335946ce3310a6613259e55332483e5c322ffa513213c84231fd5f3831d7d84f31b5671631912cd231825b973149465431296d51310f3ee430e7c2ea30ad16c130ab91a4
  | 4, 5 => 0x4454806e444e73ad4447ae56440371f143f8f8e643b2d6eb439b30ad431923ef42afaa07429a313f427362f341fe1ed2418de9ad41732fff41482e0b412dda1e412a64f340c5968840a59fd64096a9aa40916cfd40834d35402037ae3ff599c13fec97693f480ff93f408c833f31fcc83f1ebd373f1569993ee73ade3ec978c53ec40e713ec3baae3e9f8e2f3e6dec593e60136d3e0a6c783ddb70c73dd729ca3dd3d3163dd1524a3db850883d6a95473d6a6bde3d3a75193d1d4fc53cd5b44f3cb47fc93ca39fe03c753dcd3c5d2e4f3c1768da3bf357d13b9914ff3b8062a63b596eb23b5110143b4fe0193ab610ce3aa1d5bc3a5625d73a3152d53a3116bb
  | 4, 6 => 0x4f0dc0e84ef7752f4e94357c4e91de244e8be00a4e8b08704e8995fe4e8535de4e6939164da82a114d9d55ed4d8a7d8b4d764bdb4d716fb84d6ff7af4d6450f54d5f60bf4d433f184d056a4a4cb458034ca2ec014c5f3e064c5789c04bf9d5084bcb00e94b573a744b3a25aa4b36a68c4b1e9b184ae552ec4ac3eebd4ab833894a7cf3bb4a7772544a08f62f49cca106495b189d4932ac0348c6608d48b973d24897f139487cb99348659e4f480727f3479de19f471f135e4701a45946e23d3d4637a4e14613b66b45ce4ade45bec6b64566780945666439452bf24d451b8e47451b7f6d450f90164501d1474500298e44f7403f44c63120447866f1446534c6
  | 4, 7 => 0x59072b2458c6d989589cb62f5891f5745887ca56585d0c625855a3f9583a40b9582a20a05813c17057d4e30956e835c556b9d8165674fa39566c2e30565a0914564e8453561eef8255f7537155de5c5455c3c14b55c17d2055c021d355bc7d6055a1f1ff559c4f18558f93bd554e8e31553e5339551d0eae54f1f1e254caee7a54bf2e7d549cd38c547ab40f542fd8c553eda0a653dacd7f532ea1a353195fef5301252e52d6f55252a9fe8f528dc3d65263787052464490523dcf825228d6be51e07fbf51d0f53351d0c8fe51b794a651a2dcbf515f322950dc763350c21ac150c09e04509b517f507134e1502ac17f500381d94f70d2554f6376e64f4650ee
  | 4, 8 => 0x648f315a641af26163cb759763a10af963949ead6352c27f634ce55b6312d7376309357262dc10c462b61ab8626079b6623a433e61ee1a1c61bd6ae461ba4b106142b7a66114a09a610a388660e58a9560c5fe90609dfcad606e8189604d85b460087cdd5fcdf2975f72cc6e5f3616305f32447a5f1450475f122ddf5edd80265ed8e78e5ead8a1f5e60aff15e4831d25e1ac8815daf3a855d8ce0b05d8bea495d84d9215d73e8be5d5a3bcd5d59feab5d528cc15d2605315ca6637f5c8bfe395c56714b5bcab9da5b9f22a35b68c7415b5729ed5b1e6fc55b08f6fd5aec30905acae31e5ac0e12f5a2d3abe5a08481d59f4fe3e59ed0d5f59ea02a6591c44fc
  | 4, 9 => 0x700ea6636fbd8d4f6f978dad6f3c96c66f0007fd6eb5be896e413e606e2b49386e1ce8a16e115b446df54f3c6dd499556da9654d6d1804636ce518a06ccefcb76cb2758f6ca8f4ea6c3cec8c6bfa83f06bebd2d86bcb9b8a6b89848a6b7a05126b3911dd6b22f5e16b00c5716afc89946aee5a426aeb727d6abee1ba6aabfdc76a8aa13a69ff1401698d2ca86962440b694cdc3369436d276933b4eb6924fe8968c4fe6068bb288f68209bc067e1e20867be0e7e679cdf18678c64a7670a018a66b9af1f66a68d27667eca2165e24b2665de26f565d6d85565c88ecb65be805665b3f0956596f5db651512ec650679e164e7833f64d34aaa64ce836264b1208f
  | 4, 10 => 0x7b4b8dc37b1469487abbe16c7a90651d7a7976237a6b635d7a532f9d7a236d037a0dcbbf7981e4e379689a5b793fd4c07930749179018fa878ce410c78ba1c0d78b5fcb87843115377cb921177b44b4377aba6b0777acd2777663c72772f18947712e65576d35b43767d211376660cb2762338df75b5794275ab8ff9759b69b87583b1aa7569e7ca756192c87507de4d74e943c17499df7f7477ff10745a8aee74580e6e74543cab7452da17742922e8740f1f11740661d773bd3297737008d77356a6c2732b8bdd72bdb3867298dc23725d8a267225cbc47217729a71f8975971e95b48719c4691711c3cff7113d224709e1e5c7066633e70628468702a21d7
  | 4, 11 => 0x88b99a9d888cea4e8857305787fa620387ce2a51878268cb8774e741876f696f870ededd86b030d5864c635e860699af85cb05bc8573017385621d6584aba1c3847e04f584511871844e339884368165841584348402af4883fc862e83e317a383ac1cfc82f5a26e82d8f3d682d463bc825ed1ac8258c9e9823789c181bd051b816384ac815938ec81219f46810590bd80acc12a80230e9b7ffbe5a27fd9215c7fa620c37f7450357f6976e07f64016a7f61d2587f12e3d97ef8cd957ea9c14b7e6c742b7e3297927e0e125c7e0ad04d7dd24f1e7db3c38c7d73d5f97cc8baa17cbb82717c86a8027c5685af7c398ab07c05f5317bd819557bd020b97b8bbd74
  | 4, 12 => 0x91b10e5f919a462a918efd2c9144824a9113cf409112849b90eefb4690774a10904254c69011e25e900ef3a3900e52248ff8d95c8ff84cbc8fe1de7c8fdfcc5c8f53e67c8f4fbb098f33f5cf8f2182f68ebd293f8ebc0df18eb0d6478ea2524a8e9344ac8e7ed9d98e17043e8dd9f6038db7ce3f8d6205c68d372c808d278fcb8d1aa4e28d0d80458ce75f1c8cd144058c7cb4008c69b41f8c5f44ed8c5b402a8c4b3e8e8c221d538bc907fb8bc685098ba6bb408ba3fdbe8b9707fd8b76f9d18aa87c0a8aa81fae8a88da658a8638588a3ce52e8a3645c789f85e3089e9281589a28584898e72bb897adad28945cce28902009988f2ebe388d4d1ba88d142f5
  | 4, 13 => 0x9cbc0bb59c91a8319c72c7989c639d0d9c5eb7749c36707b9bf62a6e9bea2cac9bb7019f9bad1ecd9ba187c69b80f1769b384c189ade3e999aca66339a9ad07f9a7a711a9a41556199e8a04799d63613999a43a59981c693993fb1389936099c98e3bbd598d540949892127597e4261d97c6cb669782ebfd977b42cf9749b81f96bd9d0f968104a696628e76964c4b97963fd0c795ee3fcd95364be3951637ec9513f55894cf43329484d8e0945fb65594511f7c9449b6c094404cc3943b08759426b0c893fb258a93f4f24293ed483593bcbd3b93a34dd5938ee1229362ef2c933a409293022c6692c1f55b92a4fd3392833fbf92120d6091c4434c91b4cffd
  | 4, 14 => 0xa78db0dfa7807cbda77e9bf8a768e7b2a726bdfea6fe801da6e5a618a6e34191a6cb892fa69984a6a66bfd13a60d1541a5df8b0ba5bdc5bba579d077a56e2a74a56d3277a56516cca520f424a4c0baf8a4920949a48b1663a473071fa448611ca40d3603a3b107f6a3900f71a38e94f9a35810d5a3355288a31810a6a2c2497ca2bfbfffa2817df2a243aad8a1ee0909a1da0d67a1b79980a14b09dfa11be134a1174992a0b84897a08b2e88a06229d0a05a2b28a04db091a03ef7a4a0267075a02202049fe01c2b9f6c101d9f6930ad9f4d08d89f3bae959f12563f9eee5d939e8fefff9dee38ee9ddb5ad69d845c469d61bcf59d0b528b9d06ae819d008cee
  | 4, 15 => 0xb1b0b315b17c0a25b179a957b147e84eb0e74ff9b06c6923b06bd50fb0444ee5b03838eab02905adaffa632caf3332adaf23f349af07eb97aefcd9adaeeffe27aeea1d77aec830fdaec43fd4aeae6a9daea01b2eae911140ae86053bae484e38ae3c78c8ae33a14eae2318c6adf66799add6780fadc108d0ada397c7ad1fc872ad122c1cad109d2bacdb305baca260adac87c1f6ac6e4249ac5f4bbbac587178ac4832e2ac40e52aaba578eeab45d6c8aaff18c3aad3709daa115796a9bd755aa9afd19ca997bda6a979f3a2a94bc335a94adaa1a933c056a92e2e09a8d590c1a8b5b51da86959bba8286178a82345baa807e213a7d19724a7b82237a7b38b2b
  | 4, 16 => 0xbc51d463bc040f0cbbd71028bbbd6623bb7c4e24bb7209dcbb440694bb42b42ebb0174f8bac71793bac3ddaebaa918e2ba36e3a3ba2fda75b9a0f814b98fdea4b976bb65b94056acb91c6eebb9155f5ab891f115b877b1a6b85abd78b8513f68b79a7e5ab7980d46b72b6ba3b721c3dfb713ac0bb708f264b6dc000db6b582a3b6adf13bb683a5c8b64c347ab640fbc0b5b3f539b5ae9e65b5a89f8cb552fe78b53986d0b530e343b4efac8cb4e83a35b4daf91db4876461b46aa918b4467071b4228b56b3d30ae1b3a222c5b3929a9ab37ca899b30c1f4fb2e44be3b2d867ebb2cc4cb8b2c054b4b2ab141bb298a190b28c165fb2563d33b22a55bdb1b316da
  | 4, 17 => 0xcab2c247caaceaadcaa4edf7ca15cf62c9f22723c97a3bd8c9788263c929523bc81ce121c7f7ffe3c7e98014c75108e9c6b75b3dc69c14a7c67642f4c65ab217c5a0c16fc569d21ec5386d37c4cf9b68c4a79da0c48c07ffc4876f10c4379ff6c41aee8cc33380d2c2ac4b16c2785827c2631bcec2290b5fc222749dc2170c26c1eb1c05c17f70fcc17abfcdc11bd38dc11a9fc4c0e2c6f3c05a98c8c057c89bc0222e86c0149fb1bfe90fdabfc6880ebf542590bf53f135bf222a53beed1e80beec2a27beca6e83bec7d3debe9ecbaabe7a3714be6f36bdbe56a7a0be4ba3d2be0b767abdf53876bddb5f4ebda7ed90bd40b63ebcbe569bbcaaaa18bca5195f
  | 4, 18 => 0xd62cc4b1d6284d1dd622f26bd5cc311ed5ac221ad5412f17d51eada2d4d59bbdd4362b4dd3606619d350f8f9d30a948bd2f56676d2f12007d2c38fa9d28c9502d27ab5f4d26f1170d2162445d20f375cd20766e8d1f3d832d1b1bafbd1ab3548d1740b4fd0cf699bd09b1e5cd0803229d06af01cd0395319d00d9f8dcfdd1883cfdc3966cf973f8acf7e9576cf5e30f3cf35a9f2cefd1f04cec589ffcebc2379ce8fd49ece5a3c13ce0aa3adce0059f3cdc2f72ecda09f43cd746ba8cd5d85f0ccc84e16cc9b4939cc7671d3cc63aa6bcc5f6b44cc3375d0cc1e9922cb67cd4dcb5e28e4cb4ff939cb309bdacb18c04acb139bd1cafef18ecac6ffcbcab4e614
  | 4, 19 => 0xe2211b0de21fa2f6e10270a2e0d8524ce0d058eae0bb5153e0b97773e0a4f674e0695a4ce02fbaffdfdbc9d8df17aafbdeeed979dec9fa36dea591e5de871f75ddf09c44ddd47ec5ddb62215ddb61d20dd23a99edd022f57dc79b209dc559c55dc37d507dc1db603dc12d51cdbeab3d7dbd61434dbce0c33db259a5bdac6d104dab9d744da97e76fda9314b5da7f9eceda5620ccda4c90b0da4abf7cda3218ebda04cf09d9e5769ed9d34bc5d9682384d8fc97acd8ee66eed8ee3836d8eb82aad8e1bc35d8df7234d8b30da7d7dbc63cd7a09b3dd77dfb7ed75bc975d739a409d7118e3ad6f7f741d6aead87d68dea13d671fe44d668ded0d659330ad6415120
  | 4, 20 => 0xece16446ecb735f4ecaf5344ec863f95ec694733ec4127f6ebc81444ebb9ffbfebb34f05eb7465c9eadf1f47eada51aaeab139b3ea887f32ea45b575ea1170e3ea0e9618e9f89b8ce9f276eae9cbe13ae9c3a868e9a28398e90fc9cae87c0785e8596a64e8571d14e80febace7bc72f4e79690f8e78c0fffe76d6c57e7208a15e7186c38e7019790e6fe0d6ae6dd5594e6af99b6e696f826e67ed6bfe6110dd0e5f18e73e5eadad4e5b13be9e5aeb6f3e5a38916e4e3a4bae4c09734e4758218e4688272e4627efde4478808e43ec5b5e42fea0ce3efbf18e3e84051e3c14b15e3597717e35017d9e34b82dee3423af8e319a992e2a1a978e285f977e22ac92f
  | 4, 21 => 0xf905c76af8f12b18f8addaaaf826d85df7ac1cf5f79741daf7945b56f774aac7f748a8f0f715582af6ee4009f6e10ffaf6c50a00f6940331f64b208ff6367364f62a3260f612444df5db731af58bc7acf56faed8f5633d8cf4f27152f4f01bbbf4d5b915f4c164c2f4b4079cf49e3d2af479527df407a750f3af19d1f348558ef2f4bb6af2e183ecf2c9f331f2c9becff261338ff24d052ef2224b52f21f1436f1bdd859f1845793f166afd0f12a96ebf125390ef0b3f430f08884d7f0788a35f05f5c4cf05b52e2ef9e44f2ef6e0b92ef2bafaeef2a7141ef20c175ef07ca19eef35b10eece860aeec5f9a1ee402b1aedc3e402ed7d0acfed53adececfadcf6
  | 4, 22 => 0xffcf52b0ffbe2863ff6e2c71ff5e8867ff24c6ebfeda51dcfed60ea2fec32708febe0e63feb922d9feaef001fe3026b0fe04dc15fdfea291fddbdc0afda536b4fda37058fd928a83fd7f4db4fd6ea8f9fd2b1a8efd0724eefd060db4fcb065d0fca12341fc3b3618fb8dfc69fb8c44d6fb86cb52fb66d982fb500cd3faf10699faec2900fad6b038fac6562ffab51574faa4d2fdfa8c5c49fa4f1f38fa363cebfa2f5ab5fa2514e6f9f71285f92744db
  | 5, 0 => 0x6859ddc067c6af7066c4846065d3d59060dde4505ff45f305f6320805c4336a0599da480578b8300514631804ffdd2b04cfe10304cccd1b04c8704804bcc70504b2f78004acf97404a2b7d3045dd3cc045a31c5041ed5b40413b4fd0407dda403f7a40b03bc4e1f03a2eaac037845470375c194036480d7033d4fa70328857a030bc5cf0300d05102fc949b02ccf52a0276de4e0270f0a7026b538b0268e32c02620266025a327d024b6618022b583c020c917501f5d5e301b052b50184224c015474d6014ac30900fa242900f588b400f0f7d200e586bc00cd251700a0b0a5008c5857007f68e700668cc10064149200405c1f003b41460037c2b000094a57
  | 5, 1 => 0xbdc7fa30bbfb28e0b9ecea10b8e07950b8a651c0b845d9d0b7c4e350b61740f0b4418b50b4151d50b3e9b630af843b20af519470ae48f8a0ab969410aa345630a9ed4870a67153f0a5bd7e10a2712650a1e6f4a09f3b14209e3e08b09b9bdbc09b87a7709b4d998095991a70951204c093c17720935e1c208df58de08c4a07c088fc13e088388f50883171b0854beec084b23b00846483308105a5607fb97b207d8baba07adc877079f0f9607958bad07856f10077991c1076544d3073ff469073d06f2070d108606fc084b06fbdb8d06f9162106e9128c06d8340c06c73e9906c0ca9206bdf7ef06b905de06b688fe06aa83e806aa428206a973f706927797
  | 5, 2 => 0x119f0514119e07e2119940c811912a05117c6c9f115fa04f113b5a981112772f10e4d0ef10db8f9d10befd2310b4450410abd70010a964f9109795471094c6c3106adeb6105b8025102c0afa10283d0b0fbf0cae0f8febed0f64333d0f3882430f37f1ba0f25242b0f0ea32e0f093a8b0eecf1720ee701980ebe9a810eb797cf0e842a880e7aff9d0e70aff20e67f23c0e669d3b0e62efad0e2170140e205aa30ddc65850dbc86a40d9470d50d92f77c0d8365040d4d0ee80d28bfdc0cfb57fe0ceed2df0ce8d9c20ce0e7820ce094770cd73ee60ca01d8e0c9b213e0c99dd980c94b58c0c8d6adc0c6a680a0c4274e00be8a15b0be45d6c0be3ffc30be38549
  | 5, 3 => 0x16c65a8716c3241e16c22c9d16b599cd169e361f169cf492169999f6168abb4f167e16f31663fe291658483c1654f8c715ffde3c15f6507715ec7f3215e7266115c5d28e15828bbb1574f57b155679d615231f5a14ea855a14d9ca7014d6682c14ba439b1495a714147ca21714390a691438da8314148b191412610513d56c2a13d1216f13bb9491139bfebd1388ab8e137d0ed8135ab95b135ab4b513558516133dc03b1333d47013218285130c0ab71306b435130454c512e25bb912e1e07c12ba71a612ab092012a2e18d128e153d128804cf125b452f125b39d112572066123d7664123aa3201235d68611f10a2211eca84311e323be11c8e3bc11a08ec1
  | 5, 4 => 0x1d75bb821d7078ef1d6b01561d6ac6a41d2a2b4e1d1bb8261d137f341d0767461cf6222b1cd4faed1c9201191c8a61981c827abb1c7071301c6133741c2f2ca31c0d2a561c01cdd81bad0bb81b88b9dd1b11c4041af864b31ae79fb71ade1e521acd5d031abd19731aaa028b1a7d42141a7863db1a697de21a38121c1a2642291a00182819ffae0b19fc731619db805519d30e4c195d11de195bbb35195ba19d1939724f193220ed190f85b21903006a18dea1dc18c8252818bf92aa188fc63d183054c517febdff17f3474717e006c817ae2d6217a28fcb17805254176ea1d8175e97401757713a1756f474173a1fc5172fbdb516f4bd9116db5a1e16d21b37
  | 5, 5 => 0x235d44952331aafa232b7e05232aac4a22ff1e5d22cf007d22a98a4322a1a2a3229cf3d0228e2dfd228ca02c2270622d2253b8b0224712a0223c258a2229618c221dc49d22094a8b220256a921f3bc83219710852189302c217563cd21664c87215bed4a215b2dfa215217a721506fe2214f135721394d8b20f75b5a20f6fdc920f4f61620ee334f20e6c00d20cce04720bed2b12079e931203cf2842036247d202873352012dee1200fae58200ac8891ffca32d1ff5872e1ff0ea631fea49071fc37ff61f87832b1f7ac7fe1f75dcc81f08f5581f06bf6b1eaa6db41e99e3811e87e4731e30b3241dfc60fb1d9b67cf1d9998ed1d8ed4111d8b65d91d7f3d13
  | 5, 6 => 0x2947f67d294708c529392be4292ebfe9291e187f29136dc02908444928eee88a28a4b7d22881dc022860e3f228525c1a284744fa2833fac0282c4c252827136e280cdc3e27f4bb4c27f2470127e2d51727d8e64d27b20afd27a23f7b278c8ba32771742227651b7527591c2327576989272c99c1271c67f1271c0af92703204026d00eb326bd07f926b4c9c926b44233262c23dc262903e825e2689325d5c2eb25c103ce25b112aa25a9f5f825826ef3257bfd9a254a0c6d254a09ad250324b124faabc824f23b8224ca8ed424aca9242485a3b12475af332445db7c2439fa14242c38e623e8a98e23d411a823c5ab552399e48a239104242375690e23714564
  | 5, 7 => 0x2f7be6bf2f75ec212f5edb232f323d9e2f2a78ea2edb52a32eccfd132eb244ac2eb1c6d72e81f2c72e492a822e30d4252e1933dd2e0d17b62dd3b0c72db3d2c92daa50022da3bb5d2d77f2592d6fecbc2d6cede02d5e8ee62d5acd8c2d5221432d1af6992d0865552d06d4eb2cd4fb9f2c534b512c145db82c07d9562be9b8532be61b3c2be14f282bdc6d1a2bd43f8b2bce28e12bc2ed832bb3e5852ba36ff02b8e800e2b8acdb12b7395ee2b0586a02b023bcf2acd76532ac2e44e2ab420572a9d26782a9a15302a97bfe12a81371f2a75b3bc2a5526632a3e78f42a25a1182a24ac592a2216da2a10d2a929f7843a29b6c26d29b13d062986c81e297ec3c1
  | 5, 8 => 0x3650b6d63635d4973624682435bdf35535adb6fc35aac60935a90238355a3f8f3540ca44352d5a78351d1849351b3e5135171bf5350e620b350a92f034b3e7ec346b24743460a2d1343038db33c3db0a33bb8756338ce9aa3387ccc533788fd33317e3ce3315412c331535e13302167e32f5c88c32e6403832cd7f8832b55ace32931cd832905c96326f4f60326f47aa3257749e323f48cf31d106d031cb3db9317fab923174cb8a316f0b9b316233f4315242993146f457312679f5310e7a5a30cbe07c30b7acfb30ab91a430a81824309c702a3098a7a130843acc3082e2d3306914e6305a5ddd3058c065301b9f58300587042fc401582fbb95322f804014
  | 5, 9 => 0x3ce31c9c3cd498913cb0bb203ca6a8643ca52f1e3c998df33c765bdc3c5ea83a3c26dcbf3c0eb80e3c0482f23beae5fe3b9c115b3b9222443b7827413b63a42e3b616c933b4838da3b1828e53af8e8843aef28523aee34a93ae911df3aa243643a8e6cb13a5625d73a3ec4f93a3116bb3a14cbfd3a1201cd3a0e5f753a0d2d5f39f7657e39daf79a39d5d0ac39c3d61839a508e739a348b73981362c39761b0f3957c87e394740a038e1f44f38ca476838b0b1f2388b5fd6388b2fbb3882791f387ed2f33824e4ea380134f037fd586237bf61973763829b3750150f370ccf3b36ed345c36d030ee36a75b37369cb653369a03a83697cfcc3692e3203663ed77
  | 5, 10 => 0x42cb120c42c944d942afaa074294b0d14271953f426e31ad42692cb74215fb90420f55f041f2aa7641ea364941d4bd8141ac7d9641a393f941a338c24195fe36419182e74179cafa41686b1341676f0241567aee4139983440fa61ed40ee544f40d85b2b40d68f3240d5c5d340af25044091caed40834d35407b7be83ffc979e3ff1b3ea3fdfb5703fb1f4b13fa14d473f7734563f6d5bb43f6896b63f658c073f62423e3f47873e3f1ebd373f19be9a3f1598ec3eb96c723e8424033e6c890a3e65f05e3e5889e93e43c55a3e34a48a3de372c73ddade863dd3d3163db683af3d9d43143d712e043d6abc863d6a6bde3d45870e3d3880113d1347d43d03a79b
  | 5, 11 => 0x4936251c48f4880a48d2b01348cf0f1c4895a3e94819dd6248092e6f47faf9c947ec28b947dad06147d517cd47c02e2247abf32c476781d1475281cd473f8da24732a8f0470572664701a45946f4629b46e501f346e23d3d46c37d5746c276fb46a80cae4684d0d5466e751a4656d1594651017e463015484618114d45ecefed45d1fbe345d0138645ae1bfe45aafb8845aa01d445849e59455c568f455665ca4553a295452dd6fb452b65a74509764244e8126b44d3bb3144d1da6344b1259d44a77b0d44a5e0ed44920245447fdc734452def54447ae56443bb0dd43f18ef843dce3b743d9018d43b9e7384397fdec43861a9e42f3cced42e2897842e0304d
  | 5, 12 => 0x4e24dc4f4df49b364def34be4dd467a74dd43a164daffe394da31faa4d9404604d7f81104d69bcbb4d4e38404d2a04e34d1c1b924d0522bd4cf91bfc4cf69ca44ce7223f4ccff76b4cc978274cb084cb4c9ea8014c90df3d4c749d214c73d2254c6c3c6a4c422ef44c3ec0f34c29d75c4c280b0b4bee0b594bdf93bd4bd88e9d4bd252364bc1fa4c4b9a50bd4b6f44bd4b6c7b0d4b6b2a514b42fffe4b3e30e04b3cfb964b3c5ae14b367c5a4b35336e4b31b3d74b1d9a554b0e66dc4affe19c4ad83fdc4abd36334a929e114a718d064a68bb704a6883bb4a4957e74a2df0884a1d127b4a1021ad49cdc8fe49cca10649aa6efd49939bb54957596d494b8cf4
  | 5, 13 => 0x54b23a6c549532025485cacc546fa0ed545ac9d0542fa9575412ab5253d75fce53c5a94f53b4286f53888bf4538574575346aa80530e998452d83cd952a7fbef52a4690f529fba64529f7bf55295d8ff5290449e5246e07f5207942c5205b3f851fc5f2e51df564b51cb51f651c8836051c8501851b63498518c98525166948f515f3229515be30a514cd34151042cd050fd65c150c3a06450b7110a50ae1bbf5076c93b507134e150434ebe502fe9645016317250093c844fe6b6ea4fc90a914fa0289b4f9ff2bd4f8e79ec4f77bb1e4f6cd6a04f5a5bb44f4bea294f4337e44f2f846c4f05ade74ef7752f4ef65b8d4ed554144ed1996f4e99cc414e625333
  | 5, 14 => 0x5a82c9205a5c17e35a4a35135a3ab9d059f5267959eca27259ba8119599f16e659913e03598f40cb598353bf59832ea5597fed6659667bf95956c09e592e034459261f81591d4ef658cc3dc558c3bd3f58a952bb5888a78f5886c890587dceb95870b7cf586d6b11582424c55821dcde580ac76057feee5a57981f09578336db577694dc5722f9d85709be0056fa524156f7c4d656dca13856d28a0656a15ecf569a469a56864f1c566077f25626acf6561dae0355fa041655f9db4855f9c83a55ecdc9755d1612355a79284559cf362558c69a5557ba261554adbb15545d1d355203926550758cb550404f25503e69754dbb4e454d6aa0e54c6fa2254bf2e7d
  | 5, 15 => 0x60fb37b760e2802c60dfe11a60d64a6260aa4ea6608975ba60815a0f6038f6f2601c48fc600baa4f600ac44760000b0a5ffa7d235ff654bb5ff1100a5f9c3d365f98a71c5f7e42475f634dc05f5243e45f32447a5f23304a5ed8e78e5ea14a4e5e5a3ae25e55bd145e1ea9b05e1791f25e0bf0ba5df0df425de3bd895de385605dda99f75dd5eac05dc36b365dc0b3195dba53a35db9abc25da12ae25d7e9fe95d73e8be5d6b6dd35d69a1635d3462a05d19db805c923a985c88489d5c8091a95c712aef5c6c3a955c52ff2c5c47a1dc5c346ebb5be575da5b8cab0a5b4ba1255b419de15b2f8bbf5b2aafd55b1e6fc55b1c856a5b04dd045af182335adff01e
  | 5, 16 => 0x67b8c61867ab9d39679aee0e6725751466fd3b9766d0fe6c668e8b6d667eca216663650c6659dae16654e5d366515f7666484b3c6646987f663c2edc662d86e865edf46965de26f565c88ecb65b3f09565b30a69659bc3546589ef106560cf94652973c364d3f8ef649e2c7b6498d60864779531644cb143643bdc2a642c7e8c642654726403955063ea524263e127f563d9222c63c71e9c63767e4c63321596630b7bff62e3a66862d0424562afd9a9628acc2c627c4563627371ab626a2d946269df1162167bf361f2a93861e475bd61cb900d61c634c661c0139e61ba4b10619bf31661647bf6614757af6145574c612d0aa8610f3f5c610f39b860fcd2e2
  | 5, 17 => 0x6e3f9ba66e34e1f06e0726606dede8cc6de88ffb6ddd1ae26dd068d16db550806d8fec2b6d43f1fc6d14a57a6cd24f296cccf6586cba84516cae7c6e6c9a44756c9066906bfb29a36bfa83f06bdd55766bd055516bb627936b912da86b8dc07c6b6be00d6b4548f06b3c3e996b0ef0bb6b00f3086af2ab856af1b4856af06f026af046ca6ae2d1656aa59c146a8d10fd6a7b3a856a6bf6656a5b304c6a4084ac6a3d72ec6a399a7e6a2f0b336a2cb8696a242eda6a0f8af869ab44b1697a9e47696f57ee696f25b4696691be6933b4eb68d60ea468d3848068bb288f6899b2cf68719e196867f923685fd68b68218c6c681424566806c50167f208c367bd8293
  | 5, 18 => 0x734e5fdd730b809972dd5fa272d3e47e72b63692727230fc726fd7fa72600510724e599e724acee57244a252723f6ec0722b6971722b2f187205819071df85a371c4d2a971bb60ef71b01bae71a325ef717c8bb3715731eb715719227108007e70fa76c870d54a9770d4f27770caec6670be493a70b3cd0d70a9c79f70924b2e70778bd67071a95d70622a807050b220704b9525703d8e667026107b701bfd67701275936ff6330b6fde726c6fbd4e816f9d1de26f978dad6f933b126f82d7b76f7596346f6cde2d6f3d2f656f3b55bd6f32bf616f2b76596f1821116f0038e16ed333a06eab58dc6ea7c7856ea524106e8b07e56e67fb316e52949d6e421b4e
  | 5, 19 => 0x78eb79db78c8c11178c23ed978a80248785bace4784f429b784bbf617845aa9b781caf977810c3237801950377e9886277e7b0be77c3aa1377c33c6177bc3d6277ba61a9779aad7a77865126776f804177663c727763c6a8776215b8771adf507712e65577062fd076e3448f76d5ebe576cb991176a6f2ed76a068047697a14d765ef771763d172c7630cf6775f1962675e3984675db4fb375c13fc475becae675a7d5f97599d1ce756cde63753f95127524ac5575105a4374d30c5974c31040747ee7b0747e2029747d759a74650d0a745158a17449d604743c07a3741e15ac7404e46b73f8924373ae345873924a19737a88ff736e9081736c96ae7362fa85
  | 5, 20 => 0x81e036f78199b4cf81989f5e818f83b58188e41a813863028103436d80f3308780dfe25880d625bd80d5da4680b60f5980a75fa48088678d804f83a1803226f5800b503b7ffb1e057ff9d2457fb6138e7f7450357f6bc54d7f64d16b7f4ff6f17ef3c5187ed7a67c7e5c28fa7e3297927e1ecdbb7e1498327e0e125c7dc42c327da465d77d92c6597d7629697d7559a37d72dd677d5801f07c882c217c8092017c2a41d37c1be95c7c0f114a7c0d23d87c0129ff7bccf8cc7b8c09027b77141a7b10ef017ace48c97abdeeb17a5a8bd47a33a75f7a3223ef7a16977a79f7450579f27d9f79d6689179aad1ef799a995579715e36793c78257928344578ef740f
  | 5, 21 => 0x87cc16fc87bb5834878a07b98768b2ca875f9e6c8718ab3587046deb86f4177c869be69c8642274286397f63860c53f085ff8aa385f65a0885f012f585d23bc385b2a79685a6dfa2859ed95e85972e5d8587a68e857160bf8558e5ff85378f0e85266f5f85164c9d84eb2ff984d4a58184c94a5184bd39b484b0e52884967f1b847f861a847e04f584760b6184632c0e845e68fa845dc2508441b93e8432e63a8431aa05842ba2ac8420936383e8ae9c83dbee6383c726c483c2ec5183be585883bd106a83b2c971836edaab833fd51683260511831ffd5a82cb632782c47a0382b66f5a826c12a6825fcbe28246679682446274823c356281f8d22381f26468
  | 5, 22 => 0x8d80a59a8d7d9de38d78b3178d68c8a58d54e05c8d17ddb38ce7b9ed8cae379e8ca8ddc08c7c4eab8c6f8f308c6e553a8c6bdf208c61424c8c5e07ce8c23fb828c17a3398c02e8408bf436388bebacde8be661018bdadf358bcb64678bc685098bbae0788b99b7e38b8670258b7765aa8b535c2a8b4b25398b4211188b263dd18b1045038b05d7708ae92c2b8ae4e4b78ab070438a3e9f428a3720118a3645c78a0d662289fb05d889de64b889dbd34189c8b02889b3d91889867d5289663f158950959a89409859892531f68921a23c891f5a3588a54dd588a44989889f0e048884cad2887b31b5887295eb884b631388418f1a882eccaf8806659887e214c4
  | 5, 23 => 0x92c07c2892b72fbd92aa2614929d4922928174859279eafa927767269271bf46924e4285924d9c759205d12a9205c94991f986be91f1649d91c45f66919d30bc9190c77d917e4486915fe6f391502b8d914b1507914a79e991412379912be68e90fcb8e990ea187990d264a190cb81ea90be98c490abe62b90858279908033569075958f900e5224900aef359008da148ffae1398fd048e28fb0175f8f6eaea38f4780bc8f33f5cf8f2514528f0b83e88ef934e88ee7445a8ed6d17a8ec06f4c8eaf431b8e9a48148e966e4e8e944cba8e57380e8e3a4d458e35e5068e2d08118e24b6c48df89ed98de242328dd2bd148dd142508dc931968da147758d827fa6
  | 5, 24 => 0x98cd275a98c6b21c98c2252c98636bbf98594b8498465a7d983d2dab981a7fb197fde86c97ef859a97eb23e597e6326a97a3bd98979dde0e979724659796d86c9758a7fa974c2a1a97393e35973585e7972b49bc9716d45f970ee74596da11df96d330f096cd2da79697c4a896726eb296615042961a90139606f86f9601fc7395f60e6695f5585f95f2c4f695da5464956870619544bd4f952d84f89517053294d36e46949861fc94649efa945f04c894534005944b4dba9445a3149432c4619429f44294279a9f93ff338893ee813f93bc2e3093a34dd593984f599387f3139383c3909362ef2c93443e2d932fb4ad92fd625092f8097f92eefa8692e4f89e
  | 5, 25 => 0x9ec531a99eb5cfe19e9adf1c9e96ae629e7e13369e7a808a9e60a8e29e45bb0e9e37910e9e367b9d9e1259eb9dee38ee9dc023059d961f619d6fc8f59d4209bd9d15044f9d0b528b9d098c519d03f6a79ced5fe09ce920829cad37d39c9eae879c8f88b89c79a0d59c7277619c64f7779c5eb7749c3a17bc9c2b36049c0d54c89c03bd259bfdc6b89bee445d9bd8cf1f9b93f6a39b8b010e9b74acb79b5960639b3daacc9b3834b99b2987979b25ef859b1a84369b0058059ac80dcf9ab61b029aafbc649a9f74039a94acac9a9316049a85a9aa9a6f9d909a6137be9a3543c19a2c86ee99b5081e9979738a9970388c996f2f4d992b6b7b98f2234f98db4a02
  | 5, 26 => 0xa5860be7a55a74b0a4eb3b07a4bd820da491c302a47080cba4638188a45b54b6a4105ff6a405b46ea3f37187a3ccf236a3c564fca3a91f7ba37fa95fa3711472a347355da3329d77a2f7c798a2ee30dca2cbfee0a2c534e3a2c27d31a2c2497ca2a69488a2845312a2822732a269df26a26313a6a25f8e54a258083ca2541340a22be5fda210f606a2035ab6a1b428dca174d95fa16185b5a1226c62a10df591a10649c2a0fc95f1a0cd47bba0c89a53a0c1d40aa07da0d4a074ef02a06229d0a0310e68a02bbf9ba00bcc689fc4c4d59fb2a57e9f99ae619f6cb7db9f5d440c9f4e51a19f3d0c1d9f28829d9ef3cb649ee36dd59ed8210b9ed573109eccec0a
  | 5, 27 => 0xab0ef50fab0b3a31aaf4a897aacff31eaa932108aa0b27dbaa059d19a9e9dfe3a9ca3cd4a9aa8779a98f0c05a979f3a2a9348e2ea903b9cba8dcee9ba8d7a505a8aa8a6da8a6cc2ba8a31ceaa8860ce2a86ccb6ba86b4551a85cfc8da83fa4ada83a0b21a82df072a80dfe59a80bf0bca7f96673a7af5e17a76625afa759f3f6a74832bda7465b91a7402b2ea7352ac6a72ab8daa729155fa726bdfea720c412a71550b8a712740ea6fe801da6dc7b81a6d91a4fa6cf7934a6a91f4ca68fadf3a688a08aa6855d90a6800c0ea66bfd13a6672ce3a6478dcca640d54ca636f103a61b61cba5eb7ddea5e78c65a5e0f3d7a5ccff2ea5cab584a5a72c5da5894032
  | 5, 28 => 0xb179608bb1734dc5b1524a19b0fce107b0f7b65db0e408f7b0d45681b0afbbb6b088d264b075012cb057b1efb04713a1b043c4f8b0319335b025cf52b01d5eb6b0101bebaff03073afe7dc87afbdf924af606eeeaf533b08af35fc04af17a69caf14b8dfaebf4213aeae6a9dae97a95bae761a3eae71654cae5f5ab6ae3c78c8ae2a8a69ae1a46bfae1a0d34adfd30f1add4a825add09876adb1b80dadadcb58ad84b975ad7dd02fad6b137ead549b8cad0c2e6aad0896e6ace77e6daccb79afaca260adac9a9a26ac82c359ac7324b9ac425f7eac11f89babf5954babe6bf91abc22377aba578eeab759d1dab45d6c8ab3a9b2aab326613ab22ff09ab170898
  | 5, 29 => 0xb78872f4b755253db7324e02b7177cb5b7040821b6fe4ec6b6cd2521b6ca632db6ad5c5db68a4ec4b689a714b683a5c8b67fa4cfb66b0ce9b65ace33b64c347ab645556bb5ed0261b5dab86eb5c86647b5bed7d7b5b62cdab5a89f8cb5a724e5b58fea87b58bc654b582f3f3b579ca5cb55163dcb547eb6db5379186b5058be7b4fdb552b4e42c5fb4e0a6f6b4de47eeb4d168c6b4a9ac4fb48fef3cb47a33c7b45cd7a1b454e2b2b41ceda0b3a3c63eb3929a9ab367b997b3487eb5b33c7d7db321e34fb31d9618b3082e40b2f9fbd7b2eb13ceb2c054b4b2bfd4dbb2ac420db2727b01b2240c85b2107fccb1ce4744b19db8feb19c4d5cb197cf92b19242ab
  | 5, 30 => 0xbd02ac46bcea6e9dbce07baabcd85f3fbcd035f3bccd7e71bcc6e9c0bcbad3a3bcb6816ebcb08486bca2df68bc73d320bc71a72fbc62faf2bc582092bc51f8d3bc4af4cebc42098bbc2a6125bc254964bc03baedbbfb204bbbf8ff2dbb91ae52bb6ad10abb66347fbb5cf69abb185cc9bb0ab1c1baeee8e9bae3974dbadbcd1abad94dfebab9bbc6bab0362abaa918e2ba6e333cba5b6c0cba544cd8ba49bcefba1e061bba0da534b9e573e4b9d86bedb9d08c15b9cd3d68b9cb3344b9829e9cb9477369b945e240b9457f69b92ef723b925aad3b90394b6b8ad7f39b8513f68b8509e1fb821678db7ec09bbb7e9bb8ab7bdb280b7b86075b7a7018eb7a351a3
  | 5, 31 => 0xc3b14132c38f6332c3879709c341454ac33d36f0c315be7ac308f070c2f71cb6c2f441e0c2b25f50c28568a4c263bbf3c2631bcec2405de2c21fe8aec20278d9c1f8d1e5c1e9a112c1c1360bc1a31eeac1a20979c198cef4c155cd02c134a588c108c83ec0fb0f87c0ca83e9c0a8c041c088d1e1c08895f2c08107a9c06c5395c059da27c058edbcc0408fc3c03451a2c003e921bfd040cabfcef5f8bf89d1c3bf8278e6bf4b6b5ebf3f03b7bf2582a5bf17dff2bf176e63bf0941aabefa3302bee3e1bebece68f6beca6e83bec0ce0dbebda37ebe934fb4be251f1ebe0f36eabdf53876bde7287ebdca5db2bdb26f93bd71be13bd539bc1bd40b63ebd1e8435
  | 5, 32 => 0xc948329bc92249cbc9064c17c8f9af64c8e55ee7c8d6c0e0c8bb6365c8ab33dbc8aaa2a0c8a5ea9dc896380dc87833c0c8717483c854bcd7c85313d9c83b68bac83a0661c83637e1c813795cc801446dc7f3b449c7af3e81c7a76919c79536e0c7530b09c71c2625c7130ef6c6fddcc1c6f8458ac6d21beec6c34accc6c0ce4ac6bd50f6c6b88296c6a9041ac69134bfc67642f4c61cadcac60715a0c5f2776ac5de9c79c5cdcdd5c5a8609ec5a0bc33c59ec6ddc59c8622c5769d1cc54c2219c535ef32c527eab4c51fb6b8c4fb1a9ec4f8b4ddc4bce472c48c07ffc489f176c4684ca5c4600bdec4573584c4310020c4300942c3ff6c19c3de076dc3b16ac4
  | 5, 33 => 0xd01d21abd01adf67d00ca78ecfdd1883cfd61482cfa1da8dcf8d7f52cf7e45bacf62b904cf503e2ecf3efdf5cf3c2a5fceef3b3eced23c30ceb1e2f6ce9bae59ce496112ce0aa3adcdc5c0efcdaead3ecdadd34bcd1ac15ccd19dcd5cd1315ddcd02d997ccee41b1ccd6a789ccd0570bcccb5886ccc8eefcccc84e16cc9245aacc3c0428cc390ac5cc0a7bb8cbf93cb1cbf2dbcecbd87ff6cbcb2035cb57fdbbcb50eaf2cb4ff939cb44a517cb36af6acb357b69cb222afccb104e77cafefe2acaeed997cac852d4cac6ffcbca9a829cca48095dca3d6618ca3086d7ca28ab72ca234504c9f908a1c9bf36f0c99d5891c9723bc0c95da465c950ba72c94af8ba
  | 5, 34 => 0xd62dfe99d62a9b16d61a96fad617b895d6169237d604e0bdd5f18e7cd59a6537d581b7a4d57c39d2d5620d4dd521d208d5218509d51d5f2ed4ef34d5d4d3708ad4b4dbd7d4b40e17d48eede0d47b0a26d46b393dd468a389d4686ee3d444b3a9d433ae71d42d2643d428ccabd40922fdd405557fd3db3681d3bb1c89d3915d2ed38e3526d36cc114d369c5ffd350b339d32e1d6cd3024c30d3011eefd2f8aa72d2edb26cd2ce36d3d2c38fa9d2a19f05d28e64c0d28c9502d274ab32d25e0e47d2422f7ad20ede3fd1f93d7fd1f07087d18fd6add15bca1bd14e0dabd131f07dd12f3652d103f68dd0fd980cd0d10b43d0aba9e6d0a1d9fcd0659a4cd04bd09e
  | 5, 35 => 0xdae18d5ddab52c12da9d7548da85435ada7cb18ada7b5f73da76f003da6c1550da6b1fe8da61fc46da537008da499a3bda495288da45ffc3da4302ceda3da940da35f109d9fc28ebd9ecb7c5d9d9f30cd9c9a431d9b42b69d9add341d98462d7d951336cd90c4d60d8e8d10dd8d3c869d8c924fbd8b54c6dd8b11a7ed8af0c8ed8a02866d8997d34d884918bd85cf002d854fe22d84fc498d849b591d814bd0fd7efd9ecd7cae390d7c260e8d7beaccdd7b0afd5d7a7ff4bd7a4c347d794942dd7766248d75cce08d7516d2ad7118e3ad7091c67d6e9da36d6c76f17d6c66b00d6c5558fd6aead87d6ae20bad6a68302d6871de9d681da97d63f1363d6322a42
  | 5, 36 => 0xe0d52f85e0c609b9e0c2f5c5e0b4b003e0580566e04e7595e017178cdff2b898dfebb1c3dfde4527dfd113afdfce65c5dfb2d70adf8e6396df7f6183df3e982ddf332520df1ed9bfdefbcba9defb1a20def647bfdec2fc49de890361de841a73de83eaa5de835848de7da463de711e67de4f2529de4c9931de3924a1de1bc406ddfb9ed0ddc8565addc2a694dda1c69fdd8be815dd7c1569dd793310dd780f48dd66eeb3dd5061ecdd0efa9bdd09404ddcfe8480dce4b188dcd5e2ecdcd025a5dcc9f9a2dcbb6653dcac43bddc37d507dc078996dbf491e5dbd0fff0dbc4107adbbfc9c3dbbc39dbdb8c67d2db8b834bdb70220adb6c606cdb23ee51db23374c
  | 5, 37 => 0xe65ca490e64a2fcde63bd0bee5f18e73e5f0f680e5e9e77ee5c42ea4e5c296c6e5bf5f27e59f57d4e55cd9d3e54b2cabe536fc05e5268ffae51dcf7ce511ece9e50916fee5006501e4f1e1bde4e2f30fe4d0671ae4bf5b63e4ab34e7e49990a6e4819b15e46836a8e425ee49e3cd2715e3c75c06e3918820e37aaf6be36b0c97e35a60bbe3597717e3489015e3451700e33fb3c4e305bb18e2da49ffe2bf38f0e2be237fe2a1a978e2a037c5e28aa149e279ef57e2732dc8e257233ae24d6482e24d63abe24cc7c0e1c8b963e1c4ef9de1bf96cce1a55fc4e19ee6d7e1971ddfe190c29ee17507c2e150b729e148ad8ce141de38e11ef245e1144ccce0f0fd7a
  | 5, 38 => 0xeb956ce6eb955f74eb873186eb7f0738eb76b288eb735b7feb642363eb60b92eeb49ab8eeb2ee120eb0d6a96ead1dc8cea74cc9cea706d70ea58f01aea2489b5ea18acbfea1769f3ea1491f6ea04092de9f4eed3e9f3c185e9eff5dce9c08290e99f107be986245fe9814875e970e734e957ad7ee90e92ede8ee5800e8d128a0e8b4a944e8b1101ce88320d4e87c7247e87530eae8700ea0e8571d14e83f6d4fe83b3bdfe80f1eebe8067cc0e7c7faafe7bcde6ae7bc72f4e7a440afe79a75afe79690f8e78cb5d6e78c9849e77744a5e76d6c57e7519cd8e74fbb2ce73de50de7250ec4e71ebad3e71c239be6d7d177e6c6a498e6a3131be68f825fe6742d63
  | 5, 39 => 0xf0f7a3f4f0f24b23f0cc9062f0c0b67ef0bf849cf0b9d819f090b822f0788a35f054d6b3f04cd8f9f0310809f006a9ecf0026914eff5aa1cefdf4551efa6c288ef924ed6ef727ca4ef6a27b2ef5b5839ef4cfadbef4bd476ef4a3ae5ef493bb6ef324156ef219f26ef102f1cef102adcef0edf48eeef2fb9eed42203eec8acb9eeafbebbee65d977ee4595b0ee2db2ecedcfccbcedc88810edc6b2c7edc18e4eedbbe5eeedb37799ed908035ed7b0c26ed79f6b5ed6d0efeed6b54d6ed59b800ed1e99b2ecfa83f3ecf0a546ec84bbd5ec7d7d2aec73f0c1ec604ec8ec5510a2ec30daf8ec2b8227ec084871ec050bdeec04062debedbbdfebeb0905ebb7a311
  | 5, 40 => 0xf664384ef639a125f630161df628e998f61ff699f61a9dc8f60e5294f5ee19f6f5d4f9ecf5d055faf58488e9f55b3fc5f54d9ea7f5216e14f50128d5f500f331f4d85992f4ca4337f4ad7734f486daccf481aff4f47beec4f46bb75af44a1176f4429f86f4289207f427506cf4150a53f41107aff3e1d4aaf3dafe7ff3c398d9f3a17601f39aeafff38193bef37558aff372713ff3521ca4f31aa256f2ef1263f2ecd598f2d60a2cf2cdc63ef2cc031ff2c6d681f2b5422df2a717b7f28f741ef26d34e9f261338ff2563ca7f20eb813f203aea1f1f93bbbf1ea8038f1c3136bf1bdd859f1b5900bf19d343af19beaf9f18fefa8f17885b4f1385405f10f06fe
  | 5, 41 => 0xfd37faa6fd2b1a8efd2716bcfd1cb711fcd77fedfccee7e3fcb0857bfc9d3e49fc93b9f8fc662db1fc5b533efc545ee9fc400857fc1d72a4fc0b271dfbe42f68fbba30cdfb9f9078fb8ca120fb80e65efb6660b5fb62decafb57f2b4fb520b0ffb2cdf55faefb676faec2900fac6562ffac1ce00fa9bcd83fa667169f9d84b5df9c84bc8f9bf80b7f9ba6bfdf95d7ec7f95285f0f95062c4f9276cabf91bf32bf8e0fd1ff8c33da4f88d4e8ff88a61d5f86f0b4af86510bbf834c09cf81ae70df7f7cad5f7de6ad3f7b07101f7a7a401f7142d35f70469bcf6fbb9def6e2eb91f6d32e34f6cbef38f69be126f6940331f691be19f6782336f66d5357f6678070
  | 5, 42 => 0xffeae9d9ffe3b1b3ffe1985effa9ec47ffa004abff6b3f2fff694a6aff63f199ff549f7cff37de0cff328f26ff24c6ebfeeda64cfee8feb7fe954d16fe8c1ab1fe675092fe5b3d21fe3b6960fe2cbfc3fe11f7aefe0fd99afe08e54afde689cbfdae5dfbfda536b4fd52a7abfd4f77d8fd49d960
  | 6, 0 => 0x1073d4a31064562710550f1f0f1d4f220eecf1720ee46b7e0edf44480ec4739d0e7799c10e239eb20d8bff020cfc97570cf752210cd73ee60cb26ec30cb0c0710c6db15d0c6a680a0c1f0e000bdda9100bdc7fa30bbdcae60b9ecea10b399cc60b2913090b1211600a5f18750a4423ee09252d2c08a9cc26089f33cb0889bb0307ca88f707b7d8dc073a15cb071954df06fc084b068b880005fd5b9805963a6905314f570521868c0514648204d5ab2904c8704804971f27040f9ee5030a85b50298d1d7026b538b025ceb710232bda8022cc5a5021bc785020c917501f2afb10143c501010f494e00f0f7d200d2cec200cd251700bf5a2e00ab1040006d3fd3
  | 6, 1 => 0x1fd30aa21face0891f75dcc81f2268931e99e3811e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1d8ed4111d793c9f1cbeb3591c9201191bf18f371babc2941b27ec1c1afc76ca1abf489a1ab8ea191a8c5d501a6b01df1a44c5b719ffae0b19a03eb419421b8b182129ae17e6a14b17b3255717a1d4e0177ca586173d3743173a1fc516f4bd9116be2ba416a993be16a2991316997c46162b89361606daaf15ec7f32157dfcbb151aebab14ba50371418f1d313d3d5aa13d2224a13b45aae137a88fd1318f67212e1e07c1252c7fe12518a1a123d766411f189ee11bc967a119e07e21162bb261135bc0111228fcc110e5d16108d6dfb107e9cd9
  | 6, 2 => 0x2aac4f872a9a15302a9081922a7002102a55b8a42a25a11829c0cf4729a703d029999734299687c829504b02293ab390292ebfe92901c84528f9ea3a28b66c2d28562fd12844556e27f476ae27b687b82783a8672769a896271c0af92710a2c326e78aef26c4925a265444e0265163c925f1c52f25d677f725c8794d255e3d8d253d100a24de895924ca8ed424b442f72458c7552427675d241d4e5323c7684123625cbf233e2fb22335a38b232a2f9123068a012286e15422847708224712a021e1a5bf21bdd8fa2192984621635158215b2dfa2151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca42012dee1200fae581fe5ed23
  | 6, 3 => 0x373fe0343728610b3726a6e336e93c0f3692e3203663ed773635668a3626a5f9361062af35c14f993542839335092c4e34ee3c503499b06f33efb1fa33cfe40333ab47e9337bd49d335c07e333476ffd33201ef33317e3ce331203073302167e32fa1c9832dbd398328c7aad3237c454323545cd323001793222731331c97665317830773155c7bc30f9371a30d0e92330cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342f2a78ea2eec600d2eb078632e5ce8c32e33539c2df856482dd3b0c72d2b4a3a2d15b2c82c90bb082c7a8afd2c79758c2c224c902be9b8532bcf76f72b832bec2b60b1d12b5a38e42b3059cf2ada4452
  | 6, 4 => 0x467a579345ecefed455ae2854554486c4509764244a77b0d445a49b84421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e422a5d5742261df34203767241ea364941b38e9741a393f9416bc30e413998344131bcee40fa61ed40cf7f423faa0f863f904bf93f3fdaf63f39a0f53f19be9a3f08f0b43f0870cd3ef8d7bc3ee009b63e3740d13e1787fc3e0563833dd3d3163dc3e2e03d624ab33c97f3253c87552c3c118eb43beae5fe3bca0a203bb48dc83b4b41b53aca590b3ab4eac63aa8c51f3a90ed8d3a8189a33a46a2a23a1201cd39084ce83907abd038f8099238ed93633882791f385989453800e7bd37f376e33747a33c
  | 6, 5 => 0x534c1b7f532813f15283cb5c51faf40951cf165451a0668951940cc751554ac75153fc5351362ac950c8629350b4682e509dca565096d816507949fc5076c93b506dc0425040efe94f161cee4e2b8c134e160cb64e0334ef4def34be4dbd02604dacd50e4cbbd8de4c94ff0a4c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4b238a544b0e66dc4a9d762e4a5318cb4a3abaf44a1f669f4a1de24b4a13515249f6935349f314bd49cca10649aa6efd49a63be6499bdcec4964c3174926913c490ff18948f3301948a89de648509f2348476cbe47fb653f47f8152347ce360e47cd49bb4769b00847262b3a470a126f46e95f6c46e4935346e268c9468a39f0
  | 6, 6 => 0x62167bf361f8bec461ae9954613ba4616104fc9760fcd2e260f571d260e091e060cdd88f608d6d446059882c6058469f605073746018af035fa7d13f5f8f9c1d5f7e42475f7664e15f634dc05ecc520e5ea5d7675e6e6bde5e4e28745e099f4d5e07eeb55d1606c25cf912485c9d32895c5e339a5c49674a5c04c5af5bde174d5bc4df255b419de15b1c856a5acdc93c5ab5643b5a9fccc95a2630c359fe078c59f055ac59cc82f1598f40cb591f854a58f343c758c48c985868a8445800af9357eef7d656d2657456b6aa0b56a42bcf566162e9561c13c35597d1b0558c69a554ebfe0954d9b58154d31b0054ba7599545b4a4d53d9c15753b866f553a382e3
  | 6, 7 => 0x75a50a60758f91987580196f755bad6474cc0a5b74808b227320675172b5b2607246ca777235adef720dae277202970771dc8eb771b2f21c7189da4871819a927147ddb070caec667094e46870008ce66fde726c6fbc80dc6f6cde2d6f222de16efccbdb6e67fb316e1475e36dd7f2e46dba8b396d58b99b6d508f746d2c97716d15c5bb6cd24f296c83f5186c1b06786bdd55766bd916aa6b39c3ea6a7a24be6a4240da6a154a5669c4b7ec69312ed56903545568d3848068bfd6486899b2cf68085fc3673363ea672bcafc6680b25b6654e5d36645b3a5662d86e86628f90d65b5203965440bea648dba396424cfef6403955063e46ae462a9da60626c9aee
  | 6, 8 => 0x83a9fb2983843cdf828aeb1582859975823ef06481e9f29581e036f781a360e58199b4cf81989f5e8191497781752d298115ff06804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567eae52a37e6f39f97e20f2177df672ba7dcd5ae67da465d77d934e117d7559a37d483bb77ced3f907cd087ee7c88d2687c8343cb7c70acdb7c6ec5527c4e6ee57c45ad7e7c12c6ab7b6ccb7a7b3afd9f7b301d977b10ef017ae1cc027a3e34e07a1b7382793c7825793b9221793b0ec8790f0c3278ed8fab78e5caf77893c61a7826769477c869c377bc7acf7778a69a77663c727733446677255e1c77161f99762b060776257b457608388a75e3984675cfafc5
  | 6, 9 => 0x93d864889387f31393566aa39306df0192f17729929db4989281748592808503926bdd139242e69f91865312911ca6ec90d6153c901a8c90900c538b8fb0175f8f68ffbf8f634b518f4780bc8ee8e5178eab8a668e2d73338da00f1e8d78b3178d5e72bd8d13ca228ca5c5cb8c60d3658c55ddf08c2ce74c8c2983ba8c283f288c1022408c0f4c408b9539878b5ee6068b5e8acf8af4ea418ad89c058a3e9f428a0d662289dbf04e89b7e9ab899b077d89917c1f896d46be88a54dd5887b31b587271649871e73af868fea9e865812738654e000860c53f085f012f585644ca08533794e8523d8fc851cbea085164c9d84b43a9184a986b68432e63a83cd53da
  | 6, 10 => 0x9f5cc4f29f58456f9f4d40e79f47bbb29f3d0c1d9ee135369e7a808a9e45bb0e9e1259eb9dcdfd5f9d6fc8f59d60278a9d5987ce9d3c54cf9d1529409ced5fe09cec116c9cd7c86e9cc9eb919ca69ca49c467e799c296cd39c03bd259bd87a229b1a84369ac7edde9ab8b7ce9a8677eb9a5088a29a2c86ee99a208f79979738a9949cbf9993a2a0899330d2b98c33da398c0fff498995e8e98758bd39796d86c978f8c23977fb57d9711b12696d76d9f96d169f596a2744c966807b4961f70ec960124e295fd810195a13bcb9526ef1095267c5e94f982ed94f7acee94f5682494f0857b94c9b8e99497c38494664602945f04c894279a9f93ff338893dd017f
  | 6, 11 => 0xb1679528b13c39dcb0e408f7b0e3d783b025cf52b01eb719b01037e0afa94676af5c2a1baf455a95af2e2725aed4c7cdaeae6a9dadbee75dad78ba00ad4d1a65ad4c29b9abd1ce00abadfb45ab759d1dab4cedb1aaca9169aab824efaa18b43aaa0b27dbaa059d19a9f8df53a98c50e3a9578f43a9399454a86b4551a7fcc245a792c680a727e641a6efb4ada6abb062a68066a6a66b02e7a60b22fda5e78c65a547fd17a4a056e5a49b422ba34c9010a33b3f73a309b862a2cbfee0a291472fa264a4c8a2421a9da228bd1ea1e21acea1b428dca19e916aa1781f09a1537116a138e8c2a137a000a0fedbeda0da3fd3a06b3019a05598a79fb13b5a9fa82ea4
  | 6, 12 => 0xc300d66fc2f71cb6c25502c8c21af5f3c216fef1c200fca8c1a31eeac1792907c167c752c13b59b7c11f18b5c0cd5560c0913df2c09048bdc05c9a54c058edbcc0579f48c021465fc0162ac8c003e921bfbcc91cbf8b44f0bee3e1bebdffebbcbdc2b6aabdc03678bdb3e450bd27e8bbbd1e4c92bc7ede10bc4af4cebc2d8309bc1b571dbbe6bb7ebbe597f1bb8024b6bb1d02e4b9cdc7a0b9586fefb917a88ab90394b6b8bf053ab7f033fdb7b81514b74b3e38b74203acb6bd55d1b67fa4cfb66b0ce9b65ace33b65a9a98b6245d62b5eea7e8b5ed0261b5caf07ab5ae747bb53e2772b4368c92b41f1d39b3f83c3eb3df80e7b2c3e744b193d19cb17d5d6c
  | 6, 13 => 0xd1fce127d1f93d7fd1f6bef8d1e29dcad18fd6add14559c6d131f07dd0bfbff8d0028e09cffc5625cfab6502cf48df1fcf3c2a5fcf14380ccee2f620ce5e7691ce0cb97dcdf37e53cd974070cd10d5feccd6c929ccae141fcc3c0428cc35c40ccb685021cb54035dcb44a517cb222afccafe545ccaf3b50fcaeed997caae8294ca9f4341ca821623ca6dc8b2ca5cc39cca56b2f6ca317b3bca063748c927175ac9202378c8bb6365c87e89e0c86faa3fc81ab465c756012ec74e1866c730abb0c71353fdc6d21beec6a9041ac6936ca8c5d77093c5906acac5622e4dc55711b9c5475b0fc53ce369c51fb6b8c4cc410ec48c07ffc488a302c4421c25c3d6bdf5
  | 6, 14 => 0xe1c42e7fe1933521e18661b7e17507c2e173b94ee16a1d4de148ad8ce1077c27df5125cddefb1a20deee27ecde15aa77de00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd293507dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb4f75d6db44c7a0db399693dafbf2fedab80af6da86b7b4da4302ceda0b4f18d9c9a431d94ee17bd8e0665fd8d3399bd8c924fbd8b486f5d8af0c8ed7c260e8d7a4c347d74d68bcd7091c67d6e9da36d6ca8e81d6abde67d62ae13dd5bfeeb8d57aeb5ed541c232d5067746d4d32304d4c31f21d4a036c4d4823c91d3c8b82fd3915d2ed36cc114d2c38fa9d295d5b1d2869fc0
  | 6, 15 => 0xefa6e514ef860791ef0e13f6ee4d150fee2bd2d8edc85178edb739eced80b709ed7d2d17ed750da2ec8750edec846a27ec30daf8ec2f8c84ec2db48eec1a6e62ebedbbdfebdb381beb873186eafad8feeaddbe6feac18f0aea4becf7ea351cafea18acbfea1491f6e9e711a8e97bcb6ae942fe6fe924edcee909a3aee8f85e2ae8e3d4aae8b9b88ae8b4a944e8937318e7bcde6ae766eb92e71c54f6e6cbbc2ce6c6a498e6a496e0e64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e5a9966ae4f2d7fbe4bbaa12e4716d0fe3ce87efe3b4f0e8e36a6108e3451700e344a98ee334c597e30e0f1fe2da49ffe2bf38f0e27d7739e21f8cf5e1c4ef9d
  | 6, 16 => 0xff24c6ebfeae405dfe675092fe40c84dfd54fe89fd2be6b5fcf7cf8afcd77fedfc4243fafbdf5e92fb9f9078fb579f69fa9f5b04fa5861d4fa2d8d55fa0a7bdbfa0265aef9bf80b7f9ba6bfdf9b7fa5ff979ff51f91bc0fbf8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f7b07101f78bea83f76d0a1af7403d5df6fa4ecdf6d64198f6a2d07af6782336f62e76c6f5ef3d0af566c459f50128d5f4ad7734f48b452bf47beec4f4662174f43dba5df365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f24db3b8f226975ef2184e9af1365899f101ad9ef0f7a3f4f0e60ae7f0cdc61bf0ac8b34f066946ef019a1fbf002dfd9f0026914efee9e34efaeab31
  | 6, 17 => 0xffd2a1d6ffc22430ff7b92f2ff694a6aff63f199ff37de0c
  | 7, 0 => 0xff694a6afa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x11110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 0, 2 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0x220022002200220000000000000000000000000000000000000000000000000011001100110011000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 4 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa0000000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000440044004400440000000000000000000000000000000000000000000000000033003300330033
  | 0, 5 => 0xee00cc00ee00cc00000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc0000
  | 0, 6 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000ee00eeeeeeeeee00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000ee00ee00aa00aa00000000000000000000000000000000000000000000000000ee00ee00000000
  | 0, 7 => 0x10101010101010100000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fc00fc00fc00fc
  | 0, 8 => 0xa0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000040404040404040400000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000202020202020202
  | 0, 9 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa
  | 0, 10 => 0xe0e0e0eeeeeeeee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000e0e0e0e0a0a0a0a0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000e0e00000e0e0000
  | 0, 11 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000e0eeeee0e0eeeee
  | 0, 12 => 0x11111111000000000000000000000000000000000000000000000000000000001111000011110000000000000000000000000000000000000000000000000000110011001100110000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 13 => 0x11ff11ff11ff11ff0000000000000000000000000000000000000000000000001111ffff1111ffff0000000000000000000000000000000000000000000000001111555511115555000000000000000000000000000000000000000000000000111133331111333300000000000000000000000000000000000000000000000011111111ffffffff000000000000000000000000000000000000000000000000111111115555555500000000000000000000000000000000000000000000000011111111333333330000000000000000000000000000000000000000000000001111111111111111
  | 0, 14 => 0x22ee22ee22ee22ee00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000222222220000000000000000000000000000000000000000000000000000000022220000222200000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f
  | 0, 15 => 0x3333333300000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033223322332233220000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000323232323232323200000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002e2e2e2e2e2e2e2e0000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a
  | 1, 0 => 0x4444444444444444000000000000000000000000000000000000000000000000444444440000000000000000000000000000000000000000000000000000000044440000444400000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333
  | 1, 1 => 0x545454545454545400000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004e4e4e4e4e4e4e4e0000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044ee44ee44ee44ee00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc
  | 1, 2 => 0x55ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000055445544554455440000000000000000000000000000000000000000000000005500550055005500
  | 1, 3 => 0x88888888888888880000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 1, 4 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088cc88cc88cc88cc00000000000000000000000000000000000000000000000088aa88aa88aa88aa
  | 1, 5 => 0xaa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa
  | 1, 6 => 0xaaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000aa000000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 1, 7 => 0xaaaa888800000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffffffff000000000000000000000000000000000000000000000000aaaa0000ffff0000
  | 1, 8 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa888888888888
  | 1, 9 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8
  | 1, 10 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa
  | 1, 11 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 1, 12 => 0xaaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 1, 13 => 0xaaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb
  | 1, 14 => 0xaaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb
  | 1, 15 => 0xaaeeaaeeaaaaaaaa000000000000000000000000000000000000000000000000aaeeaaee00cc00cc000000000000000000000000000000000000000000000000aaeeaaee00000000000000000000000000000000000000000000000000000000aaeeaaaaaaeeaaaa000000000000000000000000000000000000000000000000aaee00ccaaee00cc000000000000000000000000000000000000000000000000aaee0000aaee0000000000000000000000000000000000000000000000000000aaaeaaaeaaaeaaae000000000000000000000000000000000000000000000000aaaaffffffffffff
  | 2, 0 => 0xaeae0c0caeae0c0c000000000000000000000000000000000000000000000000aeae0000aeae0000000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aafeaafeaafeaafe000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeeeeeaaeeeeee000000000000000000000000000000000000000000000000aaeeaaeeeeeeeeee000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee
  | 2, 1 => 0xaeeeaeeeaeeeaeee000000000000000000000000000000000000000000000000aeaeeeeeaeaeeeee000000000000000000000000000000000000000000000000aeaeaeaeeeeeeeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aeaeaeaeaaaaaaaa000000000000000000000000000000000000000000000000aeaeaeae0c0c0c0c000000000000000000000000000000000000000000000000aeaeaeae00000000000000000000000000000000000000000000000000000000aeaeaaaaaeaeaaaa
  | 2, 2 => 0xc0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afaeafaeafaeafae000000000000000000000000000000000000000000000000afaaafaaafaaafaa
  | 2, 3 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000
  | 2, 4 => 0xcccc0000cc000000000000000000000000000000000000000000000000000000cccc0000c0c00000000000000000000000000000000000000000000000000000cccc000088880000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c
  | 2, 5 => 0xcccc8080cccc8080000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000ffffffff000000000000000000000000000000000000000000000000cccc0000ffff0000000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 2, 6 => 0xccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000ccccc0c000000000000000000000000000000000000000000000000000000000ccccc000ccccc000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000cccc888888888888000000000000000000000000000000000000000000000000cccc888800000000000000000000000000000000000000000000000000000000cccc8800cccc8800
  | 2, 7 => 0xcccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000cccccc0000000000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000
  | 2, 8 => 0xcccccccc88008800000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00cc00cc000000000000000000000000000000000000000000000000cccccccc0000cccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0
  | 2, 9 => 0xcccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc88880000
  | 2, 10 => 0xccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88
  | 2, 11 => 0xccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffffcccc000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ccccccccfcfcfcfc000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccccccdddddddd000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff
  | 2, 12 => 0xccccffff0000ffff000000000000000000000000000000000000000000000000ccccffff00000000000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccffccccccff
  | 2, 13 => 0xcceeccee00000000000000000000000000000000000000000000000000000000cceecccccceecccc000000000000000000000000000000000000000000000000ccee00aaccee00aa000000000000000000000000000000000000000000000000ccee0000ccee0000000000000000000000000000000000000000000000000000ccceccceccceccce000000000000000000000000000000000000000000000000ccccffffffffffff000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffffcccccccc
  | 2, 14 => 0xccffccffccffccff000000000000000000000000000000000000000000000000ccfeccfeccfeccfe000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceeeeeecceeeeee000000000000000000000000000000000000000000000000cceecceeeeeeeeee000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000cceecceecccccccc000000000000000000000000000000000000000000000000cceeccee00aa00aa
  | 2, 15 => 0xcecececeeeeeeeee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000cececececccccccc000000000000000000000000000000000000000000000000cececece0a0a0a0a000000000000000000000000000000000000000000000000cececece00000000000000000000000000000000000000000000000000000000cececccccececccc000000000000000000000000000000000000000000000000cece0a0acece0a0a000000000000000000000000000000000000000000000000cece0000cece0000
  | 3, 0 => 0xdddddddddddddddd000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcecfcecfcecfce000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000ceeeceeeceeeceee000000000000000000000000000000000000000000000000ceceeeeececeeeee
  | 3, 1 => 0xe0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000e0e0e0e0a0a0a0a0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000e000e000e000e000
  | 3, 2 => 0xeaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0eee0eee0eee0ee
  | 3, 3 => 0xececececa0a0a0a0000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeeeaeeeaeeeaee000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 3, 4 => 0xee00ee00aa00aa00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000eceeeceeeceeecee000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc
  | 3, 5 => 0xeeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ee0eee0eee0eee0e000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00cc00cc00
  | 3, 6 => 0xeecceeccaa00aa00000000000000000000000000000000000000000000000000eecceecc00000000000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000eeaeeeaeeeaeeeae000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00
  | 3, 7 => 0xeeee0000aaaa0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000eeceeeceeeceeece000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc
  | 3, 8 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000eecc0000000000000000000000000000000000000000000000000000eeee0000eeaa0000000000000000000000000000000000000000000000000000eeee0000ee000000000000000000000000000000000000000000000000000000eeee0000ecec0000000000000000000000000000000000000000000000000000eeee0000eaea0000000000000000000000000000000000000000000000000000eeee0000e0e00000000000000000000000000000000000000000000000000000eeee0000cccc0000
  | 3, 9 => 0xeeee8888eeee8888000000000000000000000000000000000000000000000000eeee4444eeee4444000000000000000000000000000000000000000000000000eeee2222eeee2222000000000000000000000000000000000000000000000000eeee0e0eeeee0e0e000000000000000000000000000000000000000000000000eeee00eeeeee00ee000000000000000000000000000000000000000000000000eeee0000ffffffff000000000000000000000000000000000000000000000000eeee0000ffff0000000000000000000000000000000000000000000000000000eeee0000eeeeeeee
  | 3, 10 => 0xeeeeaaaaeaeaaaaa000000000000000000000000000000000000000000000000eeeeaaaae0e0a0a0000000000000000000000000000000000000000000000000eeeeaaaacccc8888000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeeeaa00eeeeaa00000000000000000000000000000000000000000000000000eeeea0a0eeeea0a0
  | 3, 11 => 0xeeeeaaaaffffaaaa000000000000000000000000000000000000000000000000eeeeaaaaeeeeeeee000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaeeee0000000000000000000000000000000000000000000000000000eeeeaaaaeeccaa00000000000000000000000000000000000000000000000000eeeeaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeeeaaaaee00aa00000000000000000000000000000000000000000000000000eeeeaaaaececa0a0
  | 3, 12 => 0xeeeeccccaaaa8888000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000eeeecc00eeeecc00000000000000000000000000000000000000000000000000eeeec0c0eeeec0c0000000000000000000000000000000000000000000000000eeeeaeaeeeeeaeae000000000000000000000000000000000000000000000000eeeeaaeeeeeeaaee000000000000000000000000000000000000000000000000eeeeaaaaffffffff
  | 3, 13 => 0xeeeecccceeee0000000000000000000000000000000000000000000000000000eeeecccceecccccc000000000000000000000000000000000000000000000000eeeecccceeaacc00000000000000000000000000000000000000000000000000eeeeccccee00cc00000000000000000000000000000000000000000000000000eeeeccccececcccc000000000000000000000000000000000000000000000000eeeecccceaeac0c0000000000000000000000000000000000000000000000000eeeecccce0e0c0c0000000000000000000000000000000000000000000000000eeeecccccccccccc
  | 3, 14 => 0xeeeee0e000000000000000000000000000000000000000000000000000000000eeeee000eeeee000000000000000000000000000000000000000000000000000eeeececeeeeecece000000000000000000000000000000000000000000000000eeeecceeeeeeccee000000000000000000000000000000000000000000000000eeeeccccffffffff000000000000000000000000000000000000000000000000eeeeccccffffcccc000000000000000000000000000000000000000000000000eeeecccceeeeeeee000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | 3, 15 => 0xeeeeeaeaaaaaaaaa000000000000000000000000000000000000000000000000eeeeeaea00000000000000000000000000000000000000000000000000000000eeeeeaaaeeeeeaaa000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeee0e0eeee0000000000000000000000000000000000000000000000000000eeeee0e0e0e0e0e0000000000000000000000000000000000000000000000000eeeee0e0ccccc0c0000000000000000000000000000000000000000000000000eeeee0e0aaaaa0a0
  | 4, 0 => 0xeeeeececcccccccc000000000000000000000000000000000000000000000000eeeeececaaaaa0a0000000000000000000000000000000000000000000000000eeeeecec00000000000000000000000000000000000000000000000000000000eeeeeccceeeeeccc000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeeeaeaeeeeaaaa000000000000000000000000000000000000000000000000eeeeeaeaeaeaeaea000000000000000000000000000000000000000000000000eeeeeaeaccccc0c0
  | 4, 1 => 0xeeeeee00eeee0000000000000000000000000000000000000000000000000000eeeeee00ee00ee00000000000000000000000000000000000000000000000000eeeeee00cccccc00000000000000000000000000000000000000000000000000eeeeee00aaaaaa00000000000000000000000000000000000000000000000000eeeeee0000000000000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeececeeeecccc000000000000000000000000000000000000000000000000eeeeecececececec
  | 4, 2 => 0xeeeeeecc00000000000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeaacccccc00000000000000000000000000000000000000000000000000eeeeeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeaa00000000000000000000000000000000000000000000000000000000eeeeee00eeeeee00
  | 4, 3 => 0xeeeeeeeceeeeeeec000000000000000000000000000000000000000000000000eeeeeeeaeeeeeeea000000000000000000000000000000000000000000000000eeeeeee0eeeeeee0000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeecceeeecccc000000000000000000000000000000000000000000000000eeeeeecceecceecc000000000000000000000000000000000000000000000000eeeeeecccccccccc000000000000000000000000000000000000000000000000eeeeeeccaaaaaa00
  | 4, 4 => 0xeeeeeeeea0a0a0a0000000000000000000000000000000000000000000000000eeeeeeee88888888000000000000000000000000000000000000000000000000eeeeeeee44444444000000000000000000000000000000000000000000000000eeeeeeee22222222000000000000000000000000000000000000000000000000eeeeeeee0e0e0e0e000000000000000000000000000000000000000000000000eeeeeeee00ee00ee000000000000000000000000000000000000000000000000eeeeeeee0000eeee000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 4, 5 => 0xeeeeeeeecc00cc00000000000000000000000000000000000000000000000000eeeeeeeec0c0c0c0000000000000000000000000000000000000000000000000eeeeeeeeaeaeaeae000000000000000000000000000000000000000000000000eeeeeeeeaaeeaaee000000000000000000000000000000000000000000000000eeeeeeeeaaaaeeee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeeeaaaa0000000000000000000000000000000000000000000000000000eeeeeeeeaa00aa00
  | 4, 6 => 0xeeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeee0e00000000000000000000000000000000000000000000000000000eeeeeeeee000e000000000000000000000000000000000000000000000000000eeeeeeeecececece000000000000000000000000000000000000000000000000eeeeeeeecceeccee000000000000000000000000000000000000000000000000eeeeeeeecccceeee000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeecccc0000
  | 4, 7 => 0xeeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeee000000000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeececcccc000000000000000000000000000000000000000000000000eeeeeeeeeccceccc000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeeeaeaaaaa000000000000000000000000000000000000000000000000eeeeeeeeeaaaeaaa
  | 4, 8 => 0xeeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec000000000000000000000000000000000000000000000000eeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeecccccc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeaaaaaa
  | 4, 9 => 0xeeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeeeee00000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa
  | 4, 10 => 0xeeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeffffeeee000000000000000000000000000000000000000000000000eeeeeeeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeefefefefe000000000000000000000000000000000000000000000000eeeeeeeeefefefef000000000000000000000000000000000000000000000000eeeeeeeeeeffeeff000000000000000000000000000000000000000000000000eeeeeeeeeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 4, 11 => 0xeeeeffffaaaaffff000000000000000000000000000000000000000000000000eeeeffffaaaaaaaa000000000000000000000000000000000000000000000000eeeeffff0000ffff000000000000000000000000000000000000000000000000eeeeffff00000000000000000000000000000000000000000000000000000000eeeeffeeeeeeffee000000000000000000000000000000000000000000000000eeeefefeeeeefefe000000000000000000000000000000000000000000000000eeeeefefeeeeefef000000000000000000000000000000000000000000000000eeeeeeffeeeeeeff
  | 4, 12 => 0xefeeefeeefeeefee000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eefeeefeeefeeefe000000000000000000000000000000000000000000000000eeeeffffffffffff000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeffffeeeeeeee000000000000000000000000000000000000000000000000eeeeffffccccffff000000000000000000000000000000000000000000000000eeeeffffcccccccc
  | 4, 13 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f050f050f050f050000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000f010f010f010f010000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef
  | 4, 14 => 0xf0f0f000f000f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 4, 15 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0e0f0f0f0e0000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000
  | 5, 0 => 0xf0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0e0f0e0000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0
  | 5, 1 => 0xf0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 5, 2 => 0xf0fcf0fcf0f0f0f0000000000000000000000000000000000000000000000000f0fcf0f0f0fcf0f0000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0faf0faf0f0f0f0000000000000000000000000000000000000000000000000f0faf0f0f0faf0f0000000000000000000000000000000000000000000000000f0f4f0f4f0f4f0f4000000000000000000000000000000000000000000000000f0f2f0f2f0f2f0f2000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 5, 3 => 0xf0fef0fef0fef0fe000000000000000000000000000000000000000000000000f0fef0fef0fcf0fc000000000000000000000000000000000000000000000000f0fef0fef0faf0fa000000000000000000000000000000000000000000000000f0fef0fef0f0f0f0000000000000000000000000000000000000000000000000f0fef0fcf0fef0fc000000000000000000000000000000000000000000000000f0fef0faf0fef0fa000000000000000000000000000000000000000000000000f0fef0f0f0fef0f0000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc
  | 5, 4 => 0xf500f500f500f500000000000000000000000000000000000000000000000000f4f4f4f4f4f4f4f4000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f100f100f100f100000000000000000000000000000000000000000000000000f0fff0fff0fff0ff
  | 5, 5 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 5, 6 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000
  | 5, 7 => 0xfafaf0f0aaaa0000000000000000000000000000000000000000000000000000fafaf0f000000000000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000
  | 5, 8 => 0xfafafafa00000000000000000000000000000000000000000000000000000000fafafaf0fafafaf0000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0f0f00000
  | 5, 9 => 0xfafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa
  | 5, 10 => 0xfc00fc00fc00fc00000000000000000000000000000000000000000000000000fafefafefafefafe000000000000000000000000000000000000000000000000fafafffffafaffff000000000000000000000000000000000000000000000000fafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000
  | 5, 11 => 0xfcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfcccf000f000000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000fcccf000fcccf000000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fccc0000fccc0000
  | 5, 12 => 0xfcfccccccccccccc000000000000000000000000000000000000000000000000fcfccccc00000000000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000fcfc0000cccc0000000000000000000000000000000000000000000000000000fcfc000000000000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 5, 13 => 0xfcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f00000000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000fcfcf0f000000000000000000000000000000000000000000000000000000000fcfcececfcfcecec000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcccccf0f00000
  | 5, 14 => 0xfcfcfcfcecececec000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00000000000000000000000000000000000000000000000000fcfcf8f8fcfcf8f8
  | 5, 15 => 0xfcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00000000000000000000000000000000000000000000000000fcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0
  | 6, 0 => 0xfeee0000feee0000000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfefcfefcfefcfe000000000000000000000000000000000000000000000000fcfcfffffcfcffff000000000000000000000000000000000000000000000000fcfcfcfcffffffff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 6, 1 => 0xfeeefeeeaaaaaaaa000000000000000000000000000000000000000000000000feeefeee00000000000000000000000000000000000000000000000000000000feeefcccfeeefccc000000000000000000000000000000000000000000000000feeefaaafeeefaaa000000000000000000000000000000000000000000000000feeef000feeef000000000000000000000000000000000000000000000000000feeeeeeefeeeeeee000000000000000000000000000000000000000000000000feeeccccfeeecccc000000000000000000000000000000000000000000000000feeeaaaafeeeaaaa
  | 6, 2 => 0xfefafefafefafefa000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeefcccfccc000000000000000000000000000000000000000000000000feeefeeefaaafaaa000000000000000000000000000000000000000000000000feeefeeef000f000000000000000000000000000000000000000000000000000feeefeeeeeeeeeee000000000000000000000000000000000000000000000000feeefeeecccccccc
  | 6, 3 => 0xfefe0000fcfc0000000000000000000000000000000000000000000000000000fefe0000fafa0000000000000000000000000000000000000000000000000000fefe0000f0f00000000000000000000000000000000000000000000000000000fefe0000eeee0000000000000000000000000000000000000000000000000000fefe0000cccc0000000000000000000000000000000000000000000000000000fefe0000aaaa0000000000000000000000000000000000000000000000000000fefe000000000000000000000000000000000000000000000000000000000000fefcfefcfefcfefc
  | 6, 4 => 0xfefecccc00000000000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefeaaaafcfc0000000000000000000000000000000000000000000000000000fefeaaaafafaaaaa000000000000000000000000000000000000000000000000fefeaaaaeeeeaaaa000000000000000000000000000000000000000000000000fefeaaaaaaaaaaaa000000000000000000000000000000000000000000000000fefeaaaa00000000000000000000000000000000000000000000000000000000fefe0000fefe0000
  | 6, 5 => 0xfefeeeeecccccccc000000000000000000000000000000000000000000000000fefeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fefeeeee00000000000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefeccccfcfccccc000000000000000000000000000000000000000000000000fefeccccfafa0000000000000000000000000000000000000000000000000000fefecccceeeecccc000000000000000000000000000000000000000000000000fefecccccccccccc
  | 6, 6 => 0xfefef0f0f0f00000000000000000000000000000000000000000000000000000fefef0f0eeee0000000000000000000000000000000000000000000000000000fefef0f000000000000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeefcfccccc000000000000000000000000000000000000000000000000fefeeeeefafaaaaa000000000000000000000000000000000000000000000000fefeeeeef0f00000000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee
  | 6, 7 => 0xfefefafaeeeeaaaa000000000000000000000000000000000000000000000000fefefafacccc0000000000000000000000000000000000000000000000000000fefefafaaaaaaaaa000000000000000000000000000000000000000000000000fefefafa00000000000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefef0f0fcfcf0f0000000000000000000000000000000000000000000000000fefef0f0fafaf0f0000000000000000000000000000000000000000000000000fefef0f0f0f0f0f0
  | 6, 8 => 0xfefefcfceeeecccc000000000000000000000000000000000000000000000000fefefcfccccccccc000000000000000000000000000000000000000000000000fefefcfcaaaa0000000000000000000000000000000000000000000000000000fefefcfc00000000000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefefafafcfcf0f0000000000000000000000000000000000000000000000000fefefafafafafafa000000000000000000000000000000000000000000000000fefefafaf0f0f0f0
  | 6, 9 => 0xfefefeeefefefeee000000000000000000000000000000000000000000000000fefefeccfefefecc000000000000000000000000000000000000000000000000fefefeaafefefeaa000000000000000000000000000000000000000000000000fefefe00fefefe00000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefefcfcfcfcfcfc000000000000000000000000000000000000000000000000fefefcfcfafaf0f0000000000000000000000000000000000000000000000000fefefcfcf0f0f0f0
  | 6, 10 => 0xfefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefefcfefefefc000000000000000000000000000000000000000000000000fefefefafefefefa000000000000000000000000000000000000000000000000fefefef0fefefef0
  | 6, 11 => 0xfefefefefefafefa000000000000000000000000000000000000000000000000fefefefefef0fef0000000000000000000000000000000000000000000000000fefefefefeeefeee000000000000000000000000000000000000000000000000fefefefefeccfecc000000000000000000000000000000000000000000000000fefefefefeaafeaa000000000000000000000000000000000000000000000000fefefefefe00fe00000000000000000000000000000000000000000000000000fefefefefcfcfcfc000000000000000000000000000000000000000000000000fefefefefafafafa
  | 6, 12 => 0xfefefefefefefcfc000000000000000000000000000000000000000000000000fefefefefefefafa000000000000000000000000000000000000000000000000fefefefefefef0f0000000000000000000000000000000000000000000000000fefefefefefeeeee000000000000000000000000000000000000000000000000fefefefefefecccc000000000000000000000000000000000000000000000000fefefefefefeaaaa000000000000000000000000000000000000000000000000fefefefefefe0000000000000000000000000000000000000000000000000000fefefefefefcfefc
  | 6, 13 => 0xff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefffffefeffff000000000000000000000000000000000000000000000000fefefefeffffffff000000000000000000000000000000000000000000000000fefefefefefefefe
  | 6, 14 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fe00ff00fe00000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00f000ff000000000000000000000000000000000000000000000000000000ff00f000f000f000
  | 6, 15 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fe00fe00000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 7, 0 => 0xff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00
  | 7, 1 => 0xff0cff00ff0cff00000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff0aff0aff00ff00000000000000000000000000000000000000000000000000ff0aff00ff0aff00000000000000000000000000000000000000000000000000ff04ff04ff04ff04000000000000000000000000000000000000000000000000ff02ff02ff02ff02000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff0fff00ff0f
  | 7, 2 => 0xff0eff0eff0cff0c000000000000000000000000000000000000000000000000ff0eff0eff0aff0a000000000000000000000000000000000000000000000000ff0eff0eff00ff00000000000000000000000000000000000000000000000000ff0eff0cff0eff0c000000000000000000000000000000000000000000000000ff0eff0aff0eff0a000000000000000000000000000000000000000000000000ff0eff00ff0eff00000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ff0cff0cff00ff00
  | 7, 3 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff44ff44ff44ff44000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0eff0eff0eff0e
  | 7, 4 => 0xffaaaaaaff000000000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffaa0000aaaa0000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 7, 5 => 0xffaaff00ff000000000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000ffaaff0000000000000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaacc88ffaacc88000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 7, 6 => 0xffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaffa0ffaaffa0000000000000000000000000000000000000000000000000ffaaff88ffaaff88000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00
  | 7, 7 => 0xffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0
  | 7, 8 => 0xffcc0000ff000000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffcc000000000000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaeffaeffaeffae000000000000000000000000000000000000000000000000ffaaffffffaaffff000000000000000000000000000000000000000000000000ffaaffaaffffffff000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 7, 9 => 0xffccf0c0ffccf0c0000000000000000000000000000000000000000000000000ffcceeccffcceecc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffccccccff000000000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcccccc00000000000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffcc0000ffcc0000
  | 7, 10 => 0xffccffc0ffccffc0000000000000000000000000000000000000000000000000ffccff88ffccff88000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccff00ff000000000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffccff0000000000000000000000000000000000000000000000000000000000ffccfcccffccfccc
  | 7, 11 => 0xffccffccff88ff88000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffccf0c0f0c0000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffccaa88aa88000000000000000000000000000000000000000000000000ffccffcc00000000
  | 7, 12 => 0xffceffceffceffce000000000000000000000000000000000000000000000000ffccffffffccffff000000000000000000000000000000000000000000000000ffccffccffffffff000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccffcc0000000000000000000000000000000000000000000000000000ffccffccffc0ffc0
  | 7, 13 => 0xffee0000ff000000000000000000000000000000000000000000000000000000ffee0000eeee0000000000000000000000000000000000000000000000000000ffee0000cccc0000000000000000000000000000000000000000000000000000ffee0000aaaa0000000000000000000000000000000000000000000000000000ffee000000000000000000000000000000000000000000000000000000000000ffecffecffecffec000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0
  | 7, 14 => 0xffeeaaaaffcc0000000000000000000000000000000000000000000000000000ffeeaaaaffaaaaaa000000000000000000000000000000000000000000000000ffeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffeeaaaa00000000000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffee0000ffcc0000000000000000000000000000000000000000000000000000ffee0000ffaa0000
  | 7, 15 => 0xffeeeeee00000000000000000000000000000000000000000000000000000000ffeeccccffeecccc000000000000000000000000000000000000000000000000ffeeccccffcccccc000000000000000000000000000000000000000000000000ffeeccccffaa0000000000000000000000000000000000000000000000000000ffeecccceeeecccc000000000000000000000000000000000000000000000000ffeecccccccccccc000000000000000000000000000000000000000000000000ffeecccc00000000000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa
  | 8, 0 => 0xffeef0e0ffeef0e0000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeffcccccc000000000000000000000000000000000000000000000000ffeeeeeeffaaaaaa000000000000000000000000000000000000000000000000ffeeeeeeff000000000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffeeeeeecccccccc000000000000000000000000000000000000000000000000ffeeeeeeaaaaaaaa
  | 8, 1 => 0xffeeff00ffaaff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00000000000000000000000000000000000000000000000000ffeeff00ff000000000000000000000000000000000000000000000000000000ffeeff00eeee0000000000000000000000000000000000000000000000000000ffeeff0000000000000000000000000000000000000000000000000000000000ffeefeeeffeefeee000000000000000000000000000000000000000000000000ffeefcecffeefcec000000000000000000000000000000000000000000000000ffeefaeaffeefaea
  | 8, 2 => 0xffeeffaaffaaffaa000000000000000000000000000000000000000000000000ffeeffaaff00ff00000000000000000000000000000000000000000000000000ffeeffaaeeeeaaaa000000000000000000000000000000000000000000000000ffeeffaacccc0000000000000000000000000000000000000000000000000000ffeeffaaaaaaaaaa000000000000000000000000000000000000000000000000ffeeffaa00000000000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ffccff00
  | 8, 3 => 0xffeeffccffaaff00000000000000000000000000000000000000000000000000ffeeffccff00ff00000000000000000000000000000000000000000000000000ffeeffcceeeecccc000000000000000000000000000000000000000000000000ffeeffcccccccccc000000000000000000000000000000000000000000000000ffeeffccaaaa0000000000000000000000000000000000000000000000000000ffeeffcc00000000000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeeffaaffccff00
  | 8, 4 => 0xffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffeeffecffeeffec000000000000000000000000000000000000000000000000ffeeffeaffeeffea000000000000000000000000000000000000000000000000ffeeffe0ffeeffe0000000000000000000000000000000000000000000000000ffeeffccffeeffcc000000000000000000000000000000000000000000000000ffeeffccffccffcc
  | 8, 5 => 0xffeeffeeffccffcc000000000000000000000000000000000000000000000000ffeeffeeffaaffaa000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeefeeefeee000000000000000000000000000000000000000000000000ffeeffeefcecfcec000000000000000000000000000000000000000000000000ffeeffeefaeafaea000000000000000000000000000000000000000000000000ffeeffeef0e0f0e0000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee
  | 8, 6 => 0xffeeffeeffeeff00000000000000000000000000000000000000000000000000ffeeffeeffeeeeee000000000000000000000000000000000000000000000000ffeeffeeffeecccc000000000000000000000000000000000000000000000000ffeeffeeffeeaaaa000000000000000000000000000000000000000000000000ffeeffeeffee0000000000000000000000000000000000000000000000000000ffeeffeeffecffec000000000000000000000000000000000000000000000000ffeeffeeffeaffea000000000000000000000000000000000000000000000000ffeeffeeffe0ffe0
  | 8, 7 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffffffeeffff000000000000000000000000000000000000000000000000ffeeffeeffffffff000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffeeffcc000000000000000000000000000000000000000000000000ffeeffeeffeeffaa
  | 8, 8 => 0xfffaaaaafffaaaaa000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00
  | 8, 9 => 0xfffafffa00000000000000000000000000000000000000000000000000000000fffafff0fffafff0000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000fffaff00ff00ff00000000000000000000000000000000000000000000000000fffafafafffafafa000000000000000000000000000000000000000000000000fffaf0f0fffaf0f0000000000000000000000000000000000000000000000000fffaf0f0f0f0f0f0
  | 8, 10 => 0xfffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafff0fff0000000000000000000000000000000000000000000000000fffafffaffaaffaa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa
  | 8, 11 => 0xfffcfff0fffcfff0000000000000000000000000000000000000000000000000fffcffccfffcffcc000000000000000000000000000000000000000000000000fffcff00fffcff00000000000000000000000000000000000000000000000000fffcff00ff00ff00000000000000000000000000000000000000000000000000fffcfcfcfffcfcfc000000000000000000000000000000000000000000000000fffcf0f0fffcf0f0000000000000000000000000000000000000000000000000fffcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fffcccccfffccccc
  | 8, 12 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcfff0fff0000000000000000000000000000000000000000000000000fffcfffcffccffcc000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcfcfcfcfc000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcfffc00000000
  | 8, 13 => 0xfffe0000ffee0000000000000000000000000000000000000000000000000000fffe0000ffcc0000000000000000000000000000000000000000000000000000fffe0000ffaa0000000000000000000000000000000000000000000000000000fffe0000ff000000000000000000000000000000000000000000000000000000fffe0000fefe0000000000000000000000000000000000000000000000000000fffe0000fcfc0000000000000000000000000000000000000000000000000000fffe0000fafa0000000000000000000000000000000000000000000000000000fffe0000f0f00000
  | 8, 14 => 0xfffef0f000000000000000000000000000000000000000000000000000000000fffeeeeefffeeeee000000000000000000000000000000000000000000000000fffeccccfffecccc000000000000000000000000000000000000000000000000fffeaaaafffeaaaa000000000000000000000000000000000000000000000000fffe0000fffe0000000000000000000000000000000000000000000000000000fffe0000fffc0000000000000000000000000000000000000000000000000000fffe0000fffa0000000000000000000000000000000000000000000000000000fffe0000fff00000
  | 8, 15 => 0xfffefefefffefefe000000000000000000000000000000000000000000000000fffefefe00000000000000000000000000000000000000000000000000000000fffefcfcfffefcfc000000000000000000000000000000000000000000000000fffefcfc00000000000000000000000000000000000000000000000000000000fffefafafffefafa000000000000000000000000000000000000000000000000fffefafa00000000000000000000000000000000000000000000000000000000fffef0f0fffef0f0000000000000000000000000000000000000000000000000fffef0f0f0f0f0f0
  | 9, 0 => 0xfffeffee00000000000000000000000000000000000000000000000000000000fffeffccfffeffcc000000000000000000000000000000000000000000000000fffeffcc00000000000000000000000000000000000000000000000000000000fffeffaafffeffaa000000000000000000000000000000000000000000000000fffeffaa00000000000000000000000000000000000000000000000000000000fffeff00fffeff00000000000000000000000000000000000000000000000000fffeff00ff00ff00000000000000000000000000000000000000000000000000fffeff0000000000
  | 9, 1 => 0xfffefffe00000000000000000000000000000000000000000000000000000000fffefffcfffefffc000000000000000000000000000000000000000000000000fffefffc00000000000000000000000000000000000000000000000000000000fffefffafffefffa000000000000000000000000000000000000000000000000fffefffa00000000000000000000000000000000000000000000000000000000fffefff0fffefff0000000000000000000000000000000000000000000000000fffefff000000000000000000000000000000000000000000000000000000000fffeffeefffeffee
  | 9, 2 => 0xfffefffeff00ff00000000000000000000000000000000000000000000000000fffefffefefefefe000000000000000000000000000000000000000000000000fffefffefcfcfcfc000000000000000000000000000000000000000000000000fffefffefafafafa000000000000000000000000000000000000000000000000fffefffef0f0f0f0000000000000000000000000000000000000000000000000fffefffeeeeeeeee000000000000000000000000000000000000000000000000fffefffecccccccc000000000000000000000000000000000000000000000000fffefffeaaaaaaaa
  | 9, 3 => 0xffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe000000000000000000000000000000000000000000000000fffefffefffcfffc000000000000000000000000000000000000000000000000fffefffefffafffa000000000000000000000000000000000000000000000000fffefffefff0fff0000000000000000000000000000000000000000000000000fffefffeffeeffee000000000000000000000000000000000000000000000000fffefffeffccffcc000000000000000000000000000000000000000000000000fffefffeffaaffaa
  | 9, 4 => 0xffff0000fefe0000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000
  | 9, 5 => 0xffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffee0000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000
  | 9, 6 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff
  | 9, 7 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 9, 8 => 0xffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc
  | 9, 9 => 0xfffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000ffffeeeeffffaaaa
  | 9, 10 => 0xfffffefefffffefe000000000000000000000000000000000000000000000000fffffefe00000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000
  | 9, 11 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000
  | 9, 12 => 0xffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000f0f000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000ffffffee00000000
  | 9, 13 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff
  | 9, 14 => 0xffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 9, 15 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeecccc000000000000000000000000000000000000000000000000ffffffffeeeeaaaa000000000000000000000000000000000000000000000000ffffffffeeee0000
  | 10, 0 => 0xffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa
  | 10, 1 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x9c91b5359c8f8e69ace56c804d67361f7a8b39c91ad359c687089f4e7246a4d672b5b835339c91a1359ce46e0c80e4fb8466e72b63f26b395b1e9359cad6f6cd4e7246c4d6739234a6b3
  | 2, 0, 1 => 0x95b1dd359c9f81aa2ce723f24ee739239a6b393edfd9c1ca4708cd4e56c8d4d672b642a6b38d8dd9459cad9129ace724714d672a205a8b38eee11399ce48dc9ace7246f4d672b605a823
  | 2, 0, 2 => 0x12b612a7739c91c9359c9f81ca18e56c8b4d673923826b395b23d359ce46e4c74e4036c5167339c231d395b21d359cad8f89ace723ef4f272b641a6b3
  | 3, 0, 0 => 0x9c91cdc226f4948e113ea3749c92b5ca28b49c92b64aa6b4948e113e9d7493ee11768e449c927a39a6b495b1f1c228b49c933dc232049b10e9b628b495b20dc228b4950dd9459f0495b23e2b26b493ee1143220495b1ddc228b49c91cd359564
  | 3, 0, 1 => 0x9c92b63aa6b499ce1139a3149c92b5c229a49c8db1a628b49b0db13ca50494ee11a9a8b499ce1139a0349c8db13c9c7495b21dc228b49c92a20728b49b0db145a5049a4e119028b49c92b64a26b499f2b5c2353493edfd45a49493ee11431c74
  | 3, 0, 2 => 0x93edfd459e8493ee1143248495adeda9a8b49b0fc9c228b4957095c228b4948e113ea3d49c92b64ba6b49c9209b628b4950dd9412504948e113e9f049c92b64c26b493edc545a5049b12b616a8b493f0cdc228b493edfd459f049c92b6073384
  | 3, 0, 3 => 0x9c92b639a6b493ee114322a49c91cde026b4950dd945a31495aed17a26b4948e11ab27d495af6163a6b495b23dc228b493edfd4325049c91cdb426b49c91cdc226b49c91cd69a6b495b23d45a6b4948e11758e449c92b5bdb3b499ce1139a204
  | 3, 0, 4 => 0x93edfd45a4749c92b5cb28b495b095c2282495b23e22a6b499ce11399c749b0db1459f049c92b61d277495add9a9a6b49c91cd8026b49c91c9c228b495add941220495add9ad28b49b12b60728b49c9365f928b495b22dc228b49c91c1c228b4
  | 3, 0, 5 => 0x9b8fc9c228b49c92b64d26b49c92b64e26b4950dd945a2049c91b1c228b49c91a5c228b4948e113e9c149c8e917226b49c90f5359c7495b23d3595649c91cd358e4493ee11431dd49ff2b5c233549b0db145a1949510a1bb28b49c8db13ca104
  | 3, 0, 6 => 0x95b23dc226f49c92b64ea6b493ee11b22864950dd945a434a092b605a8b493edfd45a314951095c228b49c8dcd9028b49c92b64526b493edfd459d349c91ce1d26b495b1e9c228b495b27a47a6b49c8dc9399c7494ae11a9a8b49c92b5c9a8b4
  | 3, 0, 7 => 0x9c92b5c928b4950f45458e4495b1f9c228b49c91cd6ba8b493ee11431be49c8fc9c227b49c936df7a8b49c91cd35a5049c91cdc2271495b10935a204950dd9459c7493ee11b428649c92b649a6b4948e113ea314946e113ea5049bcfc9c228b4
  | 3, 0, 8 => 0x948e113ea2049c91cdc2270499d2b5c235749c92b5d82ee49c92b64826b499ce1139a2a4948e113e9eb493edfd45a2049c92b64ca6b49c92b5b42a1495b181358cf49b0e8d459564948ded3ea5049c92b64da6b495b24dc227d495adf9a9a8b4
  | 3, 0, 9 => 0x948e113e9c749c91a9c228b499ce11718e4493ef51430e4493f0e9c2286499ce11399dd493edfd459c749c91a1c228b49c92b63fa6b49c92b5c229d49c8dd59028b49b0db145a3149c92b61d26c49c92b5c229e49c8f215ba6b49ace119028b4
  | 3, 0, 10 => 0x95b23d8026b495adf5a9a8b49c91cd5528b495b095c228349c92b5b836849c92b608a82493ee1143250495b23de026b495aded3ea37495b23db426b49c91adc228b499ce11399ff495b23dc226b495b13d3594149c92b5b9357495b23d69a6b4
  | 3, 0, 11 => 0x9b0db145a1249c92a208a8b49c92b640a8b4950dd9459dd495b23d358e449c92b5c229f49c92b5caa8b49c92b5c229c49c92b5cba8b499ce11b4273499ce115b15649b0db145a2049b32b612a8b49c91cdf226b4a1327e0728b4950dd945a2a4
  | 3, 0, 12 => 0x9c91ce33a6b49c92b5c229949c92b64f26b495b23e1d26b400139239a6b391f1cdc228b493edfd45a48495b201c228b493ee116015649c92b64126b49b0db1459c74950dd9459c4495b0a5c227d49b0f1d458e449c92b616a7949c92b63c3844
  | 3, 0, 13 => 0x948e113ea2a4950dd9b428b499d0e9c227349b1019b628b495b23d35a50495b23dc227149c8fc9c227c49c91b5c228b49c8fc9c227949c91cd8228b493edfd45a2a49c8fc939a6b493ee1143249495b25dbb28b495add94123f49c92b5c229b4
  | 3, 0, 14 => 0x99ce1139a5049c0fc9c228b49c91b9c228b49c91ce2b26b49c91bdc228b4950dd945a41493ee11431f04950dd945a3f493edfd459dd49c91193592849c91e5c227349c92b60728b495b0953ea6b4955095c228b495b23d6ba8b49c92b64226b4
  | 3, 0, 15 => 0x93ede945a5049a8e119028b495b095c228549c8fc9c227a49c91c5c228b49c9345c231d495b23dc227049c92b63ea6b499ce11399f7499ce1139a0749c915d358b649c9291c233b49b0db145a1649b0db145a0b4948e11a9a8b4948e113e9dd4
  | 3, 1, 0 => 0x99ce1139a0a49b0db145a10493f0d9bfa8b495b235c228b4946dd945a5049510e9bb28b49c92b648a6b493edfdb428b493ef4d458e449b0db145a2a493ee11431e8495b095c2284495b215c228b493eebd45956495b225c228b499ce119028b4
  | 3, 1, 1 => 0x9c901dc22734950dd945a5049b0db1459dd4953095c228b495b23d5528b49c92b5ea2c1493ee11b0a8b49c8dc99028b49b0db145a1c493edfd60956499cdc939a504996db145a504948e11b427d4a1327dc233849c8dd19028b493edfd459be4
  | 3, 1, 2 => 0x99ce11399f049c92b5cc28b49c8dc9399fc493f0e9bfa8b49c92b64726b49c8db19026b49c92b64b26b4948e115f156493ee11432474950dd9459ee494ce11a9a8b499ce119a27349c92b64326b495adf1a9a8b495b23df226b499ce11399fc4
  | 3, 1, 3 => 0x93ee1140a5049c92b64926b493edfd770e4495b23e33a6b49c91cdc228b49490e9c227d493ee1143231495aded3ea2049b0db1b428b49c9291c2338493ee113c25040012b647a6b393ee11431d349c91cd45a6b4948e113ea3a49c92b64626b4
  | 3, 1, 4 => 0x950dd9459da4996e1139a50499d2b5c233849c92b63a26b493eec14315649c92b63da6b49c92b63ca6b4948e113ea5049c92b63b26b49c91ce22a6b4950eb54595649c92b64426b49c92b5c2338495b23d8228b493edfd45a5049c92b647a6b4
  | 4, 0, 0 => 0x9c9291c228b3bab39256b825169416724bc708a2ce3ace495ae114123159c9291c227d4a0b3926cba45165596724b8708a2ce3ace495ae394597e59c92b620a6b4a0b392543845049416724ad708d5d35ace495ae11ac26b5a1327dc228b37cb339c22732723916724ad708a2cfcace495ae61458565
  | 4, 0, 1 => 0x9c92b5c22f8584b39256b8465aa2d4004e495ae603024ce7089ccab0e459b12b5c228b3e0b27dc22fd5163916724ad93c9acab2ce495ae11458355950dd94595619eb392233845164a16724ad708a35282cde95ae1145a5059ad2b5c228b4a0b39256b845168416724ad708a2d122ce495ae1187a8b5
  | 4, 0, 2 => 0x9c92ddc228b38eb39256c1b708a2d6724aa708a2d282ce48e7159c228b59eb2b5c2353516b39256b8461ca2d6674ad708a2d152ce495ae11459d259c92b5c228b4b4b39256b84664a2d6724ad708a2c1a2ce495ae113ca2a599ce1145a734a0b39256b8451688d6724ad708a2d2f2d0993ee11609565
  | 4, 0, 3 => 0x9c92b622a6b454b39256b844f69416724ad7089e5082ce495ae1145a3059c92b5c228b438b3f256b845169416724ad708a5c722ce49a2e1139a0359c92b5c228b400b39256b845169596804ad708d4d45acda93ee1145a5059c92b62b43a4d6b39256b84626a2d6724bb708a2ce02ce495add545a505
  | 4, 0, 4 => 0x9c9335c22734a0b39256c7d708a2d672457708a2c5b2c9f6f4a2cab0e459c92b61d38450ab36256b845168656724ad708a2ceeace495b061c228b59c92b62fa6b1c8b39256bd45168a96724ad7f0a2d35ace495b081c228b59c92b5c2286440b39256b845167ed6724ca708a2ce3ace495ae11a7a8b5
  | 4, 0, 5 => 0x9c92b5c2357318b39256b846c6a2d6724ad708d3d3cace495ae11459c45a092b5bb2824a0b27dc22862ac2c96724d17089cd18ace495af9165a6b59c92b5c2279438b3926db6c6d0a2d6724ad6faa2d282ce495b0c9c228b599ce115da732acb39256b845167a96724ad7f0e1145aca86ecb4d459565
  | 4, 0, 6 => 0x9c92b5c228b3feb39256c35708a2d6674ad708a2ceeace4950e1145a3159c92b60728b2acb39256b845dc8a96543c06eca2cab2c9f708c01430e459c92b5c22793bab39256b84676a2d6724ad7f4e1145a8009c92b54f83c49c92b5c235d504b39256b846589ad6724ad7c8e3945ace495ae114590f5
  | 4, 0, 7 => 0x9c92b5c235a516b39256b725168a9651b76516558722ce495ae11459d959c92b5c228b3f0b39256c454d67754004d86d8a2d2824e495ae1145a4659c92b5c23264d6b3d656b845167956724ad708d9945ace495b0e9c228459b8e91c228b2acb39256c9e7089bd6724ad708c0d45ace495b15935a505
  | 4, 0, 8 => 0x9ff2b5c227d462b39256b845300956724ad708a2cf12ce495ae11b228b5a1327dea28b1c8b39256b7f5169256724ad708ced39ace495b245c228b59c92b5c228638eb39256b84516409684c9f874e1145ace495ae11a9a6b59c9291c2368516b39256b8450a9416724ad708a09102ce495af51459dd5
  | 4, 0, 9 => 0x9c92b5c22ee3bab39256c14708a2d6724ad826e1145ace495aec145a5059c92b5c226c4a0b39256c564d65056724ad708a0921ace495aded45a31599cdc9399561c8b3926c36c516941665b6c516558722ce495ae118e28b59c92b61d28b310b339c22734a05596674ad708a2cfface495ae11b128b5
  | 4, 0, 10 => 0x9c92b5ea28b19eb39256b846d0a2d6673844e64a0722ca86eca2cab0e459c9291c22c12acb39254c3a708a2d6724ad8bc9ac722ce495ae45458b659c92b5c22844a0b39256b8451687d6724ad718a2cab2cce708add4595659c92b5c228b132b27dbfa8b2ac33d6724ad89e9acab2ce495b059c228b5
  | 4, 0, 11 => 0x9c92b5c228b478b39256bfc708a2d6724ad86ce1145acfd95ae113ea5059c92b5f22771c8b3fe56b7b4fa9416724ad708c3545ace495adc9459dd59c92b5c228b2fab392543b051655964fb8450c548722ce495ae114596e5a092b5bb28b462b4264fb845dc3916724ad83ee1145ad04950dd945a505
  | 4, 0, 12 => 0x9c92b5c22952e4b39256b915164316523844fa55867ace495ae1145a1859c92b62aa6b2acb39256b84672a2d66a4ad708da145ace49a2e1139a2059c92b5c228238eb39256b845168096724ad708a2cdf2ce495affdc228b5a0d2b612b84516b39256b845166016724ad862e1145ad0993ee1145a505
  | 4, 0, 13 => 0x9c92b5e02f44d6b39256b845dc33d6724ad708a2d20ace495ae11459d8593ee11431561c0b392543845168816674ad708da145ace495ae114585959c92b619b84516b39256b7f5167c16724ad708a2d1face495ae11b427959c92b643384516b39256bc05de9ad656c9f708a19282cad91ef91c228b5
  | 4, 0, 14 => 0x9c92a5c228b4a0b39256b6c4f29416724ad6e2a2d282ce495ae11afa8b59c92b622b684d6b39256b815169416724db874db145ace495af5169a8b59c92b616a8b4d6b39256c487085596724ad88e9acab2ce495b021c228b59c92b5c22c12acb39256b845168e564fb7f5a6a2cab2ce495aec1459415
  | 4, 0, 15 => 0x9c92b5c234b4d6b39256c96708a2d67fcad7089f5102ce495aded6115659c9291c22ef1c8b3925438451690d66a3845c8a2c722c9f780dfd4595659c92b5c5300516b39256c2d708a2d6724ad874de545ad0495b0a1bb28b59c92b5c2365516b39256b846aaa2d6724ad708cd945ace495b09d45a6b5
  | 4, 1, 0 => 0x9c92b5bda8b440b39256b846708816673845c8a2c722ce4708db19028b599d2b5c22c12acb36656bb451655966c3a86d8a2cab2ce495ae11b528b59c92b5c2368540b39256bc073aa2d6724ad708c8945acd8790e11458e45948e1169a7d2acb392523845168e96724ad7a8f0145ace495b09dc228b5
  | 4, 1, 1 => 0x9c9299c2368516b2a1ec3845163916724ad6e8da145ace495ae11459fe59c92921d384516b39256c8e708a2d6724ad842a2d35ace49a2e11399c759c92b5c2300546b3d656c25708a2d6724ad762a08ab2ce495ae11772d359b12b5ef28b1c8b27dc22864a03916543b56eca2cab2ce495adf1b428b5
  | 4, 1, 2 => 0x9c92b5c2314516b39256b84642a2d6724ad918e1145ace495b1193595659c92b5c233f516b39256c12708a2d6724ad8a49acab2ce497ce11459c759c92b616384516b291e03844fa55964fb844f0558722ce495ae1145a0c59e72b5c228b440b39256b8451672d6724c7708a2ce3ace495ae11459d15
  | 4, 1, 3 => 0x9c9305c228b37ea00256c8f708a2d2724ad842a2cd2ace495b1513595659c92b5b9368516b39256c565bc9ad6724ad708a54ab2ce495af01c22ee59c92b5f3b8e516b3926db6c5169416724ad708a2cf6ad0495add945a2059c92b616a8b352b39256c21708a2d654376516940ab2ce4950e11459c75
  | 4, 1, 4 => 0x93ee11409561c8b39256c9e6d09ad66c36c516558662ce495b279c226b59c92b5c228b344b36256b845168c5677cad708a2d102ce495ae11459f359c92b64f2d34d6b291c22c75165596724ad81ee1145ace495ae114581c59c92b601384516b39256c3a5169ad6724ad708a605b2ce495ae1145a3a5
  | 4, 1, 5 => 0xa092b5bb28b486b3926cbc851639167fcad7089f4e3ac9f708a18a08e459c92b5c2333516b39256c597083916724ad708a2d0a2ca86eca2c940e459c92b61d384516b41256c25708a2d6724a4708bb8722ce495b199358e4593edfd459561c8b39256b70600391656c8f8cee1145ace495ae11432485
  | 4, 1, 6 => 0x9c92b647b84516b39256b84670a2d6724ad708a60802ce495ae1145a2e59c92b5c233838eb392523845169416724ad93cf0135ac9f708a18ab0b659c92b5c228b3acb39256c567c89ad6724ad708a7c722ce495afc945a6b59c92b5ea28b1c8b39256c92708a2d6724ad708ca945ace49b6db13ca505
  | 4, 1, 7 => 0x9c92b5c228b444b39256b846b6a2d6523844fa558722ce495ae11b426f59c92b64f3004d6b39256b845165e1684c9f708a2d24ace495ae3d458e459c92b5f9384516b3924fbf2708a2d6724ad774c0135ace495b0e939a6b59b0db14595619eb39256b845160b56724ad6f6a2ce3ace495adfd432505
  | 4, 1, 8 => 0xa092b5bb28b38eb3926dcad85aa2d6724ad708a2d222ce495b0e9c227c59c92b5c2286454b33a56c3a708a2d6724cc708a2d282ce495b0e9cca8b5948e1145a7d4a0b36256bba5165596724ad716b4d45ace4950ec54595659c92b644384516b339c23004e63916724ad874e113cad0795b095c228b5
  | 4, 1, 9 => 0x9c92b5f23b0516b39267b844e69416724ad708a2cf92ce495ae1145a5059c92b63db84516b39256c79708a2d6724ad88b0e935ace495ae114895659c92b5cc28b2acb39256c76708a2d6724ad6d8da135ace48e7115c228b5996e11399561c8b39256b845824a16724ad708bb8722ce495b0e9459a95
  | 4, 1, 10 => 0x9c92b5c228b40eb39256b845167b96824ad7a2a2c722ce495aec1459f059c92b62c26b1c8b39257b845169416724ad708a2d252cd86d8b4d4595659f32b5c228b3a4b39256c0e708a2d66c4ad760a2cab2ce495b1d1c228b59c92b628a6b2acb39256be45849ad6724ad708a2c182ce495ae11b3a8b5
  | 4, 1, 11 => 0x9c92b5bfa8b48eb39256b8462aa2d6674ad708bb8722ce495b279358e459c92b5c2308516b35256b845169416724ad8ceac535acce7089ccab0c459c92b5c228b2e0b39256b846d06216724da6d8a2d282ce495ae11459f759c92b611b84516b39256bd5774a2d6724ae708a2d282ce495ae11609245
  | 4, 1, 12 => 0x9c92b5c22863bab36256b845168816724ad708a2d15ace495ae113e25059c9291c228b3aeb33a56b845169416724ad708a2ceaace495b0edc228b59b0f01b628b2acb39256c9f81ca2d6724ad7089e5282ce495ae1145a5559c92b60728b37cb39256b985161816724ad708a2d142ce48e6e11459565
  | 4, 1, 13 => 0x9c92b622a6b4a0b3926dbf2708a2d6724ad708a2d202ce49c2fc9c228b593edfd45a502acb39256bec708a2d6724ad708a2cbface095b0e9c228b59c92b62626b2acb39256bd45dc3916724c4708a2ce3ace4984fc9c228b59c92b5c2282454b4264fb845167c16724ad708a2cfaacad91f159c228b5
  | 4, 1, 14 => 0x9c92b62726b2acb39256b845165c564fb844fa9cd282ce495aa9145a5059c92b5c229f4a0b39256c3a6e4a2d6724ad8ce9ac5b2ce495ae1145a0d59c92b5ea28b4a0b39256c678ac9ad6724a4708a2d1bace495ae114a92859c92b5c2307516b33a56b845167dd6674ad708a2d03ace495ae11459dc5
  | 4, 1, 15 => 0x99d2b5c22734a0b39256b845163fd6724ad708a1d282ce495b0bd459a859c92b5f8384516b3924f473708a2d6724ad70aa2d282ce495ae2d458e459c92b5d43004d6b39256b845169156724ad708a2d0d2ce495ae114596d59c92b5c228b0a4b39256b846705596724ad708a2d29ace495ae119d98f5
  | 4, 2, 0 => 0x9c92b5c228b064b39256b7c5169416724ad7089b5282ce495b255c228b59c92b60d384516b39256b84640a2d67249f708c8145ace495ae11459d75948e113ea502acb39256c3a7089e96724ad8b69ac722c9f6fea2c940e459c92b5c228b38cb39256b84612a2d6724ad88ac5535ace495b27a1d26b5
  | 4, 2, 1 => 0x9c92b5c228b46eb40a56b846a6a2d6724ad708a2d212ce495ae1145a3b59c9321c228b37eb3de56b845168816724a6708a2d282ce495b039458e459c92b5c22ee4a0b39256b845168296724ad708a2ceface495add145a5059b12b5c228b424b379e438451639167c4ad708a2d102ce495ae119da6b5
  | 4, 2, 2 => 0x950dd98028b1c8b39256bb05167a16724ad708a2cbb2ca47089f4940e459c92b5c2327516b39268b844e68a96724ad708d91432c9f6fea2c920e459b12b5c228b38eb39256b7f5168c56724ad708a2cf3ace495b0b5bb28b59b0db1459561c8b27df238450c3916704ad708a2d282ce495ae11411dd5
  | 4, 2, 3 => 0x9c92b5c228b0bab39256b84606a556724d195ae11abace495afd5c228b59c92a1c228b454b3926bb84640a2d6724c1708a2ce3ace495ae11458fc59c92b64a384516b39256b846766256724ad708a2cf02ce495b0bd45a6b59c92b61ea6b4a0b39256b845168216724ad708a2d14ace495adc945a505
  | 4, 2, 4 => 0x9c92b5c227a4a0b4264fb845167a16724ad708a2cfe2cce7089cd280e459c92b617b84516b361b62792ac3916724ad708da0c7ace49b6db1459f059c92b5c228b2fcb39256be45909ad6724ad93c9ad282cce95ae1145a0a59c92b64f3844e2b2b64fb846a6a2d6724cf708adcab2ce495ae114582e5
  | 4, 2, 5 => 0x9c92b5c2300582b39256b845aca616724d07089cd282ce495adc939a50599d2b5b928b4a0b39256b8d5165596724ad708cd145ace495ae11a528b59c92b64f2d7516b39256b845169256724ad80ae1145acee95ae1145a2059cd2b5c228b4a0b39256b846d0a196724ad708a2c84ace495b0c1c228b5
  | 4, 2, 6 => 0x9c92b5e1b91516b39256b845165cd6724ad780b9135ace495ae11b426b59c52b5c228b4a0b39256c634d63916724ad848e1145acd995af61458e459c92b5d8b004d6b40e4fb8451694167fcad7089f5152ce4984e119028b5a1327dc22864a0b39256b8451660d6724ad708a3d282cf295ae1145a205
  | 4, 2, 7 => 0x9c92a1c228b3bab39256bc06d09ad6724ad708d0d45ace49a2e11718e4593edc5459561c8b39256b845166056724ad8eae1145ace495ab4d5395659c9291c228b3e0b33a56b845167f16724ad80ee1145ace499f2b5c236859c92b5bda8b454b39268b844e67756724ad708a2cfd2ce495b10d35a505
  | 4, 2, 8 => 0x9c92b5c2341516b39256be4736a2d6724ad780bd935ad0495add945a2a593ef85c228b1c8b339c22732ac2d96724bc7e4e1145ace495afedc228b59c92b5c228b3b4b39256b845168f96724ad708a2c3cace495ae1194a8b599ce11399411c8b39256bf7708a2d66938456ea2cab2ca8708dd945a505
  | 4, 2, 9 => 0x95b2a1bb28b4a0b39253b846d0a2d6724ad6e4a2d052ce4950e11459c459c9291c228b47ab39256b846d0a09654376504558722ce495ae11459cf59c92b5c228b20cb39256c3c708a2d6724ad708c6545ace495ae11a328b59c92b60728b4a0b39256bf9708a2d6724ad708c6945ace495b261c228b5
  | 4, 2, 10 => 0x9ff2b5c2353516b39256b846aa9ad6724ad93ce11382ce495ae11aba7d59c92b5c22ef596b3fe56b844fa7756724ad708a2cf82ce499ee11720e459c92b5e03004d6b39256b845162356724ad7b0b4d35ace49bafc9c228b59c92b630a6b1c8b361b628b4a05596724ad6fea2d102ca4708bd1458e45
  | 4, 2, 11 => 0x9c92b5c228247eb27dbfa8b2ac2c96724ad708d0945ace495b0b945a6b5952ed1c228b2acb39256bc05f09ad6724ca7e4e1145ace495aded459dd59c92ae1d384516b39256b7b4fa9416694ad708da145ace495ae1145a3859ff39256b84676b39256b84526559684c9f708a2d23ace495ae11802955
  | 4, 2, 12 => 0x9c92b5b928b3f8b39256b845168f56724ad85ce1145ace495ae113c9f059c92b5c228b464b2a1ed37651639164fb7f600a2c722ce495af51458b259c92b63126b1c8b39256b845049056724ad708a2d0eace495ae114596c59c92b64bb84516b339c227326c39166c36c5164a0722ce495af01371565
  | 4, 2, 13 => 0xa0939256c11516b39256bee708a2d6724d1708ad8ab2ce495ae61c228b59c92b5c228b0a6b39256b845169896523845ec9f4722ce495b029c228b59b12b5c228b42cb3c656b845168816724ad85aa2cd32cd895ae1145a0b5a032b5c2353516b41256b765167756674ad708a2cf82ce495ae1145a195
  | 4, 2, 14 => 0x9c92b5c728b2acb291c23004fa3916724ad708a2c88ace495ae114597459c92b61d38450cb2b5c228b44024d6724ad760a2d18ace495adfd459c7593edfd431561c8b39256c10708a2d6724ad708d0cc52ce49a2e11b42735950dd945a501c8b39256c454d67c16724ad54ea2d282ce495ae11458505
  | 4, 2, 15 => 0x9c92b61d3684d6b39256b8e5161316724c7708a2cdf2ce48e6e11b428b59c92b5e0384524b4264fb8451674d6724ad89a9acab2ce495b0e969a6b59c92b5c23415dcb39239b845a6a2d6724ad708a2cedace4956e1145a5059c92a1c2368516b39256b84674a2d6724ad708a2d19ace495ae11770b25
  | 4, 3, 0 => 0x9c92b5e6ad34d6b39256b8451643565437651653c722ce4978e119028b59c92b5f22c74d6b39256b846aca2d6724ad708d1d45ace495ae119828b595aed1c22f4516b4264fb845168c56724ad7809dcab2ce495ae114525059c92b5c228b422b3c656b846a6a2d656bd8708b1d45a80093ee11432504
  | 4, 3, 1 => 0x950dd9459411c8b39256c73708a2d6724ad708a2cef2ce495b089c228b59c92a1c228b47eb36256b845168a96724ad87e9ad282c9f708dfd45a505948e113e94c1c8b39256bde762a2d6724db746a2cab2ce495ae11459e859c92b5c22c14a0b39256b845168b16724ad708a2c80ace48e6f01c228b5
  | 4, 3, 2 => 0x9c92b5b928b3e0b39239b84600a2d6724ad708d6545ace495ae1197a8b59c92b5ed2d34d6b39256b8451641d6724ad93caa945aca86eca2cab0b6599d2b5c22cb2acb39256b8463ea2d6553d8708a2c722c9f708bf9430e459c92a1c228b482b39256b8451689d67fcad708da13eac9f6fea2ca90e45
  | 4, 3, 3 => 0x9fd2b5c227d4a0b39256b84516161656c9f84ae1145acce7c8e11398e4599f2b5c22c72acb39256c3a708a096724ad8c09ac722ce495b279f226b59c92b5da3004d6b36256b845168416724ad874c0135ace495ae114325059c927dc22864a0b2b5c23766a6a2d6724ad708a2d07ace495adedb428b5
  | 4, 3, 4 => 0x9c92b64fb84670b27dbfa8b2ac38167238451671c3f2cce95ae117c0e459fb2b5bb28b4a0b39256b8451695d6724ad708ce0df2ce495ae1145a6359c92b5cc28b1c8b2b647c45708a2d6724ca708c8145aca6708bd1458e459c92b5c228b49ab39256b8451693d6724ad8929acab2cad93edfd45a505
  | 4, 3, 5 => 0x9c92b5c228b4cab36256b845168716724ad708b04a0ace495b079c228b59c92b5c22921c8b39256b9151633d6724ad708a2d10ace495ae11459aa59c92b5802a41c8b41256b766d0a2d6724ad708da138a8009c92b5c229f49c92b60bb84516b39256b845163e5665cad708a2d282ce4948e11459c15
  | 4, 3, 6 => 0x9c92b5c22961c8b2b647b84516559672473708a2c722ce495ae114aa5059c92b601b84516b39256b845169816724ad708a2d2a2ce495af91368e459b12b5c228b3bab4264fbb0516559656ca47089f5282ce495aed58026b59c92b605372516b39256b845168796724ad708a2cf62ce495ae1195a8b5
  | 4, 3, 7 => 0xa092b5bb28b482b39256b845169756724ad7cee1145ace495add9b426b59c92b5c2354516b39256c2b708a2d6723a4708b9145acf495ae1145a2059c92b5c2368500b39256b84516855681cad6eca2d282d0495add945a3f59c90f5c228b38eb33e56b844fa9416724ad708a2d132ce495ae11459ba5
  | 4, 3, 8 => 0x9c92b61c384516b39256c04708a2d684c9f708a2d102ce495ae1145a4c59c93461d3844e6b361b63005163916724ad708a2d33ace495adc965956593edfd45a501c8b39256b8451691d6724a7708a2d282ce495ae11459c159ff2b5c22be2acb39256b845049416724db6d8a2d18ace495ae11458545
  | 4, 3, 9 => 0x9c92b62526b2acb39256b84646a2d6724a8874e1145ace495ae119428b59a52b5c228b4a0b39256b845168056724ad802e1145ace495ae394592859c92b5c23381c8b39256b84678a2d6724ad934e1145ace495ae114585659c92b5c8ad3516b39256c9c708a2d6724ad708a2d022ce495b05dea28b5
  | 4, 3, 10 => 0x948e113ea501c8b392523845168c56724ad780e4545ace495b229c228b59c92b5c2295282b39256c2c6f6a2d672473874e1145ace495adc97c0e459c928dc228b4a0a002724ad93c9ad2724ad708a54152ce4950f51458e4595b27a47b84516b39256b845168bd6784ad708a2d102cfb95ae1145a205
  | 4, 3, 11 => 0x9c92b5f9b84516b41656c25708a2d6724ad93ae1145ace495ae11b427059c92b5c228b200b39256b8451680d6724ad708a2c18ace495ae114596f59c92b64f4674d6b36656b765169416724ad708a2c862cff95ae113ea3a59c92b5c235831ab39256b846409ad6724ad708da545ace495ae114597a5
  | 4, 3, 12 => 0x9ff2b61d3844fab39256b8451670d6724ad708a2cdfac9f6fea2ca08e459c92b5c228b38ab39256c405169416724ad708a50ab2ce495ae118928b59c92b5bda8b474b39256b846a2a2d6724ad6f6bbc722ce495b14d3595659c92b62e28b1c8b28dc227d2ac39167238451671c332ce495adfd45a485
  | 4, 3, 13 => 0x9c92b5ef2791c8b39256b845189416724ad93cc1145ace495ae11459d359c92b5ea28b16cb39256b8468aa2d67fca47089f5282ce495b0e9bda8b59c92b608b6c516b3ee56b846a6a2d6724ad708a2cea2ce49a2e1139a5059c92b5c234a582b27dbfa8b2ac2d96724ad708a7c1e2ce495ae6145a505
  | 4, 3, 14 => 0x9c92b606384516b39252b846d0a2d6724d5708c8145ace495ae1145a3159b12b5c2368516b33a56b8451680d656c42708a2d102ce495ae11b028b59c92a1c228b4a0b39256c0b708a2d66c3846d8a2d282ce495ae11b427659c92b649b84516b2a1f2376516391684c9f708a2ce3ac9f7c4dfd458e45
  | 4, 3, 15 => 0x948e113e95616cb39264b845167016724ad708c7545ad0495b0e9bb28b59c92b5c228b116b2b5c228b4401fd672473708a2d282ce495adfd45a2a59c92b5c235c516b291c227d2823916724ad708a2cfeace495ae1145a5159c92b5c229819eb3925237b5169416724ad708a1924ace49befc9c228b5
  | 4, 4, 0 => 0x9c92b5c228b40cb39256b846689ad6724ad708a2d04ace495ae45458e459b12b5b628b4a0b39256b845168d16724db6d8a2d102cd199ce1139a505948ded3e9561c8b39256c564d65594004e495b03945a4e496ce11459c759c92b5c228b49cb39256c39708a2d6724ad708a2c852ce4950e11459ee5
  | 4, 4, 1 => 0x9c92b5c235e516b39256b846aea2d6724ad708d6145acce95ae1145a3159c92b5c228b394b3c656c25708a2d67fcad7089f5282ce495ae113ca3159c92b5c2311516b392523845167ad6724d1708c8145ac9f708a18ab0cf59c92b61d2d7516b39256b8467ca2d6724ad708bb85b2ce495b065459a45
  | 4, 4, 2 => 0x9c92b5c2331516b39256b845827c1656b8451688033ace495b0e9b7a8b59c9291c22c22acb39256bd451674d6724ad708a2d1aace495aded45a5059c92b5c23384a0b361e6b6c5163916724ad850a2d35acce7089ccab0c759c92b5c231e516b39256be4708b056724ad936e1145ace495b075c228b5
  | 4, 4, 3 => 0x9c92b64cb84516b39256b736d0a2d6724ad93d15935ace49b2db145a5059c92b5c228b3a0b39256bf6708a2d6724ad708a2d25ace4948e1145a205001339c22734a0939256b845166416784ad708a2cf2ace495b0a1c228b59c92b5c23434d6b2b63038451633d6724ad88a9ad18ace495ae1169a985
  | 4, 4, 4 => 0x9c92b5b928b406b39256be45a69ad6724ad708a2ce62ce495b241c228b59c92b5c228b3d6b39256bba4f25596724ad780e114c2ce495ae1145a0559c92b5c235d516b39256bb051655967c4ad708a2cdf2ce495ae11431f05a092b5bb28b4a0b39256b7f5167756724ad896a2cab2ce495ae11458fb5
  | 4, 4, 5 => 0x9c92b5c228b44ab39256b84688a2d678cad708a2ce92ce49b6db1459c759c92b5c228b384b391c228b38e2496724ad708bb8e9acd86d8a2d280e459c92b5c2325516b39256be46d09ad6724db78ea2c722ce495ae114582f593ee1169a862acb39256b845168b56724ad874e6945ace49a2e1139a0a5
  | 4, 4, 6 => 0x9c92b5c231b516b36e6c36c5169416724ad7c8e114aace495ae11458fa59c92b61f3844a0b39256b845168816724ad71cc0145acd86d8a2cab0c9593ef01c22862acb39268b724e69416724ad7d6e1145ace495ae114597b59c92b5c228b066b392673844e694166c36c5164f8722ce495adf9b428b5
  | 4, 4, 7 => 0x9c92b633a6b19eb39268b846689cd6724ad708a08f82ce495ae4545a50593ef91bfa8b1c8b3925238451671d6724ad6f4a2d282ce495b1fdc228b59c92b5c2310516b39268b844e67f16724ad7aab4d35ace495b045459a359c8f21c22b7516b39256b725168c56724ad708cb145ace49a6e119028b5
  | 4, 4, 8 => 0x9c92b5c22981c8b361b628b2ac2d96673845d29cc722cd895af51458e459c92b608a8b4d6b39256b846a4a2d6674ad708a2d102ce495ae0145a50599f2b5c22f41c8b39256b8451690d6724ad7089e5102cd895b0e9c228b59b0db1459411c8b39256b885169416724ad708c9945acff95ae113ea375
  | 4, 4, 9 => 0x9c92b5c228b3e8b39256b845161dd6724ad88a9ad102ce495b1593592859c92b5c228b4b6b39256b845167216724ad82ae1145ace495ae114590e59c92b5f6b84516b39256b8453e0cd6724ad708d4d45ace495b175358e459c92b5c228b1fab39256b845827a16724ad6eca09282ce495aded45a375
  | 4, 4, 10 => 0x9c92b5bfb68516b2b627b845165056724ad708cb945ace495ae1145999594ae1163a8b2acb3ea56b845167956724db80cdb145acad91ee1169a8b5a1327dc228b490b291f23844fa3916724ad708a2ce4ace495ae116b28b59fd27dc228b4a0b27dc22d05165596724ad708a2d092ce495b045c228b5
  | 4, 4, 11 => 0x9c92b5c2348516b39256c3a708a0d6724ad708a2cbcad0993edfd45a5059c92b61b37f516b39256be4708a456724ad8ceb4d35ace495ae11ab26b5950dd94595616ab27dc228b50c9416724ad708a2c822ce495ae11459f1595b23dc2368516b39256c34708a2d6724ad708a2ce3ac9f708a18ab0e45
  | 4, 4, 12 => 0x9c92f1c228b37eb39268b844e67c16724d995b0e945aca4708b213e95659c92b5c22884a0a002543765169412543765165586eace494ae1145a5059b12b5c228b4a0b39256c09708a2d6724ad708a2cb92ce495ae118628b595b23de0384516b39256c676d09ad6724a8708a2ced2ce495ae0d45a505
  | 4, 4, 13 => 0x9c92b5c228b2d6b39256c644d63916724ad760a2c942cd695ae11b428b599d2b5c228b38eb39261b8451671d656c8f708c0145ace495ae11ac98e5a1327dc228b454b39256c677809ad6724ad708d6535ace495ae113c9c759f72b612b84516b39256b845165f16724ad7089b9282ce495b045459a95
  | 4, 4, 14 => 0x9e92b5c228b3a4b39256bde5a69ad66c4ad7089e5282ce495b115359c759c92b5c2361516b39256b845167916724ad6e4a2d102ce495ae454584659c92b5c228b3cab39256b845161556724ad708a2cf7ace495af915da6b59c92a1c228b3e0b39239be4708a2d6724ad7e2e1145ace495b0e95528b5
  | 4, 4, 15 => 0x9c92b5c22834a0b39256b846d0a896724ad542a2d282ce495aec14592459c92b5c230a516b39256b84698a2d6724db6d8a2d0b2ce495af2169a6b59c92b5c328b4a0b39256c20760a2d6724ad80ca2d35ace495add5b428b59c92b5c229f516b41256bad5165596724a86eca2d282c9f77ae11459565
  | 4, 5, 0 => 0x9c92b5c234b316b39256c5a4d63916523844fa498722ce495b06545a6b59c92b5c228648eb39256c265169ad6724ad852e1145ace495af55410e459c92b603384516b291c227d2ac2d16724ad708a61282cff95ae113e9f059c92b62226b4a0b3926138451671d6724ad708c2d45ace499adb145a505
  | 4, 5, 1 => 0x99ce113995619eb39256b845129416724ad708d5135ace495ae113ba5059c92b5c234e516b39256b7d6d0a2d684c9f708a2ceeace495ae114585759c92b5c234b516b39256b7b5167c16724ad708a2c842ce495b1413595659c92b5c728b4a0b2b647b845163916724ad854e1145ace495adcd45a505
  | 4, 5, 2 => 0x9ff2b5c227d47ab39256b705a65596724ad708cf545ace495afbdc228b59c92b60e384516b39256b8469aa2d64fb8450c940ab2ce495ae119228b500139256b98516939256c674d639164fb766d8a2d282ce495b065c228b59c92b5c228b380b39256b845a6a996724ad84ce1145ace495b195358e45
  | 4, 5, 3 => 0x9c92b62126b4a0b39256b7b5168f56724ad7fae1145ace495b209c228b59c92b5e1b84516b39256c00708a2d6724ad708a2cd92cd87c8db1458e459b92b61d384516b39256c566d09ad6724ad708a2d0dad0495add9459f059c92b5b928b38eb39256b7e5169416724ad708cd545ace495ae1145a615
  | 4, 5, 4 => 0x9c92b5c728b282b39256b845167d96724ad708a2d1b2cad91f0e9c228b59c92b62ba6b1c8b27dc22862503916724ad708a2d0728009c91cdc228b49c92b61d37f516b39256c0e5168816724ad714a2cab2ce495b27945a6b593ee1168a862acb3926db6c5168a96724ad708d4145ace495aff945a6b5
  | 4, 5, 5 => 0x9c92b5c228b426b39256c678749ad6724bb708a2ce3ace495b1598026b59c92b5c228b42cb39256b845169616724738cee1145ace495ae1145a0b59c92b64f384516b339c22d34e655967fcad708bac722ced95ae1145a2059c936db628b420b39256b84692a2d6724ad708b0518ace495aff9c228b5
  | 4, 5, 6 => 0x9c92b5c228b216b3fe56b846ac9f56724a4708a2d152ce495ae41458e4593ee11431241c8b39256c37708a2d6724a87aaa2c722ce495ae114323159c92b5f22b74d6b39256b845161456724ad7e8e1145ace495ae114f95659cb2b5c228b4a0b361d238451655940049f6fea2d2824e495ae113c2505
  | 4, 5, 7 => 0x9c92b5c227942cb39256c3a608a2d66849f708a2d282ce495ae1145a5959b92b5c228b4a0b39256b8451697d6724db6d8a2d0e2ce4984e11459c059c92b612a8b4d6b37a56c3a708a2d6724ad708a2c1cace47e4e1145a7359c92b5d23004d6b39256b845169216673c07089ccab28009c92b5c23384
  | 4, 5, 8 => 0x9c92b61d27d4d6b2b647b845169416724aa874e1145ace495ae11ab98f59c92b5bfa8b4a0b3924fb7f5169416724ad84ae1145ace495ae11459e359c92b5c228b4b8a002523844fa9412724ad708a2cf0ace495ae1140a5059c92b5c228b3d2b39256b845163f96724db6d8a2ceeace495ae1145a645
  | 4, 5, 9 => 0x9c92b5b828b4a0b39256bb0600a2d6724ad708d0145acf595ae1145a2059c92b5c228b4a4b39256c3a7089ed6724bd708a2ce3aca86eca2c938e459c92b5c228b3ccb392563845169416724ad81ca2ce3ace495b27a22a6b59c92b61728b34eb4264fb846d0a2d6543b4708a2cab2ce495ae1145a175
  | 4, 5, 10 => 0x9c92b5d82c12acb39256b8451673966c36c5164ec722cad84ae1145a7d59c92b5c228b454b39256c674d69416724ad908e1145ace495af0174a6b59ed2b5c228b440b27ddf37f5165596523844fa5586d2ce495ae11459cd5
  | 5, 0, 0 => 0x9c92b5c22d5516559a724ad748a2d3595669c92b5c22b74d6559a724ad708a2caf8cf69c92b5c228b2ac2d9a724ad708a2d39a3169c92b62b384516559a724ad708a2cab05669c92b5c23004d633da724ad708a2d2809b69c92b5c228b45447da724db95ae113ca5069c92b5c22d328229da724ad708a2d2801269ff2b5c228b4fa941a724ad708a2cab0d96
  | 5, 0, 1 => 0x9c92b5c228b3ba031a7dcad708a2d1015669c92b5c228b4064e58004e495ae1145a1059c92b5c23004ea391a724ad79ae1145a5069c92b5f238451633da724ad708a2cab0d669c92b5ed3b5708a2da834ad7b0e11458e46a0339256b845169418004e4978e11459c759c92b5bda8b2ac391a724ad708a2d2803f69c92b5c22b8516559a724ad7aae11459dd6
  | 5, 0, 2 => 0x9c927dd2384516559a724ad88aac53595669c92b5c228b3e033da7acad708a2d1514169c92b5f236e516391a724ad708a2d1889469c92b5f9384516941a724ad708a2ce388069c92b5c228b2ac44da724ad708b4d459b969c92b5c23685a69ada84ce495ae11b428b69c934656b84516775a724ad708a08940e469c92b5f1384516391a6c4ad708a2cab0cf6
  | 5, 0, 3 => 0x9c92b5ed384516941a724ad708a2c980e469c92b5c228b38e2b5a724ad708b4d3815669c92b5c2279282391a724ad708c81458e469c92b5df37f516559a724ad7c8ec5c228b69c92b5eab6c516391a724d96d8a2cab0e469c92b5c228b1c823da724ad708a2c5b04c69c92b5c228b454461a7ace495ae1145a2069c92b5d23845165598004ce7089ccab0e45
  | 5, 0, 4 => 0x9c92b5c228b406559a724ad76ae1145a506a092b5bb28b2ac391a674ad708a2ca08e469c92b5c228b4e8941a724ad874e11bb28b69c92b5c228b33a2d9a724ad708b7969a8b69c92b5c236851610da724ad708a2d2800169f739256b846d0a2da724ad708a2c940e069c92b5c228b2ac431a78cad708b1d4595669c92b5c228b1c81358004e495ae11459d25
  | 5, 0, 5 => 0x9c92b5c22dc516391a674ad708a2cab0b669c92b5e03845166e5a724ad708a2d050e469c92b5c228b2d0391a724ad874a2d281a969c92b5e02de5169ada724ad762e11459f069c92ee56b84516941a724ad88ae1145a3169c92b5c228b2ce391a724ad7089e4ab0b669c92b5c228b4e2941a724ad708a2c3005669c92b5c228b2ac401a724ad708d0d69a8b6
  | 5, 0, 6 => 0x9c92b5c22cc5165598004e4994e11459c759c92b622a6b282391a724ad768e114594169c92b5c228b4a0299a724ad874e114594169c92b64f456708a2da724ad708a2d1b8e469c92b5c228b37e559a724ad708d2d6128b69c92b5f22d35169ada724ad708aed45941600139256b845168716724ad762a2cab0ab69c92b5c228b2ac3458004e495ae114586b5
  | 5, 0, 7 => 0x9e339256b84516941a724ad8ad11535956600139256b845167756724ad780e116f28b69c92b5eab8451633da724d17089cd2815669c92b5c228b25e391a724ad708b4d4595f69c92b5c22fd516391a724bc95b0e9c228b69c92b5ea28b282391a724ad708c0169a6b69c92b5ef3845168a9a724ad708a2d3ea2a69c92b5c228b218131a724ad708a2c9b0e46
  | 5, 0, 8 => 0x9c9345b92732ac391a724ad708a2d2801569c92b5c228b3a6559a724ad708a2cee91f69c92b5f23845a6a2da724ad780e114582169c92b5b928b4a0391a724ad7fce91c228b69c92b5c228b4d67c18004e4708a2d3181859c92b5c22c2516559a724ad708da18026b69c92b5ebb84516391a724ce7089ccab0e469c92b5c228b3a8559a724ad88a9acab0b66
  | 5, 0, 9 => 0x9c92b5c228b4a0021a724a8708a2d2815669c92b61d3845169c1a724db7c8db1458e4600139256bf8708a2d6724ad87ce10ab0e469c92b5f23846d0a2da724ad7c8f0145a6b69c92b5c228b462701a724a5708b4d4595669b12b5c22d3516559a724ad708b99458e469c92b5c228b218181a724ad708a2d188a769c92b5c22c6516559a724ad708a2d2813e6
  | 5, 0, 10 => 0x9c92b5c228b4a024da724ad708c5545a5069c9345c22b7516559a724ad780e114595f69c92b5e03846009ada724dd95b0e9c228b69c92b5bb28b4d6941a724ad708a2cf809d69c936a56b84516941a6dcd86d8a2cab0e469c92b5c22d35167c1a724ad708a2d2810569c92b5c228b462559a724ad708a2d101c76a0939256b84516881a724ad708a2d402506
  | 5, 0, 11 => 0x9c9345c2273250391a724ad7c8f01c228b69c92b5c2300596a2da724ad74ae114595669c92b5c228b2ac2a5a724ad708a2cfe0e469c92b5c23005162c9a724ad708b8145a5069c92b5c228b454525a7acad7b0e11458e469c92b617b84516391a724ad708a2cc995669ff39256b845168dda724ad708da0c78e469c92b5c228b366391a724ad708a2cbf0e46
  | 5, 0, 12 => 0x9c92b5c228b32c505a724ad708c01458db69c92b5c228b4a061da724bd95ae1145a5069c92b5d1b84516559a724ad708a2cab0f069b12b5e0384516559a724ad708a2cac0e469c92b5c228b2ac309a724ad780e7945956699d2b5c228b26c391a724ad708a2cf81a5600139256b84676a2d6724ad708a2cab0f369c92b5dab845165058004ad708da14580c5
  | 5, 0, 13 => 0x9c92b5c8a8b2ac391a724ad708a2cb50e469c92b5c228b492391a724be708a2c940e469c932a56c3a708a2da724ad708b91358e469c92b5c228b4a053da724ad708a2d318f76a1d39256b84516941a724ad6f4a2cab0e469c92b5c22ee282391a724ad708b04ab0b269c935656b846d0a2da7ace495ae11459c769c92b5c2306516391a724ad708dd945a506
  | 5, 0, 14 => 0x9c92b5c228b462181a824e495ae1145a4369c92b5c228b3cc2d9a724ad93ee11459f069c92b5c028b2ac391a724ad708a2d2802a69c92b5c22b2516559a724ad708a2d1503c69c92b5c428b2ac391a724a8708a2c940e469c92b5c228b2ac121a724ad762a2cab0ad69c92b5c228b440465a724ad708cd1458e469c92b5c22c24e6559a724ad780e11459f06
  | 5, 0, 15 => 0x9c9291f2384516391a724ad708a2d39a2069c92b5c2357516559a724db748e114595669d339256b84516941a724b895ae1145a5069c932656b845168c5a724ad708d614595669c92b5dd3845168c5a724ad708a2d151a769c92b5c22b15164a1a724ad708a2d1501869c92b5d0b84516559a724ad7aae1169a8b69c92b5c228b4a0505a7fcad7089f5281566
  | 5, 1, 0 => 0x9c92b5c228b4621a5a724ad708c00c78e469c92b5c228b4a001da724ad722a2c7204c69c92b5c23005167c1a724ad708b75458e469c92b5c22b7516941a724ad708a2d150b669c92b5c228b4fa775a724ad708a61458e469c92b5b928b282391a724bc95ae1145a5069c92b5bb2822ac391a724ad708a2cdc8e469c92b5c23684d6391a724b995ae1145a506
  | 5, 1, 1 => 0x9c92b5d5b84516559a724ad708b79458e469c92b5c228b440251a724ad708bd9358e469c92b5c230050c391a724ad708a2cab0c869c92b5c228b45427da824ad76add94595669dd2b5c228b2ac33da724d195ae11b428b69c92b5c228b27a391a724ad708a2cf40cf69c92b5b928b2ac2d9a724ad708da14580c69c92b633b8451633da724ad6f6a2d281566
  | 5, 1, 2 => 0x9c92b62eb84516391a7fcad7089f4940e4600139256b844541816724dd95ae1145a5069c92b5c228b1c8085a724ad6e6b4d4595669c92b614384516559a7acad708a2ca08cf6a092b5ec384516391a724ad7aaf01c228b69c92b5c8a8b1c8181a724ad85cf01c228b69c92b5c2343516391a724ad708a2d3825069c92b608b8451671da7f49f708a2cab0e46
  | 5, 1, 3 => 0x9c92b5c228b262391a724ad708a2d2804669c92b62b3845164a1a724ad780e114195669c92b5c7384516559a4fb84516a18ab0e469c92b5c228b336391a724ad7f0f21c228b6a0939256b8451671da56c9f708bd1458e469c92b5f228b4d6391a724b795ae1145a5069c92b5c2320516941a724ad708d65458cf69c9355c22e4516391a724ad708b2d359566
  | 5, 1, 4 => 0x9c92b5c228b2ac16da84c9f6fea2cab0e469c92b61d384516079a724ca95ae1145a5069c92b5f22d34d6559a724ad708a2c940d669c92b5bda8b250391a724ad708a2caf8e469c92b5f239c516391a724ad708c01358e469c92b5c2334576a2da724ad708a2cab0ef69c92b5c228b252391a724ad708a2c940b669c92b622b84516881a824ad6eca2d281566
  | 5, 1, 5 => 0x9c9295c228b2ac391a724ad708a2cda8e469c92b5f23845a629da6c4ad708a2cab0e469c92b5c228b4a0211a724ad708b08ab0a769c92b5c228b4a08dda724ad708a2d151bf69c92b5de384516559a724ad780a2cab0ad69c92b5f2384516391a724cf95ae11800e469c92b5c1a8b2ac391a724d995af01459566a1339256c3a708a2da724ad708c01528e46
  | 5, 1, 6 => 0x9c92b5c228b4a020da724ad780aa94595669c92b5e0377516559a724ad780c01358e469c934dc22b7516559a724ad708be1358e469c92b5ef38451633da724ad748e114592869c92b5c22882ac3918004e495ae11b428b59c92b5c2300516095a724ad708a2cee83c69c92b5c228b4a01918004a86eca2cab0e459c92edc228b2ac2d9a724ad708a2d3b2506
  | 5, 1, 7 => 0x12b5c228b0d003167dce495b0e9c228b69c92b633b845a6a2da724ad708a2d100a769c92b5c228b2ac351a724ad708a2cee81869c92b5c226e2ac391a724ad708a2cab03369c92b5c236851647da724ad7c6e11458e469c9345c22e4516391a724ad708a2ce391969c92b5c228b2ea391a724ad708a2cf80e469c92b5c22b7516505a724ad708a2c720866
  | 5, 1, 8 => 0x9c92b5c228b4e671da724ad88ab79358e469c92b5c228b44055980050993ee1145a5059c92b610be4708a2da724ad8cee11b428b69c92b5e438451633da724ad7c89cd358e4600139256a8b2000f16724ad708a2cee8b669c92b5c228b2482d9a724ad708db145a316a092b5bb28b250391a724ad708a2cab11469c92b62b3844de559a75ce495ae1145a506
  | 5, 1, 9 => 0x9c92b5c2300504391a724ad842e11459f069c92b5c232c516559a724ad7c8e113c8e469c92b5c228b2ac37da724ad708d597b28b69c92b5c22d34a063da724ad708a2cee89f600139256b845166f96724ad7aaa2d358e469c92b5c22bf516559a724ad708a2cab0d069c92b61d3845162c1a724c295ae11459f069eb2b5c22d3516505a724ad708a2cab0e76
  | 5, 1, 10 => 0x139256b845168fd6724ad708a2c9b8e469c92b633bc0708a2da724ad708a2d281fc6001391c228b4620616724ad708a2cdc0cf699d2b5f2384516391a724ad708a2d2809e69b12b5c22792ac391a724ad708a2ca48cf69c936e56b845167c1a724ad7c8e65458e469c92b5c23684a063da724ad874f9145a6b69c92b5c22c8516559a724ad6fea2cab0cf6
  | 5, 1, 11 => 0x139256b845169056724a4708a2cab0b469ff39256b845167c1a724ad7aae11458e469c92b5f228b352391a724ad708a2d1e8e469c92b5c22c25164a1a724ad85ce11458e469c92b632384516391a724ad708a2cea12869c92a1bb28b2ac391a7a4e495ae1145a5069d139256b84516941a724ad708a2ce389469c92b5c228b2821198004e495ae10ee8605
  | 5, 1, 12 => 0x9c934e56b846d0a2da724ad874f91c228b69c92b5c23345169418004e495ae116095659c92b5c228b2ac3d1a78cad708a2d100e469c9291c228b24c391a724ad708a2cab0ed69c92b5c328b2ac391a724ad708c01458e069eb2b5e0384516505a724ad7c8e115da8b69c92b64fb845167a1a724ad708a2cab0bc69c92b5c22862a4391a724ad708a2ce99286
  | 5, 1, 13 => 0x9c9335b628b2ac391a724ad7bce1169a8b69c92b5c22832ac391a84ce493ee1145a5069c92b5c228b2ac3ada724ad88ae11459c7600139256a8b4620f16724ad708a2d1006069c92b5c228b486559a724ad708a2d1892869c92b5c228b4a0079a724ad708c994595669c92b622be44d6391a724ad7c8ed1c228b6a0939256bb1516559a724ad708a2cab0f86
  | 5, 1, 14 => 0x9c92b5e13845165598004e495ae11aaa8b59c92b5c228b4a06e5a724ad792e11458e469c9309c228b2502d9a724ad708da135a5069c92b5c228b4a0459a724ad708a2cc992869c92b5c23685169f5a724ad708d6145a2a69c92b5c22982ac391a724ad8889acab0e469c92b5c228b486375a724ad708b4d35a5069db2b5c228b282391a84ce495ae1145a506
  | 5, 1, 15 => 0x9c92b5c2359600a2da724ad7e4f91c228b69c92b5c728b2ac391a724ad708a2d2804369f739256b84516941a724ad708a2c940c2600139256c2d708a2d6724ad708be5458e469c92b5e43845a6a2da724ad708c012818f69c92b5c2353516559a724ad6e6a2cab0e460012b61d3845160316724ad708a2d2811d69c92b5c228b2ac35da724c195ae1145a2a6
  | 5, 2, 0 => 0x9e32b5c228b2ac33da7fcad708bd1458e4600139256c27708a2d6724ad7bcf01c228b69c92b5c228b2ac2e9a724ad7089dcab0e469c92b5c22ce516559a724ad708b7945a5069c92b5c228b454201a724ad708a18ab0e069c92f1c228b2ac2d9a724ad822e114595669ff39256b845168f5a724ad708a2ce992469c92e1c228b2ac2d9a784e495ae1145a506
  | 5, 2, 1 => 0x9c92b5c228b4a0271a724ad708a2cab0b469c92b62d384516391a724ad7c8ed5c228b69c92b5c228b4a02c9a724ad708a2cd595669c92b5c22d3516525a4fb766d8a2cab0e469c92b5c228b4a0205a724ad708a2d280b069c92b5bfad3516559a724ad708a2ce38a769c92b5c22952ac095a724ad74ee114595669c92b622384516941a724ad708da16ba8b6
  | 5, 2, 2 => 0x9c92b5d6b84516559a724ad708a2cde15669c92f1d2384516559a724ad708a2c9d8e469c92b628384516559a724ad708a2d2801669c92b5c228b24c391a724ad790f01c228b600139256b845161a16724ad708a2d281a669c92b5f228b4d6941a724ad708a2ce395669b92b5e0384516559a724ad8cea2d358e469c92b5c228b4542b5a724ad708b2d45a506
  | 5, 2, 3 => 0x9c92b5c228b4a0295a724ad780dfd4595669c92b5c22e45162d9a724ad77ee114595669c92b5c23155bca2da724d195b0e9c228b69c92ddc228b2ac2d9a56b845165586789369c92b61d384516031a724ad8cae11458e469c92b5c228b4a057da724ad78ae11458e469c92b5c2356516391a56c9f768e114595669c9345c23004e6391a724ad708c0135a506
  | 5, 2, 4 => 0x9c9375d23845165598004e49b6db145a5059c92a1c2300516391a724ad7c8dc9458e4600139256c21708a2d680cad708bd1458e469b12b5c228b4a0559a724ad708da14583c69c92b5c228b2e4559a724ad708b4d3594169c92b5c228b3d0391a724ad8849acab0e469c92b5c228b2ac2cda724ad780e114594969c92b5f2384516941a724ad8cee11458e46
  | 5, 2, 5 => 0x9c92b5c228b28a391a724ad708a2ce386069c92b5c228b2a4381a724ad708c0158a8b69c92b5c23685162d9a724ad708db145a2069c92b62b3846d0a2da78ce495ae11459f069c92b5c228b2fc119a724ad708a2d1518d69c92b5c228b3a833da724ad708a2d281f0600139256b8452a5596724ad708da14581869c92b5c228b3422d9a7acad708a2ca08e46
  | 5, 2, 6 => 0x9c92b5c228b4a0189a724ad708a2d1522069ff2b5c22f64fa391a724b295ae1145a5069c92b5c22864a0391a724ad884e1145a5069c92b5d3384516559a724ad708b494595669c92b5c22fb5043918004e495b0e945a6b59c92b5c228b2ac1d58004e495ae1145a3a59c92b5c23595163918004ad708a2d2800c59c92b5c228b4626a1a724ad708c15459566
  | 5, 2, 7 => 0x9c92b5c228b3ba201a724ad708a2d2807f69c92b5e028b2502b5a724ad708d518028b69c92b5c22f65162d9a724ad708a2d2809a69c92b5c228b3ca559a724ad708a2ce386e69c92b5e03005aea2da724ad708a2cb18e469c92b5c228b24a391a724ad708a2d188cf69c92b5ef28b4d6391a724ad708da14589f69c935656b84516941a724ad708a2d188ac6
  | 5, 2, 8 => 0x9c92b5c22a3516559a724ad708a2c7204e69c92b5c228b4c6391a72cad708a2cab0e4600139256b846d01816724ad708a2cb28e4600139256c3a708a2d4004e4708a2d1001859c92b5c22e951633da724ad708b2d4594169b12b5c228b25039180049f6fea2cab0e459c92b5c22be516559a724ad8aee11458e469c92b5c228b2822c9a724ad7089e0ab0e46
  | 5, 2, 9 => 0x9c92b5c228b2ac101a724ad708a2d2800569c92b5eab84516941a724ad7c8a2d281a969c92b5c22ec516391a7fcad708c013e8e4600139256a8b0780cd67ace495ae1145a2a69c92b5c228b16c21da724ad708a2cee8ad600139256bd45163916724ad7bce11458e469c92b61d38451647da724c2708a2c940c269c92b5c228b4ae391a724ad790a2d358e46
  | 5, 2, 10 => 0x139256a8b4400f16724ad708b4d4584269c92b5c228b4404a1a6e4ad708a2cab0e469c92b633c454d6391a724ad708a2d2800c69c92b5c23005162d9a724ad8cf0e9c228b69e32b5c228b4a0881a724ad8ace118028b69c92b5c228b2682d9a724c1708a2c940e4600139256b845160fd4004e4948e1145a5059c92b5c23765167c18004e45169401e0185
  | 5, 2, 11 => 0x9c92b5c22c12ac2d9a724ad7809f535956600139256bf2708a2d6724ad708a2d1506a69c92b5c228b4d4941a724ad708a2d2802569a127dc228b2ac391a724ad6f6c01458e469c92b5c228b2821d1a724ad708a2c7204a69c92b5e4384516391a7249f790e11458e469c92b5c228b27231da724d195ae1145a5069c92b5c228b4a00f5a724ad766e11459566
  | 5, 2, 12 => 0x9c92b5bfa8b2ac391a724a4708a2cab0da69c927dbfa8b2ac391a724ad774a2cab0ac69c92b5c22f85162d98004a47089f4ab0e459c92b5c228b462639a724ad708a04ab0e469c92b5c228b4d68c5a724ad708a2d3325069c92b5c22c85164a1a724ad80ce114595669c92b5c228b3e0505a724ad708a2d3196969c92b5f238456ea2da724c2708a2ce39566
  | 5, 2, 13 => 0x9c92b5efb845163918004e495ae114586d59c92b5c228b3ba209a724ad708a18a08e469c92b5c228b1c8229a724ad708a2d2806769c92b5c228b2c4391a724ad708a2cdc0e469c92b5c22a6516391a724ad708a2cab0bd69c92b5ec3845162d9a724ad708a2ca48e469c92b5c228b4401ada724bc95ae11459f069c92b5d2384600a2da724ad708a2ccf8e46
  | 5, 2, 14 => 0x9c92b5c22862ac2d9a824ad6ecc01458e4600139256b845dc3916724c1708a2c920e469c92b5c228b2703918004e495b0e9459a959c92b5c228b2503b5a724ac708a2cab0e469c92b5e3b84516391a724ad708a2cab0b569c92b5c228b2b6391a724ad708b4d45a3169c92b5c228b4e4941a724ad708d2d4595669c92b5c23002322d9a724ad708a2cab0c76
  | 5, 2, 15 => 0x9a333a56b84516941a724ad708a2ca60b669c92b5f2384516119a724ad708a2d238e469c92b633a6b2ac391a724df95b0e9c228b69c92b5c22e95a6a2da724ad832e114595669c92b5c22824a0391a724ad708db1459c769c92b5c228b380559a724ad6e0a2cab0e469c92b613384516559a7fcad7089f4a60e469c92b5c22cb2ac299a724ad708d51458e46
  | 5, 3, 0 => 0xa1339256b84516925a724ad93d115c228b69c92b64fb8451674da724ad708a2c940d769c92b62b2d34d6559a724c795ae1145a5069c92b5c22db516391a724ad85ce114594169c92b5c228b4a01f1a724ad6f6a2ca60e4600139256a981c80f14004e495ae1145a5059c92b5c228b2ac375a724ad874e1145a7d6a0939256b845168a9a724d195ae1139a506
  | 5, 3, 1 => 0x9c92b5d7384516559a724ad708b1d4595669c92b5c2356516941a724a47089f4ab0e469c92b62b3844d6559a724b095ae1145a5069c92b5c228b1c8159a724ad708a2d280e069c92b620a6b2ac391a724ad708a2d2803e69c92a1c22822ac391a724be95ae1145a5069c92b5d828b2ac33da724ad780e1145a3169c92b5c228b4a047da82cad768e11459566
  | 5, 3, 2 => 0x9c92b633b84516941a724ad780e1174a8b69bd2b5c228b2ac391a724ad874e114582069c92b64fb845168c5a724ad708a2cab8e469c92b61d3c8708a2da724ad708c016128b69c92b5c228b1c80a1a724ad950e1145a5069c92b5c8b84516391a724ad708bf1458e469c92b5c228b0540958004e4708a2ce381859eb39256b84516775a724ad780e114593f6
  | 5, 3, 3 => 0x9c92b5c228b29c391a724ad708d6169a8b69c92b5c228b2ac369a724ad708a2cae8e469c92b5c228b4a004da724ad7bca2c8f0e469f72b5c228b440391a724ad708a2cab049699d2b5c228b2ac31da78cad708a2c940cf69c92b5c228b2ac32da724ad708a2ca082569c92b5c228b4a0019a724ad708a34ab0e469c92b5dd28b4d6559a724bc708a2c940b66
  | 5, 3, 4 => 0x139256b840d01816724ad708a2ce392869c92b620b84516941a724ad708a2d2811869c92b5c228b2ac379a724ad708a2cc10e4699ce1145a732ac391a724ad754e114595669c92b62b3c04d6559a7acad708a2d28141600139256b8462aa2d6724ad708c0145a3169c92b5c22fe516391a724ad708a2d1511969c92b5bb3004d6391a724ad708a54ab03c6
  | 5, 3, 5 => 0x133a56b845169416724ad708a2d39a2a69c92b5c228b218391a724aa708a2cab0e469c92b5c237b516941a84c9f708a2cab0cf69c92b5ff384516559a724ad708a2ca90b669c92b5dd3845165598004e495ae113ca5059c92b5c228b2d22d9a724ad708a2cac8e469c92b5c228229e391a724ad842e11458b669c92b5c23785169418004e495aa2ce383c5
  | 5, 3, 6 => 0x9c92b617be4708a2da724ad708a2d0b15669c92b5c2368516201a724ad708a2c7202c69c92b5c228b334391a724ad708c01458c269c92b5c228b200391a724ad708a2cab0d569c92b64f384516559a724ad708a2d018e469c932256b845168a9a724ad708a2d100cf69c9309e4384516391a6d49f708a2cab0e469c92b5c228b2ac1e1a724ad708b7969a6b6
  | 5, 3, 7 => 0x9c92b5c228b1c8109a724ad708a2d1509469c936dd436c516559a784ad708a2cab0cf69c92b5c228b37e391a724ad708a08ab0b669c937e56b84516941a724db790e11458e469c92b5c228b2902d98004e495aa2cb903c59c92b5c228b44063da724ad874e114583c69c92b5c227b2ac391a724d395ae1145a5069f92b5c228b2ac391a724ad708a08a08e46
  | 5, 3, 8 => 0xa092b5c2376516941a824e495ae11459dd69c92b5d8b6c516559a724ad7bce1145a5069c92b5c228b4fa941a724ad708a2cab02769c934656b84516829a724ad708af54595669c92b5c22a2516941a724ad708a2d2ba5069c92b61d384516061a724ad708da1458ad69c92b5c22d3516535a724ad77ce114595669c92b5c228b4c69418004e495b11535a505
  | 5, 3, 9 => 0x9c92b5f23845a69ada724cd7089ccab0e469c92b5c22c24d6559a724ad708da15528b69c931a56b84516941a724ad708a2c9407569c92b5c228b490559a724ad760e114595660012b5c22500c00316724ad708a2cea0e469c936e56bde516391a724d17089cd280e469c92b61d3845162d9a724ad708a2ca08e069c92b62b43a708a2da724ad708a2cee9c76
  | 5, 3, 10 => 0x9c92b5c228b258391a724a8708a2d280e469c92b5c228b4a0195a724ad6faa2cab0e469c92b5c228b4a0081a724ad772ded4595669c933a56b84516941a724ad708ba1458e469c92b6033846d8a2da724ad790e1145a5069c92b622b845168a9a724ad71ca2cab04669c92b61d38451627da7cce495ae11459dd69c92b5c228b4a048da724ad708a2ce98e46
  | 5, 3, 11 => 0x9c92b5c228b2ac40d8004e495b0e9c206059c92b5c228b27e391a824ad6eca08ab0e469c92b61d3a4708a2da724ad708d617c28b69c92b5c228b4d6881a724ad708c01380e469c934656b72516941a724ad708a2d188e46a1339256b845167c1a724ad8bee11458e469c92b5c22d7516941a724ad708c01458c869c92b5e6b845162d9a78cad768e11459566
  | 5, 3, 12 => 0x9c92b5e03845bea2da724ad708a2cab0bf69c92b5c22bc516559a724ad708ced459c769c92b5c22d3516881a724ad93eec14595669c92b5c228b4a0525a724ad708a2cee91969c92b5c22e9516391a84c9f708b4d4595669c92b5bfa8b4a05598004e495ae119028b59c92b5c228b2ac1cda724ad84ae114595669c92b5c228b282305a724ad708ac545a506
  | 5, 3, 13 => 0x9c92b5b928b2ac31da724ad708a2d399dd69c92b5c228b45429da724ad708ab14595669c92b5c236f516941a724ad7c8e11458b269c92b62b26b2ac391a724ad708da145a20600139256b845168296724ad7b4e11458b669c92b5c228b3cc559a724ad7089f539a5069e139256b845167c1a724c295ae1145a3169c92b5c22ef516775a724ad708a2cab0c36
  | 5, 3, 14 => 0x9c92b5e8384516391a724ad708a2d2803c69c92b5c228b454559a724ad708a2d282476001361b628b2ac3916724db6d8a2cab0cc600139256b845168dd6724db95ae1145a3169c92b5c228b4a0051a724d195ae11459fc69c92b5c232c5a6a2da724ad7c8e1165a8b69c92b5c2302516391a724ad7c8a2cd891f69eb2b5c228b440559a724ad7c8e11458cd6
  | 5, 3, 15 => 0x9c92b5e0384516881a724d17089cca08e469c92b6033a8708a2da6c4ad708c01458e469c92b5c228b3ba45da7fcad7089f5280e469ff39256b845168c5a724ad708c997228b69c92b5e03005162b5a864e495ae1145a5069c92b5c2315562a2da724ad708a2ce38cf69c92b5c22e3516391a84c9f780e114595669c92b5c228b3e02c9a724ad708a2d281846
  | 5, 4, 0 => 0x9c92f1c228b38e559a724ad708a2d280b669c92b62b384516941a724ad708a2d101be69c92b5c228b30c391a724ad708a2d2805669c92b5c228b38e63d8004e495adc945a5059eb39256b846d0a2da724ad708d5d458e469c92a1c228b29e391a724ad6fea2c940e469c92b5c2358516391a724ad708a2d2801169c92b5c228b3ba251a724ad708a2d280186
  | 5, 4, 1 => 0x9f72b5c228b4a0881a724ad708a2d2809f69c92b5c228b3e0295a724ad708a2c9f0b669c92a1c228b282391a724ad734e1145a506a092b5ed376516391a724ad6f6a2d280e469c92b5c228b420559a724ad708a2ce39a369c92b5c22f6590a2da724ad750a2d3595669c92b5c228b25031da724ad93ee1145a206a0139256b846d0a2da724d17089ccab0b66
  | 5, 4, 2 => 0x9c92b5d23845169418004e495b0bdc228b500139256b846d063d4004e495ae114597e59c92b5c23535a6a2da724ad708ac54594169c92b614384516391a724a8708a2cab0b669c92b5c22e9576a2da724ad708c0145a2069c92b622b84516775a724ad832e114592869c92b5f238451607da724ad708a2cab0c669c936db628b2ac33da724ad7c8e11459f06
  | 5, 4, 3 => 0x9c931256b845169418004ad708a2cf800c59c92b5c228b2a8391a724ad708c016428b69c92b5c23686a6a2da724ad708a2ce915669c92b5c22ef51633d8004e495ae11459fc59c92b5c228b4a02c5a724d86d8a2cab0e4600139256b844a01816724ad7c8e11430e469c92b5c228b250375a724ad708a2d101a969c92b5c228b454181a724ad750e11459566
  | 5, 4, 4 => 0x9c92b5c228b3ba629a724ad708a2d1018c69c92b5c22c35165598004e495ae119a28b59c92b5d828b2ac391a724ad708a2cd8956600139256b845169256724ad708a2cab0f769c92a5e0384516559a724ad708bd1458cf69c92b5c22c75164a1a824ad6eca2d280e469c92b5c228b29a391a724ad708b154595669c92b5c228b4d671da724db95aee9459566
  | 5, 4, 5 => 0x9c92b5e5384516391a724ad708b7d458e469c9329c228b38e559a724ad708a2c940da69fb39256b84516941a724ad708b4d459c769c92b5c22842ac391a724ad708a2ca78b669c92b5c228b3ba29da724ad708a2ccf0e469c92b5c23005163b5a724ad708a2d248e069ff39256b7b5169418004e495ae114581e59c92b5f22d34d6391a724ad708a2d0e1566
  | 5, 4, 6 => 0x9c92b5c230022c391a724ad780a2cab0a4600139256b846d09ad6724ad708a2cee95669c92b5c228b16c0a9a724ad708da1459c769c92b5c22da516391a824e495ae11b428b6a092a1bb28b2ac391a7fcad7089f4a08e469c92b5ddb84516559a724ad708c998028b69c92b5f228b23e33da724ad832e11459dd69c92b5f228b22c391a724ad85ae1145a206
  | 5, 4, 7 => 0x9fb2b5c227d2ac391a724ad708a2d34a5069c92b5c228b2ac3d9a724ad6f6a2ca08e469ff2b5bda7d2ac391a724ad708c01458d769c92b5f2384516095a724ad89ee114595669c92b5c22c2516941a724ad708a2c7203369c92b5dd3845164a1a724ad708a2ca08b669ff2b5c227d2ac2d9a724bb95ae1145a3169c92b62b384516505a724a4708a2cab0cf6
  | 5, 4, 8 => 0x9c92b5bda8b2ac2d9a724ad708a2d100e469c934656b845167c1a724ad708a2d1006869c92b5e038451671da724ad8bce11458e469c92b61d384516201a724ad708a2d188a669c92b5c228b3e0031a724ad708b153c95669c936db62d3516559a724ad7f0e1145956695b27dec384516391a84c9f708a2cab0e469c92b5c2353600a2da724ad708a2ce39896
  | 5, 4, 9 => 0x9e72b5c228b282391a724ad7bae11458e469c92f1c23005162d9a724ad708da1458416a092b5bb28b29e391a724bc708a2c9a0b669c92b5c228b368391a724ad708a2ce39be69c92b5c228b4a08c5a724ad708bdd458e469c92b5c228b330559a724ad708a2c938e469c92b5cf3845169418004e495ae11a1a8b5a0d39256c3a708a2da724ad7bcdd9458e46
  | 5, 4, 10 => 0x9c92b5c22e9516941a724ad708b213595669c92b5c228b2ac1f5a724ad708a2c9c8cf69c92b61d3845162b5a723845164a07207e69c92b5c232c516391a724ad708da14591969c92b5c22ef5a6a2da78cad708c01458cf69c92b5c228b3ba691a724ad708a2cab0cc69e339256b845168c5a724ad93ee11459c769c92b5d2384516505a56c9f708a18ab0e46
  | 5, 4, 11 => 0x9c92b5f2384504391a724ad708c01459c76a092b5bb28b282391a724ad708bd169a8b69c92b5c228b3ba181a724ad708a2d280ab69c930a56b84516881a81ce495ae1145a5069c92b5c22fa516391a724ad7c8c01358e469c92b5c228b2000a9a824e495ae1145a3f6a1339256b8450c941a724ad708ced4595669f139256b8451671da724ad708ad9459566
  | 5, 4, 12 => 0x9c936e56b84516881a724ad708a2ce39a969c92b62ab84516559a824ad6eca2cab0b669c92b5c228b3d02c9a7d4e495ae11459f069c92b5c236c5168a9a724ad708da17a28b69c92fe56b84516941a724ad708a2d2800d69ff39256b84584559a724ad708da145a736a0939256b84516905a724db780db14595669c92b5c228b4a0009a724ad708a2d280c26
  | 5, 4, 13 => 0x9ff39256b84516881a724ad6e2a2cab0e469c92b5c228b486391a724ad702a2cab0e469c92b5c228b2ac33da724ad708a2cab0be69c92b5e03845dea2da724ad762a2d3595669c92b5c2326516391a724ad708a2cdf94169c92b5f22d351647da724ad874f01458ad69c92b5c2368608a2da724ad708b054595669c92b5c228b38033da724ad7aaa2c8e8e46
  | 5, 4, 14 => 0x9c92b5c228b2501cda724ad780e117a28b69c92b5e8372516391a724ad7089e4ab0cc600139256b845167c16724ad708a2d2811569c92b6143da708a2da724ad708a2cab0bb600139256bc06009ad6724a4708b4d4595669c92a5c228b2ac391a724ad708a2d2803669c92b5c2368516251a724ad708a2c998cf69c92b5f2384516381a724ad6d89e4ab0e46
  | 5, 4, 15 => 0x9c92b5c2353516391a724ad88ee114595669c92b5c228b3a6505a724ad708a2cf811f69c930656b845169418004e4708a2d1501859c92b5c22c2516505a724ad708a2d2801769c92b5c2359596a2da724ad708b354595669c92b5c228b2ac2dda724ad850ed5c228b69c92b5c2357516941a724ad708dd945a3169c92b5c228b2ac371a724b395ae1145a506
  | 5, 5, 0 => 0x9c92b5c228b4a0201a724ad708a2d1894169c92b608b84516391a724ad88ae11b428b69c92b5f23c051647da724ad708a2cab0ea69c92b5c2305600a2da724ad874e1145a2069c92b5c228b19e131a724ad708a2c7204b69c92b5e7b84516391a724ad7c2e11458e469c92b5c228b360559a724ad762e114595669c92b5c228b25c391a724ad708a2cb20e46
  | 5, 5, 1 => 0x9c92b5c228b38e391a76ce495ae1145a50699d2b5c228b2ac33da724ad708a2d280ad69c92b5c228b38e1a1a724d995ae1145a5069c92b5c22792ac33da724ad798e11458e4600139256a8b4540f16724bc95ae1145a3169c92b5c22d35164e5a724ad850e1145a5069c92b5c228b4544a1a724a4780e11459566a0d39256b84516941a724ad708ab9459566
  | 5, 5, 2 => 0xa1339256b8451691da724ad708c014584069c92b5c236851629da724ad758e114595660013c656b845168816724ad708aa945a5069c92b5c2377516941a724ad736e114595669c92b5c228b4ae57da724d195ae116595669c92b5c228b2843918004e495ae1145a3d59c92b5c228b282309a7ace495b0e9c228b600139256c2e708a2d6724ad708a2cb08e46
  | 5, 5, 3 => 0x9c936db628b2ac391a724ad708da14595669c92b5e028b4d6559a724ad708a2cb90e469c9345f23844e6391a724ad780a2d280ad69c92b633b844d6391a724ad708a2d2809069c92b5dd376516559a724ad88a9acab0cf69c92b5e03845164e5a724ad708db1459dd69c930a56b8451671da724ad76ce114595669c92b5c22d3516559a724ad708b7958a8b6
  | 5, 5, 4 => 0x9b12b5c228b27c391a724ad708a2c7208c69c92b5c228b3a44a1a724ad708a554595669c92b5c228b4fa7c1a724ad708c5d4595669c92b5d43845164a1a724ad7c8ac545a6b69c936e56b8451671da724ad708d614594169c92b5f4384516941a724ad708a2d1512469c92b5c228b1c80e18004e495ae10bf06059c92b5c228b358559a6c4ad708a2d280e46
  | 5, 5, 5 => 0x9c92a1f23845163918004e495ae394595659c92b5c236858ea2da724ad708c0158a6b69c92b5c22d3516131a724ad708a2cdc8b669c92b629384516559a724ad708bbd458e469c934656b845f0391a724ad832f01c228b600139256b8451619d4004ad708a2d2b80c59c92b5c228b4a0209a724ad708a2d2803369c92b5c22ce504559a724ad850e11bb28b6
  | 5, 5, 6 => 0xa012b5c22c7516559a724ad708ae54595669c92b5f2b84516391a724ad708a2cd795669c92b5c22e7516391a724ad708a2cd892869c92d656b84516941a724ad708a2c940f769c92b5c228b1c8225a724ad780e11459566a1327dc228b4a0559a724ad708a2cab0f16001391c228b3ba0616724ad88ce114595669c92b5bfb00516391a7fce495ae11459c76
  | 5, 5, 7 => 0x9c92b5c228b35a559a724ad708a2cab07669c92b5c228b4a0029a724ad708b79458b669c92b62a384516559a724ad708a2cf28e469b736256b84516941a724ad708b4d3c95669e339256b84516881a724ad7c8e1158a8b69c92b5c234b600a2da724ad708bd1458e469c92b5c228b37c559a724ad708c01458c769c92b5c228b4a0881a6c4ad708a2cab0c96
  | 5, 5, 8 => 0x9c92b5c22ef232391a724ad7809cd3595669c92b5e0384516131a724ad708a2cab0e669d539256b84516941a724ad7c8a2c8f8e4600139256a8b3ba0f16724ad8cec01358e469c936db62792ac391a724ad708a2cee92869c92b5c2368516181a724ad708a2d1f95669c92b5c22c8516941a724ad874e11459c76a0939256c3a708a2da674ad708b4d459566
  | 5, 5, 9 => 0x9c92b5c228b4ae031a84c9f708a2c940e469c92b5bfa862ac391a804e495ae1145a5069c92b64f3846d0a2da724a4708a2cab0e469c92b5c228b36c3918004e495ae11ab28b59eb39256b84516941a724ad7c8a2d358b669c92b6173de708a2da724ad708b114595669c92b5c228b3ba749a724ad708c01458dd69c92b5c228b482559a724ad93ce1169a8b6
  | 5, 5, 10 => 0x9c92b5c228b37a391a724ad708a2caf8b669c92b5e028b2822b5a7fcad7c8e113e8e469c92b6133d8708a2da724ad708bbd398e469c92b5c230058ea2d8004e495ae11459e859c92b5e03844f2559a724ad708c01358b669c92b5c228b4a0041a724ad8cce11458e469c92b61d384516089a724ad708a2d280ed69c92b622ad34d6559a7b4e495ae1145a506
  | 5, 5, 11 => 0x9c92b61d384516465a724ad7c8de1458e469c92b5f23845162d9a724ad708a2c940cc69c92b62b3e4708a2da724ad708a2cf803c69c92b5ff3c0708a2da6c4ad708a2ca08e4699d2b5e0384516559a724ad708a2ccc12869c92b5c228b4a0169a724ad708a2d1889e69c92b5c228b236391a724ad708a2d150cf69c92b5e0399516559a724ad85ee1145a316
  | 5, 5, 12 => 0x9c92b5c22ef22e391a83ce495b0e9c228b69c92b5c228b3e0061a724ad7c8ded458e469c92b5c228b36a2d9a724ad80ce11458e469b12b5c228b2ac2d9a724ad93cf01c228b69c92b5e028b352559a724ad708c01458da69c92b5c2355516559a724ad708bc5458e469c92b5b928b2ac33da7a4ad708a2c920e469c92b5c2376516881a724c2708a2ce38e46
  | 5, 5, 13 => 0x9c92b5d93845165598004e495ae114325059c92b61d3845169cda724ad88af013595669c92d9c228b250391a724ad708b3d4595669c92b5c228b3e02d9a724ad708d4d45a5069c92b5c228b2723918004e495ae11aca8b59c92b5c228b4a00e9a724ad85ae114595669c92b5c228b4a035da724cc708a2cab0e46948e1145a7d2ac391a724ad708a2cee9246
  | 5, 5, 14 => 0x9c92b5c22ee516391a724bc708a2d280b669c92b5c228b438331a724ad7c8e91c228b6a1327dc228b248391a724ad708bad458e469c92b608b84516941a724ad708cd174a8b69c92b5c228b4a002da724ad84ee114595669c92b5c234b516391a84ce495ae1145a3169c92b5c235558ea2da724ad708a2d1014169c92b5c22d3540559a724ad774e118028b6
  | 5, 5, 15 => 0x9c92b5c22cb4fa559a724ad7b6e11458e469c92b5c228b4a0011a724ad832e11458e469c92b5c228b25033da724ad708a2cab0f569c92b5c228b380391a724ad942e1145a5069c92b613384516391a724ad6f8b4d4595669c92b5c22f8230391a724ad93ce118028b69c92f256b84516881a78cad708a2d280cf69c92b5eaa8b23e391a724ad708a2cf809f6
  | 5, 6, 0 => 0x9c92b5c232c56ea2da724ad708a2d281c76a0939256b845169418004e495ae10f8060500139256b84544a2d4004e495ae1145a5759c92b5c237f516941a724ad708a2cab0e46a092b5f23765163918004e495ae1145a6359c92b61d384516251a724ad874f914591f69c92b5c22c8516505a7fcad708b213e95669c92b5c228b4a0259a724ad7c8e1169a706
  | 5, 6, 1 => 0x9c92b5c23565169f5a724ad708ac14595669c92b5c228b298369a724ad762e114592869c92b5c228b2ac3b1a724ad708a2c950e469c92b5c22af516559a724ad708bf9430e469e339256b8451671da724ad796e11458e469c92b5bfa8b2a4391a724ad708b4cab0a769c92b5c228b4d68a9a724ad708a2c998e469c92b5c228b4a0255a724cf7089ccab0e46
  | 5, 6, 2 => 0x9c9369b628b2ac391a724ad708a2d2802269c92b5c228b4622c9a724ad84af01c228b69c92b9c228b2ac391a724ad7c8b5d458e469c92b5c228b2ac34da674ad708a2c9c8e469c92b622c3a708a2da724ad708b4d45a2a69c92b5eab845162d9a724ad708db1b428b69c92b5c22c74d6559a724af708a2cab0e469c92b5c228b2823b5a724ad708a2cb00e46
  | 5, 6, 3 => 0x9c92b5beb00516391a724ad708a2c920cf69c92b5c228b4a0105a724db6d8a2d2815669c9309c228b3ba4a1a6a4ad708a2cab0e469c92b5b92d3516559a724ad708be13e8e469c92b610b84516559a724ad708a2c990e469c92b5e036d516559a724ad708a607202a69c92b5d6372516559a724ad76ee114595669c92b5c22cb5168c5a724ad708a2c7204c6
  | 5, 6, 4 => 0x9c92b62c384516391a724ad708bd5458e469c92b61d28b4d6559a83ce495ae1145a506001391c23685160616724ad708a2d1d15669c92b5c228b2ac2a1a724ca95ae1145a2069c92b5c22792ac391a724ad708a2ca08d769c92b5c228b4a0465a724ad708a2cab02669c92b5c228b33a391a724ad8a2e114595669c92b5f2384584a2da724ad708a2cee8cf6
  | 5, 6, 5 => 0x9c92b5c228b4e6941a724ad80cf35c228b69c927dc228b4e6941a724ad708dd9459c769c92b5e03845168a9a724ad708a2cab04469c92b5f23845168c5a724ad7fce11458e469c92b5c22d35164e9a724ad6fea2cab0e069c92b5c22c25167c1a724ad708c0145873699d2b5c228b2ac391a724ad708a2d3ca5069c92b5da28b4d6559a724ad708bbd45a506
  | 5, 6, 6 => 0x9c92b64fb845168a98004e495ae114125059c92b5c22ab516559a724ad780dc94595669c92b5c22d35164a1a724ad708a08ab0dd69e32b5c228b28233da724ad93ce11458e469c92b5c22f4516941a724ad708a2cab0ca69c92b61d38451629da724ad708a2cab0e1600139256b846a8a2d6724bc708a2ca08b669c92c656b84516941a724ba95ae1145a506
  | 5, 6, 7 => 0x9c92b5f2384516309a724ad708a2cab0af69c92b5c228b2cc391a724ad708a2cd612869c936db628b250391a724ad88a9acab0e4600139256b685160f16724ad768e114595669c92b5c23685164a1a724ad780a2d3592869c92b61d3845165598004e495ae1145a4759c92b62b2aa516559a724ad708c1145a5069c92b5c22bb516559a724ad708a2d0b0e46
  | 5, 6, 8 => 0x9c92f256b8451671da724ad7089f535a5069c92b5c228b3e02ada724ad708da1458aa693ee113ea732ac391a724ad548a2cab0e469c92b5c23005168a9a724ad7a8a2cab0e469c92b622a8b4d6941a724ad708a2d2809469c92b5f228b4a047d8004ad708a2d1880c59c92b5c228b38e505a724ad708a2d2811769c934656b8451680da724ad708a2caf0e46
  | 5, 6, 9 => 0x9c92b5c228b19e221a724ad70aa2cab0e469c92b5e03844f4559a724ad780e114592869c92b5c228b490391a724ad7c8e115928b69c92b5c228b4fe941a724ad898e1145956600139256b8e2ac1816724ad708a2cf80c269c92b5c228b4d6775a724ad708a2cab0d269c9291c228b4a0559a724ad708a2d2807069c92b5c228b2783918004e495ae11458565
  | 5, 6, 10 => 0x9c92b5c22d3516775a724ad708b4d4592469c92b5c22d34de559a724ad7e4e114595669c92b622b84516941a724ad708be145a2a699d2b5c22732ac3918004fb95ae1145a2059c92b5e8b84516391a724ad708a2c7202b69db2b5c228b2ac33da724ad76aa2d35956600139256b9a708a2d6724c2708a2c940cf69c92b5c22872ac391a724db95ae1145a166
  | 5, 6, 11 => 0x9c92b5be28b2ac391a724ad7089b4ab0e469c92b61d384516181a724ad80ce1145a5069c92b5c22a0516941a724ad708a2d2811269c92b5c228b1c806da724ad89ce114595669c92b5c228b3d02d9a724c2708a2d281c769c92b5c228b1c8245a724ad8cee11458b669c933656b84516941a724ad8cf159c228b69c92b5e028b3722b5a724ad708a2cee89d6
  | 5, 6, 12 => 0x9c92b5c22ca516559a724d195ae1145a3169c92b5d828b2ac2c98004e495ae114590c59c92b5c228b454479a724ad708a2d2809869c92b5c22c9516559a724ad750e118028b69c92b5c228b462031a7acad708a2ca08b669c92b5dab84516559a724ad708ba5358e469c92b5bfa8b4a0391a724ad708a2d2813969c92b612b84516391a794ad708a2ca08e46
  | 5, 6, 13 => 0x9c9299c228b2ac391a724ad708a3945a5069c92b5c22ee2ac391a724ad6e4a2c9c8e469c92b5c2290516941a724ad93d0e9c228b600139256b845164016724ad874a2cd495669c92b5ba28b2ac391a724ad708a2d280c7600139256b8451680d6724a4708a2c940e469c92b5c228b32c559a724ad708a2ca50e46a1339256b84516881a724ad708a2d241526
  | 5, 6, 14 => 0x9c92b5c228b3e0201a724ad708a2cce0e469c92b5c23005163dda7acad708a2d100e469c932a56b8451671da724ad708a2d280a76a1139256b84516941a724ad708a2cab04569c92b62db84516391a724ad708a2c7202969c92b5e0384516775a724ad708a2cf30e469c92b5e0384516491a724ad7bca2c8f8e469c9345c22732ac31da724ad6d8b4d359566
  | 5, 6, 15 => 0x9c92b5c228b3e02b5a724ad874e1145a6f69c92a1c228b2ac2d5a724ad708a2d280dd69c92b5c228b4c6061a724ad708a2d2815669c92b5c228b454391a7dce495ae1145a2069c92b5f22d3554a2da56c9f708dd945a5069c92b64fb845167758004e495ae11459bf59c92b5c228b4a01e9a724ad708a2d2807e69c92b5c23005166c5a724ad944e1145a506
  | 5, 7, 0 => 0x139256b8451674d6724ad7c8f01458ad69c92b5ef3845162d9a724ad708a2d281776001391c228b0d0061684c9f708a2cab0b269c92b61ea6b2ac391a724ad708c01459dd69c92b5c228b3ba4d18004e495ae11459d459c92b5b928b2ac3918004e49a2e1139a5059c92b5c228b1c828da724ad708a2cd00cf69c92b5c22ff516391a724ad708b91458cf6
  | 5, 7, 1 => 0x9c937de4384516391a724a8708a2cab0dd69c92b5c228b4a0131a724ad7a4e11458e469c92b5c228b440699a85ce495ae1145a5069c92b5cfb84516941a724ad708a2d080e469c92b5c22ba516559a724ad708a2cd08cf69c92b633ad7516391a6c4ad7c8e11458e469c92f1c228b38e391a724c295ae1145a2a69c92b5c22c7516941a724c2708b4d459286
  | 5, 7, 2 => 0x9c92b5c228b2ac069a724ad708a2d1891f69c92b5c2300516661a784ad708a2cab0b269c92b5c22b3516941a724ad790e11458b669c92b5c2315516559a724db95ae1145a2a69c92b5c228b4a0369a724ad708b4545956600139256b845168c56724ad708da1458cf69c92b5c228b274391a84c9f708c01458e469c92b5c22c22ac2958004e4950e1145a505
  | 5, 7, 3 => 0x9cd2b5c228b2ac391a724ad708a2ce90e469c92b5f2384516881a724ad708b4c940a769ff39256b845168a9a724ad708a2d2806069c92b5c2300516331a724ad7089e52815669c92b5bfa8b282391a724ad7089e8ab0e469c92b5c236851663da724ad87ae1145a5069c92b5c228b2a2391a724ad875095c228b69c92b5c228b2503918004e495aa2c3403c5
  | 5, 7, 4 => 0x9c92b64f384516941a724ad6e49ccab0e4699d2b5b928b2ac391a724ad708a2ca78dd69c92b61d3846d8a2d8004e495b1593595659c936e56b84516841a724ad708b4d3f15669c92b5c228b2922d9a724ad708a2d2800e69c92b5bfa8b2ac2d9a724ad708a2ca08c7699d2b5c228b4a0559a724ad774e1145a5069c92b5c22f651633da724c2780e11459286
  | 5, 7, 5 => 0x9c92b622a6b4a0559a724c595ae1145a506a1339256b8451671da81c9f708a2cab0e460012b5c228b440031684c9f708a18ab0e469c92b5c228b4a003da724ad708a3cab0e469c92b5f137f516391a724ad708a2c6788769c92b5c228b438391a724ad7c8e116428b600139256b915163916724ad708a2d2806e69c9341c22732ac3918003845169400c00c5
  | 5, 7, 6 => 0x9c927dc22b7516559a724ad708c01458cf69c92b5c22f0516391a724ad708a2c9a0cf69c92b5f53845163918004e495aa54ab03c50013fe56b844fa9416714ad708a2cab0e469c92b5c228b42c4f9a724ad708a2ca08dd69c92b5c22e45a6a2da724ad708d6545a3169c92b5c22d32ac291a724ca708a2ce38e469c92b5c228b2be3b5a724ad708c00cc1196
  | 5, 7, 7 => 0x9c92b5c228b4a0185a724ad708a2cab0a269c92b5c228b1c81718004ad5169401e00c59c92b5c228b4de9418004e4874e114581859c92b5c23685c8a2da724ad7089e4940e469c92b5f23845163b5a724ad8869acab0e469c92b5c23685169ad8004e495ae11aba8b59c92b5c228b3ba391a724ad708a2c920e469c92b5c22b75165598004e495ae11ac28b5
  | 5, 7, 8 => 0x9c92b5fc384516391a724ad762e118028b69c92b5c22f851633da724db95ae1145a1c6a0539256b846d0a2da724ad708da169a8b69c92b5c23685164718004e495aded45a5059c92b5c228b286391a7dce495ae11459c769c92b5c228b2d23dda724ad708b4d459a169c92b5c22c12ac33da674ad708a2c940e469eb39256b845167c1a724ad708b1d459416
  | 5, 7, 9 => 0x139256c3a5160f16724ad708a2d050c769c92b61d3845164a18004e495b0a1c228b59c92b5c228b4fa8c5a724ad7c8e11458d769d939256b84516941a724ad780e117228b69c92b5ec38451633da724ad708aed459286950e11bb28b2ac391a724ad8c6e11458e469c92b5c228b282369a724ad708a2ccb95669ff2b5c227d2ac369a724c295ae11459dd6
  | 5, 7, 10 => 0x9c92b5c228b2ac119a724ad708a2d2807369c92b612b84516941a724ad708a18ab0cf69c92b5c22f65a6a2da724ad7a8a2c940e469c92b5c228b440031a724db95ae11459dd69c92b5c23345169cda724ad6d8a2d35a5069c92b5c2320516559a724ad88a9ac940e469c92b5c230023233da724d995af91458e469c92b5da3845164a1a724ad886e1145a506
  | 5, 7, 11 => 0x9c92b5f22aa5163918004e495ae103005659c92f1f23845162d9a724ad708a2c8003c69ff39256b844fa941a724ad708ced458e469c92b5c228b4a0199a724d1708ba5398e469c92b5c228b328559a724ad780e11459a169c92b5c228b2ac339a724ad6f6a2cab0da69c92b633b844e0391a724d195ae1145a2069c92b5dd384516505a724ad708a2ca20e46
  | 5, 7, 12 => 0x9c92b5c236c516941a7249f708db145a50600139256be45a69ad6724ad708b4d4588769c92b5c228b2ac0dda724ad79aea1c228b6a1327dc228b2a4391a724ad708a2d2805f600139256bb05165596724ad708a2ca60cf69c92b5e03846d0a2da724ad708a2d0515669ff39256b84516775a78cad7c8e11458cf600141256b765169416824ad6eca2cab0dd6
  | 5, 7, 13 => 0x9c92b5c228b098119a724ad708c0169a8b69c92b5c22e1516391a724ad708b4d4593469c9309c228b250391a724ad708a2c7208869c92b5c22d3550559a724ad7c8e11459c769c92b5c2316516941a724ad93ee11b428b695b2a1bb28b2ac391a7acad708bd1458e469c92f1c228b3e02d9a724ad708a2d1b95669eb2b5c228b4a0881a724ad708bc9458e46
  | 5, 7, 14 => 0x9c92b5b928b4a0559a724db6d8c01458e469c92b5c228b3e071da724ad708da18028b69c92b5e03005169ada824e495ae11459f069c92b5d4b84516559a78ce495ae1145a2a69b12b5c228b276391a724ad708a2ca38e469c92b5e03845eca2da724ad708a2d2818869c92b5c228b4a08a9a724ad708a2cf809669c92b5c23435dea2da724ad708a2cf818b6
  | 5, 7, 15 => 0x9c92b64fb845166f9a724bc708a2d281c769c92b5e038451621da724ad708a2d3aa5069c92b5bda7d2ac391a724ad708da1459a960012b5c228b38e0314004e4708a2d28018500139256b84218181684cad93ee1145a5069c92b5dab845164a1a724ad708a2d2805e600139256b845160cd6724ad7a8a2c920e469c92b5c22e2516391a79ce495ae1145a506
  | 5, 8, 0 => 0x9c92b5c228b2d233da724c795ae1145a2069c92b5e0384600a2da724ad780e11459346a1327dc228b2ac381a724ad708b4cc7956600139256b845168816724ad7b0e1169a8b6a0939256b76516941a724ad708a2d1883c69c92b5c228b2ac38da724ad708a2d2821069c92b630b84516391a724ad708c05458e469c92b5c22ee250391a724ad708be169a8b6
  | 5, 8, 1 => 0x9c92b5c228b3f8559a724ad708a2d3f25069c92b5c228b4a04a1a724ad708b4d43156600139256b84658a2d6724ad85ee114595669c92b5c236831e559a724ad708a2cbf15669c92b5c228b462061a724ad708a2d1011f69c92b5c2318516391a724ad708a2ca90cf69c92b5c22f24f2391a724ad708a2cab0d869c92b5c23005a6465a724ad708d5569a8b6
  | 5, 8, 2 => 0x9c92b5c23765168a9a724ad708a2d280aa69c92b5b928b250391a77ce495ae1145a5069c92b5c228b2ac3a5a724ad708a2cab0e269c92da56b84516941a724d795ae11b428b69c92b5d4384516941a724ad708b65458e469c92b5c228b3e0465a724ad708a2ca087369c92b5c228b4622d98004e495aa2d2803c59c92b5c236e516941a724ad708da1801196
  | 5, 8, 3 => 0x9c92b5eb384516391a724ad708a08ab0cf69c92b5c228b3ba1b5a724ad708a2d2495669c92b5c228b46227da724ad708a2cd00e469c92b5c22e4516391a724ad708d596428b69c92b5c22e95162d9a7249f708b91458e469c92b5c228b4a0075a724ad780e117c28b69c92b64fb84582559a724ad842ec5c228b69c92b5c22d3516531a724ad708a2cca9566
  | 5, 8, 4 => 0x9c92b5c22d34d6559a724ad8c4e11458e4600139256b8464ca2d6724d195ae11459c769c9291c2300516391a724ad780e118011969c92b5c228b38e031a724ad708a2d2806b69c92b5c22ee248391a724ad708a2d281b169c92b5c228b4a03dda724ad708a2d399f069c92b5c2334516559a724ad708a2d280a469c92b5ec3c0708a2da724ad708a2cf31416
  | 5, 8, 5 => 0x9c92b5c2368516391a724ad708da13595669c92b5c23685161a1a724ad708b4cd08a769c92b553a8b2ac3918004e495ae114586a59c9329c228b4a071da724ad780e114315669c92b5e33845163918004e495ae1145a4359c92b5c228b4545058004e495ae111886059c92b5c228b3e0795a724ad708a2cd08e469c92b61d38451633da724ad940e1145a506
  | 5, 8, 6 => 0x9c92b5e6b8451633d8004e495ae11a9a8b59c92b5c228b2b4391a78ce495ae11459dd69c92b617bba708a2da724ad84ef01c228b69c92b5e0384516531a724ad708da1698a769c92b5c228b4a0775a724ad708a2d2812469c92b5c228b3e0251a724ad874e114598f69c92b5c228b2fc181a724cf95ae1169956600139256b845303916724bc95ae1145a2a6
  | 5, 8, 7 => 0x9c92b5c22ea5163918004e495ae447206059c92b5c22d35165498004e495b045c228b59c92b5c2343516559a724ad708b4d459696a1327dc228b4a0391a724ad708a2c7204f69c92b5c22d8516391a724ad708a2cb902569c930a56b846d0a2da724ad708bd9458e469c92b5c228b4a01bda724ad708bbd358e469c92b5e02d34d6559a724ad708a2cab0716
  | 5, 8, 8 => 0x9c9291c228b298391a724ad750e114594169c92b5c228b1c821da724ad708a2d280cc69c92b5c22cb516559a724ad708a2cab0cd69c936e56b846d0a2da724ad708a2cab0b269c92b5f237f516391a724ad708a2d2819869c92b5c236b516941a724db708db145a5069c92b5c22f44d6391a724ad708a2cdf0e469c92b622b845167c1a724ad708a2d3ea206
  | 5, 8, 9 => 0x9c92b5c22d3504559a724ad708a2c9a0e469c92b5c2379516941a724ad708ced45a5069ff39256b846d0a2da724ad874e1145a6b69c92b5c228a2ac391a724ad708add4592869c92b5c228b47e391a7acad708a2ca08d7600139256b8451671d6724ad708a2cab0db69c92b5e738451639180049f708a18ab0e459c92b5f238451631da724ad7b4e11458cf6
  | 5, 8, 10 => 0x9c92b5c228b362505a724ad708dd9459dd69c92b5c228b2a6391a724ad708a2ca08f769c92b5c228b4a0025a724ad780e114596969c92b5c23005a629da724ad7b0a2d358e469c92b6133e4708a2da724a8708a2c938e469c92b5c228b482391a724ad708a2d2806369c92b5c228b38e47da724ad708aa145a5069c92b5c228b27c331a724ad708c01458e46
  | 5, 8, 11 => 0x9c92b5c228b2ac1d1a724db95adb145a5069c92b61fa6b2ac391a854e495ae1145a50693ee11bfa8b2ac391a724ad708a2cf80a769c92b5c228b4a0249a724ad770e114595669c92b626b84516559a724ad874e1169a8b69c92b5c22c12ac391a724ad708a2d2b8ed69c92b5c228b2ac11da724ad8cef91358e469c92b5c234b5167c1a724ad780e11459526
  | 5, 8, 12 => 0x9c92b5c22d0516559a724d17089ccab0cf69c92b5e03004d65598004d895ae1145a5059c92b5c228b4a033da724ad708be1458e469e92b5c228b282391a724ad874e11b428b69c92b61d3c05169ad8004e495ae114597259c92b5c22b5516559a724ad70ee1145a5069c9309c228b4a04a1a724ad708a2d280ac69c92b5d828b2ac2d9a724ad7c8e11458dd6
  | 5, 8, 13 => 0x9c92b5ceb84516391a724c2708b91458e469c92b5c2355516391a694ad708b4d4595669c92b5e0384504559a6a4ad708c01458e469c92b5f238458ea2da724ad708a2c1e03369c92b5c228b2ac07da724ad7a8e11458e469c92b5ec384516391a724ad708a2cee94169c92b5c228b2ac3a1a7f4e495ae1145a5069c92b5c228b3e0559a724ad708a2c8d0e46
  | 5, 8, 14 => 0x9c92b5c23004f2391a724ad708a2cab0ae69c92b5c228b4a068da80ce495ae11b428b69c92b5c22862ac391a7249f708a18ab0e469c92b616b84516391a724ad708da14583f69bd2b5f2384516391a724bc95ae11459dd69c92b5c228b250119a724ad708a2c9f0cf69c92b5c228b4a063da724ad79ae1169a8b6a1339256b84516921a724ad708c008c8e46
  | 5, 8, 15 => 0x9c92f5c228b250391a824e495af55458e469c92b5c228b50c941a724ad708a2cab0a069c92b5e0384516541a724ad874e114592269c92b5f2384516369a724ad87ee1145a5069c92b5c22b4516559a724ad762e1145a5069c92a1c228b2ac33da724ad708a2cab0c56a1327dc228b282391a724db79adb1458e469c92b61d3c0708a2da724ad708a2d1003c6
  | 5, 9, 0 => 0x9c92b5ed3845a6a2da724ad708b95458e469c92b5c228b2823318004e495ae11459e559c92b5c22f8232391a724ad7c8e11458de6a1327dc228b2ac2d9a724ad93f0e9c228b69c92b5c228b330505a724ad708a2d1001869c92b613b84516391a724ad708a2ca60e4695b27dbfa8b2ac391a7f4ad7089f4ab0e4699d2b5c2300516391a724ad712e1145a506
  | 5, 9, 1 => 0x9972b5c228b2ac391a724e395ae1145a5069c92b5f227d4d6391a724ad832f55c228b69c92a9f2384516391a724ad79af01c228b69c92b5c2300576a2da7ecad6eca2cab0e469c92b5c228b36e391a724ad708a2cab0c469c92b64fbd4516391a84ce495adfd45a5069c92b5f23ba708a2da724ad708a2d1509e69c92b5c228b4402d9a724ad708a2cab0236
  | 5, 9, 2 => 0x9c92b5c228b29e33da724ad7e4f01c228b69c92b630384516391a724ad708a2d35a5069c92b5eeb7b516391a724ad708a2d1009f69c92b652384516941a724ad93cf91c228b69c92b622b004d6391a724ad708a2d3e9c769c92b5c228b3e0181a724ad708a2d1e95669c92b5da384600a2da724ad85ce114595669c936256b84516941a724ad874e118028b6
  | 5, 9, 3 => 0x9c933e56b84516941a724b6708a2cab0b669c92b5c228b19e0a9a724ad708a9545a5069c92b5c23004fe391a724ad708a2cab0c069c92b5c228b2ac1c9a724ad708a2d1888069c92b5d0384516941a73ce495ae1145a5069c92b624b84516559a724ad7c8e113d8e469e32b5c228b440559a724ad874e11459a96001391c22500c00616724ad708b9145a506
  | 5, 9, 4 => 0x9e32b5c228b29233da724ad874f61c228b69c9345c22d34e6559a724ad708a2ca08cf69ff2b5c227d2ac33da724ad708a2d281a169c92b5c228b4a0275a814e495ae1145a5069c92b5ed3c0708a2da724ad708b4d45a506a092b5da384516559a724ad708a2cab0256a1339256b845168a9a724ad708a2d2811c600139256b844401816724ad738e1145a506
  | 5, 9, 5 => 0x139256a500c00f14004e495b019c228b59c92b5c22d4516559a724ad708a2ca90e469c92b5c22d35164f9a724db6d8a2d280e469c92b5c228b2d2391a724ad708da145a5069c92b5e028b4d69418004e4984e11459c759c92b610b84516391a56c9f708b1d4595669c92b5c22981c80f1a724ad708a2d1d14c69c92b5c228b4622b5a56ca47089f4ab0e46
  | 5, 9, 6 => 0x9c92b5c228b25a391a724ad708a2c720a169c92b64fb845dc391a674ad708a2cab0c469c936db628b27c391a724a8708b4d4595669c92b5c228b4d0941a67cad7089f4ab0e469c92b5c228b256391a724ad6f6a2cab0cf69c92b5c23155169ada724ad708ab54595669c92b5c2300540391a724ad708a54ab0e469c92b5c228b47a369a78ce495ae11b428b6
  | 5, 9, 7 => 0x9c92b5c228b290391a724ad84eed1c228b69c92b5e03845169418004e495ae11a5a8b59c92b5dab84600a2da724ad708a2cab07b69c92b5deb84516559a724bc708add4595669c92b5c22f6516941a724ad708b2cab0a76a072b5bb28b2ac391a724ad708a2d2818969c92b61d28b4d6391a724ad708a2cf806c69c92b5d8b84516505a724ad708a2d1d0e46
  | 5, 9, 8 => 0x139256b845167016724ad708b4d3592869c92b612be4708a2da724ad708a2cc28e4600139256c26708a2d6724a6708c01458e469c92b5c22fb516391a824e495ae114125069c92b5c228b4a06f9a724ad6e8c01458e469c92b5ecb84516391a724ad708a2d1508169c92b5c22822ac391a724ad7089cd35a5069c9345e03844e6559a724ad708a2d281226
  | 5, 9, 9 => 0x9c92b61d384516391a724ad708a2c9a8e469c92b61d3845161a1a724ad708a2d2808769c92b5c228b38e0f1a724ad79aa2d358e4600139256c674d63916724ad708a2cab0b969c92b5c228b35c559a724ad708aed3595669c92b5e03845164f9a724ad780e118026f69c92b64fb845169418004e495b065c228b59c92b5f23845161cda724ad708a2d412506
  | 5, 9, 10 => 0x9c92b5c228b2ac381a7bce495ae1145a5069c92b5c2300516941a724ad772e114595669c92b5c228b324559a724ad708a2ce381869c92b5c228b4a04d1a724ad732e1145a5069c92b5c22d351653da724a8780e114595669c92b5c228b4a06eda724ad708a2d2823f6a092b5bb28b2ac33da7c4e495ae1145a5069c92b5c228b2a0391a724ad788e1145a506
  | 5, 9, 11 => 0x9c92b5c728b2ac181a694ad708a2cab0e469c92b5c228b4a06a5a724ad6e4c01458e469ff39256b845de391a724ad774a2cab0ad69c9291c228b4a0391a724ad708a2cab110695ae11459411c81fda724ad708b4d4582a69c92b5c228b38e2d9a724ad708a2d18a2069c92b5c2356516559a724ad708dd9b428b69c92b5c228b242391a7a4e495ae11459dd6
  | 5, 9, 12 => 0x9c92b5f3384516391a724ad708a2ce389f69df2b5c228b2ac33da724ad7b4a2d358e469c92b5c236c5167c1a724ad708d0d4592869c92b5c228b2e40f1a56c9f708a2d3ea5069c92b5c22d3516505a7fcad708b4d3e95669c92b5c228b2ac2e1a724ad708a2cf415669ff39256b845168e9a724ad79ae11458e469c92b5f23845168a9a724c295b0e9c228b6
  | 5, 9, 13 => 0x9c92b5c228b4a0631a724ad780e114594f69c92b5ec384516941a724ad708b2d4592869c92b5c228b2502c9a724a3708a2cab0e469c936e56c3a708a2da724db6d8a2ca08e46a1339256b84516775a724ad782e114595669c92b5f9384516391a724ad708da14594169c92b5e028b4d6505a724ad708be145a5069c92b622b844d6941a724e195b0e9c228b6
  | 5, 9, 14 => 0x9c92b5c228b322559a724ad708d654595660012b5c228b4540316724c395ae1145a5069c92b5bb36c5169418004e495ae10e386059c92b5e028b4a06a5a724db6d8a2cab0b669c92b5c23004a0465a724ad708d517a28b69c8e114595616c249a724ad708a2cab0c169c92b5c236856ea2da7ace495ae1145a3169c92b5bdad3516559a724bc95ae11b428b6
  | 5, 9, 15 => 0x9c92b5e0384516505a7fcad780e113e95669c92b625384516559a724d17089cc9c8e469c92b5c228b2ac091a724ad708a2d280036001391c228b3e00614004e495aff9c228b59b32b5bb28b2ac391a724ad708a192815669c92b616b84516941a724d795ae1145a5069c92b5ed384516391a724ad780e114582a69c92b5c228b3ba475a7fce495b0e9c228b6
  | 5, 10, 0 => 0x9c92b5c228b2963918004e495ae1145a1659ff39252384516941a724ad708a2d2814c600139256b845161b9686ce495ae1145a50600139256b845161a56724ad874a2cd48e4600139256c9e708a2d682ce495b0e9c228b69c92b5c228b2ac3b9a724ad708bbd458b669c92d256b84516941a724ad708a2cd794169c92edc228b2ac2c9a724ad708a2d2811e6
  | 5, 10, 1 => 0x9c92b5c228b4c6559a724ad780ded4595669c92b5f0384516391a724ad708bd1458b669c92b61d3b4708a2da724ad708a2ca00e469c92b617b8451633da724ad880a2cab0e469c92b5c22d34e8559a724ad708a2d2094f69c92b5c2343516775a724ad708a2d2809769c92b5c23205a6a2da724ad7c8ea1c228b69c92b5c2357516881a724ad708a2c5b0896
  | 5, 10, 2 => 0x9c92b64f467708a2da724ad85ce1145a2a69c92b5c228b4a0391a724ad708a2cab0f269c92b5c228b3ca2d9a724ad708a2d28068600139256a8b3e00f16774e495ae1145a5069c92b5c228b3e04a1a724ad708a2c900e469c92b5c228b28c391a724ad708a2c920b269c92b5c2368640a2da724ad708a2d2b95669c92b5c228b46235da824ad6ecb4d459566
  | 5, 10, 3 => 0x9c92b5c230056ea2da724ad708c01378e469c92b629b845165598004e495ae114586c59c9291c228b282391a7fca47089f4ab0e469c92b5f228b23e2d9a724ad7b8e11458e469c9345c228b4e6941a724ad708a2d1008069c92b5c22d34a029da724ad7c8e11459b169c92b5c236d516941a724ad7c8e11458f769c9345c22732ac391a724ad708b45431566
  | 5, 10, 4 => 0x9c92a1c228b2ac391a6c3846d8a2cab0e469c930a56b84516941a724a4708a2cab0b669e539256b84516941a724ca95ae11b428b69c934656b845168a9a724ad7c8e11420e469e32b5c228b46233da724ad708a30ab0e469c92b5d13845165598004e495ae1145a4859c92b5c228b454031a724ad708a2c9f0e469ff2b5c22c7516559a724ad708a18940e46
  | 5, 10, 5 => 0x9c92b5c228b4a0549a724db95ae1145a5069c92b5c22b1516559a724ad708a2d2816969c938656b84516941a724ad708a2cdc8cf69c92b5c228b462255a724ad708a2d2808e6a0939256b845168c5a724a46f6a2cab0e469c92b5c228b2ac325a824ad780dd9459566a0939254384516941a724ad7c8e11459dd69c92b5c228b4402b5a724ad874fc9c228b6
  | 5, 10, 6 => 0x9c92b61d28b4d6941a7fce495ae1145a5069c92b61d3845169c5a724ad708bcd458e469c92b5c2320600a2d8004e495ae114586659c92b5bb2d34d6559a724ad7089e5280e469c92b5fc3e4708a2da84c9f7c8e11458e4600139256b7f5169414004e495b095c228b59c92b5c228b2ac395a724ad6d8c01358e469c92b5c2372516941a724ad708c55458e46
  | 5, 10, 7 => 0x9b12b5b628b2ac3918004e495ae11459e659c930256b84516941a724ad7089e49f0e469c92b5c228b29e391a724ad708a2d2800069c92b5c228b2722d9a724ad708d514595669a3339c22732ac391a724ad7c8e114599869c92b5c22de51633da724ad708c0145846699d2b5c228b4a0391a724ad780b5d4595669c92b5f4b845165598004ad708a2cee80c5
  | 5, 10, 8 => 0x9c9345c22bb4e6559a724ad708aed45a5069c92b5c228b4a00eda724ad708a2c7202a69c92b5c228b462465a724ad708d2d458b669c92b5c228b48e559a724ad708a2d2801969b12b5c228b2ac331a724ad708a2caa8e469c92b5c228b250095a82ce495ae1145a5060013d656b845168816724ad7c8e11458cc69c92b62b28b4d6559a724ad708a09281566
  | 5, 10, 9 => 0x2724d095ae1145a5069e339256c3a708a2da724ad708a2cae0e469c92b5c23065a6a2da724ad88a9ad280e469c92b5da384516941a724ad708a2ca08e469ff2b5c227d2ac391a724ad708aa545a5069c92b61d384516941a724ad708a2c72085600139256b845168a96724ad7c8a2d358cf6
  | 6, 0, 0 => 0x9c92b5c228b2ac33c5638009c92b5f238451633da724ad708a2d399281c8f39256b845165588f8b67a1339256be4708a2c7238009c92b5e028b2ac0f18004e495aded459561c8d39256bc0708a2cab12879c92b5c228b2ac39030bce495ae1177a8b250391c004e495ae114595616cc00256a8b2ac3901e00c600139256c56708a2cab34e495ae1145a6f2ac391e724ad708a2ca091f1c8f39256b845169f5280e47
  | 6, 0, 1 => 0x9c92b5c228b2ac3902fbce495af91c228b1c82c1e724ad708c01458e415af3c6724ad708a2ca48e4700141256b765165587234ff9c92b5c227d2ac391e724ad708a2cab0e40e6f39256b845164a07209479c92b5c228b25045c723ce495adb145a6b2ac391e724ad708a2ca09181c8f39256b84600a2c72080700139256ba4708a2cab34e495b10dc228b2ac391e764e495ae11459561c8f39256c45708a2d281567
  | 6, 0, 2 => 0xa132b64fb845165587238009c92b5c22c2516559a724ad708a2cab0e40bcf39256b845169407201870013c6724ad708a2d2834f39c92b5c228b2ac391c000009c92b5c228b3bab39256bde708a2ca08e479c92b5c228b4fa504723ce495ae1145a6b2ac33de724ad708a2d280e4078f39256b845168a8ab0e479c92b622b845164a0723ce495ae1145a502ac29de724ad708db1459561c8f3924fb846d8a2cab0e47
  | 6, 0, 3 => 0x9c92b5c228b4fc558723ce495ae1145956250391c004ad7c8e11458e4018c002724ad708a2c4a080600139256b845168c4ab34e495ae1145a501c827dc004ad708a2caf8e4018d39256b845164a0720a7700139256b9e708a2cab35049c92b5bb28b2ac391e724ad708b4d4595619ef39256b845169d4ab0e479c92b5c228b4a03905b38009c92b5f23845a6a2d8004e4708a2cab0e4030d39256b845169f4ab0b67
  | 6, 0, 4 => 0x9c92b5c228b362558723ce495ae11459561ee391e724ad708a2cab0e4148e002724ad708dd945a5069c92b5e038451655867bce495ae11459561c8075c004e495ae1145956184d39256b84516558720aa79df39256b845165587238009c92b5f23c0708a2da724b695ae11459561c8e002724ad7089407206069c92b5c228b4a0558303ce495aea1c228b2ac391c004e495aa2cab0e4078d39256b846dca2cab0e47
  | 6, 0, 5 => 0x9c92b5c228b2503903038009c92f256b845169418004e495ae11459b91c8d39256b84516774ab0e479c92b5c228b2ac490723ce495ae114595616c0f1e724ad708a2ca08e4030f39256b84600a2cab0cf79c92b5c228b2be3900638009c92b5c228b4a0505a724ad708b4d45a6b2acf39256b845165047203c79c92b650384516558723ce495ae11458e40780a9e724ad93ee114595619ef3d6724ad708c01458e47
  | 6, 0, 6 => 0x9c92b5c228b2ac390663ce495ae114595616c27dc004e495ae11458e4102d39256b84516660ab0e479c92b5c236b516558723ce49b6e11b628b2ac391c004ad708a2cab0ed018d39256bc0708a2d35956700139256b845bca2c7234e495ae11459411c827de724ad708da169a8b2acf39256b845165585b01879c934656be4708a2c723ce495ae11459411c82d9e724ad708b4d45956238f39256be4708a2c7200c7
  | 6, 0, 7 => 0xa1539256b84516558723ce495ae11459561c8249c004e49952b5c228b4a0d39256b846d8a2d28156700139256b8451657c7234e495b27dc22d3516559c004e495ae118026b1c8d39256b845165587200979c92b5c228b2ac39031bd049c92b5c2300516391e724ad708aa1459561c8e002724ad708a2c940b6600139256b842ac2d83034e495af01c22d3516559c004e495af9145a6b1c8c002724ad708504720606
  | 6, 0, 8 => 0x9c92b5c2368600a2cab3ce495af01c228b2ac489e724ad708a2cab0ed018f3fa724ad708a2cab0e47000002724ad708da145ace495af91c228b23e391c004d895ae11459561c8d39256b84516558720cf79c936e56b84516558663ce495ae11802d3516559e724ad70ee11459561c8f39261384516558940e479c92b5c228b2ac3905638009c92b5e028b2ac2b58004e495af91c228b1c8d3926dcad6d8a2cab0e47
  | 6, 0, 9 => 0x9c92b5c236c5164a0723ce495ae25c228b2ac391c004e495ae1145a202acd39256b84584a2cab0b679c92b5c228b50c558723ce495b0fdc228b2ac391e724ad762e11459561c8f392614ad708a2cab0cf79c92b5c228b2ac180233ce495ae118028b232391c004e4708a2d28156030d39256c677c8e11458e479c92b64fbc0708a2cab3ce495ae118028b1c8105e724ad708a2cc79561c8e002724ad708a2cf80e46
  | 6, 0, 10 => 0x9c92b5c228b4a039056bce495b291c228b2ac391e724d895ae11459561c8f3fe724ad708a2cab0cf79c938e56b84516558723ce495ae11458e412821dc004e495ae116428b2acc002724ad516940ab03c69c92b5c228b4a0558943d099c92b5bfa8b2ac391e724ad708c017a28b1c8e002724ad708a2c7207f69c92b5c228b4a0390403ce49b72b5c228b2ac33de724ad708c0145a731c8f39256bc0708c01459567
  | 6, 0, 11 => 0x9c92b5ce3845165587238009c92b61d3e4708a2da724cf95ae11459561c8f39256b8454aa2cab0e479c937e56be4708a2c7238009c92b5c228b2ac3b5a724ad708a2cd08e414ef39256ba0708a2cab0e479cf39256b84516558723ce495ae114595616c2adc004e4708a2c940e4030c002723842ac39030018600139256bd5708a2c7234e495ae118028b1c8251e724ad708b91459561c8f39256b845169acab0e47
  | 6, 0, 12 => 0x9c930a56b845a6a2cab3ce49832b5c228b282391c004e495ae11459561aec002724ad5164a07203c6001392569561c81801e34e495b115c2300516391e724ad708da1459561c8f39256bc05169acab0e4700139256b8451620039b000a1339256b84516941a724ad7c8e1145a7d1c8f39256b845168a8ab14179c92b5c228b342558723ce495ae11459561c8275e724ad708b4d459561c8f39256b845165588e0e47
  | 6, 0, 13 => 0x9c92b64fb84516558723ce495ae1145a822ac391e824e495ae11411561c8f39256b84516941100e470013c656b8451655867b4e495ae11459411c8201e724ad7089cd359561c8e002724bc708a2cab0b669c936e56b845a6a2cab3ce495ae1145956244391e724ad780e11459561c8f39256b845eca2cab0e470013ee724ad708a2d2834e495af91c228b1c8081e724ad7c8f21c228b1c8e00256b845165584a00c6
  | 6, 0, 14 => 0x9c92b5c228b2ac4d0723ce495ae65c228b2ac391e724ad708a2cee9281c8f39256b845164a0920e4700139256b845165584ab00000139256b845161a16724ad708a2ca08e415ae002724ad708a2ce395669c930a56bc0708a2cab3ce495ae116428b4fa559e724ad788e11459561c8f39256b845165587208779c92b5c228b2ac2d8403ce495ae118028b1c829de7fce495ae1169a8b2ace002724ad708a2cab0966
  | 6, 0, 15 => 0x9c92b5f23845163900c3ce495ae117c28b2ac391e724ad88ae11359561c8f3fe724ad780e1145956700139256be4708a2d2830009c92b633b84516391a724ad708a2cab0cf14ce002724ad708a2cab022695b27dc228b4fa558723ce495af91c228b1c80f1e724ad708a2cd49561c8f3926dcad780e114595679eb39256b84516940723ce495ae114595616c2b5e724bb95ae114595619ef39256b84600a2cab0e47
  | 6, 1, 0 => 0x9c92b5c228b2ac478723ce495af01da384516559e724ad708c01458e40c0f39256b845167c0720b679c92b61d3c0708a2cab3ce495af91c228b1c827dc0000095ae1145a50018b39256b766d8a2cab0e479c92b5c228b4a063cab3d059c92b5e0384516559e724ad708c00ab1191c8e0027acad708a2ca08e469c92b5f23845163905b3ce495af61c228b2ac391e78ce495ae114595619ef39256b84516940ab0cf7
  | 6, 1, 1 => 0x9c92b5c228b4a071c723ce495ae11bb28b2ac33de824e495ae1145a501c8f39256b8451655872068700139256b845165584a34ee9c92b5c228b2ac391c000009c92b61d384516b39268cad708a2cab0c779c92b5c228b25039067b8009c92b5f23841c8181a724ad708a2cab0e412ef3fe724a4708a2cab0e4700139256b845168c467b4e495ae1145956298391e86ce495ae11459561c8f3925a4ad708a2cab0e47
  | 6, 1, 2 => 0x139256b845163901034e495ae114595628233dc004e495af21c228b1c8d39256b845a6a2d28156700139268cad708a2d2834e49852b5c228b2ac391c004e495ae1145a50018d3d6724ad708a2cab0b6700139256b84600a2c5b34f29c92b5c228b2ac391e7ace495ae11459411c8f39268b845169ccab0e479c92b5c22d32ac39053bce495ae1145a6b4a0559c004e495af79c228b1c8d39256b846daa2cab0e47
  | 6, 1, 3 => 0x9c92b5e0384516940ab38009c92b5c228b2ac31da7fce495ae11459561c8f39256b845169ac940e4700139256b845165247230009c92b5bfa8b2ac391a724ad708a2d281191c8f39256b846e4a2cab0e479c92b5c228b2ac548723ce49b72b5c228b2ac391e724bc95ae114595619ef39256b845165a4ab0e479c92b5c2368516940ab3ce495ae11459561c8239e78ce495ae1169a8b2acf412724a8708a2cab0e47
  | 6, 1, 4 => 0x9c92b5c22a9516558723ce495b0e9c228b2ac391e724ad708db18028b1c8f39256b84576a2cab0e479c92b5c228b2ac3901dbce495b27dc228b4a0559e724ad708a2c940e413af39256b845a6a2c940e479c92b5c228b2ac3900cbd059c92b5c228b2ac391e78ce495af01c228b2acf412724ad708a2ca78e4700139256b8451633c4034e495ae1145a734a0391e724c095ae11459561c8f39256b84516558720007
  | 6, 1, 5 => 0xa0939256b845165585b38009c92b5c228b4a047da724ad708a2cdc8e415af39256b84600a2d2815679c92b5c228b2ac3904dbce49b72b5c22792ac391e724ad708a2d280e4128f39256b845165585b09679c92b5c228b2ac390093cff95ae1145a7d2ac391c000009c92b5c228b4a0a002724ad708a2cab0dd69c934256b84516558723d049c92b5c228b282391e724ad708dd969a8b2acf39256bb4708a2cab0e47
  | 6, 1, 6 => 0x9c92b5c23005164a0723ce495af69c228b2ac391e724ad708a2ca09191c8f39256bc0708dd94595679c92b64fb845164a0723ce495ae1169ab7516559c004e495ae11459561b4d3925e4ad708b4d4595679c92b622b845169407238009c8e118028b1c8061a724ad780e11459281c8f39256b845a6a2cab14179c92b5e6b84516558723d019c92b5c228b2ac391e724ad708a2d281a92ace002724ad708b1d459566
  | 6, 1, 7 => 0x9c92b5c228b4a039053bce495ae1145a732ac2d9e724bc95af01c228b2acf39256b84600a2c720aa7a0d39256be4708a2c723ce495ae1145a73282391e724bb95ae11459561c8e002724ad708b4d4588069c92b5f2384516390403ce495af01c228b2ac505e724ad76ae11459561c8f39256b845169d0ab0e479c92b5c228b2ac4645b38009c92b58028b1c80f1a724ad708a2cab0e4002e002724ad774e11459566
  | 6, 1, 8 => 0x9c930a56b84516940ab3ce49bb2b5e0384516559e724ad708a2cab13e1c8f39256b845165587201579c92b5c228b2ac2d84a38009c92b5e0384516201a78ce495ae11459561c8e002724ad708a2d3ea5069c92b5c228b4a0558723ce495ae11459411c8251c004ad708a2c72080018d39256b84516940ab06879c92b64fb84516490723ce495ae11459561c8299e724ad7c8e11458e415af39256b845165586789e7
  | 6, 1, 9 => 0x9c92b5c228b4a03903038009c92b5c22e95163918004e495ae11459560e6d39256b845c0a2cab0e4700139256b845164a04a30009c92b5c2156128181a724ad708a2cab0e4126f3926dcad708a2d2815679c92b622b845165585b3ce495b15a22b84516559c004e495ae1145a311c8d39256b765169acab0e479c936a56b84516558723ce495ae114595620a391e724ad88ae11459411c8f426724ad708a2cab0cf7
  | 6, 1, 10 => 0x139256b845169401e34e495b0e9c228b4a0559c004e495ae1145a2a2acd39256b84596a2cab0cf79c92b5c228b2ac390153ce495ae114595619e2c9c004e495aa2cab03c04ad392614ad708a2c940e479c92b5c228b28239053bce495ae114595629e391e874e495ae11459561c8f39256b846eca2cab0e479c92b5c228b30e558723ce497b2b5c228b2ac391c004e4708a2cb48e4030d3fe724ad708a2d281567
  | 6, 1, 11 => 0x139256b845169405b34ff9c92b5c228b250391e724ad708a2cab0e400ef39256b8456ea2cab0e479c92b5e6b846d8a2c7238009c92b5c228b4a0061a724bc95ae11459561c8e002724ad708a2c8a8e469c92b5c230051639067bce49732b5c228b2ac391e74ce495ae11459561c8f3925c4ad708a2cab0e479eb39256be4708a2c723ce49b72b5c228b250391e724ad708a2cab1411c8f39256b845165585b0a77
  | 6, 1, 12 => 0x9c92b5c228b2ac2d8303d099c92b5e0384516559e724ad708a2cab0e408cf39256b84516504720607000002724ad708940302ce496f2b5c228b2ac391c004e495aea1c228b2acc00256b845165586780c69c92b5c22d351655821bce49bb2b5c228b2ac391c004e495ae11458e4100d39256b845169c0ab0e4700139256b845169404fb4e495ae11b42d3516391e724ad7c8e114595619ef426724ad708b4d459567
  | 6, 1, 13 => 0x9c92b5f23845a6a2cab38009c92b5c228b2822d9a724ad708da18028b1c8f3c6724ad708a2d28156700139256b84516774ab34e495ae11459561c820de724ad708c0169a8b1c8f39256b84516558720847a0939256be4708a2c723ce495ae11459b12ac47de724ad708db145a501c8f392654ad708a2cab0e479c92b5c23005c8a2c7238009c92b5c228b362559a724ad708c0145a6b1c8e002724ad708a2cab0f76
  | 6, 1, 14 => 0x9c92b5c228b2ac3904f38009c92b5c228b2ac3318004ad708b4d45956018d39256bc0708c01458e4700139256b84516660ab34e495af91c228b232391c004e495ae1145a201c8d39256c9f708a2cab0b279c92b5dab846eca2cab3800a1327dc228b2ac391a7ace495ae11459561aee002723845169407201869c934656b8451655867b8009c92b5c228b1c8209a724ad708a2cab0cf018f3ae724ad708a2cab0e47
  | 6, 1, 15 => 0xa1339256b84516558723d099c927dc228b2ac391e724ad7c8e11458e4128e00256bc0708a2cab00c600139256b845165584934e495ae11b628b282391e724ad708dd945a502ace002724ad708aa14595669c92b5f23845169cc723cf19c92b5c228b250391e7a4e495ae11459561c8f3a2724ad708a2cab0e479c92b5f23c0708a2cab38009c92b545a501c80f1a724ad708a2d281281c8f39256c9f708c01458e47
  | 6, 2, 0 => 0x9c92b5c228b2ac39021bcfb9c92b5c228b2ac391c004e4708a2ca08e4030d39268cad708b4d4595679c92b5c228b2ac474723ce495ae1169a8b2ac031e724bc95ae1145a502ace000004e495ae11459f059c92b5c228b372558723ce495ae114595623e33de724ad708a2cab1161c8f39256b84516940ab14179c92b5c228b454504723ce495ae11b628b2ac2d9c004e495ae114595619ed39256b845a69acab0e47
  | 6, 2, 1 => 0x9c92b5c22cb5165587238009c92b5459411c80f1a724ad708a2cab0e4138f39256b84516504940e479c92b5c228b2ac3905938009c92b5458e40780a9a724ad708a2cab0e4102f39256b84516558720b0700139256b845169404034e495b111c228b2ac391e724ad708b79459561c8e002723845165585b018600139256bb1708a2cab34f09c92b5c228b2ac391e724ad708dd9459281c8f39256c457c8e11458e47
  | 6, 2, 2 => 0x9c92b5c228b2ac3dc0c3ce49952b5c228b4a0559e724ad708a2caf9561c8f39256be4708a2c720a779c92b5c23004d65587238009c92b5c23005162518004e495aa2cab0b6078d39256b84516558940b6700139256b8451671c7234e49792b5c228b250391c004e495ae1145a5015ad39256b845165587201679c934656bc0708a2cab3ce495af9145a6b2ac391c004e495ae114589410ed39256bc0708a2cab00c7
  | 6, 2, 3 => 0x9c92b5c228b4a063c723ce49b72b5c2300516391e724ad708a2ca09241c8f39256b845167c0ab0e4700139256b8451639020b4e495ae1145a501c833dc004e49b6db1459561c8d39256b845169f4ab0cf700139256b846d0a2cab30009c92b5e028b4d6559a724ad708b4d4595623ef392614ad708c01458e4700139256b841c82003030009c92b5c22d3516559a724ad7c8e11459561c8f39256b84516558720a57
  | 6, 2, 4 => 0x9c92b5f2384516390303ce49a32b5c228b272391e724ad708a2cab0e40fef39256bc0708a2cab11f79c92b5c228b2ac3904d38009c92b5c22f45163918004e495ae1145a50440d3fe724ad708c01458e479c935656b84516558723ce495b0e9e0384516391e724ad708a2cab0e40c4e002724ad780e114595669c92ca56b84516558723ce495b109c228b2ac391c004e495ae1177a8b1c8c00256b845165587200c6
  | 6, 2, 5 => 0xa0339256b84600a2c723ce495ae1169a8b4fa559e724ad708a2cab0cf078f39268cad708a2cab0e479c92b5c228b2ac3901ebce495ae11459561c8031e724ad874f91c228b2ace002724a4708a2cab0e460013d6724ad708a2d2834e495ae1145a6b4a0391c004e45165587203c030d39256b845165587200579c934e56b845a6a2cab3ce495af55c228b2ac391c004e495af914591f1c8c002724ad708a2cee9286
  | 6, 2, 6 => 0x9f739256b84516940ab3ce495b19e22b84516391c004e495ae11459391c8d39256b84562a2d3595679e939256b845164a0723ce495ae114595619e2d9e724ad708da145a501c8e002724ad7c8e11458b669ff39256b84516530723ce495ae114595619e061e724ad708a2ca08e419ef39256b845165584007379c92b5c22d3516940723ce495ae1145a6a2ac391e724ad708a2cab0e404af426724ad708a2d281567
  | 6, 2, 7 => 0x9c92b5c228b2ac3903e38009c92b5c228b2ac3918004e495ae11459560d0d39268cad7089ccab0e479a333a56b84516558723ce495b27dc228b4a0391c004e495ae114592819ec002724ad708a2c7207e600139256b842ac33c3035099c92b5c228b250391e724ad762e114595616cf39256bc0708a2d280e479c92b5e03845169f4ab3ce495ae114595619e27de724ad708a2d391561c8e002724ad708a2cf80b66
  | 6, 2, 8 => 0x9c92b5c22d35165581e3ce495b2a1c228b2ac391e78ce495ae118028b1c8f39256be4708db1458e479c92c256b84516558723ce495ae11459561c8381e724ad708a2cab0e407cf39256b84600a2d280e479c92fa56b84516558723ce495ae114595623e391e724ad708a2d359411c8f39256b845164a08e8e4700139256b845a655853b0009c92b5c228b4a071d8005049c92b5c228b4a0d412724ad708a2cab0dd7
  | 6, 2, 9 => 0x9c92b620b845165587238009c8f91c228b1c8061a724ad708a2cab1181c8f39256b845165585b09d79eb2b5c228b2ac504723ce495ae1169a8b2ac2d9e724ad8ace1169a8b2ace002724ad708a2c7204c69c92b5c228b2ac39009bce495ae1169a8b2ac061e724ad708b4d459411c8f39256b845165587200679c92b5f2384516940ab3ce495b19dc228b2ac391e724ad708a2d281a91c8f39256b845169acab0b67
  | 6, 2, 10 => 0x9c92b5f23845164a07238009c92b5c22d32ac181a724d395ae11459561c8f39256b846ecc01458e479c92b5e03845165580c3ce495ae1145a312ac33dc004e495ae1145a734a0d39256bc0708a2ca08e4700133a56b845165587234e495af01c228b2ac0f1e724ad708ded459561c8f39256b845a6a2cab09f70012b5c228b4a05580630009c92b5c22792ac391a724ad708de1459561c8e002724ad708a2d281196
  | 6, 2, 11 => 0x9c92b5c228b4a0390343ce495af79c228b2ac391e724ad780e114595613ef39256b845169f4ab0e4700139256b845169404a34e495b27dc228b2ac2d9c004e495b115359561c8c002724ad768e1145956600139256c3a708a2cab34e49bf2b5c228b2ac391c004e495ae115da8b2acd39256bc0708a2cab0b679c92b64fb84516504723ce495b159e0384516559c004e495af91458e4078c002724ad708b4d459286
  | 6, 2, 12 => 0x9c92b5c228b2ac390103ce499d2b5c228b2ac391e724ad790e11459561c8f39268cad708a2d28156700139256bc0708a2c9430009c92b5e03842ac181a724ad708a2d28156018f39256b84516558918e479c92b5c23005165585b3ce495af01d2384516559e724bc95ae118028b1c8f3925e4ad708a2c9a0e470012b5c228b25039006300095ae10ab0e40c0031a724ad708c01459411c8f41256b846eca2cab0e47
  | 6, 2, 13 => 0x9c92b5c228b250390063ce495ae114595619e201e724ad7089f5399561c8f39256b845165048f0e479ff39256b84516940723ce49b72b5c228b27c391e724ad7aae11459281c8e002724ad76ae114595669c92b5c228b2ac524723ce49b72b5c228b4a0391e724ad708ac5459561c8f39268cad6e4a2cab0e479c92b5c22d7516558723ce495ae117c28b282391c004e495b115c228b4a0d392614ad708a2d280e47
  | 6, 2, 14 => 0x9c92b5f238451639067bce495ae11459561c82d9e724ad8ace11459561c8e002724ad6e4a2cab0e469c92b5c228b4a05588fbce495ae11459561c8045e724ad708a2cab0e4030f39256c3a708a2d280e4700139256b84516940ab30009c92b5c228b4543918004e495ae1145941128d39256b84516558678ad79c92b5c228b308558723ce495ae11459561c80f1c004e495ae1145a5014ed39268cad708a2c940e47
  | 6, 2, 15 => 0x9c92b5c228b25047c723cff9c92b5c228b282391c004e495ae1145a500c0d3926dcad708a2cab0b6700139256b845164a07234e495ae11459561c82c5c004e495ae10ab0e40c0d39256ba4708a2cab0e479c936e56b845165047238009c92b5c228b2ac24da724ad708b7945a6b1c8f392614ad708a2cab0b67000002724ad708a2d18ace495ae11459561c827de724ad708ba545a731c8f392614ad708a2ca08e47
  | 6, 3, 0 => 0x139256b845164907230009c92b5c22b7516559a724ad780e1145956100f3d6724ad708a2cab0cf79c92b5c22d3554a2cab38009c92b5c230051633da724ad708a2d3ea502acf426724ad708c01458e479c92b5f23845169ac723cfd9c92b5c228b2ac391c004e495ae1072060098d39256b845a6a2cab0ad79ff39256b7b516558723cff9c92b5c228b2ac2d9e724ad708b4d45956100e002724ad708a2cc39566
  | 6, 3, 1 => 0xa0739256b84516558723d099c92b5c22862ac391e724ad708a2d3e9281c8f39256b845d2a2cab0e4700139256a8b2ac2501e34e495ae1145a312ac391e724ad73ce11459561c8f39256bda708dd9458e4700139256b846d0b4d45b4e495af01c228b2ac2b5e724ad708a2d349561c8f39256be4708b4d458e479c92b5c22c25165587238009c8e1145956128061a78ce495ae1145a501c8e002724ad708a2cee8e46
  | 6, 3, 2 => 0x9c92b5f2384600a2c723ce49852b5c228b2ac309e824e495ae114595619ee002724c2708a2c940e469c92b5c228b4a05581e3ce495ae11459982ac465c004e495ae11b628b4a0d39256c9f7c8e11458e479c92b5c2376516940723ce497f2b5c228b2ac391e724ad708a2cab0e401af39256b845165587200279c92b5c228b2ac390613ce495af91e0384516391c004e495ae114595608cd39256b84516558720ab7
  | 6, 3, 3 => 0x9e339256b845165585b3800001391c228b4a00616724ad708a2d2815616cf3925e4ad708a2d280e479c930656b84516558723ce495ae11459561c805dc004e495ae11b4300516d3c6724ad708a2ca08e47a0139256b845a6a2cab3ce495ae1145a502ac061e724ad708a2cab1151c8f39256b84516940a08e479c92b5c228b2ac3901b3cf59c92b5c22d3516559e724ad708a2cab0cf12ae002724ad708c0169a8b6
  | 6, 3, 4 => 0x9c936656b8451655872380000139256a8b4a00f14004e495ae1145a50250c002724ad708940ab06069c92b5c228b2503901e3ce495ae114595623233de84ce495ae11459521c8f3d6724ad780e11459567a0d39256b84516558723ce49ab2b5c2300516391c004e495af01c2300516d39256b84516558720807000002724ad708a2d102ce495af91ec384516391e724ad708a2d2815613ee00256b84600a2c7200c6
  | 6, 3, 5 => 0x139256be4708a2c4a35049c92b5c22d3516559c004e495ae71c228b1c8d39256b845164a07209f79c932a56b845169407238009c92b5c22a5516391a724ad708dd94595616cf39256b84554a2cab0e479c92b5c23775165587238009c92b5c22e4516391a724ad708dd9459411c8f39256b845164a0720b679c92b5c228b4e655867bce495ae11459281c8061e76ce495ae11459561c8f39256b84516558720ad7
  | 6, 3, 6 => 0x139256b8451655821b4e49852b5f2384516391e724ad708a2cab0e4104f39256b84516558a08b679c92f256b845165047238009c92b5c21281c81818004e495ae11b428b1c8d426724ad708a2cab0e079c934656b84600a2c723ce495ae114595619e251c004e495ae1145a2a282c002724ad708a2cd08e469c92b5c2300516390063ce495af01459561c82b5c004e495ae1169a6b2acd39256b84516558720907
  | 6, 3, 7 => 0x9c92b5c22c85165587238009c92b5c228b1c821d8004e495ae11458b6100d3fe724ad7c8e11458e4700139256b84596a2cab34e495ae11459561c8029c004e495ae1145956164d36e6c4ad708a2cab0e479c936e56be4708a2c723ce495ae1169a8b2ac465e724ad708a2d101561c8f412724ad780e1145956700139256b845eca2c7234e496b2b5c228b2ac391e724ad88ae114595619ef3925e4ad708a2cab0b67
  | 6, 3, 8 => 0x9c92b633b84600a2c723ce495ae11459561c8169e724ad708b4d45956128f39256c3a7c8e11458e479c92b5c228b2ac390083ce495ae11459561da391e724ad708c014591f1c8f39256bc0708a2cab1197a0139256b84516558723ce495ae114595619e29de7ace495ae11459561c8e002724ad708c01458e4600139256b845164d072300000139256b8451671d6724ad780e1145956044f39256b845a6a2d399567
  | 6, 3, 9 => 0x9c92b5e03845165584a38009c92b61d3c0708a2da7dce495ae1145a501c8e002724ad708a18ab0e469c92b622b845a6a2cab3ce495ae11459561c80e9c004e495ae10ab06008cc002724ad708a2d2818f69c92b5c228b2ac3906bb8009c92b5c23002323918004e495af61c228b1c8c002724ad708a2cf815669c92b5e03845169ccab38009c92b5c228b4a033d8004e495ae117c28b1c8d426724ad708a2d280e47
  | 6, 3, 10 => 0x1391c228b1c82000c34e495ae1145a502ac2b5e724ad774e114595619ef39256b846fea2cab0e479c92b5c228b2823904f3ce495ae114595619e181e724ad708a2cab0e412cf39256b845165587200479c92b650b84516558723cf195ae11459561c833dc004e495ae114594c1c8d39256b84516940ab08079c92b5d43846d8a2cab3ce4978e11459561c82d9e724ad708bd945a7d1c8f39256b845165587200b7
  | 6, 3, 11 => 0x1391c228b2ac3dc0c30009c92b5458e41000f1a84ce495ae11459411c8e002724ad708b4d45a5069c92b5f2384516940723ce495ae11459281c8201c004e495ae114595604ad39256b845165587202279c92b5c23005169f47238009c92b5c228b4d6941a724ad708b4d4595614ef39256c45780e114595679c92b5c228b2ac3904ab8009c92b5c228b1c81a1a724ad708a2ce39561c8f412724ad708a2cab0e47
  | 6, 3, 12 => 0x9c927dc228b4e655872380095ae1145a501c8031a724ad708a2d3c9561c8f39256b845dea2cab0e479c92b5c228b25039056bce495af01c228b2ac29de724ad708b4d63a8b2ace002724ad708a2ca90e469c92b5c23005aea2c723ce495ae1145956232391e84ce495ae114595616ce002724ad708a2cb48e4600139256b846d0a2d2834e495ae11459561c8105e78ce495af91c228b1c8e002724ad708a2ca08cf6
  | 6, 3, 13 => 0x9c92b5f228b2ac47c723ce495ae11459dd2ac4a1c004e495b0e9c228b1c8d39256b845165588b8e4700139256c9f708a2d2834e495ae1169a8b2ac181e724ad708a2ca08e4102f39256b845168c4720cf700139256b845045587234f09c92b5c228b2ac2d9e724ad708bd1459561c8e002724ad780e1145a5069c92b5c228b4a0880ab3ce49632b5c228b2ac391e724ba95ae11459561c8f39256b845169ccab0e47
  | 6, 3, 14 => 0x139256bcd708a2c7234e495ae118028b1c82d9c004e495ae1145a50352d39256b846d8a2cab0cf79c92b5c228b4fe558723ce495ae118028b1c8061e7ace495ae1145a502acf39256b845164a072082700139256b845165587030009c92b5c2300516941a724ad7089f5359561c8f39256b845165585b0b279c92b5c23005163901e3ce495af91c2376516391e724ad88aa2d359561c8f39256b84516558720947
  | 6, 3, 15 => 0x9c92b5c22bb5169ccab3ce495ae1145956272391c004e4708a2cab0cf030d39256b84540a2cab0e479c92b5c228b2ac448723ce495ae118028b1c827de724ad7c8e114595616cf39266cad708a2cab0e479c92f256be4708a2c723ce495ae114595616c295e724ad88ae11459561c8f39268cad708a2d280e4700139256b845a6a2ca0b4e495af91c228b282391e724ad780e11459560c0f39256b845169407200c7
  | 6, 4, 0 => 0x9c92b5c228b2ac3903f3ce495af01c228b4de559e724ad708a2cab0e414ef422724ad708a2cab0e470012b5c228b2ac2d80634e495ae114728b2ac391c004e495af01c228b282d39256b84520a2cab0e479c92b5c228b2ac39063bce495af91c228b4e0391e7ace495ae11459281c8e002724ad708c007206069c92b5c228b2ac3904c38009c92b5ed384516391a724ad708a2cf815616ce00256b845165047200c6
  | 6, 4, 1 => 0x9c92b5c228b282390063ce495ae1163a8b2ac391c004e495ae114593e1c8d39256b845165dcab0e479c92b5c228b4a047c723ce495ae11b62d3516559c004e49a2e11399561c8c002724ad708a2d280e469c92b5c228b2ac3906eb8009c92b5c228b4a01a1a724ad708a2d281c72acf412724ad708a2d28156795b27dc2376516558723ce495ae11459561c81e9c004e495aa2cab0cf078d39256b84516558940cf7
  | 6, 4, 2 => 0x9c92b61eb845165587238009c936e56b845169418004e495ae1158a8b2acd39256b84516940ab1197001391c22d35165580c34e495ae1159a8b2ac391e724ad708a2cab0e41b4f39268cad708a2cab0b679c92b5c228b2ac2d80638009c92a1c228b2ac391a724ad708a2cab0e4098e002724c295ae1145a506a1739256b84516558723ce495ae7dc228b2ac391e724d195ae11459411c8f39256b845165581e0257
  | 6, 4, 3 => 0x2724ad708a2d152ce495ae11458e40c0131c004e495ae11458e4054c002723c0708a2cab018600139256ad35165581e34e495ae1169a8b2ac4a1c0038451655872018018c002724ad708a2ca78e469c92b5c228b4e6940ab3ce495ae11459561c8039c004ff9c92b5c228b4a0d39256bba708a2cab0e479c92b5c228b2ac390303d049c92b5c228b250391e724ad780e11b628b2acf39256b845165a4720187
  | 6, 4, 4 => 0x2724ad708a2c941191c8f3fe724ad708a2cab0da79c92b5c228b4a05584a38009c92b5c228b2823918004ff95ae113e9561c8c002724ad874e1145a506
  | 7, 0, 0 => 0x9ff39256b84516558723ce49b72b5c228b2ac391e724c295ae11459561c8e002724ad708a2cab09469c92b5c2300516558723ce495b27dc228b2ac391e724ad780e11459561c8f39256b845a6a2cab0e479c92b5c228b4d6558723ce495ae11459561c833dc004e495af91c228b1c8c002724ad5165587203c69c92b5c228b2ac4a07238009c8e11459561c8061a724ad708db1459561c8e002724ad708a2cab0b66
  | 7, 0, 1 => 0x139256b845165587234e49a32b5c228b2ac391e724ad708a2cab0e4018e002724ad780e114595660012b5c228b2ac3900630009c92b5c22d3516559a724ad7c8e11459561c8e002724ad708a2cab0cf6a1339256b845165587238009c92b5c228b1c8201a724bc95ae11459561c8f39256b84516558a08e479c92b5c2376516558723cf19c92b5c228b2ac391e724ad708a2d281561c8e000004e495ae1145a505
  | 7, 0, 2 => 0x9c92b5c228b4e6558723ce495ae1145956232391e824e495ae11459561c8f3d6724ad708a2cab0e4700139256b84600a2c7234e495ae11459561c82b5e724ad708a2cab0e4100e002724ad708a2c940e4600139256b842ac3903034e495ae11459561c827de724ad708a2cab0e416cf39256b8451655872018700139256b84516940ab34e495ae11459561c80f1e724ad708a2d3e9561c8f39256b845165588f8e47
  | 7, 0, 3 => 0x4e495ae11459411c8d39256b8451655872060700139256b845169407234e495ae11459561c829de724ad88ae11459561c8f39256b84516558720947
  | 8, 0, 0 => 0x2724ad708a2cab0e46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 37
  | 3 => 48
  | 4 => 59
  | 5 => 70
  | 6 => 81
  | 7 => 81
  | 8 => 70
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e1e1bc00000066665cc00000066668cc00000078790f000000060600c000007f8070000000001ffc000000000000ff
  | 0, 1 => 0x3030000000c3fc038000000000ffe0000000000007ffffff000001ffffc00000007f800ff00000001fe3fc000007e7e7fc
  | 0, 2 => 0xffffe00000003fc0000000ff000ff000003fc3f3f380000fc0f0f0c00003c03333280000cc03333400000cc03c3c800000f
  | 0, 3 => 0xc20018403c000c0001800f0000e0001c0000003800070000000c00018000000280005000fffffffffffc3ffff80000ff
  | 0, 4 => 0xcccca019973000332e6665cc000cca01994000033280000000000000199403c00cd0019a000003040060803c003c8007900
  | 0, 5 => 0xf0c01f9c0000332807e70000000001f9c003c3c300786f0000f0de1e1bc0003c30078600000f0c0000000000000078600
  | 0, 6 => 0xffa01ff400003fc007f8000fcfce01f9ff0003f3fe7e7fc000fce01f9c00003f38078600000fce0199400003f38000000
  | 0, 7 => 0xf030000600003fffff807fffff00ffffffffffc03ff807ff00f00ffe0000003c0000007ff00000ffe01ffc00003ff007fe00
  | 0, 8 => 0xcc00b999973033002e6005000cc00a0000000000006600500f3300466008000c0011800200f0f0021e00400030008600100
  | 0, 9 => 0xf0f0de1e18003c3c378006f00f000de1e1bc03c00378006000f000c00000000000078006000ccccb999940033332e6005cc
  | 0, 10 => 0xfc00ff9f9ff03f003fe007000fc00fe0018003f003e6005000fc00e00000003c0037e007000cc00bf801c00000007e00700
  | 0, 11 => 0xfff00e0000003c00007f807000ff00ffe01c003fc037f806000ff00bfe014003fc007f800000fcfcff9f9c003f3f3fe007fc
  | 0, 12 => 0xf030300000003c00000181800003000060000c0000c0001803ffffffffffc03fffffff807fffff00ffffffffffc03ff80700
  | 0, 13 => 0xf03ffe07ffc0ffffff81818fff3333406060cfc3c3c818180ff03031fffffffc0c0c1999a33f030301e1e43fc0c0c0181803
  | 0, 14 => 0xcfce19f9c3003332866650c0cccca181873003030e6665cc00c0c218184300303080000000000001818403ffc0fff81f03
  | 0, 15 => 0xf0f0f20000003c0000078790000f0c21e1843c03c00078000f00c0f2181e43c0003c000780f0fc0cff819c3033032e60650c
  | 1, 0 => 0x3030460608c00c0c100000000000006060803ffc3fff87f0ff0fffe1fffc3ffffff87879fff0f0f3fffffffc3c3c878790f
  | 1, 1 => 0x3033460668cc000cc00198330fc30ff861cc03c0c37818630030fce61f9cc00c3c318786300f0f0c6060bc00c0c178786f0
  | 1, 2 => 0xf33ffe67ffccffffff9999afff33335fffffffccccd1999a33f333340000003c00001999a0003330466608cc0cc001980033
  | 1, 3 => 0xc0c09818130030302000000000000181810003000060000c0000c000180303cfcfd9f9fb3f03c3c67878cf3ffccfff99f33
  | 1, 4 => 0xcc0019833000330000000000000001980000000000000cc0f0c0de181b0033302e6605c00c0f0d81e1b0030332e0665c0
  | 1, 5 => 0xcc0c3981873033002e6005cc0cc001980033033000000000000000198000003033260664cc00ccc219987300033280665cc
  | 1, 6 => 0x19999730000006666500000001980000000000006600000000181810000000000000000cccc199983303330266604cc
  | 1, 7 => 0xc0c0800000003000066665c0000c01999970003030e66650c0cc00b999940000332e666500000001ffffffc000007ffff00
  | 1, 8 => 0xcc19999730003306666500000cc0019833000330000000000000199997303030266665c00c0c0999994003030260604c0
  | 1, 9 => 0xcccca00000003333066665cc0ccc0999997303300066665cc0cc00199994003300066000cc0cc00000000003033266665cc
  | 1, 10 => 0xccccb818130033332e0604000ccccb80003003333280600c00cccca181843033332e6005000cccca01994003333280000cc
  | 1, 11 => 0xccccb999833033332e6604cc0ccccb980033033332e6000000ccccb81993303333280660cc0cccca01980003333280000cc
  | 1, 12 => 0xccccbff99f3033332e67ffcc0ccccb99997fc33332e6665cc0ccccb999973033332e6665cc0ccccb999970033332e666500
  | 1, 13 => 0xffccf9999730333ffe6665cc0ccccbffffffc33332fffffcc0ccccbff997fc33332e67fdff0ccccbf9f9ff033332e7e7dcf
  | 1, 14 => 0xfffff99997fc3ffffe6665cc0ffffe00003fc3ffff80000000ffccb99997fc333fee6665ff0fcfcf99997f033f3ee6665cf
  | 1, 15 => 0xccfcf9999730333f380786000ccfce000000033332e67e7cc000f0d99f9c0000000667e7000ccccf9999f303fffffffffff
  | 2, 0 => 0xf000df999c00000007e66700fccfff99fff30333ffe67ffcc0ccffb99ff7303f3f3e67e7fc0ccfcff9f9ff0333f3e67e7cc
  | 2, 1 => 0xfcfcff9f9f303f3f3fe667fc0fcccff9f9ff03f333fe667cc0fcccf99997303f333f8006000fccce000000033332fe667cc
  | 2, 2 => 0x1e00000000000000f0fcfcfb9f9f73c33f32e7e65cf0cccfb999f73ffff33ffe67cc0ffccfff99f303ff32ffe65cc
  | 2, 3 => 0xf0001e0003c03c0000000000000001e000000303c260784f0030f0461e0bc0003c300786f0000f0001e03c0003c00000000
  | 2, 4 => 0x1e00000000000007800000000181810000000000000000f0f01e1e03c03c30278604f00f0305e060bc03c00378006f0
  | 2, 5 => 0xc01e1e1b000c0c178786300f000de1e1800003c37878600000001ffffffc000007ffff00000001e1e1bc0000007878600
  | 2, 6 => 0xf0001e03c0003c00000000000001e1e1bc03030278786c00c0c09e1e18003030260604c00c0c0800000003000078786c0
  | 2, 7 => 0xf0c09e1e1bc03c00078786f00f0001e1e18003c00078000f00f00000000000303c278786f0000f01e1e1bc0003c07878600
  | 2, 8 => 0xf0f0d80003003c3c300600c00f0f0c60608c03c3c378006000f0f0c01e18003c3c300000f00f0f0c00000003c3c078786f0
  | 2, 9 => 0xf0f0de0003c03c3c378000000f0f0d81e13c03c3c300780f00f0f0c01e00003c3c300000f00f0f0d81813003c3c36060400
  | 2, 10 => 0xf0f0de1e1bfc3c3c378786f00f0f0de1e1bc03c3c378786f00f0f0de1e1b003c3c378786000f0f0de1e03c03c3c378604f0
  | 2, 11 => 0xf0f0dffffffc3c3c37fffff00f0f0dffe1bfc3c3c3787feff0f0f0df9f9ff03c3c379f9ef30f0f0dffe1fc03c3c3787fff0
  | 2, 12 => 0xffffe00003fc3ffff80000000fff0de1e1bfc3c3ff78786ff0fcfcfe1e1bf03cfcf78786f30fff0fe1e1bc03c3fff8786f0
  | 2, 13 => 0xf0fce00000003c3c3787e7f0000ccbe1f9c0000000787e7000f0f0fe1e1fc03fffffffffff0fffffe1e1bfc3fffff8786f0
  | 2, 14 => 0xff0fffe1fffc03c3fff87fff00f0ffde1ffbc03f3f3f87e7fc0f0fcff9f9ff03c3f3f87e7f00f0fcfe1e1bc03c3f38066500
  | 2, 15 => 0xfcf0ff9f9ff03f3c3fe787f00fcf0fe1e1bc03f3c3e6005000fcf0e00000003c3c37e787f00cc00bf9e1c00000007e78700
  | 3, 0 => 0xff3f3de7e7bcc3cfc379f86f30f0f3de1e7bcffffc3fff87f00fff0fffe1fc03ffc37ff86f00fcfcff9f9fc03f3f3fe787fc
  | 3, 1 => 0xfc001f83f0003f000780f0000fc00198330003f00000000000f0001f83c000330007e0cc00000001f80000000000000fc
  | 3, 2 => 0xccfca01e03c0333f2e6665cc0ccfca0000000003c0667e5f00ccccb99f973000000667e5000ccccb99997f0003f3807e7fc
  | 3, 3 => 0xf0fcc01983303c3f300000000f0f0de1f9bc000330787e6cc000001e1f98003c3c378786fc0ccfcf99f9ff0333f2e67e5fc
  | 3, 4 => 0xfc00198003303f00000000000f0001f8003c0330007e000cc000001f8000003c3f3f87e7fc0f0fcde1f9bf03c3f378786f0
  | 3, 5 => 0xfcccb99997303f33280000000f0001f9997c033332fe665cc000001f9994003f003fe007fc0fc001f8003f03f00078000f0
  | 3, 6 => 0xfcf0d98003303f3c300000000f0f0df9e1bc0330007e786cc000001f9e18003f333fe667fc0fcccbf9997f03f332f8000f0
  | 3, 7 => 0x199994000000000000000fcfcdf9f9bf03f3f2fe7e5fc0fcfc1f9f83f03f3c3fe787fc0fcf0df9e1bf03f3c378786f0
  | 3, 8 => 0x1f9f9c00000007e78600000001f999400000007e00000000001e1f980000000667e50000000001f8000000007878600
  | 3, 9 => 0xc0c09f9f9f000c0c17e7e73000c0c3f9f9c303f003fe7e700000fcff9f9c00000007ffffff000001ffffc00000007e7e7fc
  | 3, 10 => 0xccccb99f973033332807e0cc0ccccbe1e1b0033332f8786000ccccb99997303333280000000cc001f9f9f30003307e7e7cc
  | 3, 11 => 0xccccbfffff3033332fe7e7fc0ccccbf9f9f3033332fe7e7000ccccbf9e1b3033332fe665cc0ccccbf80033033332f87e6cc
  | 3, 12 => 0xf0f0d99997003c3c366665000f0f0c00000003c0007e7e7f0000f01f9f9fc03f333fe7e7cc0ccfcff9f9f3033332fffffff
  | 3, 13 => 0xf0f0df9f9c003c3c37e786f00f0f0df9997c03c3c37e000f00f0f0de1f9bc03c3c3667e5f00f0f0c01f83c03c3c378786f0
  | 3, 14 => 0xfc00000000000007e7e7fc0fcf0ff9f9fc03c3f3fe7e7f00f0f0dffffffc3c3c37fffff00f0f0df9f9ff03c3c37e7e7f0
  | 3, 15 => 0xccfcb9999730333f280000000ccccbf9f9ff0003f07e7e7fc000fc1f9f9c00003f0007e0fc000fc1e1e1bc0003f066665cc
  | 4, 0 => 0xf0fcde1e1bc03c3f366665cc0f0fcc00000003c3c37e7e7fc0ccfcbf9f9ff0333f2fe7e7cc0ccfcb99f97f0333f2f8786f0
  | 4, 1 => 0xfc001f9f9c003f0007e000fc0fc001e1e1bc03f00066665cc0fc00000000003c3f37e7e7fc0f0fcdf9f9fc03c3f3787e6fc
  | 4, 2 => 0xfcf0c00000003f332fe7e7fc0fcccbf9f9f303f332fe665fc0fcccbe1e1bc03f332e6665cc0fccca00000003f0007e7e7fc
  | 4, 3 => 0xfcfcdf9f9ff03f3f2fe7e7fc0fcfc1f9f9ff03f3c37e7e7fc0fcf0df9f9fc03f3c37e786fc0fcf0de1e1bc03f3c366665cc
  | 4, 4 => 0xfcfce01983303f3f3e0604c00fcfce60608c03f3f3860610c0fcfcff801c003f3f3807e7000fcfce00003f03f3f38000000
  | 4, 5 => 0xfcfcfe0003c03f3f380780f00fcfcff999f303f3f3e67e7cc0fcfcf99997f03f3f3e6665cc0fcfcf99994003f3f3e6000cc
  | 4, 6 => 0xfcfce01f83f03f3f3807e0000fcfce00003f03f3f3fe787f00fcfcfe1f9fc03f3f3f8786fc0fcfcfe1e1bc03f3f3f878600
  | 4, 7 => 0xfcfcff8003f03f3f3fe000000fcfcfe1f9bf03f3f3f87e6f00fcfcfe1e1bf03f3f3e67e5fc0fcfcf99f97303f3f3e6665fc
  | 4, 8 => 0xfcfcff9f9c003f3f3fe7e6fc0fcfcff9f97f03f3f3fe7e0fc0fcfcff9e1bf03f3f3fe786f00fcfcff9997f03f3f3fe665cc
  | 4, 9 => 0xfcfcff9f9ff03f3f3fe7e7fc0fcfcff9f9ff03f3f3fe7e7fc0fcfcff9f9ff03f3f3fe7e7fc0fcfcff9f9fc03f3f3fe7e7cc
  | 4, 10 => 0xfcfcfffffffc3f3f3ffffffc0fcfcffff9ffc3f3f3fe7ffff0fcfcffff9ff03f3f3fe7fffc0fcfcff9f9ffc3f3f3fe7e7fc
  | 4, 11 => 0xfffff99997fc3ffffe6665cc0ffffe00003fc3ffff80000000fffcff9f9ffc3f3fffe7e7ff0fffcff9f9ff03f3fffe7e7fc
  | 4, 12 => 0xfffcffff9ff3ff3fffe7fffc0fcffff9ffff03fffffffffff0ffffff9f9ffc3fffffe7e7fc0fffffe1e1bfc3fffff8786f0
  | 4, 13 => 0xcc001983fc000cc00198ff0000f0001e3fc0000c00018ff00000000003fc0000000000000000000000003ffff3fffe7fc
  | 4, 14 => 0x3fc003f0007f8fc000f0001fe3c000330007f8cc00000001fe000000000000000000fc001f83fc003c000780ff
  | 4, 15 => 0xff001e03c0003fc00660cc000ff00000000003f0007f8ff000f0001fe3fc00330007f8ff00000001fe3fc00000007f800
  | 5, 0 => 0xff001fe330003fc007f800000ff001f83fc003fc00780ff000ff001983fc003fc00000ff000ff00000000003fc007e0fc
  | 5, 1 => 0xffe01fe3fc003fc7ffffff000ff001ffffc003fc007f8ff000ff001fe3fc003fc007f8ff000ff001fe3f0003fc007f8f0
  | 5, 2 => 0xffc01fe3fc003fc007feff000ffa01ff7fc003fe807f8ff000ff001ff7fc003fd007faff000ff201fe7fc3ffff807f8ff
  | 5, 3 => 0xffe01ffffc003ff807feff000ffe01ff7fc003ff807f8ff000ffc01ffffc003fe807ffff000ff001ffffc003ff007feff
  | 5, 4 => 0x3300066003fc0c3fd187fafff0fff21ffe7fc03c0007800ff00cff219fe7ffc0ffc01ff8ff00300006003ffc03ff807ffff
  | 5, 5 => 0xccccb999973033332800000000000199997fc33332e6665cc00000199994003300066000ff0c0ff981ff3ffccffd19ffaff
  | 5, 6 => 0x199ff40000000007f80000000199994000000000000000ccff199fe3fc333f2e67e5ff0ccccb99997fc3333280000ff
  | 5, 7 => 0xff19999400003fc00000000ccfcb99ff7f0303c2667fdf00ccccb99ff73033332807f8000ccccb9999730333328000000
  | 5, 8 => 0xccffa0000000333fc667fdff0ccccb99ff7fc33000667fdff0c0ff999ff7fc003fc667fdff000ff001fe3fc003fc007f800
  | 5, 9 => 0xccffb99fe3fc333fee6665ff0ccffb98003fc333fee07fcff0ccffa01fe3fc333fee67e5fc0ccffb81e13c0333fee6665cc
  | 5, 10 => 0xf0001e0003fc333ffe67ffff0fffff99ff7fc333fefffffff0ccffb99ff7fc333fee67fdff0ccffb99ff730333fee67fd00
  | 5, 11 => 0xf0fcde1f9bfc3c3c378786ff0f0f0c00003fc3c3c378786f00f0f0c00000000000078786ff0f0f0de1e1bc0000007878600
  | 5, 12 => 0xf0f0de1e1bc03c3c300000000c0cc9e1ffb3000000787fe0000000001fe00000000787860000000000000003c3fc787f8ff
  | 5, 13 => 0xff1e1ffbfc003fc007f8ff000ff001fe000003fc7878600000ff000000003c3f3787fefc0f0f0de1ffbc03c3c3007f800
  | 5, 14 => 0xf0ffde1f9bf03c3ff78786f00f0ffd81993303c3ff00000000f0ff1e1ffbfc3c3c3787feff0f0001e1ffbfc303fe787feff
  | 5, 15 => 0xf0ffde1ffbfc3c3ff787fef00f0ffde1ff8003c3ff787f8ff0f0ffde1e1bfc3c3ff78000ff0f0ffd81ff3fc3c3ff007f8ff
  | 6, 0 => 0x1f9f9c003f3c37e786ff0fcccbf9997fc3f0007e000ff0f0fffe1ffffc3fffff87feff0f0ffdffffffc3c3ff787feff
  | 6, 1 => 0xfcfcf99997303f3f380000000f0f0df9f9ffc33332fe7e7ff000001f9f9ffc3f3f3fe7e7fc0f0f0df9f9fc033332fe7e7cc
  | 6, 2 => 0xfcffbf9ff7fc3f3fc7e7f8ff0fcfcff9f9ffc3f3f3f8786ff0fcfcf99997fc3f3f380000ff0fcfcff9f9ff03f3f3f8786f0
  | 6, 3 => 0x1e1ff80000000667fd0000000001fe000000007e7e700000001e1e180000000666650000000000000003f3ff7e7feff
  | 6, 4 => 0xf0f0c000000033332fe7ffcc0ccccbe1ff80033332e67fdcc0ccccbf9f9f3033332e6665cc0cccca0000000000007e7ff00
  | 6, 5 => 0xfcfcfe1e1bc03f3f3e6665cc0fcfce00000003c3c37e7fff00f0f0de1ffbc03c3c3667fd000f0f0df9f9fc03c3c378786f0
  | 6, 6 => 0xff001fe000003fc7e7e700000ff000000003f3f3fe7fffc0fcfcfe1ffbc03f3f3e67fdcc0fcfce01fe0003f3f3fe7e7fc
  | 6, 7 => 0xccffbf9f9f30333fef8786000ccffb9999730333fe8000000000ff1f9ffffc003fc787feff000ff199ff7fc003fc007f8ff
  | 6, 8 => 0xf0ffdf9f9fc03c3ff78786f00f0ffd99994003c3ff00000000ccffbf9ffffc333fef87feff0ccffb99ff7fc333fe807f8ff
  | 6, 9 => 0xfcfcff9ffffc3f3c37e7ffff0fcccbf9ffffc3f0007e7ffff0f0ffdf9ffffc3c3ff787feff0f0ffd99ff7fc3c3ff007f8ff
  | 6, 10 => 0xfcffe01fe3fc3f3fffe7e7fc0fcfffe1e1bc03f3ffe6665cc0fcffe00000003f3ff7e7ffff0fcffbf9ffffc3f3fc7e7ffff
  | 6, 11 => 0xfcffff9ff7fc3f3fffe7f8ff0fcffff9f9ffc3f3fffe786ff0fcffff9997fc3f3fffe000ff0fcfffe1ffbfc3f3ffe67fdff
  | 6, 12 => 0xfcffff9ffffc3f3fffe7ffff0fcffff9ffffc3f3fffe7fffc0fcffff9fffc03f3fffe7ffcc0fcffff9ffc003f3fffe7feff
  | 6, 13 => 0xfc001fe003f03c0007f800f00cc001fe00330000007f8000000000000000003fffffe7ffff0fcfffffffffc3f3fffe7ffff
  | 6, 14 => 0xff00198003303fc0000000000fc001fe003fc3c0007f800ff0cc001fe003fc000007f800ff000001fe000000000000000ff
  | 6, 15 => 0xff001fe000003fc007e000ff0ff001e0003fc3fc0066000ff0ff00000003fc3fc0000000000ff001f8003f03fc0078000f0
  | 7, 0 => 0xff001ffffffc3fc007f807ff0ff001fe003fc3fc007f800ff0ff001fe003fc3fc007f800fc0ff001fe003c03fc007f800cc
  | 7, 1 => 0xff001fe01bfc3fc02ff805ff0ff00bfe003fc3fc007f805ff0ff005fe00bfc3fc00ff801ff0ffffffe003fc3fc03ff800ff
  | 7, 2 => 0xff00ffe01bfc3fc03ff805ff0ff00ffe003fc3fc037f807ff0ff00bfe01ffc3fc007f807ff0ff00dfe01bfc3fc037f800ff
  | 7, 3 => 0xffc09ff813ffffccd7f99aff0ff305fe60bffffc3cff879ff0ff0c3fe187ffffc0c7f818fffff00ffe01ffc3fc03ff807ff
  | 7, 4 => 0xccccbfe0000033332e6665cc0cccca0000000000007fe6500000001fe0000000000666650000000000000003ff307fe60ff
  | 7, 5 => 0xff001fe000003fc0066665000ff000000000033332ffe65ff000cc1ff997fc3f332ffe65fc0f0c09ff997c033332ffe65cc
  | 7, 6 => 0xffccbf9997f03ff32f8604f00ffccb99997303ff3280000000ffcc1ff997fc3ff027fe65ff0ff001ff997fc3fc007f800ff
  | 7, 7 => 0xffccbff997fc3ff32ffe65cc0ffccbff994003ff32ffe60ff0ffccbff813fc3ff32ff800ff0ffccb99997fc3ff3280660ff
  | 7, 8 => 0x1fe0000000000787860000000000000003ffc07ff80ff0ffccfff99ffc3ffffffe65ff0ffccbffffffc3ff32ffe65ff
  | 7, 9 => 0xf01ffe1bfc3f3c37ff86fc0f0f0dffe1bc03c3c37f800000f0f0de1e1bc03c3c300000000ccc09ffe1b30000007ff8600
  | 7, 10 => 0xfff01ffe1bfc3ff027ff86ff0ff001ffe1bfc3fc007f800ff0ff001fe000003fc0078786000ff00000000003c3c37ff86ff
  | 7, 11 => 0xfff0dff813fc3ffc37f800ff0fff0de1e1bfc3ffc300780ff0fff0df9e1bf03ffc378786f00fff0d99813303ffc30000000
  | 7, 12 => 0xfff0fffe1ffc3fffffff86ff0fff0dffffffc3ffc37ff86ff0fff0dffe1bfc3ffc37ff86f00fff0dffe18003ffc37ff80ff
  | 7, 13 => 0x1fe00000000007e7e700000001e1e180000000666650000000000000003fff37ffe6ff0fffcbfff97fc3fff07ffe0ff
  | 7, 14 => 0xccccbffe180033332ffe65cc0ccccbf9f9f3033332e6665cc0cccca0000000000007ffe700000001ffe1800000007fe6500
  | 7, 15 => 0xfcfce00000003c3c37ffe7f00f0f0dffe1bc03c3c37fe65000f0f0df9f9fc03c3c378786f00f0f0c000000033332fffe7cc
  | 8, 0 => 0xfc1fff9ffc3f3f3fffe7fc0fcfcfffe1bc03f3f3ffe65cc0fcfcffe000003f3f3fe7e7fc0fcfcfe1e1bc03f3f3e6665cc
  | 8, 1 => 0xff001ff997fc3fc007f800ff0ff001fe000003fc007e7e7000ff00000000003f3f3fffe7ff0f0fcdfff9ffc333f2fffe7ff
  | 8, 2 => 0xffccbff997fc3ff32ff800ff0ffccbf9f9f303ff32f8786000ffccb99997303ff3280000000ff001fff9ffc3fc007ff86ff
  | 8, 3 => 0xfff0dff997fc3ffc37f800ff0fff0df9f9fc03ffc378786f00fff0d99994003ffc300000000ffccbfff9ffc3ff32fff86ff
  | 8, 4 => 0xfffcfe1e1bc03fff3e6665cc0fffce00000003fff37ffe7ff0fffcbfff9ffc3fff07ffe7ff0fff0dfff9ffc3ffc37ff86ff
  | 8, 5 => 0xfffcfffe1bfc3fff3ffe65ff0fffcffe003fc3fff3fe7e7ff0fffcfe1f9bfc3fff3e67e5ff0fffce01f83fc3fff3fe7e7fc
  | 8, 6 => 0xfffcffff9ffc3fff3fffe7fc0fffcffff9fc03fff3fffe7cc0fffcffff9c003fff3fffe6ff0fffcffff97fc3fff3fffe0ff
  | 8, 7 => 0xff1fffe3fc003fc007f8ff000001fffe0003fffffffe7ff0fffcfffffffc3fff3fffe7ff0fffcffff9ffc3fff3fffe7ff
  | 8, 8 => 0xccccbffff730000007fffd000ffff1fffe3fc3fffc7f800ff0ffff001fe3fc3fffc00000000ff001fffe3fc3fc007f800ff
  | 8, 9 => 0xffffa00000003fffc7fffdff0ffccbffff7fc3fc007fffdff0ff001fe003fc333feffffdff000ff1ffff7fc003fc007f8ff
  | 8, 10 => 0x1ffff8003fffeffffdff0ffffbfffe3fc3fffeffe65ff0ffffbfe003fc3fffee67fdff0ffffa01fe3fc3fffee6665cc
  | 8, 11 => 0xffff1ffffbfc3ffc37fffeff0ff001ffffbfc3fc007f800ff0f0ffdffffbfc003fc7fffeff000ff001fe3fc3c3c37fffef0
  | 8, 12 => 0xffffdffffbfc3ffff7fff8ff0ffffdffe1bfc3ffff7f800ff0ffffde1ffbfc3ffff007f8ff0ffffde1e1bc03ffff0000000
  | 8, 13 => 0x1fff9c00000007ff8600000001ff99400000007f80000000001f9ffc0000000787fe0000000199ff40000000007f800
  | 8, 14 => 0xff000000003f3f3ffffffc0f0f0dfffffc033332fffffcc000001ffffc00000007fffe00000001ffff400000007fff800
  | 8, 15 => 0xfcfffffffffc3f3ff80000000f0ffdffffffc3c3ff00000000ccffbffffffc333fe8000000000ff1ffffffc003fc007f8ff
  | 9, 0 => 0xfffce00000003ffc37ffffff0fff0c00000003ff32fffffff0ffcca00000003fc007ffffff0ff001fe003fc3fc000000000
  | 9, 1 => 0xffffe00000003ffff7ffffff0ffffc00000003fffefffffff0ffffa00000003fffc7ffffff0ffff000000003fff3fffffff
  | 9, 2 => 0xffffffe003fc3fffffe7ffff0fffffe1ffbfc3ffffe67fdff0ffffe01fe3fc3fffffe7e7fc0fffffe1e1bc03ffffe6665cc
  | 9, 3 => 0xf0000000000003fffffffffff0fffffffffbfc3ffffffffdff0ffffffffe3fc3fffffffe7ff0fffffffe1bfc3ffffffe65ff
  | 9, 4 => 0xf00001f9ffc03c0000787fe00f0000199ff403c0000007f800f000000000003c00007e7e700f00001e1e1803c00006666500
  | 9, 5 => 0xf00001ffffc03c00007ffff00f00001ffffc03c00007fff800f00001fff9c03c00007ff8600f00001ff99403c00007f80000
  | 9, 6 => 0xf00cc1fffff33f03027ffffc0f33335ffffccfc3c3cfffff0ff03031ffffc0fffc03fffff00f00fffffffc03c00007ffffff
  | 9, 7 => 0xff0f0c0000003fc0007fffff0f00f01fffffc3f3332fffffccfccccbffffc03f3332e6665ccfcccca0000003f30007ffffcc
  | 9, 8 => 0xffcfcfffffc03ff3f3fe7e7fcffcfce0000003ff0007fffffcf00fc1ffffff3fc3c37fffff0ff0f0dffffc03fc3c378786f0
  | 9, 9 => 0xf00ff001fe3ffc03fc0000000f00001fffffffc00007ffff00f000000000003ff3f3ffffffcffcfcffffffc3ff3f3fffffcc
  | 9, 10 => 0xffcffffffffffff3ff8000000ff0ffdffffffffc3ff0000000fccffbffffffff33fe8000000f00ff1fffffffc03fc7ffff00
  | 9, 11 => 0xffff0dffffffffffc30000000fffccbffffffffff328000000fff001fffffffffc007ffff00fff001fe003ffffc000000000
  | 9, 12 => 0xfffffe00003fffffff8000000fffffe0000003fffff8000000fffff1fffffffffffc0000000ffffcffffffffffff38000000
  | 9, 13 => 0xffffff9800333fffff80660ccffffff8181303fffff9999a33fffffe1e1e43ffffff8181803fffffffe01c03fffff807ff00
  | 9, 14 => 0xfffffff8003f3fffff807e0fcffffffe1e1bc3ffffff878600ffffffe0003c3fffff80780f0ffffff9999733fffffe666500
  | 9, 15 => 0xfffffe01fe3fffffff807f800fffffe00003fffffff8000000fffffff9f9ff3ffffffe7e7f0fffffff9f9f33ffffffe7e700
  | 10, 0 => 0xfffffffff9fffffffffff86ffffffffff997fffffffff800fffffffffe00003ffffffe7ffffffffffe1ffbfffffffe67fdff
  | 10, 1 => 0x3ffffffffffffffffffffffffffffffffffffcfffffffffffc3ffffffffffccffffffffffc03fffffffff8ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa0a0140000002222044000000222204400000028280500000002020040000000000000000000000000000000000000
  | 0, 1 => 0x101000000080000000000000000000000000000002aaa855000000aaaa154000002aaa855000000aaaa154000002a2a054
  | 0, 2 => 0x5555000002a81555400000aa05555000002a81515000000a80505000000280111100000088011110000008801414000000a
  | 0, 3 => 0x100082001040100008000100030000e0001c00c0003800070020000c0001800400028000500055550aaaa3fc1555400000aa
  | 0, 4 => 0x144cca011162040222a26654410088a011140040222804450010088a01114018008900112002002040040801400288005100
  | 0, 5 => 0x300a8e0151c00c02a38054700300a8e0151c00943c300506a0200a0ca1e1940802830050600200a0c0141800802830050600
  | 0, 6 => 0x500aaa0155401002a80055000354fce0151ea0c02a3aa7e754300a8e0151c00c02a38054700300a8e0151c00c02a38054700
  | 0, 7 => 0x8020000400001d57ff80557aa700aaeabffd55c02ab8055700700aae0155c01c02ab8055700700aae0155c01802ab0055600
  | 0, 8 => 0x18800b988951062002c40050018800b100140062002c400500a22004440080088001100020090a0021400400420008400100
  | 0, 9 => 0x2a0a0d4141800bc14350006a02a000de0a1940a800350006002a000d4001800a8003500060018888b111140073112c400588
  | 0, 10 => 0x3a800ff8a9d50ea003d4007003a800f5001c00ea003d4007003a800f5001c00ea003d4007003a800f5001c00ea003d400700
  | 0, 11 => 0xbaa00f5401c02ea803d500700baa00f5401c02aa80355006009aa00b54014022a80055000003a8a8f5151c00ff153d4007a8
  | 0, 12 => 0xc03030040400b008080181801803010060200d0040c0081803faaaaf5555c02ffd57d5007aabaa00ffeabd56ea803d500700
  | 0, 13 => 0xf03abe0757c0f15d5c01818abc13130060608f01c1c018180bc03030aeae15f00c0c0989813c030300e0e01f00c0c0181803
  | 0, 14 => 0x30cace1959c3043232864650c14c4c2181863043030a62614c10c0c218184304303084041081080821818413eac0fd581f03
  | 0, 15 => 0xd0f0f2141442b42828878790590f0d21e1a43e03c14078280f50d0f21a1e43d0143c028780f3ac0cf5819c3063032c60650c
  | 1, 0 => 0x23030460608c08c0c110102202202046060843ebc3fd787f0ff0fafe1f5fc3f57d7c87879afd0f0f2bebe57f43c3c878790f
  | 1, 1 => 0x63133462668cd044cc08998333b830f7061cc0ac0c35818630330b8e6171cc08c2c318586302707046060ac08c0c13838270
  | 1, 2 => 0xf33bbe6777ccf9dddd1999abbe33334eeee9df8cccd1999a33e33334444488b888891999a11a3331466628ce0cc441988833
  | 1, 3 => 0xc0c09818130030302404048008080981811003010060200c0040c008180303cfcfd9f9fb3f33c3c67878cf3eeccfdd99f33
  | 1, 4 => 0x44cc0899833011330004408800088089981101111022220cc2e0c0dc181b0072302e4605c02c0e0d81c1b0070322e0645c0
  | 1, 5 => 0x1cc4c3989873073112e6225cc0cc441988833033110440008808800198881103133262664cc14ccc2999873051332a2665cc
  | 1, 6 => 0x18888b999951062222e66654418888b999951062222e66654418888b919150062222c4445000cccc199983303331266624cc
  | 1, 7 => 0x1c8c8b111160072322e6665c41c8c8b999971063232e66654c18888b999951062222e66654418888bbbbb55462222eeeed55
  | 1, 8 => 0x1ccccb999973073332e6665cc1ccccb999973073332c4445881ccccb999973072322e6665c41c8c8b999971072322e4645c0
  | 1, 9 => 0x1ccccb111162073332e6665cc1ccccb999973073332e6665cc1ccccb999973073332e6665cc1ccccb111162073332e6665cc
  | 1, 10 => 0x1ccccb919172073332e4645c81ccccb919172073332e4645c81ccccb191963073332c4445881ccccb111162073332c444588
  | 1, 11 => 0x1ccccb999973073332e6665cc1ccccb999973073332e6665cc1ccccb999973073332e6665cc1ccccb999973073332e6665cc
  | 1, 12 => 0x1ccccb999973073332e6665cc1ccccb999973073332e6665cc1ccccb999973073332e6665cc1ccccb999973073332e6665cc
  | 1, 13 => 0x1ccccb999973073332e6665cc1ccccbbbbb77473332eeeeddd1ccccbbbbb77473332eeeeddd1ccccbb9b977073332e6e6dcd
  | 1, 14 => 0x1ddddb99997b877776e6665ee1ddddb11116a877776c4445aa1ddddb99997b877776e6665ee1dcdcb99997b073736e6665ce
  | 1, 15 => 0x3ccecf99d9f30f33b3c4547883ccecf1151e20f33b3e6767cc388a8f99d9d10e22a3e6767443ccccf9999f3077776eeeedff
  | 2, 0 => 0x3a888fd999d10ea223f6667447cceef99ddf31f33bbe6777cc5cceeb99dd730f73f3e6767ec3ccecfb9f9f70f33b3e6767cc
  | 2, 1 => 0x3ececfd9d9f30ff373f6667ec3ecccff9b9f70fb333f6667cc3ecccfd999f30fb333d4447883ecccf5111e20fb333f6667cc
  | 2, 2 => 0xa00a1e01401414028280f0dcfcfb9f9f73e73f36e7e6dcf5cdcfb9b9f73efbb33f7667ccbeeccfdd99f327bb32f7665cc
  | 2, 3 => 0xf0501e0a03c03c14050000a00a0001e0a0140343c268784f0270f04e1e0bc0943c328786f0050f00a1e03c0143c000500a0
  | 2, 4 => 0x2a0a0de1e1940a828378786502a0a0dc1c1900a828350506000f0f01e1e03c03c34278684f02f0705e0e0bc0bc14378286f0
  | 2, 5 => 0x2e0e0de1e1b40ac2c378786702a0a0de1e1940a828378786502a0a0debeb954a82837afae552a0a0de1e1940a82837878650
  | 2, 6 => 0x2f0f0de1e1bc0bc3c350506a02f0f0de1e1bc0b838378786d02e0e0de1e1b40b838370706c02e0e0d4141a00b838378786d0
  | 2, 7 => 0x2f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f02f0f0d4141a80bc3c378786f02f0f0de1e1bc0bc3c378786f0
  | 2, 8 => 0x2f0f0dc1c1b80bc3c370706e02f0f0d6161ac0bc3c350506a02f0f0d4141a80bc3c350506a02f0f0d4141a80bc3c378786f0
  | 2, 9 => 0x2f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f02f0f0dc1c1b80bc3c370706e0
  | 2, 10 => 0x2f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f02f0f0de1e1bc0bc3c378786f0
  | 2, 11 => 0x2f0f0debebbd4bc3c37afaef52f0f0debebbd4bc3c37afaef52f0f0de9e9bd0bc3c378f8ef12f0f0de1e1bc0bc3c378786f0
  | 2, 12 => 0x2f5f5d4141aa8bd7d750506aa2f5f5de1e1be8bd7d778786fa2f4f4de1e1be0bc7c778786f22f0f0de1e1bc0bc3c378786f0
  | 2, 13 => 0x3f0f8f4151e80fc3e3f87c7f03a0a8fe1f1d40e82a3f87c7503f0f0fe1e1fc0bd7d77afaeff2f5f5de1e1be8bd7d778786fa
  | 2, 14 => 0x7f0fafe1f5fc1fc3ebf87d7f06f0fade1f5bc0fd3f3f87c7f83f0f8fe9f9fd0fc3e3f87c7f03f0f8fe1f1fc0fc3e3d0547a0
  | 2, 15 => 0x3f8f0ff9e9fd0fe3c3fc787f03f8f0ff1e1fc0fe3c3d4507a03f8f0f5141e80fe3c3fc787f03a8a0ff1e1d40ea283fc78750
  | 3, 0 => 0xef3f3de7e7bcebcfc779f8ef36f1f3de3e7bcefebc3fd787f0bfaf0ff5e1fc2bebc37d786f03f8f8ff1f1fc0ff3d3fc787f8
  | 3, 1 => 0x54fc0a9f83f0153f0287c0f8054fc089d83b0153f000540a8050f80a9f83d0113b02a7e0dc000a80a9f8150151502a2a0fc
  | 3, 2 => 0x1dcfcbb1f17e0773f2e6765ec1dcfcb11516a0763e2ee7e5f41ccecbb9f9770622a2ee7e5541dcdcbb9b97f0d53f3aa7e7fc
  | 3, 3 => 0x2f4fcdc9d9bb0bd3f350546a82f0f8de9f9bd0b93b37a7e6dc2a0a8de9f9950bd3d37a7a6fc3dcfcfb9f9ff0773f2ee7e5fc
  | 3, 4 => 0xfc541d8883b03f15054000a80f8501f8a83d03b1107e2a0dc0a8001f8a8150fd3f3fa7e7fc2f4fcde9f9bf0bd3f3787c6f8
  | 3, 5 => 0x1fcdcbd9997b07f372d4445a81f8d8bf9b97d07b332fe6e5dc1a888bf9b9550ff153fe2a7fc0fc541f8a83f03f1507c280f8
  | 3, 6 => 0x2fcf4dd9c9bb0bf3d354506a82f8f0df9e9bd0bb3937e7a6dc2a8a0df9e9950ff373fe6e7fc1fcdcbf9b97f07f372fc6c5f8
  | 3, 7 => 0x3a8a8fd9d9d10ea2a3d4547002fcfcdf9f9bf07f3f2fe7e5fc0fcfc1f9f83f0ff3d3fe7a7fc2fcf4df9e9bf0bf3d37c786f8
  | 3, 8 => 0x3a8a8ff9f9d50ea2a3fe7e7543a8a8ff9f9d50ea2a3fe7e7543a8a8ff9f9d50ea2a3fe7e7543a8a8ff9f9d50ea2a3fc7c750
  | 3, 9 => 0x3e8e8ff9f9f50ee2e3fe7e7743acacff9f9d70ea2a3fe7e7543a8a8ff9f9d50ea2a3fefef553a8a8ffbfbd54ea2a3fe7e754
  | 3, 10 => 0x3ececff9f9f70fb3b3fe7e7dc3ececff1f1f60fb3b3fc7c7d83ececfd9d9f30fb3b3d4547883ececff9f9f70fb3b3fe7e7dc
  | 3, 11 => 0x3ececffbfbf74fb3b3fe7e7dc3ececff9f9f70fb3b3fe7e7dc3ececff9f9f70fb3b3fe7e7dc3ececff9f9f70fb3b3fe7e7dc
  | 3, 12 => 0x3f8f8fd9d9f90fe3e3f6767e43f8f8f5151e80fe3e3fe7e7f43f8f8ff9f9fd0fb3b3fe7e7dc3ececff9f9f70fb3b3fefefdd
  | 3, 13 => 0x3f8f8ff9f9fd0fe3e3fe7e7f43f8f8ff9f9fd0fe3e3fe7e7f43f8f8ff9f9fd0fe3e3fe7e7f43f8f8ff9f9fd0fe3e3fc7c7f0
  | 3, 14 => 0x3fcfcf5151ea0ff3f3fe7e7fc3f8f8ff9f9fd0fe3e3fe7e7f43f8f8ffbfbfd4fe3e3fefeff53f8f8ff9f9fd0fe3e3fe7e7f4
  | 3, 15 => 0x3fcfcfd9d9fb0ff3f3d4547a83fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff1f1fe0ff3f3f6767ec
  | 4, 0 => 0x3fcfcff1f1fe0ff3f3f6767ec3fcfcf5151ea0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fc7c7f8
  | 4, 1 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff1f1fe0ff3f3f6767ec3fcfcf5151ea0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 2 => 0x3fcfcf5151ea0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff1f1fe0ff3f3f6767ec3fcfcf5151ea0ff3f3fe7e7fc
  | 4, 3 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff1f1fe0ff3f3f6767ec
  | 4, 4 => 0x3fcfcfd9d9fb0ff3f3f4747e83fcfcf7171ee0ff3f3d6567ac3fcfcf5151ea0ff3f3d4547a83fcfcf5151ea0ff3f3d4547a8
  | 4, 5 => 0x3fcfcff1f1fe0ff3f3fc7c7f83fcfcfd9d9fb0ff3f3f6767ec3fcfcfd9d9fb0ff3f3f6767ec3fcfcfd9d9fb0ff3f3f6767ec
  | 4, 6 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fc7c7f83fcfcff1f1fe0ff3f3fc7c7f83fcfcff1f1fe0ff3f3fc7c7f8
  | 4, 7 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 8 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 9 => 0x3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 10 => 0x3fcfcffbfbff4ff3f3fefeffd3fcfcffbfbff4ff3f3fefeffd3fcfcff9f9ff0ff3f3fe7e7fc3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 11 => 0x3fdfdfd9d9fb8ff7f7f6767ee3fdfdf5151ea8ff7f7d4547aa3fdfdff9f9ff8ff7f7fe7e7fe3fcfcff9f9ff0ff3f3fe7e7fc
  | 4, 12 => 0xbfefcffdf9ff1ff3fbfe7f7fc7fcfeff9fdff0ff7f7fefefff3fdfdff9f9ff8ff7f7fe7e7fe3fdfdff1f1fe8ff7f7fc7c7fa
  | 4, 13 => 0x55dd0abba3fd155dc2abb8ff4555f0aabe3fd1555c2aab8ff055550aaaa3fc1555400000aa000000aaaa156ffbf3ff7e7fc
  | 4, 14 => 0x455ff0abfe3fd153f82aff8fd450fa0abfe3d5113b82aff8dd400aa0abfe155002a80055000055fd0abfa3fc157d42afa8ff
  | 4, 15 => 0x455ff0a1f43e9157fc22770ee455ff001542a9157fc2aff8ff455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff
  | 5, 0 => 0x455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2a7f0fe
  | 5, 1 => 0x455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff455ff0abfe3fd157fc2aff8ff
  | 5, 2 => 0x655ffcabffbfd957ff2affeff555ffaabff7fd557feaaffdff555ffaabff7fd957fd2affaff555ff2abfe7fd157fc2aff8ff
  | 5, 3 => 0x755ffeabffffdd57ffaafffff755ffeabffffdd57ffaafffff755ffeabffffdd57ffaafffff755ffeabffffd957ff2affeff
  | 5, 4 => 0x877550eeaa3fd9d7fd3affaffd5fff2bffe7fe17d542faa8ff55dff2bbfe7ff15ffc2bff8ff857550aeaa3fdd57ffaafffff
  | 5, 5 => 0x1ddddb99997b877776c4445aa1ddddbbbbb7fc73332eeeeddd18888bbbbb554375546eaa8ff4d5ff9abff3ff9dffd3bffaff
  | 5, 6 => 0x588aabbbff555622aaeeffd55588aab99dd511622aac4555004ddff1bbfe3fc777f6eefedff1ddddbbbbb7fc77776eeeedff
  | 5, 7 => 0x5ddffb99dd7b9777fec4555aa5dcfebbbff7f5763eaeeffdf55cceebbbff775733baeeffddd5cceeb99dd731733bac455588
  | 5, 8 => 0x5ddffb11556a9777feeeffdff5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feeeffdff
  | 5, 9 => 0x5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feee7f5fe5ddffbb1f57e9777fee6775ee
  | 5, 10 => 0xf5551eaaa3fdf77ffeefffff5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feeeffdff5ddffbbbff7fd777feeeffdff
  | 5, 11 => 0x2f5fddebfbbfcbd7d77afaeff2f5f5debebbfcbd7d778786fa2f5f5d4141aa8bd7d77afaeff2f0f0debebbd4a82837afae55
  | 5, 12 => 0x6f0fade1f5bc1bc3eb50556a06e4eedebffb75a82ab7affe556a0aadebff955a82ab787d6506a0aad41558013d7fc7aff8ff
  | 5, 13 => 0x6f5ffdebffbfdbd7ff7affeff6f5ffdebffbfdbd7ff787d6fa6f5ffd4155aa9bd3fb7affefd6f0fadebffbd5bc3eb7affef5
  | 5, 14 => 0x6f5ffde9fdbf9bd7ff787d6fa6f5ffdc9ddbb9bd7ff50556aa6f5ffdebffbfdbd7ff7affeff6f5ffdebffbfdbd7ff7affeff
  | 5, 15 => 0x6f5ffdebffbfdbd7ff7affeff6f5ffdebffbfdbd7ff7affeff6f5ffdebffbfdbd7ff7affeff6f5ffdebffbfdbd7ff7affeff
  | 6, 0 => 0x3a8a8ffbfbd54bf7d77efaeff1fdddbfbbb7fc3f5547eaa8ff7f5fffebffffdbd7ff7affeff6f5ffdebffbfdbd7ff7affeff
  | 6, 1 => 0x3fdfdfd9d9fb8ff7f7d4547aa3fdfdffbfbffcff7f7fefefff3fdfdffbfbffcff3f3fefeffd3f8f8ffbfbfd4fb3b3fefefdd
  | 6, 2 => 0x5fdffbfbff7fd3f7fc7eff8ff3fdfdffbfbffcff7f7fefefff3fdfdffbfbffcff7f7fefefff3fdfdff9f9ff8ff7f7fc7c7fa
  | 6, 3 => 0x7a8aaffbffd55ea2abfefff557a8aaffbffd55ea2abfe7f7547a8aaff1f5d41ea2abf6777447a8aaf5155c01bf7ff7effeff
  | 6, 4 => 0x7f8faf5155e81fb3bbfefffdd7eceeffbfff75fb3bbfefffdd7eceeff9fdf71fb3bbf6777cc7eceef5155e21ea2abfefff55
  | 6, 5 => 0x7fcfeff1f5fe1ff3fbf6777ec7fcfef5155ea1fe3ebfeffff57f8faffbfffd5fe3ebfeffff57f8faff9fdfd1fe3ebfc7d7f0
  | 6, 6 => 0x7fdffffbffffdff7fffe7f7fe7fdfff5155ea9ff3fbfeffffd7fcfeffbffff5ff3fbfeffffd7fcfeffbffff5ff3fbfe7f7fc
  | 6, 7 => 0x7fdffff9fdff9ff7fffc7d7fa7fdfffd9ddfb9ff7ffd4557aa7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 8 => 0x7fdffff9fdff9ff7fffc7d7fa7fdfffd9ddfb9ff7ffd4557aa7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 9 => 0x7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 10 => 0x7fdffffbffffdff7fffe7f7fe7fdffff1f5fe9ff7fff6777ee7fdfff5155ea9ff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 11 => 0x7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 12 => 0x7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 13 => 0x8fe541feaa3f63e9407faa8f58ee441feaa3762a8007faa8558aa0015400001ff7fffefffff7fdffffbffffdff7fffefffff
  | 6, 14 => 0x8ff551dc883ba3fd5455000aa8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff
  | 6, 15 => 0x8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff8ff551fca83fa3fd547d280fa
  | 7, 0 => 0x8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff8ff551feaa3fe3fd547faa8ff
  | 7, 1 => 0xaff55dfeabbfe7fd56ffaadff9ff55bfeab7fe7fd56ffaadffaff555feaabfe7fd54ffaa9ff8ff551feaa3fe3fd547faa8ff
  | 7, 2 => 0xbff55ffeabffeffd57ffaafffbff55ffeabffeffd57ffaafffbff55ffeabffeffd57ffaafffaff55dfeabbfebfd577faaeff
  | 7, 3 => 0x8ffd59ffab3ffbfddd7fbbaffaff755feeabff7fd7cffaf9ff9ff5d3feba7ff3fd5c7fab8ffbff55ffeabffeffd57ffaafff
  | 7, 4 => 0x9eeccbffbb7767bb32f7665cc9eeccb55116226aa22ffeed559aa88bffbb5566aa22f7665449aa88b55114023ff747fee8ff
  | 7, 5 => 0x9ffddbffbb7fe7ff76f7665ee9ffddb55116aa7ff76ffeedff9ffddbffbb7fe7fb72ffeedfd9fad8bffbb7d67bb32ffeeddd
  | 7, 6 => 0x9ffddbfdb97fa7ff76fd6c5fa9ffddbdd997ba7ff76d5445aa9ffddbffbb7fe7ff76ffeedff9ffddbffbb7fe7ff76ffeedff
  | 7, 7 => 0x9ffddbffbb7fe7ff76ffeedff9ffddbffbb7fe7ff76ffeedff9ffddbffbb7fe7ff76ffeedff9ffddbffbb7fe7ff76ffeedff
  | 7, 8 => 0xaaaa0dffeb956aaa837d78650aaaa0d55418023ffd47ffa8ffbffddfffbbffe7ff76ffeedff9ffddbffbb7fe7ff76ffeedff
  | 7, 9 => 0xafff5dffebbfebfbd37ffaefdafaf0dffebbd6bebc37ffaef5afaf0df5e1bc2bebc355506a0aeee4dffebb76aaa837ffae55
  | 7, 10 => 0xafff5dffebbfebffd77ffaeffafff5dffebbfebffd77ffaeffafff5dffebbfebffd77d786faafff5d5541aaabffd77ffaeff
  | 7, 11 => 0xafff5dffebbfebffd77ffaeffafff5dffebbfebffd77ffaeffafff5dfde9bfabffd77d786faafff5dddc9bbabffd755506aa
  | 7, 12 => 0xbfff5fffebffebffd77ffaeffafff5dffebbfebffd77ffaeffafff5dffebbfebffd77ffaeffafff5dffebbfebffd77ffaeff
  | 7, 13 => 0xbaaa8ffffbd56eaaa3ff7e754baaa8ff5f1d42eaaa3f776744baaa8f5551c02bfff77ffeeff9fffdbfffb7fe3fff47ffe8ff
  | 7, 14 => 0xbeeecffffbf76fbbb3fffefddbeeecffdf9f72fbbb3f7767ccbeeecf5551e22eaaa3fffef55baaa8ffffbd56eaaa3fffef55
  | 7, 15 => 0xbfefcf5551ea2febe3fffeff5bfaf8ffffbfd6febe3fffeff5bfaf8ffdf9fd2febe3fd7c7f0bfaf8f5551e82fbbb3fffefdd
  | 8, 0 => 0xbfffdffffbffeffbf3fffeffdbfefcffffbff6ffbf3fffeffdbfefcffffbff6ffbf3ff7e7fcbfefcff5f1fe2ffbf3f7767ec
  | 8, 1 => 0xbfffdffffbffeffff7fffefffbfffdffffbffeffff7ff7e7febfffdf5551eaaffff7fffefffbfffdffffbffeffff7fffefff
  | 8, 2 => 0xbfffdffffbffeffff7fffefffbfffdffdf9ffaffff7fd7c7fabfffdfddd9fbaffff7d5547aabfffdffffbffeffff7fffefff
  | 8, 3 => 0xbfffdffffbffeffff7fffefffbfffdffdf9ffaffff7fd7c7fabfffdfddd9fbaffff7d5547aabfffdffffbffeffff7fffefff
  | 8, 4 => 0xbfffdff5f1feaffff7f7767eebfffdf5551eaaffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefff
  | 8, 5 => 0xbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7ff7e7fe
  | 8, 6 => 0xbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefff
  | 8, 7 => 0xcffff1fffe3ff3fffc7fff8ffcaaaa1fffe156ffff7fffefffbfffdffffbffeffff7fffefffbfffdffffbffeffff7fffefff
  | 8, 8 => 0xdeeeebffff7776aaaaffffd55cffff1fffe3ff3fffc7fff8ffcffff1fffe3ff3fffc55550aacffff1fffe3ff3fffc7fff8ff
  | 8, 9 => 0xdffffb55556ab7fffeffffdffdffffbffff7ff7fffeffffdffdffffbffff7ff7fffeffffdffdffffbffff7ff7fffeffffdff
  | 8, 10 => 0xeaaaadffff9577fffeffffdffdffffbffff7ff7fffeffffdffdffffbffff7ff7fffeffffdffdffffbffff7ff7fffef7775ee
  | 8, 11 => 0xeffffdffffbffbffff7fffeffeffffdffffbffbffff7fffeffeffffdffffbffbffff7fffeffeffffdffffbffbebeb7fffef5
  | 8, 12 => 0xeffffdffffbffbffff7fffeffeffffdffffbffbffff7fffeffeffffdffffbffbffff7fffeffeffffdf5f5bebbffff55556aa
  | 8, 13 => 0xfaaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55
  | 8, 14 => 0xffffff5555eabffbfbffffffdffafaffffffd7fbbbbfffffddfaaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55
  | 8, 15 => 0xffffffffffffffffffd5557aaffffffffffffffffffd5557aaffffffffffffffffffd5557aafffffffffffffffffffffffff
  | 9, 0 => 0xffffff5555eabffffffffffffffffff5555eabffffffffffffffffff5555eabffffffffffffffffffffffffffffffd5557aa
  | 9, 1 => 0xffffff5555eabffffffffffffffffff5555eabffffffffffffffffff5555eabffffffffffffffffff5555eabffffffffffff
  | 9, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7fefffffff5f5febffffff7777ee
  | 9, 3 => 0xfaaaaf5555c03fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 9, 4 => 0xfaaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55faaaafffffd57eaaabff7f754faaaaff5f5d43eaaabf777744
  | 9, 5 => 0xfaaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55faaaafffffd57eaaabfffff55
  | 9, 6 => 0xfeeeeffffff77fababfffffd5fbbbbfffffddfebebffffff5ffababfffffd5feaaabfffff55faaaafffffd57eaaabfffff55
  | 9, 7 => 0xffafaf5555e83febebffffff5ffafaffffffd7fbbbbfffffddfeeeeffffff77fbbbbf7777ccfeeeef5555e23fbbbbfffffdd
  | 9, 8 => 0xffefefffffff7ffbfbff7f7fcffefef5555ea3ffbfbffffffdffefefffffff7febebffffff5ffafaffffffd7febebfd7d7f0
  | 9, 9 => 0xffffffffffffffffffd5557aafffffffffffffffffffffffffffffff5555eabffbfbffffffdffefefffffff7ffbfbffffffd
  | 9, 10 => 0xffffffffffffffffffd5557aaffffffffffffffffffd5557aaffffffffffffffffffd5557aafffffffffffffffffffffffff
  | 9, 11 => 0xffffffffffffffffffd5557aaffffffffffffffffffd5557aafffffffffffffffffffffffffffffffffffffffffffd5557aa
  | 9, 12 => 0xffffff5555eabfffffd5557aaffffff5555eabfffffd5557aaffffffffffffffffffd5557aaffffffffffffffffffd5557aa
  | 9, 13 => 0xffffffddddfbbffffff7777eeffffffd5d5fabfffffddddfbbffffff5f5febffffffd5d5fabffffff5555eabfffffd5557aa
  | 9, 14 => 0xfffffffdfdffbfffffff7f7fefffffff5f5febffffffd7d7fafffffff5f5febffffffd7d7faffffffddddfbbffffff7777ee
  | 9, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdffbfffffff7f7fefffffffdfdffbfffffff7f7fe
  | 10, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 10, 1 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1295 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1295 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1295 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1295 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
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
private theorem z2_c1 : span (Z 2) 13 32 = true := by decide +kernel
private theorem z2_b1 : ∀ i, 32 ≤ i → i < 45 → Z 2 i = true := span_ok z2_c1
private theorem z2_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 2 i = true := range_split z2_b0 z2_b1
private theorem z2 : ∀ i, 0 ≤ i → i < 45 → Z 2 i = true := z2_m0_0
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
private theorem z3_c9 : span (Z 3) 32 288 = true := by decide +kernel
private theorem z3_b9 : ∀ i, 288 ≤ i → i < 320 → Z 3 i = true := span_ok z3_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c10 : span (Z 3) 16 320 = true := by decide +kernel
private theorem z3_b10 : ∀ i, 320 ≤ i → i < 336 → Z 3 i = true := span_ok z3_c10
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 3 i = true := range_split z3_b4 z3_b5
private theorem z3_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 3 i = true := range_split z3_b6 z3_b7
private theorem z3_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 3 i = true := range_split z3_b8 z3_b9
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 3 i = true := range_split z3_m0_2 z3_m0_3
private theorem z3_m1_2 : ∀ i, 256 ≤ i → i < 336 → Z 3 i = true := range_split z3_m0_4 z3_b10
private theorem z3_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 3 i = true := range_split z3_m1_0 z3_m1_1
private theorem z3_m3_0 : ∀ i, 0 ≤ i → i < 336 → Z 3 i = true := range_split z3_m2_0 z3_m1_2
private theorem z3 : ∀ i, 0 ≤ i → i < 336 → Z 3 i = true := z3_m3_0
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
private theorem z4_c39 : span (Z 4) 32 1248 = true := by decide +kernel
private theorem z4_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 4 i = true := span_ok z4_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c40 : span (Z 4) 32 1280 = true := by decide +kernel
private theorem z4_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 4 i = true := span_ok z4_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c41 : span (Z 4) 32 1312 = true := by decide +kernel
private theorem z4_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 4 i = true := span_ok z4_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c42 : span (Z 4) 32 1344 = true := by decide +kernel
private theorem z4_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 4 i = true := span_ok z4_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c43 : span (Z 4) 32 1376 = true := by decide +kernel
private theorem z4_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 4 i = true := span_ok z4_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c44 : span (Z 4) 32 1408 = true := by decide +kernel
private theorem z4_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 4 i = true := span_ok z4_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c45 : span (Z 4) 12 1440 = true := by decide +kernel
private theorem z4_b45 : ∀ i, 1440 ≤ i → i < 1452 → Z 4 i = true := span_ok z4_c45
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
private theorem z4_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 4 i = true := range_split z4_b38 z4_b39
private theorem z4_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 4 i = true := range_split z4_b40 z4_b41
private theorem z4_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 4 i = true := range_split z4_b42 z4_b43
private theorem z4_m0_22 : ∀ i, 1408 ≤ i → i < 1452 → Z 4 i = true := range_split z4_b44 z4_b45
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 4 i = true := range_split z4_m0_10 z4_m0_11
private theorem z4_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 4 i = true := range_split z4_m0_12 z4_m0_13
private theorem z4_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m0_14 z4_m0_15
private theorem z4_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 4 i = true := range_split z4_m0_16 z4_m0_17
private theorem z4_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 4 i = true := range_split z4_m0_18 z4_m0_19
private theorem z4_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 4 i = true := range_split z4_m0_20 z4_m0_21
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 4 i = true := range_split z4_m1_4 z4_m1_5
private theorem z4_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m1_6 z4_m1_7
private theorem z4_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 4 i = true := range_split z4_m1_8 z4_m1_9
private theorem z4_m2_5 : ∀ i, 1280 ≤ i → i < 1452 → Z 4 i = true := range_split z4_m1_10 z4_m0_22
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m2_2 z4_m2_3
private theorem z4_m3_2 : ∀ i, 1024 ≤ i → i < 1452 → Z 4 i = true := range_split z4_m2_4 z4_m2_5
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m3_0 z4_m3_1
private theorem z4_m5_0 : ∀ i, 0 ≤ i → i < 1452 → Z 4 i = true := range_split z4_m4_0 z4_m3_2
private theorem z4 : ∀ i, 0 ≤ i → i < 1452 → Z 4 i = true := z4_m5_0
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
private theorem z5_c60 : span (Z 5) 32 1920 = true := by decide +kernel
private theorem z5_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 5 i = true := span_ok z5_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c61 : span (Z 5) 32 1952 = true := by decide +kernel
private theorem z5_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 5 i = true := span_ok z5_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c62 : span (Z 5) 32 1984 = true := by decide +kernel
private theorem z5_b62 : ∀ i, 1984 ≤ i → i < 2016 → Z 5 i = true := span_ok z5_c62
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c63 : span (Z 5) 32 2016 = true := by decide +kernel
private theorem z5_b63 : ∀ i, 2016 ≤ i → i < 2048 → Z 5 i = true := span_ok z5_c63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c64 : span (Z 5) 32 2048 = true := by decide +kernel
private theorem z5_b64 : ∀ i, 2048 ≤ i → i < 2080 → Z 5 i = true := span_ok z5_c64
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c65 : span (Z 5) 32 2080 = true := by decide +kernel
private theorem z5_b65 : ∀ i, 2080 ≤ i → i < 2112 → Z 5 i = true := span_ok z5_c65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c66 : span (Z 5) 32 2112 = true := by decide +kernel
private theorem z5_b66 : ∀ i, 2112 ≤ i → i < 2144 → Z 5 i = true := span_ok z5_c66
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c67 : span (Z 5) 32 2144 = true := by decide +kernel
private theorem z5_b67 : ∀ i, 2144 ≤ i → i < 2176 → Z 5 i = true := span_ok z5_c67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c68 : span (Z 5) 32 2176 = true := by decide +kernel
private theorem z5_b68 : ∀ i, 2176 ≤ i → i < 2208 → Z 5 i = true := span_ok z5_c68
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c69 : span (Z 5) 32 2208 = true := by decide +kernel
private theorem z5_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 5 i = true := span_ok z5_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c70 : span (Z 5) 32 2240 = true := by decide +kernel
private theorem z5_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 5 i = true := span_ok z5_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c71 : span (Z 5) 32 2272 = true := by decide +kernel
private theorem z5_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 5 i = true := span_ok z5_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c72 : span (Z 5) 32 2304 = true := by decide +kernel
private theorem z5_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 5 i = true := span_ok z5_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c73 : span (Z 5) 32 2336 = true := by decide +kernel
private theorem z5_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 5 i = true := span_ok z5_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c74 : span (Z 5) 32 2368 = true := by decide +kernel
private theorem z5_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 5 i = true := span_ok z5_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c75 : span (Z 5) 32 2400 = true := by decide +kernel
private theorem z5_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 5 i = true := span_ok z5_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c76 : span (Z 5) 32 2432 = true := by decide +kernel
private theorem z5_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 5 i = true := span_ok z5_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c77 : span (Z 5) 32 2464 = true := by decide +kernel
private theorem z5_b77 : ∀ i, 2464 ≤ i → i < 2496 → Z 5 i = true := span_ok z5_c77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c78 : span (Z 5) 32 2496 = true := by decide +kernel
private theorem z5_b78 : ∀ i, 2496 ≤ i → i < 2528 → Z 5 i = true := span_ok z5_c78
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c79 : span (Z 5) 32 2528 = true := by decide +kernel
private theorem z5_b79 : ∀ i, 2528 ≤ i → i < 2560 → Z 5 i = true := span_ok z5_c79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c80 : span (Z 5) 32 2560 = true := by decide +kernel
private theorem z5_b80 : ∀ i, 2560 ≤ i → i < 2592 → Z 5 i = true := span_ok z5_c80
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c81 : span (Z 5) 32 2592 = true := by decide +kernel
private theorem z5_b81 : ∀ i, 2592 ≤ i → i < 2624 → Z 5 i = true := span_ok z5_c81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c82 : span (Z 5) 32 2624 = true := by decide +kernel
private theorem z5_b82 : ∀ i, 2624 ≤ i → i < 2656 → Z 5 i = true := span_ok z5_c82
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c83 : span (Z 5) 32 2656 = true := by decide +kernel
private theorem z5_b83 : ∀ i, 2656 ≤ i → i < 2688 → Z 5 i = true := span_ok z5_c83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c84 : span (Z 5) 29 2688 = true := by decide +kernel
private theorem z5_b84 : ∀ i, 2688 ≤ i → i < 2717 → Z 5 i = true := span_ok z5_c84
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
private theorem z5_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 5 i = true := range_split z5_b60 z5_b61
private theorem z5_m0_31 : ∀ i, 1984 ≤ i → i < 2048 → Z 5 i = true := range_split z5_b62 z5_b63
private theorem z5_m0_32 : ∀ i, 2048 ≤ i → i < 2112 → Z 5 i = true := range_split z5_b64 z5_b65
private theorem z5_m0_33 : ∀ i, 2112 ≤ i → i < 2176 → Z 5 i = true := range_split z5_b66 z5_b67
private theorem z5_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 5 i = true := range_split z5_b68 z5_b69
private theorem z5_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 5 i = true := range_split z5_b70 z5_b71
private theorem z5_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 5 i = true := range_split z5_b72 z5_b73
private theorem z5_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 5 i = true := range_split z5_b74 z5_b75
private theorem z5_m0_38 : ∀ i, 2432 ≤ i → i < 2496 → Z 5 i = true := range_split z5_b76 z5_b77
private theorem z5_m0_39 : ∀ i, 2496 ≤ i → i < 2560 → Z 5 i = true := range_split z5_b78 z5_b79
private theorem z5_m0_40 : ∀ i, 2560 ≤ i → i < 2624 → Z 5 i = true := range_split z5_b80 z5_b81
private theorem z5_m0_41 : ∀ i, 2624 ≤ i → i < 2688 → Z 5 i = true := range_split z5_b82 z5_b83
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
private theorem z5_m1_15 : ∀ i, 1920 ≤ i → i < 2048 → Z 5 i = true := range_split z5_m0_30 z5_m0_31
private theorem z5_m1_16 : ∀ i, 2048 ≤ i → i < 2176 → Z 5 i = true := range_split z5_m0_32 z5_m0_33
private theorem z5_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 5 i = true := range_split z5_m0_34 z5_m0_35
private theorem z5_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 5 i = true := range_split z5_m0_36 z5_m0_37
private theorem z5_m1_19 : ∀ i, 2432 ≤ i → i < 2560 → Z 5 i = true := range_split z5_m0_38 z5_m0_39
private theorem z5_m1_20 : ∀ i, 2560 ≤ i → i < 2688 → Z 5 i = true := range_split z5_m0_40 z5_m0_41
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 5 i = true := range_split z5_m1_12 z5_m1_13
private theorem z5_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 5 i = true := range_split z5_m1_14 z5_m1_15
private theorem z5_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 5 i = true := range_split z5_m1_16 z5_m1_17
private theorem z5_m2_9 : ∀ i, 2304 ≤ i → i < 2560 → Z 5 i = true := range_split z5_m1_18 z5_m1_19
private theorem z5_m2_10 : ∀ i, 2560 ≤ i → i < 2717 → Z 5 i = true := range_split z5_m1_20 z5_b84
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 5 i = true := range_split z5_m2_6 z5_m2_7
private theorem z5_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 5 i = true := range_split z5_m2_8 z5_m2_9
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 5 i = true := range_split z5_m3_2 z5_m3_3
private theorem z5_m4_2 : ∀ i, 2048 ≤ i → i < 2717 → Z 5 i = true := range_split z5_m3_4 z5_m2_10
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5_m6_0 : ∀ i, 0 ≤ i → i < 2717 → Z 5 i = true := range_split z5_m5_0 z5_m4_2
private theorem z5 : ∀ i, 0 ≤ i → i < 2717 → Z 5 i = true := z5_m6_0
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
private theorem z6_c34 : span (Z 6) 6 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1094 → Z 6 i = true := span_ok z6_c34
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1094 → Z 6 i = true := range_split z6_m0_16 z6_b34
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1094 → Z 6 i = true := range_split z6_m4_0 z6_m1_8
private theorem z6 : ∀ i, 0 ≤ i → i < 1094 → Z 6 i = true := z6_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 22 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 54 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 54 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 54 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446445010573328384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446445010573328384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446445010573328384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (28 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107553__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446445010573328384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446445010573328384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107553__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107553__k10

theorem PEqualNP.Outside.V_meta_107553__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276850179802672566142110273365868544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107553__k10.Seven.upper, PEqualNP.Outside.V_meta_107553__k10.Seven.lower⟩
