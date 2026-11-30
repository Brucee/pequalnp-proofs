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

namespace PEqualNP.Outside.V_meta_107714__k10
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
def goal_63 : Nat := 0xffffeac0eac0c000ffffeac0eac0c000ffffeac0eac0c000ffffeac0eac0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (16, 48), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 56), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (32, 48), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 56), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 6, 6, 7, 7, 7, 9, 9, 10, 11, 11, 11, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 24, 24, 26, 26, 26, 28, 28, 28, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [14, 22, 38, 15, 23, 39, 25, 41, 14, 15, 27, 43, 14, 15, 29, 45, 48, 25, 49, 22, 50, 23, 27, 51, 22, 52, 23, 29, 53, 25, 56, 27, 30, 58, 29, 30, 60, 48, 41, 49, 38, 50, 39, 43, 51, 38, 52, 39, 45, 53, 41, 56, 43, 46, 58, 45, 46, 60]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 20
  | 3 => 110
  | 4 => 515
  | 5 => 1039
  | 6 => 622
  | 7 => 47
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfccef670fa4bdc22f75c9aced49d284bc91c6d38bfcba31bb3a22342af4d96d0aa5c6131a9ea6349a6bbb554a4fad95a9bb2e78090e3f48789a27e3f8836efa27339f9903d7a7612272c278b213c80ae
  | 3, 0 => 0x8a3a7e9f880a9b4687d38c1684a9990d82dbd8618211dde78051ae0e7f7dfe797e9ec1e27d175a2c7bca0a437a618ff77663f8147339f99072a2de777259ab466d494ea46ba30d426ab5655667ee0337626b8a8b618b7e3f5cf406f65c04937857df55365780df4656c826165377400552a661814e87b61648d9f612470be4af4622140e431c75ab42f4c8be36abe1b536a1e9f634dbaf2031f3c3ae31c3cc5e2f7403c02e2320812da513b92cf562722b10513728e06dde25cfccbb2449facf241bcfc6205e46f01f2c4b6f1e1acfbe1d3b93271c4daf471b2713961a53ec7d121542ea10aeac810d4e92310be61fe909d306b90845e0e805949fe705802ff1
  | 3, 1 => 0xfeeae578fb7f4e2efaa164bdf82152f3f817fdf6f6aa6bd6f4b2f328f447bdbbf37d47c5f2140611ef403142ece431f5ddcc4a39d49d284bd3788065ca80acb8ca79bebcc8fe3609c7fd926ac66ec3d2c3597607c2e6cc14c1461f02c0aa7725bfdf2bb6becd0f22bdc91cb4bd5c1168b9ad03d9b82b54d1b795fe7dae9392b8ade3ff46aae48d9ea6e2b22da31bceeca2dd9a88a052e79f9d87b6bd9a1c1f739986c22998862622981b338c916df4d18e58912d8ca555c8
  | 4, 0 => 0x1fff06951e682b5f1dcc051e1dc51fb31d6dfd811d55bf661d4d3b691d32d61b1d09126f1ca264ec1b63650c1b4e16d21ad0beb11a62a8321a53ec7d1a34ae89198fb29318d55ffe18a79a4f168fe27b15c7d3a415aa14f1157407d714bd9af7134723bc12ce49bb12b6d5f2128cb58e12432058123024ec117adff31150b3db10de09e80fdcb0a30e3b97710e22861b0db5372f0c11043a0ba3d3b30b185afb0ade0fca0ac9b51a0a85a8a70a1c19f50958afc708bb1b8208a5a2ba083e578606e569a6062292a505d050e004d1fdb90453a03e040258d5033175700315dedb02ef7f4b0289071701c8fb240156f2e900d4bcc000bf9bf200ab9f270067b56e
  | 4, 1 => 0x429aafb4421302de41e6f15541a810484194517c417585c54158c9604144200241280e1a3f92bffe3ed9b1a53e6501ef3e206b273e07646b3d8551e33d14d3223cd8da513afad18d3ae347f03ac4fb0b3a129ac0399626cc38671b9e3836241437c4fe4136f2864336af544435b410a5357f6ecb34a3134534532a10342d000030ff2de230934c6c2fb39c6f2f8a6f3b2f6e09a52f14fa5b2ec1dba22eab32a42e9ced982e44b09a2e3d16532e00cac72dc59a9c2d9160522d7d23bc2c5a828c2c1fc4ec2a86082d29eb6a1c29c49d8a29581a3e28c95176283c193f2802d97b26bf5f82269c36b5246c792f231e69df22783033224eb1a5217b82e420fcf044
  | 4, 2 => 0x655c555a64e30fa164be07b6646cc22263fc07f062c799136296846d61fdacc061f8d233618207f360a9b8c35fa967355fa5f9265f4fe3a95f1c64655f181f1a5eb419c95e21fbfb5d2c0b845d0bc00a5c189b3f5c0e389e5c0493785b9cf62e5b68b9505adfeb925a864d705a3234495a1e257c596d12d558b154d05885ff6656fa165f55c23c32553a0dcb52c2def551e24f63500165b04f42f1914f34e7f14f1ef3024f1b31e64dd62eff4dd182574ca8aba84be9b5724bd3c56a4bb842da4ac0e1344a65347249e515d349317133483f56bb472ab4ca453087e144e15b8044d9f57e44d8068344c7a0e7446f37b3446a3b07443c6c974394f86c42cace8e
  | 4, 3 => 0x8a0d71078974656489619d608917e7a98831b02f86eff92485f6b82584c575bc84a9990d84590f66827b9baa81b3edb080076bdd7fb83c927eeb58887edb51767ed5744d7eb05a4b7d6b41947d3adc117bcffc4d7bc390547aa633c37a92735279d081dc79b68eb37844d2b977f0721b773274fb7647eb0b763af2a675e1626575451e99752e6ff472de689872b56a36724138a371dcfbbd71641b5070dbd853700d18096e5986016d469ca26ce193686c8e670c6be8d7626b47f6e96b1328876ab565566a72b5376a194e926a00bf0169d7dd6869365e0f6881872a6845835a6816413667c5c827678bcab067021a046690046a66403e67662d7a9765edcfce
  | 4, 4 => 0xaba8e3bdab8bbef0aab4a7e2aa1d0976aa1aa9b7a8af3f4fa84ab352a7d68036a791de3fa6d6412fa69f5c37a693b69ca69002b7a60baad9a5823aeba57b7853a579817aa50967eba4bf63eaa440e7d3a27e7771a1526cf9a0bb1ebca0b8af87a07840faa0524f3ea03748929fa0f68b9eefc4159ea1079b9d84fbc99d62ece19c5710909c0f062b9bb3143a986b226997ce3aee96886c76967c5cc595ba3ecf95803c38956b1129948558fa94717761941d7096934d8b16924fd30291cfcdd191488c0191253fea9112d1e090c7d02490bf06a1908b140f907487ff9052840a8fe97ddb8ef7d54a8dbcb7058ce79b1e8c67eebb8c655bfb8aeee50a8ae018fe
  | 4, 5 => 0xc3ebb25ec3e0c939c3ab2a5fc31cdb05c1d4d811c12efe0dc093443ebfd4855dbfa73428bf6a8998bed2f681bea8b489bea1e871be77d6a2be3bdff1be1e0084bdb150cebc7ec6adbc431a4dbbc7cbd5bba75544bb744f91baa70150ba6237daba3b893db9c71051b9b572dbb9a87dcab95b2edbb91832f4b859a2a9b85251aab845a046b842f331b789be11b7256aedb6db6eedb68d7d0bb63add4eb5936d8fb544887ab50b95adb4c3d484b42bdcd1b41dacb8b3a8a7e2b26b8922b256be00b1c0100db1b098e5b0cba3e1af9f4de6af9cd588af8741f1af2b9318aef7563aae265e4dade3ff46adaf3988acfbafbfacb78c5caca060f6ac446d5eabdb30d6
  | 4, 6 => 0xddc40f71ddaf33abdd659828dd32b55cdc7bda93dc6494a9dc3803f1db619ca2d9655e55d91ca817d875b765d731f075d6fb7615d69590f2d65aa61dd61509c9d5ab0907d55a198cd537e8f0d5257830d4e1d16ad49abdbdd4566b91d3f280d4d3bd5b09d346562fd30ffcb0d2d513bfd2a0d6e1d1b5d9c4d184cf89d136095cd0bd6664d0a53066d08ebb0fcfe97261cf38bc31cee8c45bcda8ac82cc402f05cb0b4c67caf3ec2bca5c33ebca3d6834ca2c8cceca077ba4c94b6458c93f5840c8a4d52dc876b93ec7fd926ac7f33325c7ea687ac7e4cc83c730811ac650ac5dc5fcb4acc5d683e5c5d41ea1c543fc18c52a6411c4f2076cc4dbcbb8c4d1442a
  | 4, 7 => 0xfd90d1cafcd80cc4fba64b07fb60ee71faeb2104faa164bdfa815edbfa3ef08bfa1b9f0cfa0a49a4f9b21f3cf96c6971f94ec978f941e065f873226af7a4962bf6e67e41f66bc0ddf5e3555bf5cde4b2f549d4d2f4b0b9d1f49a3b53f44bff2bf38473a0f382fbc2f22d60cbf210eb63f20a04e1f1f3f6e9f1a8a0b2f17a1df7f1496999f07a5ac1f01b5552f0054e83ef9da315ee899788ee24a160ee215b0eed559d1decec5581ebdd4e54ebb18eaceba19f86eac0b4a2e7516436e70f1f0fe6dc2800e6911825e5add91be4f672c6e4e81fe2e2f4638be2f31db7e23486b4e0aff86fe0476d57dfc83a6adfc6f932df2dc446defde5b8de3748dcde2f9143
  | 4, 8 => 0xff61f1abfe4c51b9fe2816b5
  | 5, 0 => 0xec97f570eb3078d0e6fec5d0e62efad0e1057600de3c6b80ce0e7820c948dea0c7680270c2ff2a20c2a92250c19b7ab0c11043a0c0af3870bec7b560bbe21310b8a8ef10b61908f0b24dc300aa819660a9eed940a85a8a70a5b904b0a23347509ee8d8e098d3c21094735c20903f87a08d010fd08523f7d084073f20808e292076544d30705ff0506fc084b06b19df9068dc1df06873d56061accec05d49a5d056c95cf053de0eb0538b0b705376f2a0502fbbe0486f9ca03d016c40384fff2031e0499031c675002d990bb025e508401f52f4d01d83ad301c033ac01b0da2c0183dd11017c5b14016fc329013d5c2501288fd5009c4fc8009a58ef002290b3
  | 5, 1 => 0x1fe93cb01fcda2581fc70c141fc0f48d1f1d5d6b1f01a0ae1e1abaac1defd7a31dd579531dccb8361dc4f3821dc13c901d9640641d6436e31d2ffa051d03a2cc1ca7924e1c4fd5821c126cf11bf548241b34538a1ac80b9d1a8432eb1a6eba231a68b50f1a2e5be719c2bfe61995accb193ed7f918d22843180f632b17fb677316ecd6b216e1bf9216c82cb9169f6924163a7e121627063b160b6ce515ff60cd15d1f46415c7d8c515aa14f1156585c3155347e914d64a5014bd9af714390a6913661a2c134723bc1315b95a128cb58e120bbffc11ad3f0e116d304410b83f3510b445041094c6c310306e620fe1a8740f812a900f594d490f4cb4460f3e842d
  | 5, 2 => 0x2dc59a9c2d0775e42bf147cc2bedccd32bceab482bc607db2b6f13292b34088b2a6f3c382a561c562a12a1d929fbe72b29d6dfe129c49d8a2993631c2988af4129167dba28b9a3e828ac7c65284665fe283c193f2821a52f27f4bb4c27e093c42764c2002761067a27506a38274262f926c2cbf526bf5f8226a46682262c23dc25b0b06b255e3fa9254d644325308e41252d5db824eb316e241f500e23b792e1239790b3231e69df2304da89227d76022251588f224da96522276442217183d2216d84e2215bed4a214fd566212d977020f75b5a20f4f61620f1ef3620ee334f207d6396204b3b86203a2c2b20232cb2201a262a2012dee1200f46221ffca32d
  | 5, 3 => 0x3b819cd73ae911df3ae7d0a73ae393553adca98c3a5979bd3a15a5aa3a05a4e939d8ab7839d6d57939cfae0639b4ed8c39a8e174395820513918baac38eb441138e4e6e638d6f67538bc2a0a38b78d1338b43e3a3882791f38671b9e3827975537866f1137856c1e3758db6636a75b373685a78936463ec535e98fdc3598a06135766fc534eb7c16346cf5ba34553b92343d7f8c33d6d30733968eda3384dd04331d4d4f33139a94330c9bbe32df5db6315202b6310c0fd73108ac4530e3b73b30cf848730cbe07c307af1013058c065303e0e91303db35a2fd412cc2fbb95322ef48f412ec1dba22e9712362e7a30082e672da42e4c6f492e30d4252df5eb34
  | 5, 4 => 0x4dbabaa44d793c804d6ba7b44d4e38404d31c2d84d14ce5e4cc978274cbbb1804c0777b84bcb25d64bb842da4b3556a24a2725a249aa6efd497a6ab64919086e48cbcb9048745d3448665394482db98f481a67fe476944ac476781d14743cd53472143284707e5a946fe25c946d2662146c276fb463299a14601e8f245846c29455665ca45492157453ff0f64487572f44732df144376dfa4426e43d42ad25ea42334c6541a9141c417585c54114ea4140fae40140c0016c40174a3b40058007400142b53f97e0593f63a1743f524d8f3e8131823e3478f53e28f4843e13f52c3e1235b63e121ee63e0b61213da41efd3da0287f3cb1f5ad3c6eb4ae3bb6962a
  | 5, 5 => 0x605f4d4160393815603385a75ffc2b6f5f4cbe1b5f23304a5f1f3b715ef02d795ec349805eacf02b5e37987a5dd646e05dbf26515dba72e95d9e2dc55ccf5c885c2a66c35c212c375be39abc5aa5251e5a82c9205948ee2a5915b51d58d764c956aa47b256a0275e565d7727565d0121555fc8005545f93a5514cbcb54fe601354fddfa454da6335548d40e654886f01546fa0ed544c680f53c1829753639fec5346aa8052c2def552b0835e529e0fe8518c985251635cf251042cd050b0f68b508d23d0502fe9644fbb12c84fa9b9f44f974d7a4f7703e84f6cd6a04f5a5bb44f34e7f14ec81e5d4ea54b154ea3d3374e6b796e4e36b7ce4e18bcdf4de4379e
  | 5, 6 => 0x6f6bc4636f12ce086e768a3c6e67fb316e063fe56dff4c036dbcf8d16d63f7cd6d11ff776d0280486c4f8b0f6c2d40f16c0fd43b6bf27c886be8d7626b4cfd3a6afd88186ac42f7c6a5b304c6a3c0fae6a2e60266a2e060e6a26839a69c91afc69ab6999695156bf692144b068d60ea468c940dd68a8c15b689226fc6881872a6874803668142456679aee0e678ebb6b6731dbaf6704624e66f6277c66f4b71666e02533666fd7d465fe414065d1fc7865a6801c6570667d645365ba6403955062c92c53629f5f0362930cdb624a6bf46207114661fd751d61f8d23361f4b20e61e67f656176eefd610cab9460fa7fa860f1285560bd365360a9b8c3607443bd
  | 5, 7 => 0x81e036f78189751e81831c858144a0ac810c39de808bdf358018bf1e7f9733817f8d50a47f8a5d0e7dc90b447dc42c327dbf8eea7db736967db120047d93af807d726d207bd502e87bc390547b55d58c7b0a09c87ae098ff7a20eabd79e59fd1798902d4797f5f4f7950fec678a7e0ba7854bdc077ffa3e777e1c5ee77c33c6176dc09b27624825175f1962675e89bc6752e6ff474fc21cc748a8d8d746e26a77453c0ae73f3609773be25f57385aa91735c3f42733d9f1c7301ed7f72de689872cb3c6372bf1d1672b56a36727668fb71b0b9f0714e82a6713693937121ddbe7115285b7114ec9770e8ab1970caec667094df4c6fde726c6fd2dd9a6f8dab1f
  | 5, 8 => 0x8ef7d54a8eb9b8378e9c7ccc8e0421718e03bf888dff51998de8cc398de816a78dd786b58dc2fd358d729ba38d4edc398d335e848c6bdf208c04a8e98bcca44d8bb440378b2a03508ad473e48ac5b09c8aa7cf608a9e37bd8a443d838a03245f89f0724489e2b31789d4dbaf89bdc50d899ad29d897465648965880f895dedc88950959a8921a23c88f20f6188d3531a88a54dd5882bd40887613c02875c9fc487409c618719c60586fde657864adbad85e6a4b285bd270585a6dfa28587a68e851c617a850c419184e574ff8478f1b383edf39383cd507783568d93833edcaa833ccb0882f63ec282e01dac82c215378299ae208297cc62829309038232c9f1
  | 5, 9 => 0x9dfae9869daf33779d5202199d07c8ca9d0005a59ccbdf089cbc28c69cb487cc9c965d3a9c79a0d59c6b130e9c64f7779c4c32a59c02fa1e9bacef619b81f9059b0d9f519a11fa2699f5f8c299e0677899c40b15996a6db69941429c98a5a273988a405d98212fb897cf08c6979e34639705bfe996f7772596ef79b7969ade58964765fe95e0d62995c5337295aceea694edd5b494e2086494b6fe41949861fc948558fa947177619465301c945f04c89387f3139356fb89932c3d9a930afb639287835c925fdf949243685291fee71291edc15991d02bb991c315df9199fe0b916679789067e28e8fc3eaba8fbce6fa8f867e048f7401858f4780bc8f006277
  | 5, 10 => 0xb12ccaafb0fe368bb09cf371b043c4f8aff1db8caf736ec6af234c79ae761a3eadf54027ade3b66aad7e5c56aca9b182ac87f557ac6601b3ac0fec36abf6c9afabdb30d6ab455871ab38dbe7ab0ef098aadc8423aaa6ef92aa61997caa55bf66aa1d0976a9f579dfa9ec1411a9b615bea97647b2a8eec770a870f621a7402b2ea70a29ada6f23cd6a6d91a4fa622ed8ca5b1f74da59e82b9a5894032a5860be7a4da4f60a4bd2a93a4b666d8a45248a8a3ba1eeca34c155aa26fb27aa25d8f3aa1fa1658a1d6f815a1b40c9aa14c970ba0be871da08ada51a04e9b4ba036c7f49f900f289f7e838f9f5d440c9ee18e399eb7a3689eb5cfe19e7a808a9e63d1f0
  | 5, 11 => 0xc07d2ccfc003e921bfbd9318bfac7ac5bf9e7125bf9812a4bf6b85dbbf566c90bde87088bdb150cebd6d8bbcbd448d5abd1e8435bd1d1e01bca2df68bbca9038bb9d542fbb88bc49bae1668cbaca3eaaba98ebccb99978c2b99766f6b942d370b92dbbecb905f100b8d98466b8c2e8eab89bf53bb8938339b859b188b837aeabb82e59aeb80a1764b7f81efdb730b2a5b72f1013b6f1da68b6d0b279b6ba8519b69bbf05b677fa86b641e3b1b5ed85a1b5a724e5b5936d8fb56c9686b55dc564b559f5c8b552fd2eb5437eb2b5058be7b44bd33db3c22291b310aa4eb302c73db30165cab2de5023b2cad819b2add85bb1dbbfe2b191974eb1745ed4b14cd9e8
  | 5, 12 => 0xcd9594b8cd5df288cd237df9cceec6acccd39f39cc62d0f2cc275e37cbb5d800cb72cf32cb7062d8ca9bbd7dc9fae49ec9dcccb0c9bdb1e4c98be351c937efe0c9068fe8c8fc76dec8c00dffc7fd926ac7af3e81c76e01fbc7639f93c709aed7c6da1825c6bfb2d7c6908a69c652b378c64279e3c5ebaa19c5a396ffc59cf4a2c5938cacc56ca22bc540fd9ac53a2607c5219881c51c552fc4f8b4ddc4f2076cc4c515aec4bce472c4b2332dc4b07aa8c4acd4f1c48c0914c4573584c3e0c939c305b3d5c2a39d95c2a16af2c275b119c275462dc270c3e3c26d7433c2375908c2052726c183ea12c16115dcc14a5b8ec12efe0dc0e83f98c0a428b3c08aeb1f
  | 5, 13 => 0xda80909dda21ac1ed9fcaa26d9fc28ebd9999d77d986f86ed978d8fad8af0c8ed88a7074d875b765d85f2fe9d85afd28d7f553e4d794942dd76ba338d716ecdfd6e09f4ed6cd7994d6829d13d6575902d634f047d621a5edd5c70b38d5ab0907d56cf6c9d5620d4dd55a198cd53a99dfd537e8f0d50ea7fbd4d76628d4d64b56d4a573b8d459d9bfd4038888d3edf5f9d346562fd33c114ed31cef6dd3011eefd2f3f10bd2d513bfd2a0d6e1d2534c70d1e0eaddd15bca1bd159b388d0a53066d04f4769d03fda5cd039616fd00f825acfc859ddcfb96cddcfa6f0a5cf8b7812cf6faa1dcf4f2a9bce862c5bce78bfbfce1e4839cdff400dcdd912c5cdd641ab
  | 5, 14 => 0xead0603cea46da05ea3a0b10ea18acbfe9d48e03e9b2ec39e900ec01e862c660e859fb4fe7f7f95fe7e10e4ae7b66dc3e788c630e6a3e1f4e692b722e64aeb99e5fe1b5ae5aea7cde597b23ee4953cd9e47faa4ae46f7484e438bf1ee4322b7ee3e8193fe316695ce3090f75e2f6b087e2e48c0ee22b19b6e210d099e1667db7e11ef245e11a4d46e103be0be0dd7923e0a932abe093b653e02a6a40e0055f76e0015e6edfff3cbddfe0deecdfc6f932dfa98196df147c1edf0b5072df009a85deab3ea4de86162fde217245ddd2da6ddd9c731fdd7f0f2edd659828dce01048dcd29f6edc38c446dc389dbddc078996dc021729db8b834bdb65f257dae18d5d
  | 5, 15 => 0xfa15be1ff9cfe9f3f9cb2694f945d08bf8b8e9e2f84bc77df7a6d4d6f777e805f72fdda0f6dab244f6991908f68b4d0af6733552f66bc0ddf66a53faf6561caff6196b38f5a78b1ef59390b9f5587287f5201874f50128d5f4c3dfcff4affe36f4ac2c9af451e6ccf382fbc2f3521ca4f30e8fbdf2ef1263f2734c08f2720c97f19d343af10b6b3ff0e5e0b0f0db1644f0c0b67eef924ed6ef492c0bef365c1fef19e37feee96a41eed5bbdeeed23d48eeb25c90ee899788ee856471ee13d52dee05b9c7edf3e471edef1a14edd258a4eda46545ed2fc7aeed269549ecf0a546ecac7246ec696376ec48d893ebc19154ebafcca2eb955f74eb735b7feb69627b
  | 5, 16 => 0xffe90f97ffacf1c7ff63f199ff05594efe08e54afdd26c52fda3b523fc7258b5fbd986fcfb95d296fb83545afb7326b3fad88e56fac1ce00fa76fa3b
  | 6, 0 => 0x1abf489a1ab8ea191a9ea57e1a8c5d501a8432eb1995accb18d228431824b7dc16be2ba416a993be15ab1d5b1582058714bd9af714ba50371426c87513bcccb013b45aae137a88fd1318f67212518a1a11f189ee11d01e2311bc967a1162bb2611252ce7110e5d16108d6dfb107e9cd91073d4a3106456271032ba230f594d490f1d4f220ee46b7e0e239eb20dbce32b0cfc97570cb26ec30c9536490c6db15d0c1f0e000bbe21310bbdcae60a4423ee0a3b9de90a2d94490916179c089f33cb07ca88f706fc084b068b8800065beee505fd5b9805d49a5d053de0eb0516515404971f270486f9ca040f9ee5017c5b140143c50101288fd500d2cec200bf5a2e
  | 6, 1 => 0x303dcaf1302f7f702ff722cb2fd412cc2fc64b2d2f7ab1342e672da42e5ce8c32dd41b8d2d85d3ab2d15b2c82c7a8afd2b60b1d12b5a38e42b3059cf2ae931522ada44522aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28b66c2d28ac7c652844556e280f9e2127f476ae2783a86725e21dd4252d5db824de89592458c7552427675d241d4e53233e2fb22284770821fac65c216e0155216d84e2216351582151742e20e67c2620c46e7420bdcc172061d50f20426ff6203d2ca42012dee11feb019a1fe5ed231fdcf7fa1fd30aa21fcdac661face0891f656e7a1e268b4a1dc4750a1d96888e1d919b581c4fd5821bf548241babc294
  | 6, 2 => 0x45ed2ea2455ae28545061d5f44f56578445a49b84426e43d4421c37643839dd5437ad2c44335375c4318d0d442d7453841b38e97416bc30e4114ea4140cf7f423faa0f863f904bf93f3fdaf63f08f0b43e3740d13e1787fc3e1235b63e0563833c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b39a906a339a8e17438ed936338d81a4f3882791f38671b9e3800e7bd37f376e337aa2a0d3728610b3726a6e33695dfd73686c9cc354283933514d22b34c92e343499b06f33cfe40333ab47e933968eda3380075e337bd49d32e91e73328c7aad3237c454320176c3317830773155c7bc30da0ebd30cbe07c307af1013058c065304e092f303e0e91
  | 6, 3 => 0x608d6d446059882c6058469f5fa7d13f5f4cbe1b5ea5d7675e3d3ec55e099f4d5dfa68305d1606c25cf912485c9d32895c909a9e5c5e339a5c49674a5acdc93c5ab581105a9fccc95a2630c35a09ad6959e8706d58f343c758c48c9856b6aa0b56a42bcf5597d1b054ebfe0954d31b0053d9c157529e0fe851940cc750c8629350b4682e50b0f68b507949fc5063bd815040efe94f974d7a4f586a544f161cee4e18bcdf4d94237d4c2c42b44c0b7e384c06b8254bb7b2f94a7891e54a3abaf449f6935349f314bd49aa6efd49a63be64926913c4919086e490ff18948f330194898822448509f2348476cbe47cd49bb4769b00846e268c9468a39f04689726e
  | 6, 4 => 0x7df19bd27d483bb77c70acdb7c4e6ee57c33cef97c12c6ab7b3afd9f7b301d977aee79cd7ae1cc027acd31b57ac2b9c07a6335f07a3e34e0793b922178ed8fab78e5caf778b717d978a7e0ba78247a4177c869c37733446677161f9975a50a60758f9198754f335c74fc21cc733b9f89720dae277202970771c040997147ddb070caec667051442e6fde726c6fbc80dc6f97d41e6e86f1a16e67fb316d2c97716c0fd43b6bfca8066bd916aa6a7a24be69ab699969312ed5672bcafc66846b48668268046645b3a56613213265a14d3b65440bea6513560f64c5809f648dba396424cfef640395506244243961bae1e961ae9954616716aa613ba46160f571d2
  | 6, 5 => 0x98a5a273978f8c239705bfe996d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df0192b1596691a67efe9167163a91667978907c9566901299a1900c538b8f4780bc8eb607618e2d73338dd786b58d729ba38d5e72bd8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea418a9e37bd89b7e9ab899b077d896d46be88eb033a88a54dd588a158da871e73af868fea9e8654e000856be48d8533794e851cbea084e574ff84b43a9184a986b684941f588438049883cd53da83673d7382f63ec28299ae208285997581e3a36a81e036f78115ff06804e352d800c08e37ed86a56
  | 6, 6 => 0xb69ef75fb56c9686b5437eb2b43a8cbdb4368c92b3f83c3eb2dc96bdb191974eb17e4e9cb0ef7d60b0e6a612b030705fb01eb719b01037e0afd5d44fafa94676ae5743b4ade3b66aadbee75dad7e5c56ad463c1dabd1ce00abadfb45aaca9169aab824efa98c50e3a9578f43a9399454a9050f13a547fd17a49b422ba4656b12a33b3f73a264a4c8a2421a9da228bd1ea1537116a05598a7a04e9b4b9fa82ea49f7e838f9f58456f9f47bbb29e7a808a9e50bc8b9dcdfd5f9d2d330c9cc9eb919c965d3a9be0d8e19b4019af9ab8b7ce9a8478e99a26709e9a14481b99e7684999a208f799595eda9955506a9949cbf999330d2b992c389698c0fff498a7e003
  | 6, 7 => 0xd4a036c4d3c8b82fd1fce127d14559c6d04f4769d00f825acfab6502cf14380cce5e7691ce22c4f4cdd641abcd974070cd9594b8cd28d144cc576b08cc4e5b10cc42b533cc35c40ccaf3b50fcaae8294ca9bbd7dca33a57dc9e9f06ec927175ac9202378c82357bdc74e1866c730abb0c71353fdc5a396ffc54f379bc5475b0fc4cc410ec4421c25c3b2fe71c39557abc33703dec26d7433c216fef1c200fca8c12efe0dc11f18b5c0913df2c003e921bfac7ac5bf9e7125bf8b44f0bdc03678bdb3e450bd27e8bbbd1e4c92bd158983bc97c672bc2d8309bc1b571dbb8024b6bb1d02e4ba4012e6b9cdc7a0b9586fefb8bf053ab7f033fdb74b3e38b74203ac
  | 6, 8 => 0xeadcbe92ea3a0b10ea18acbfea0da6b3e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee859fb4fe6a3e1f4e64aeb99e64adac5e5e68811e5c8a6d5e5bf0f32e5aea7cde56514f8e4bbaa12e4716d0fe334c597e2f6b087e2d834f5e27d7739e194e30de1933521e1077c27e08f6067e0015e6edfe0deecdeee27ecde776508de5fb41fde00f521dde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc2d1153dbf59c9cdbacb6aadb8b834bdb399693dab80af6d8e6678fd8e0665fd8d80e0bd8b486f5d8af0c8ed866a9d9d801bec7d7f553e4d76ba338d6575902d62ae13dd541c232d52d5ae1d5067746d4d64b56
  | 6, 9 => 0xfffbb9aafffb26d5ffd2a1d6ffbd0a64ff63f199fe6ceccffcf7cf8afc20ba72fbdf5e92fb579f69fa9f5b04fa76fa3bfa0265aef9cb2694f91bc0fbf8d00aecf80d7f7af7d55f41f78bea83f76d0a1af74446bef6a2d07af62e76c6f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2a2b254f226975ef2184e9af1a5004df101ad9ef0e60ae7f0cdc61bf002dfd9ef860791ef19e37fee4d150fee2bd2d8ee160d8aedb12278ed80b709ed559ca8ec8750edeaddbe6f
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb298a5a27394c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc38671b9e33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000003f3f3f3f0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x33330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc
  | 0, 2 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000003f3f00003f3f
  | 0, 3 => 0xf000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 0, 4 => 0xff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000003f003f003f003f0000000000000000000000000000000000000000000000000033003300330033
  | 0, 5 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000
  | 0, 6 => 0x11111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f00
  | 0, 7 => 0x2aaa2aaa2aaa2aaa0000000000000000000000000000000000000000000000002a2aaaaa2a2aaaaa0000000000000000000000000000000000000000000000002a2a2a2aaaaaaaaa0000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a0000000000000000000000000000000000000000000000002a002a002a002a00000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000015ff15ff15ff15ff0000000000000000000000000000000000000000000000001515151515151515
  | 0, 8 => 0x33ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000003030303030303030
  | 0, 9 => 0x3f3f3f3fffffffff0000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000000000003f3f0000ffff00000000000000000000000000000000000000000000000000003f3f00003f3f00000000000000000000000000000000000000000000000000003f00ff003f00ff000000000000000000000000000000000000000000000000003f003f00ff00ff000000000000000000000000000000000000000000000000003f003f003f003f00
  | 0, 10 => 0x5050505050505050000000000000000000000000000000000000000000000000444444444444444400000000000000000000000000000000000000000000000040404040404040400000000000000000000000000000000000000000000000003fff3fff3fff3fff0000000000000000000000000000000000000000000000003fff3fff000000000000000000000000000000000000000000000000000000003fff00003fff00000000000000000000000000000000000000000000000000003f3fffff3f3fffff0000000000000000000000000000000000000000000000003f3fffff00000000
  | 0, 11 => 0x5f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500550055005500
  | 0, 12 => 0x8888000088880000000000000000000000000000000000000000000000000000880088008800880000000000000000000000000000000000000000000000000080808080808080800000000000000000000000000000000000000000000000008080808000000000000000000000000000000000000000000000000000000000808000008080000000000000000000000000000000000000000000000000000080008000800080000000000000000000000000000000000000000000000000007f7f7f7f7f7f7f7f0000000000000000000000000000000000000000000000007777777777777777
  | 0, 13 => 0xaa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a00000000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888800000000
  | 0, 14 => 0xaa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00ff00ff00000000000000000000000000000000000000000000000000aa00aa00ea00ea00000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00ff00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000aa00aa0000000000
  | 0, 15 => 0xaa80aa80aa80aa80000000000000000000000000000000000000000000000000aa80aa80aa00aa00000000000000000000000000000000000000000000000000aa80aa00aa80aa00000000000000000000000000000000000000000000000000aa2aaa2aaa2aaa2a000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00ff00aa00ff00000000000000000000000000000000000000000000000000aa00ea00aa00ea00
  | 1, 0 => 0xaaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa00aa88aa00
  | 1, 1 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2a2aaaaa2a2a000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 2 => 0xaaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa2a2a2a2a000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa80aaaaaa80
  | 1, 3 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa8080000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa80aa80000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000
  | 1, 4 => 0xaaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaeaeaeaea000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 5 => 0xaafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaeaaaeaaaeaaaea000000000000000000000000000000000000000000000000aabfaabfaabfaabf000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaeaeaaaaaeaea
  | 1, 6 => 0xc000c00000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000bfbfbfbfbfbfbfbf000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa
  | 1, 7 => 0xc0c0c0c080808080000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c0c000c0c0c000000000000000000000000000000000000000000000000000c0c08080c0c08080000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000c080c080c080c080000000000000000000000000000000000000000000000000c000c000c000c000
  | 1, 8 => 0xc0c0ccccc0c0cccc000000000000000000000000000000000000000000000000c0c0c0c0ffffffff000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0000000000000000000000000000000000000000000000000c0c0c0c0cccccccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000c0c0c0c0c000c000
  | 1, 9 => 0xc800c800c800c800000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000c0ffc0ffc0ffc0ff000000000000000000000000000000000000000000000000c0f0c0f0c0f0c0f0000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0ffffc0c0ffff000000000000000000000000000000000000000000000000c0c0f0f0c0c0f0f0
  | 1, 10 => 0xcc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c8c8c0c0c8c8c0c0000000000000000000000000000000000000000000000000c8c8c0c0c0c0c0c0000000000000000000000000000000000000000000000000c8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000c8c0c8c0c0c0c0c0000000000000000000000000000000000000000000000000c8c0c0c0c8c0c0c0
  | 1, 11 => 0xccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0ccc0c0c0c0c0000000000000000000000000000000000000000000000000ccc0c0c0ccc0c0c0000000000000000000000000000000000000000000000000ccc0c0c0c0c0c0c0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000
  | 1, 12 => 0xccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000
  | 1, 13 => 0xccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00000000
  | 1, 14 => 0xccffccffccffccff000000000000000000000000000000000000000000000000cccfcccfcccfcccf000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00
  | 1, 15 => 0xd5d5d5d5d5d5d5d5000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcfcfcccccccc000000000000000000000000000000000000000000000000cfcfcccccfcfcccc000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd
  | 2, 0 => 0xe0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000e0e0c0c0c0c0c0c0000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000e0c0e0c0c0c0c0c0000000000000000000000000000000000000000000000000e0c0c0c0e0c0c0c0000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd
  | 2, 1 => 0xeaaaaaaaeaaaaaaa000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ea00ea00ea00c000000000000000000000000000000000000000000000000000ea00ea00aa00aa00000000000000000000000000000000000000000000000000ea00ea0000000000000000000000000000000000000000000000000000000000ea00aa00ea00aa00000000000000000000000000000000000000000000000000ea000000ea000000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 2, 2 => 0xeac0eac0ea00ea00000000000000000000000000000000000000000000000000eac0eac0c0c0c0c0000000000000000000000000000000000000000000000000eac0eac0aa00aa00000000000000000000000000000000000000000000000000eac0ea00eac0ea00000000000000000000000000000000000000000000000000eac0c0c0eac0c0c0000000000000000000000000000000000000000000000000eac0aa00eac0aa00000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000eaaaeaaaaaaaaaaa
  | 2, 3 => 0xeaeac0c0c0c0c0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaeaaaaaaaaaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eae0eae0eae0eae0000000000000000000000000000000000000000000000000eac8eac8eac8eac8000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000eac0eac0eac0c0c0
  | 2, 4 => 0xeaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaeaeac0eaeaeac0000000000000000000000000000000000000000000000000eaeaeaaaeaeaeaaa000000000000000000000000000000000000000000000000eaeaea00eaeaea00000000000000000000000000000000000000000000000000eaeaea00ea00ea00000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0
  | 2, 5 => 0xeaffeaffeaffeaff000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaeaeac0c0000000000000000000000000000000000000000000000000eaeaeaeaeaeaaaaa000000000000000000000000000000000000000000000000eaeaeaeaeaea0000000000000000000000000000000000000000000000000000eaeaeaeaeac0eac0000000000000000000000000000000000000000000000000eaeaeaeaeaaaeaaa000000000000000000000000000000000000000000000000eaeaeaeaea00ea00
  | 2, 6 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ea00ea00ea00000000000000000000000000000000000000000000000000ecececececececec
  | 2, 7 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeaeaeaeaeaea000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa
  | 2, 8 => 0xf0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000f0c0c0c0f0c0c0c0000000000000000000000000000000000000000000000000f0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 2, 9 => 0xf0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 2, 10 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 2, 11 => 0xf0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 2, 12 => 0xf3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f3f3f3f3f0f0f0f0000000000000000000000000000000000000000000000000f3f3f0f0f3f3f0f0000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f3
  | 2, 13 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00ea00ea00ea00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 2, 14 => 0xfafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaeaeaeaeaeaea000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 2, 15 => 0xfcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0
  | 3, 0 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0
  | 3, 1 => 0xff00ea00ff00ea00000000000000000000000000000000000000000000000000ff00ea00ea00ea00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00c000ff00c000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00aa00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000
  | 3, 2 => 0xff00ff00ea00ea00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00
  | 3, 3 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00c000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 3, 4 => 0xff3fff3fff3fff3f000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff15ff15ff15ff15000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff
  | 3, 5 => 0xffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ff80ff80ff00ff00000000000000000000000000000000000000000000000000ff80ff00ff80ff00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff55ff55ff00ff00000000000000000000000000000000000000000000000000ff55ff00ff55ff00
  | 3, 6 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 3, 7 => 0xffc0ffc0c0c0c0c0000000000000000000000000000000000000000000000000ffc0ffc000000000000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffc0ff00ff00ff00000000000000000000000000000000000000000000000000ffc0c0c0ffc0c0c0000000000000000000000000000000000000000000000000ffc0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffc00000ffc00000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 3, 8 => 0xffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ff00000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00
  | 3, 9 => 0xfff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000
  | 3, 10 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0
  | 3, 11 => 0xffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000eaea0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000c0c00000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 3, 12 => 0xffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffc00000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fafa0000
  | 3, 13 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000ffff8080ffff0000000000000000000000000000000000000000000000000000ffff8000ffff8000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3f3fffff3f3f000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 3, 14 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaeaeaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 3, 15 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffffc000000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffc0c000000000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffc000ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 4, 0 => 0xffffea00ffffea00000000000000000000000000000000000000000000000000ffffea00ffff0000000000000000000000000000000000000000000000000000ffffea00ea00ea00000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 4, 1 => 0xfffff000fffff000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffeaeaffffeaea000000000000000000000000000000000000000000000000ffffeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffeaeaeaea0000000000000000000000000000000000000000000000000000ffffeaeaaaaaaaaa000000000000000000000000000000000000000000000000ffffeaea00000000
  | 4, 2 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000
  | 4, 3 => 0xffffffc0ffffffc0000000000000000000000000000000000000000000000000ffffffc0ff00ff00000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ffc0ff00000000000000000000000000000000000000000000000000ffffff00ff00ff00
  | 4, 4 => 0xffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcc00000000
  | 4, 5 => 0xffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffff80800000000000000000000000000000000000000000000000000000ffffffff80008000000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff3f3f3f3f000000000000000000000000000000000000000000000000ffffffff33333333
  | 4, 6 => 0xffffffffc0c0c000000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffc0000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000
  | 4, 7 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeaeaeaea000000000000000000000000000000000000000000000000ffffffffea00ea00000000000000000000000000000000000000000000000000ffffffffea000000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 4, 8 => 0xffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000
  | 4, 9 => 0xfffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffc0c0000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffc0ffc0
  | 4, 10 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8f20730ce4b814c338f60630cdfc67d2b3891fe464e387f50e38d5fa464e38795173829fc67ce3d7951638ddff1c8e387f87238d5e5464e367fd0e38dde5464e2481d133
  | 2, 0, 1 => 0x92dfc638e4b7f10e3891ff450e247e9193
  | 3, 0, 0 => 0x8e1e5438be4891e54590e4891fa56d1948d5e5464a248d5e5709114891e5450c3492df167cc348e1fd67ca2492dfc7d59f48e1fd700a248e1e53007248d5e567d194891e55a94d4891fa46472492e187f0a24891e5655194
  | 3, 0, 1 => 0x8d9ff6f4a2489206438c34891ec67d1948d9ff67c72492e0b7f19f4891fa464f148ade567d194891fe30c724891e5464c048d5fa30c7248e1fd67d2648d5e530c7f48d9ff67d1e4891ff6f51e4891ff2f4724891fa464c34
  | 3, 0, 2 => 0x891fa67d194891e5484c3492dfc67ca248e1e567d1548d9e5438c348e1e57012e48c5e567d164891fa30c7247659f4acc34821e5438c348d5e5464b84891fd438c348921b6ed2e4891e545cc347759f494c3492dfc67d2e4
  | 3, 0, 3 => 0x8d9ff67d2e4891ff6f52e48c5f267cc34891e5464b8489205794c348c1f367cc348219f470c34891fa464a24891fa709114891e5434c348921b7fd1948d624795194891e530c73400235795193891fa7951948f1e5438c34
  | 3, 0, 4 => 0x92e187d4c348dde530c7248d9ff67ca24891dd438c348d5e54647248e1fd67c72492dd9438c34891ff67d1248d5e57092e48d5e5438c348ddff67ca248e1e57012648e1fe67ca2491a38795194891fa30c7f4891e56ed0e4
  | 3, 0, 5 => 0x8d5e5464f14891e5638c34891e544d0e4891e530c754891e5438c34891e5631194891e5464bd48d5e5464c3492dfc67c9d4891e5308724891fc7958e4891f367d1348d5e556d194891fc7950e4891e567d184891fa464b84
  | 3, 0, 6 => 0x891fa7092e4891fa438c348d5e530c724891e56fd0e4891ff438bb48e1fd67d2e48d5fa708a2489207424c3492dfc67c724891e530c784919e56fd2e4891e54c4e348f5e542cc34002247e9193
  | 4, 0, 0 => 0x891fa30ca21c96247e9c22e0a258921b794c32656247959f30cad58920b7959f30d62486d8930c8f58921b7fcc31c962486d894b8c358d9ff67cbb2896247fde567d1958d624794c31c96247959f5cd4d58e1fb7959f2896247fdbd2eca258fa247950e30d6247959f4bcc35
  | 4, 0, 1 => 0x8d5e5708c3289624795d530c725891e56e99f2896367fd9f3c4a25891e56ccc3289624794c32e0725891e567cc30f9624795c04b8c35891e567d0c30d62486de530c7f58d5e567cc32896247f1e567d2e5891f57959f53564b7f1e567ca2592dfc7659f28963b891e5438c35
  | 4, 0, 2 => 0x891e567d161c96468e1e530c725891e567d2d30d624795a830ca25891e567cc32196247959f30c8f58cdf47959f30d6247959f4b8c3592dd967cc328963d891e5438c3592e187d55b3c56247955b438c35891e530c72069646891e5438c35891e567d1530d624795c22f4a25
  | 4, 0, 3 => 0x8e1fd67cbe289624795c730c725891e54c92e30d6247958f30ca25891e5438c316d6247959f464b858e1e567cbe1c96387959f300a25891e5438c32ed6247959f30c985891e567d2e2e56247759f30ca25891e5674c32896247959f414a25002387f59f2892247954b438c35
  | 4, 0, 4 => 0x891e530ca21d96247959f5c4c3589200794c31c9624794d930c725891e5660c32896247955b4c8d65891e5438f130d6337959f494c358921b624c32896247950e30c6d5891e567cc31c56247955b438f15891ff76d9f2896247959f34ca258e2247f59f289624795d6438c35
  | 4, 0, 5 => 0x891e567d0328962b7959f30ca25891e5664c31c9624795192e0a25891e5444c31c96247950e30c335891e5700c3289624795c2444b85891e5658c31c9624795d230c725891e55e53230d6247959f30ca45891fc7959f2896247956f438c358d1e567cc32896247b59f30ca25
  | 4, 0, 6 => 0x92dd967d4d289646891e5464c35891e567d13289624795c030c7e5891e567cc32416247956c30c725891e567cc32896247957a30c725891e567cc32b16247fd9f304a25891e530ca206d6247fd9f2f4a25891e567cd01c96467959330c725891e5728c31c96247d9e567cc35
  | 4, 0, 7 => 0x891f967cc3289624795c0498c35891e567cc320d6247f99f30ca25891ec67cc32896247953230ca25891e567cc32356247959f30c9f500224438c30752247e8c32e0725891e54390130d624794c32e07f5891f87699f30d6357e99f30ca25892097959f30d62479589438c35
  | 4, 0, 8 => 0x891e530cbd1c96247959a30ca25891e567d2330d640891e530c725891fa67d2e30d6467959530ca258d5e556cc31c9624795bf67d2e5891e5438e130d6247fd9f4b8bb5891e567cc32a16247c99f30c725891e567cc31f9624795c630ca25891e567cc31ed6247959f46cc35
  | 4, 0, 9 => 0x891e54390830d6357955b3c4725891e5438c324d6247959f30cb257959f30ca214d6367959f478c35002247950e1392247952e438c35891e567d2e2fd6247959f464625891e5630c31c9624795bd478c35891fd67cc31c96367fde567ca25891e567d3c38d6247959f498c35
  | 4, 0, 10 => 0x891e5520d92096247956b30c725891e550d0e30d6247959f30c7d5891e5364c31fd624861e530c725002247e8c31c92367959f30c725891e5708b81c9635794f130c725889e567cc32896247955b438d65891e567d1a30d624795bd30c725891e567d021c96247959f36ca25
  | 4, 0, 11 => 0x891e567cc31d16387f59f56ca25891e550cde215624795b8438c35891e567cc31f16247959f30c815919e56fcc32896467959330c995891e567d4d2896247959f30c925891e567d0e30d624794c31c8585891e55e50e30d6247950e358c35891e567d2b30d6247959f30c9e5
  | 4, 0, 12 => 0x24b7f19f2892247959f30c135891e56a4c32896387f59f30ca2592dd967cc32756247959f30ca15891ff67cbb28962479585438c35891e5438cf30d6247959f344725891e5439083c5624795c2438c358d5e567d1130d624794c31c80a5891e567ce31c9624795d9438c35
  | 4, 0, 13 => 0x8e2247950e30d6247959f30c825891e5438c3289646891e530c725891fa708c328964b891fc67ca25891e56b0c32896387959f4b8be592e118099f2896247959f288155891e54390b30d624795a54b8c35891e567cc32816247e99f30ca25891e530ca2129636795bd30ca25
  | 4, 0, 14 => 0x891e530cb91c96247950e30c655891e5708c0289624831e5438c35891e550cde1c96247959f4b8655892187d5e530d6387f59f3c4a2590a247950e30d6247955030c72589218794e328962486de5438c3591a17794c328964b7c59f56cf15891e567cc3245624811e5438c35
  | 4, 0, 15 => 0x8ce247950e30d6247959f464c35891e55010e30d6247956b30c6d5919e564d2e30d6307959f30c725891e550d1930d6247d5e567ce3500224795192e124b76d9f30ca258920f794c31c9624879e530ca25891e56f0c32896247959f4b8ff5891e567cc30ed6247959f30c7a5
  | 4, 1, 0 => 0x8c5e567cc31c1624795c130ca25891e564d0e30d6247959f458a25891ff7950e30d624795a530ca25851e567cc3289624795b730c725892077950e30d6247959f30c9d5891e5708b81fd6247959530c725891e56b8c31c96247959f30c945891e5410d91c9638795c02f8a25
  | 4, 1, 1 => 0x835e567cc328964b7659f30c72592e387fd9f2896247959f30ca55891e5744c328962479543464f15891e567cc329d6247954430c725891e56acc32896247e1e5438c358e1e567cbe2896247959f444c35891e5438e830d6357959f30c7258919f30ca21496317959f30c935
  | 4, 1, 2 => 0x891e5634c31c9646891e530c7f58d5e5708b82896087959f4b8c35891e567d2830d6247959f30c3d58921b7951930d639891e530c725919e56f8c32896247959f30c775891fd67d2e30d6247959f30ca35891e5438c313963e7959f494c35891e54390930d6247959f474c35
  | 4, 1, 3 => 0x891e54d90e30d6247950e30cb85891e5520d91c96247959f30c85592e247950e30d6247953330c725891e567ccd2896387959f498be5891e54950e30d624795a730c725891e550cc32156247e95b30c725891e567cc32116248319f470c358d5e530ca21c9624794c3288795
  | 4, 1, 4 => 0x891e567d3830d6247956b4b8c35891e54c8c31a56247950e30c395892187952e30d62486d8930c7258d9e567d2e30d624795c24b8b8592e18764c32894008d9ff67ca24891e567cc32c1624795bd4b8c35891e567cd02896247959f428c35891e567cc32b96467959330ca25
  | 4, 1, 5 => 0x92dd967ce32894007950e30c0c4891e5700c31c96247e95b3c4725891e530cc01c96247f1e567c725891e54b90e1956247959f478c3592dfc67d5b289636891ff67ca25891e572d0e30d6247959f30cab58921b784c32896247959030ca25891e565d2e30d6387959f304a25
  | 4, 1, 6 => 0x891e550cc31c95e567cc3288505891fa3c4c31c962467cc32884c5891f267cc328962486db930ca2592df57659f30d64b7f19f30ca25891fd700c32896247959f40c725891e5690c3289624865e530ca258ade567cc31c9624795b430c7258e1fd7959f289624795192e0725
  | 4, 1, 7 => 0x891e54650e30d6247f59f30ca25891e567d131c96247955a3c4725891e550cd21c96247959f30c725891e267cc328962484de5438c35891e5698c31c96247950e30c0c5891e567d2430d62c7959f30ca25891e56bcc31c96377959f30ca25891f867d1c30d624795a230ca25
  | 4, 1, 8 => 0x892187f1e5289624795a330c725002247950e30d2247e99f444c35821e567cc32896247959f440c3591a24794c323d6247955630c7258921b6ecc32896247dd9f30c885891e067cc32896247959f448c35891e5368c31c9624795b830c725891e5678c32896247959f4b8bc5
  | 4, 1, 9 => 0x891e55acd61b5624795bd30ca25891e567cc22896247959f408a25891e556d192e162479511438c35891e5438c32f96247959f628c35891e567cc327164b7f19f3c4a25891ec67cc31c96247953230c725891e567cc32c56247956b420f15891e54710e30d6247950e364c35
  | 4, 1, 10 => 0x8cde567cc324d6247956b30ca25891f867cc32216247f1f57959f58e1e5700c32896247cd9f30c885891e5464c32e1624794c3288495891e55490e30d624861e530ca25891e5648c32896367959f30ca25891e5708b82896247959f43cc35891e556cf11cd624795ad30c725
  | 4, 1, 11 => 0x891e5364c32096247950e30c295891e567ce32896307cd9f56cf1500224794c30e5247891e530c72589218794c3235624795cc438c35891e56ed9f4b96247959130c7258921b794c31c96247f59f498c358921b630c32896247959f514a25875e567cc32896247959730ca25
  | 4, 1, 12 => 0x8d5e567d2e30d6247959f47ca25891ff67d1e2ed6247cd9f30c6f5891e5464f12e16317c99f56cf15891e567cc32016247950e30c695891e567cc30fd6247950e30c885891e56c59f30d6247d5e567cc35891e5438c30756247959f344a25891f17959f30d635794c32e0725
  | 4, 1, 13 => 0x891ff67cbb1c96247959f464655891e54c9081a56247954330c7f592dd967d2e30d6247959f30c995891e556cf01c96247959f488c35891e5438c30e16247955b464d95891e55ad4030d624794e630c725891e467cc32896247959f53472592dfb67cc3289638891e567d195
  | 4, 1, 14 => 0x891e5670c32896247959f30c3c5891e367cc32896247959f30c9a5891e56f4c31f56247e99f30c725891e567cc32a96247959f30c9b5891e5618c32896247959f30c7f5891e567cc3239624794ec30c725891e5464d930d650891e530c725881e567cc32896247959f4a4c35
  | 4, 1, 15 => 0x8d9ff67cc3289624861e5534a25891e5438c31c96247fdbd30ca25891e567cc32254008d5e530c724891e567d2c30d624871e530c725891e563d2e30d6247e9e530c7258920b7f1e567d6247799f30ca258c9e567cc324d6247950e30c4458d9ff67d5b2896247759f4b8c35
  | 4, 2, 0 => 0x2247959f30caf5891e567d2a30d6307959f30ca25
  | 5, 0, 0 => 0x891e567cc3288216891e57599f30c856891e55013230ca2690a107959f3c4a26891e567cec30ca26942247959f30ca26891e556d433c4856891e567d5b3c4846891e572d9f4b8c36891e567d9330ca268ee247959f30c726891e567d0030ca26891ff7959f30ca26891e556cf1288796891e56355b3c4726891e567d5b478c36
  | 5, 0, 1 => 0x891e567d5b3c4ae6891e567d463c4a26919e564d5b3c4a26891e567d493c4a26891e567cc3288086891ff7959f2eca26891e567d7030ca26891f87959f30ca26891f47959f30ca26891e567d5b3c485689e247959f30ca26891f37959f30ca26001e567d2e30c0c5891e567ce830ca26891e556d333c4726891e567cc3288256
  | 5, 0, 2 => 0x891e567d0e30ca2691a247959f30c726891f07959f30ca268921b6255b3c4726891e567d1e30cbb6002357959f30ca25891e567cf130c8568921c7959f30ca26891fa7959f30ca26891e567d2730ca2692e187655b3c4a26891e567d4830ca26891e567d5b3c4b06891e556d36364726891e556d4330c726891e567cfe3c4a26
  | 5, 0, 3 => 0x891e56415b3c4a26891e572d48364a26891fd67d5b30ca26891e573d9f3c4a268920e7959f30ca26891e567d553c4a26891e567d5b4e0f16892137959f4b8c36891e567d2030ca26891e567d543a0a26891e567d2e30c0c6919e564cf130ca2600224794c32e0725891e567cc32882e6891e556d323c4696891e567d5b30c726
  | 5, 0, 4 => 0x891e567d4b30c7260024b7659f30ca258921b7fd9f30ca26002247955b438c358a2247959f30ca268d6247959f30ca26891e572d5b364726891e567cc3288476891e567d5b478f16891e567d5b3e4a26891e5759433c4856891e567d5b348726891e56e15b30c726891e567cc32884e6891e567d5b3c4ab68921b7855b3c4a26
  | 5, 0, 5 => 0x8ea247959f30ca2689a247959f30ca26891f267d5b3c4a26891e567cc31c85b6891e567cc32ec726891e567cc3288686891e567d2e470c36891e567d2e364c36891e567d1e3c4c3692df57659f56cf16002247959f30c8f5891e567d5b3eca26892027959f534a26891e56915b3c4a26002247959f4b8c35891e56d15b3c4726
  | 5, 0, 6 => 0x891e567cd730ca26891e567d5b3c4726891e567d3630ca26891e567cc32e0a26891e56f55b30ca26891e56995b3c472692e247959f30ca2692e247659f30ca26891e567d2e30cbe6891e57599f30c726891e56bd5b3c4726891e567d483c4a26891e56895b3c4a26891e556d433c4726891e567d5b390726891e567d2530ca26
  | 5, 0, 7 => 0x891e55ad5b30ca26891e567cc31c86d6891f867d5b30c886891e57559f30ca26891e567d7b30ca26891fd67d5b3c4a268ca247959f30ca26891e550cf130c726892187955b30ca26891e567cc32882d68fe247959f30ca26891e567d653c4a2691a24794c32887268d9e567d5b30ca26891e57095b2e0a268ce247e1e567cc36
  | 5, 0, 8 => 0x891e567cf130c726891e567d593c4a26891e567d7830ca26891e567cc3288666891f767d5b3c4886891e067d5b3c4a26891e567cc3288876891e567d5b4d0a26891e567d524b8c36891e556cf13687268cde567d5b30c936891e567d4f3c4a26891e567cc3288456891e56e15b3c4726891e567cc3288826891e56795b3c4a26
  | 5, 0, 9 => 0x891e56f4c32eca26891e556d323c4726891e567d5b3c4b16891e56e0f130c726891e572d9f30ca26891e567cc32886b6891fd67cf130ca26891e567cf330ca26891e568d5b3c4726002247955b438f158921b7955b30c726891e567d6e3c4a2691a247955b3c48f6891e5708c32e0a26891e567cc32881a6891e556d563c4726
  | 5, 0, 10 => 0x891e567d543c472691a387959f30ca26001e567cc32880c5891e567cc31c8336002247950e3c4c35891e57319f4b8c36891e567d5b38ca268d9e567cc32eca26891e567d3b30ca26891e567d8a56cf16891e567cc32884d6891e5759433c4726891e567d6f30c7260022486d8930ca25891e567d2e288656891e567d5b3c49c6
  | 5, 0, 11 => 0x2247f1e567ca25891e567d2e30c886891ea7959f30ca26891e567d2e30c1d6891e567cc3288246891e56f55b3c4a26891e567cc3288436891e567cc3288606891e567d2e30c296891f57959f56cc36892167959f30ca26891e567cc3288356891e567d5b4b869600224794d930c725891e87959f30ca26891e574d9f30ca26
  | 5, 0, 12 => 0x891e567d6d3c4a268cde567d5b3c4936891e55ad5b3c4a26891f867d5b3c4886892137959f30ca26891e567cc32882a6891e567cc32880c6891f367d5b3c4886891e567d2e30c69600224795c030ca250022430ca20a41d5891e567cc3288056892187955b3c4a26891e571d9f30ca26891e56495b3c4a268d9e567d5b3c4a26
  | 5, 0, 13 => 0x891f867cf130c886891e567d4a30ca26891e5700c32f8a26891e567d1930ca26891e56455b3c4726891e55bd433c47268921b7955b3c472689218794f130ca2689211809e567ca268d9e567cf130ca26891e567cc324c886891e5708f12e0a26891e55e56b3c46d6891e567d4230ca26891e567cc3288236891e56f4f130ca26
  | 5, 0, 14 => 0x891e556cf13648260022467ca21381d591a247959f30c996891e567cc32884168921b794f130c7268ede567d5b3a0a26002247959f30ca25891e567cc32f0a268921377d9f3c4a2691e247955b3c4726892187955b3c48d6891e567d5b4e8a26002247959f30c5e5891e567d8930c7268cde567cf130c936891e55acf130ca26
  | 5, 0, 15 => 0x891e57619f30ca26891e56c59f56cf16891f57959f56cf16891e57095b364a26891e57859f30ca260022467cc31c81d5891e567d2e30c386891e67959f30ca26891e567cc32889d6891e567cc32882b6892007959f30ca26891e567d1c30ca26891e567cd930ca26891f17959f56cf16891e567d5b30c996891e567cc3288556
  | 5, 1, 0 => 0x891e5708d930ca26891e567d9930ca268c6247959f30c726891e567d1130ca26891e567d9630ca2600224794c31c8295891e57499f30ca26891e567d5b3c4806891e567cc32f8a26891e567d5b30c7f6891e567ce130c726891e567cf138ca268ede567ce830ca2600224794a2138295891e567cc3288166891e567cc3288066
  | 5, 1, 1 => 0x891e567d5b4d4a268ede567d543a0a2692e247fd9f30ca26919e567d9330ca26891e567ccc30ca26891e57299f30ca26891e567d5230ca26892217959f30ca26891e56e59f30ca26892157959f30ca26002247953230ca25891e567d5b378a26891e567d5b30c3c6891e567cc31c86a6891f367d5b3c46f6891f57959f3c4c36
  | 5, 1, 2 => 0x8920467d5b384726002247959f1c84e5891e567d2e30c726002247959f3fcc35891e567d7a30ca26891e576d9f30ca26909e567d523a8a26891e567cc3288206892107959f30ca26891e570d9f30ca26891e55ad5b500f16891e556cf1398726891e467d5b3c4a26891e567cde30ca26891e567d2e30c446891e567cf1314a26
  | 5, 1, 3 => 0x891e567cc3288626891e567cf1320a268fa247959f4b8c36891e567d5b3c48e6891e556cf13b0726942247955b3c4726881e567d5b3c4a26891e56ed9f30ca26891e575943378a26891e57319f30ca26002247959f498c35891e567d4e3c4726891e567ce930ca26891e567d5b3c4996891e567d6c30ca26891e567d5b3f4a26
  | 5, 1, 4 => 0x891e575d9f30ca26891e567d5b3c8a26891e567d5b3c4aa6891e567cc3288116891e567cc32881d6891fa67cc32e0a26891e567d5b3c49b6891e567d5b3e8a26002247952e438c35891e567cf130c996891e56195b3c4a26891e567d5b3c47f6891e567cc324c726891e567cfd30ca26891e567cc3288296891e567cc31c8706
  | 5, 1, 5 => 0x891e567cc3288856891e567d5b4d8666891de67d5b3c4a26891e56c19f30ca268c9e567d5b3c4936891e567d623c4a26891e567cf130c7f6891e567d5b358726891e567d513c4a26002247959f30cb258b6247959f30ca26891e567cc3288696891e567d5b3c43c6891e567d2630cbe6891e367d5b3c4a26891e567cc3288886
  | 5, 1, 6 => 0x891e567d7530ca260022467cc316c1d5891e567cc3304a26891e567cc32f4a26891e567d5b3c4af68c1e567d5b3c4a26902247959f30ca26891e567d7930c726891e567cf130c3c6891e556cc32e0726891e567d4330c726891e567d483c48268921c7955b3c47268a6247959f30ca268d5e567d5b30ca268ee247959f4b8c36
  | 5, 1, 7 => 0x891e567d7f30ca26891e567d5b30c8f6891e57099f30c72600224794c316c295891e567d5b4b8c368921b6255b3c48f6891e57659f30c72691a247959f4b8c368e2247fde567ca26891e567d3f30ca26891e56a99f30ca2692dd967d5b30ca26891e567cc3288386891e567d8c30ca26891e56e19f30c726891e567d4130ca26
  | 5, 1, 8 => 0x891e567d5b370a26892017959f30ca26891e567cc32880d6891e567d6f3c46d6891e567cc3288026891e567cc32888b6002247959f534a25891e572d9f30c826891fd7959f30ca26891e567d8530c726891e567cc32886f6916247959f30ca268921b7955b3c4996891e567d083c4726002247959f438c35891e567d1e30ca26
  | 5, 1, 9 => 0x891e567cc32c8296891e567d5b3aca26891e567d5b3bca26891e55ad5b358a26891e556cf12e0726891e567d643c4a26892037959f30ca26891e567d4b4b8c36891e567cc32881c6891e567cc32d8a26891e567cc32d0a26936247959f30ca268d5e567d5b3c4a26891e567cc3288266891e567d5b3a8726891e567d5b500696
  | 5, 1, 10 => 0x891e57555b3c47268d5e567cf130ca26891e567d573c4a26002247959f16c4e5891e567cc31c85e6891e567d2e30c5b6926247959f30ca26891e567d2e30cbb6891e567cc3288446891e56f59f30ca26891e567d4030c696891e56cd5b3c4a26892117959f3c4726891e567d673c4726891e550cc3288726002247fd9f2eca25
  | 5, 1, 11 => 0x892027959f56c726892047959f30c7268e2247959f30c72692dd967d5b3c4a26891e567d6b30ca26891e567d9430ca26891e57599f4b8c36891e556cf11c81a6891e556d404c8696891e55e56b30ca26891e53c4c32e07268ba247959f30ca26891e567cc3288726892187959f30ca26002247e99f30ca25891e57099f2e0a26
  | 5, 1, 12 => 0x891e556d0e3c4c36891e567cc328895600246891e530c725891e567cc3288466891e56a15b3c4a268921b6255b30ca2689218795d930ca268921b7959f30c7268fa247959f30ca2692e247959f30c9d6891e567d5b3c4866891e567d5b3c48f68cdf47959f56cf16891e567d5b4b8f16891e56e0c3288726891e567cc3288586
  | 5, 1, 13 => 0x891e567d7730ca26891e567cc32880a6891e56755b3c4a26891e567cf130c8f6002247959f30c825891e567d2e3c4c36891e567d3d30ca26892117959f38ca26891e556cd930c726891eb7959f30ca26891e567cc328861692dd967cf130ca26891e567d2e30c6d6891f87959f30c88690a247959f30c726002247950e30ca25
  | 5, 1, 14 => 0x891fc7959f30ca26891e567d2e30c336002247959f4b8655891e57659f38ca26891e567cc328830689218845e53c4a26891e567cc32880f6891e567cc3298a26891e571d5b3c472690e247959f30ca26891e57015b30ca268ee247959f30ca26891fc7959f56ca26891e567d1130cb86891e567cc31c8656891e567d5b3c4986
  | 5, 1, 15 => 0x8921b6255b3c4a26891e567cc32885d689218809e556ca26891e567cc3288036891e57719f30ca268cde567cc3288936891f867cc3288886891e567cc32880b6891e567d5b3c4716891e556d36364a268921367d4b3c4726891e567d5b3d0a26891e567cc3288276891f5795d967cc36002247959f1383c5891e567cc3288966
  | 5, 2, 0 => 0x891e567d473c4a26892007955b3c4726891e556cf1364726891e56615b3c4a26891e567d2e3c46d6891e567d7930c6d68921b794c32887268ce247959f30c726891e567d6f3c46a6891e567d5b30ca26891e567cc32885c6891e567d3730ca2691a247959f30ca26891e567d043c4726891e567d4030c726891e567d9b30ca26
  | 5, 2, 1 => 0x891e567d8130ca26891e567d5b3c4a4691a24795c230ca26892137959f3a8a26891e572d5b364a26909e567d523c4726892117d5e567cf16891e567cc32882c6891e556cf1288766891e567d5b348a268921b624f130ca26891e567d5b4d8696891e567cc3288226891e567cc32e8a26891e567d7156cf16891e567d7e56ca26
  | 5, 2, 2 => 0x891e567d43378a26891e567d8230ca26891e56655b3c4726891e77959f30ca26891f57959f30ca26891e567d4b30ca26891e567d9330c726891e53c4d930c726891ff7959f30c726891e57015b3c4a26891e567d894b8c36891e56595b3c4726891e567d5030ca26002247959f464c35891e57495b3c4726891e55e55b4c8f16
  | 5, 2, 3 => 0x2247959f30c9d5891e567cc32e4a26891f87959f30c726891fc7959f3c4a26892027d5e567d5b6891f37959f30c726891e57594330ca260022467d2e30c1d5891e567cc32885b6891e572cd930ca26891e567cc32eca26891e567ce830c726891e567cc32884b6891e567d5b338a26891e556d3230ca26892047719f56ca26
  | 5, 2, 4 => 0x891e57099f30c7f68920f7959f30ca26922247959f30ca26891e567d063c4a26891e567d08288696891e556cf12881b6002247952e30c295891e567d2e384c36891e57599f30ca26891e567d603c4a26919e564d5b3c4726891e567d5430ca26891e567d5b3f0a26891e57295b3c4726891e567d5b390a26891e5700f130ca26
  | 5, 2, 5 => 0x891e567d5b498c36891e567d5d30ca26891e567d5f30ca26891e567cc32888c6891e567cc32888a6891e567cc32885f6891e55b15b3c4726891e57119f56ca26002387959f2f8a25002247959f444c35891e567ce430ca26891e567d793c46d6891e567d5b3c4a26891e55e95b3c4726891e567d6130ca26891e567cc32cca26
  | 5, 2, 6 => 0x891e567cf730ca26891e567d5b31ca26891e567cc328814691a2486de530ca26891e556d2e438c36891e567cc3288996891f87699f56cf16891e567cf130ca26891e567cc930ca26891e567cc31c84e6891e567cc3288406891e567cc3288426891e567cc32886d692a247959f30ca26891e567d4b390a268ee017959f56ca26
  | 5, 2, 7 => 0x891e567d6f30ca26891e567cc3288976891e567d5b30cb26891e567d5b3c4836891e567d5b354a26891e567d9530ca26891e567d523a8a26891e567cc32882f6891e556d323c4a26891e567d5b3c48d693a247959f30ca26891e567d5b3c49f6891e56b99f30ca26002247959f4b84e58e2247959f2f8a26891e567d7630ca26
  | 5, 2, 8 => 0x891e567d2e30c9360019f30ca20740c5891e54c8f130ca26891e567cc32883c6891e567cc32880e6891e567cc3288636891e567d543c4a26891e56dd9f30ca26891f267d5b3c4726891e567cc3288336891e57195b3c4a26891e57399f30ca26891e567d633c4a26891e567d5b3c47b6891e5759433c4a26891e567cc32887f6
  | 5, 2, 9 => 0x891e567d5b350a26891e567d5b4b8d66891e567d5b498f16891e567cc3288346001e530ca20a40c5891e567d4430ca268e1e567d5b3a0a26891e56695b3c4a26891e567d3630c726891e567cc32e07268921f7959f30ca26902247955b3c4726891e567d2e420c3692e247959f30c7268ee247959f538a26891e567d483c4726
  | 5, 2, 10 => 0x2467959330ca25891e567d6e3c4726891e567d5b438c36891e55bd433c4a26891e567cc32883a68e1e567ce830ca26891fb7959f30ca26891e556d2e438f16002247959f30c855891e567cc31c8666891e567d434b8c36891e567d5b4d0726891e57519f30ca268aa247959f30ca26891e567d40420696891e567d803c4a26
  | 5, 2, 11 => 0x891e56e19f4b8c36891e567cc32883168e6247959f30ca26891e567d5b3b4a26001e567ca21380c5891e54b90e3c4c36891e567d3e30ca26891e567d5b394a26891e572d9f30c726891e567d5b3c4b26891e567d8930ca26891e567cc3288326891e567d5b534a26891e567d794b8c36891e567d2e358c36891e567d263c4c36
  | 5, 2, 12 => 0x891ff67d4b30ca26891e567d5330ca26891e567ce130ca26891e567d854b8c36891e567d2e420f16891e57099f4b8c36891ff67d5b2eca2691a247959330ca26891e567cf130cb26002247959f30c385891e567d5b378856891e57659f4b8c36891e567d4e30ca260022467cc32881d5001e567cc31c80c592de57659f30ca26
  | 5, 2, 13 => 0x891ff67cc32eca26891e567d5b374a26891e567cc32886a6891e567cc32881f6892187955b3c4726891e530cb8288726891e567cc32886e6891e569d9f30ca268c6247959f30ca26891fa67d5b30ca26891ef7959f30ca26891e56c99f30ca26889e567d5b3c4a26002247959f478c3500224794c3288295891e567d8d30ca26
  | 5, 2, 14 => 0x891e567d3930ca26891e567ce030ca2692e117659f3c4a26891e556cf11c8586891e567d48364a26891e57699f30ca26891e567d6d3c4726891e55ad5b3c4726891e567cc3288546892137959f30c726891e567d5b288176891e567d5b3e0a26891e567cc31c80c6891e567d3330ca26891e567cc32a4a26891e56fd9f30ca26
  | 5, 2, 15 => 0x891e567d5b3c47468920467d5b384a26891e567d5b30c826002247959f2884e5891e567d2e30ca26891e567d8830ca268921b67d8930ca26891e567cc3288046891e567d5b3c4816002247954330c725891e556d0e30ca2691a247955b30c726919e564d5b3c4996891e567d1930c726891e567d5b3c4926891e567d5b438f16
  | 5, 3, 0 => 0x891e567cc3288096891e567cc3288366892047959f4b8c36891e567d6830ca26891e567cc32fca26891e567cd930c726891e567d4e3c4a26891e567d4d3c4a268e2247959f4b8c3692e027659f56ca26891e556cf11c80a68ede567d5b3a0726002247959f30c725891e567d0e3c4c3692e387959f30ca26891e567cc32888f6
  | 5, 3, 1 => 0x891e567d5b3c4136891e572d5b364826891e56819f30ca26891e56a55b3c4a268920467ce130ca26891e567cc328870692dd967d5b3c49d600224795b830c7258921b7958930ca26891e567d79420f16932247959f30ca268921b7959f4b8c36002247959f30c585891e567cc3288596891e567d5b3c4a16002247f59f30ca25
  | 5, 3, 2 => 0x891e57419f30ca26891e56d19f30ca26891ff67cf12eca2600000891e5438c34891e567d5b3c4a06891e57019f30ca26891e567d0830ca26891fa67d5b3c4a26891e567cc32f8726891e567cc3300a2690a247959f4b8c36891e567d5b4b8656906247959f30ca26891ff67d4b3c4a26891e567cc32889368921b7959f30c8f6
  | 5, 3, 3 => 0x891e567d4330ca26891e567cc31383c6891e577d9f30ca26891e567d5230c726892177959f30ca26892237959f30ca26891fa67cf130ca26891fc795d967ca26891e567d793586d6891e567d2e30c656891e567d5b358a268920c7959f4b8c36891e567d5b378726891e56859f30ca26891fd67cc32f8a26891e567d5830ca26
  | 5, 3, 4 => 0x891e567d5b3c4826891e567d3030ca26891e567cc3288676891e567d7930ca2600224794c32c8295891e567cd630ca26891e567cc32884f6891e56999f30ca26892117959f30ca26891e567d6730ca26891e56bd9f30ca26896247959f30ca26891e567d5b4d4726891e556d0e3c4a26891e567d7d30ca2691a247955b3c4726
  | 5, 3, 5 => 0x891e5364c3288726891e567d8330ca26891e567d5b464c36891e57094330ca2600224861e530ca25001e567cc316c0c5891e5438f130ca26891e567d5a3c4a2691a24794f130c726002367959f30ca2500224795c22e0a2591a177955b3c4a26891e567d5b3f4726891e567d5b3c4916891e567d8730ca2600224795bd30ca25
  | 5, 3, 6 => 0x891e567cc31c82968ce247959f4b8c36891e567cc31c8626891e57659f30ca26891e567d5630ca26891e567d404b8c36892187d5e556cf16002337959f30c935891e567cf130c826891e567d743c4a26002247956b30ca25891e567cc3288486002247e19f30c885891e567cda30ca26891e556d503c4726891e56e19f30ca26
  | 5, 3, 7 => 0x891e567d5b3d8a26891e567d3230ca268da247959f30ca26891e567d5b3c47a6891e567cc630ca26891e567d5b30c9d6891e567cc3220726891e567d8530ca26891e567ce230ca260022486de530c725891e567cc31c81d6891e568d9f30ca26891e567d083c4a26891e567d5b328a26891e57099f30ca26891e567cc3288566
  | 5, 3, 8 => 0x891e567cd62886d6891e567d073c4a26891e567cc3288076891e567d934b8c368920f7955b3c4726891ff7959f4b8c36002247959f38ca25891e57219f30ca268ce247959f30c936891e567cc3288646891e567cc3288516891e567d8430ca26891e567d2e3c4656891e567d5b3a8a26891e567cc31c8696891ff67d5b384a26
  | 5, 3, 9 => 0x891e567d5b500d66891e56b59f30ca26891e54c9083c4a26891e567d2e3a0c36891e567cea30ca2693e247959f30ca26891e97959f30ca26891e567cf132ca26892117959f3c4a26891ff67ce130ca26891e567d673c4a26002247d5e567cc35891e567cd830ca268e1e567d5b2f8a26891e567d4e384a26891e567d5b444c36
  | 5, 3, 10 => 0x891e567cc32dca268e2247959f30ca26891e567d5c3c4a26891e567d5b464f16891e5709433c4a268921367d4b30ca26891e55ad5b3c46d68e1e567cc32f8a26891e567d8b30ca26891e567cc3288376891e567cc3288106002247959f30c5b58be247959f30ca26891f87959f4b8c368c1e567d5b3c4726891e567cc32885e6
  | 5, 3, 11 => 0x891e567d5b310a268e1e567d5230ca2690a247959f30ca26891e567d5b3c49d6891e567cc31c86f6891e567d193c4c36891e567d9130ca26891e567cee30ca268921b7959f30ca26891e567cf530ca26891e567d2e438c36891e567cc3288576891e56b95b3c4726892027959f56ca26891e567d79500c36892047959f30ca26
  | 5, 3, 12 => 0x891e56d59f30ca26892047959f550a26891e567d6930ca26891e57359f30ca268920c7959f30ca26891e567d7230ca26891e567cc32882868c5e567d5b3c4936891e567cc32881e68c5e567d5b3c470691e247959f30ca26892027959f30ca26891e567d2e30c4e6851e567d5b3c4a26891e56dd5b3c4726891e567cc3288006
  | 5, 3, 13 => 0x891e567d5b3c4a76891e57159f30ca26912247959f30ca26891e556d443c47268921367d4b390a26891e567d5b444f16891e567d5e3c4a26891e567cf130c9d6891e567cc32886568920467d4e384a26891e567cc3288126909e567d5230ca268921b795c230ca26002247959f30c995892127959f30ca268d5e567cc32e0a26
  | 5, 3, 14 => 0x891e56f99f30ca26891e56d99f30ca26891e567d4c30ca26891e567cc3288016891e57259f30ca268921367d4b3c4a268e1e567cf12f8a26891e567d113c4c36891e567d5b30c856891e567d2e494c36002247959f30c7f5891e567d5b39ca26891e567cff30ca26891e57455b3c4a26891e567cc31c8446891ee7959f30ca26
  | 5, 3, 15 => 0x891e54b90e30ca26891e567d043c4a26891e567d4030ca26891e567d663c4a26891e567cc32886c6891e567d2e30cb86891e567cc32d4a26835e567d5b3c4a2692dd967d5b3c472692e247959f4b8c36891e567d2630ca2690a247959f390a26891f77959f30ca26002247959f30c3c5919e564d5b30ca26891e567cf1288196
  | 5, 4, 0 => 0x891e57659f534a26891e567d7c30ca26909e567d523c4a26891e567cc32885a6891e567d5b3c0a268921a7959f30ca26891e567cc32c8a26891e567d5b37ca268e6247955b3c4726891e567ce630ca26891e567cc3288186891e567d5b3c47768e1e567d523c4a26891e567d5b3c4a368ce247959f30ca26
  | 6, 0, 0 => 0x891e567d5b3c4a20c9c00919e564d5b3c4a2690a247959f548f1289e24795cb67d483c4a27891e567d5b3c4a20e9c00891f87959f30ca26002247959f56cf1215a247959f56cf11c8667891e57519f56cf1289c00891e567ce830ca268aa247959f56cf1289c00891e567d9330ca26891e567d5b3c4a20d1c00891ff7959f30ca26001e556cf128829031a247959f56d443c4a27
  | 6, 0, 1 => 0x2247959f56c5b111a247959f56d4028869791a247959356cf1289e247959f624f130ca27891e567d5b538f1289c008919f56cf12881d6001e567d5b3c472031a4b795d967d5b3c4a27891e567d5b3c4a20c5c00891e567d5b30c7268e6247959f56cf1289e247959f56d3e3c4a27002247959f56ca2139a247959f56d2e30ca27891e572d9f56cf11c9e247959f6255b3c4a27
  | 6, 0, 2 => 0x891e567d5b4ccf1289e247959f56cf12a4a27891e567d5b3c4a21a9e247959f56cf12881f7891e567d5b3c4a21b9c008919f3c4c32881d68c6247959f56cf1289e247bde567d5b3c4a27891e567d673c4a2111e24795b267d5b3c4a27002247955b3c4a20a5a247959f6355b3c4a27891e567d5b54cf1289e247959f56cf1384a27891e567d5b30ca224dc00891e567cc32884e6
  | 6, 0, 3 => 0x891e567d5b4b8f1289e247959f6215b3c4a27891e567d7956cc3289e2486d9f6255b3c4a270024b891e567cc3289800891e567d483c4a26002247955b50cf11c9a247959f56d4330ca27891e567d5b4e4f1289e247959f56cf1380a2700224794f130ca20a5a247959f3c4e130ca2700000891e567d2e30d624795da67d5b3c4a27892137959f56cf11c9e247959f56cf11c80c7
  | 6, 0, 4 => 0x891e567d5b3c4a21c1c00891e56e15b3c4726002247959f3c4a2139a2486de56255b3c4a27891e567d2e3c4c3289e4c891e567d5b3c4a27002247959f56cf1161a247959f56cf1288597891e56e19f56cc3289e247959f56cf1288097891e567d5b3c4a20d9e247959f5a15b3c4a27891e567d5b3c4d91c9c00891e567d5b3c4726002247959f30cb8289a247959f56cf12888f7
  | 6, 0, 5 => 0x891e56859f56cf1289e247959f56d583c4a27891e57419f56cf1289e24795b467d5b3c4a27891e567d8556cc3289e247959f56d083c4a27891e57099f56cc3289e3b892047959f56ca27002247959f3c4c31c9a41891e567d5b3c4a27891e572d9f56cd9289e24795d967d5b30ca27891e567d5b3c4a224de2486de567d5b3c48f7891e56819f56cf1289e248119f56cf1384a27
  | 6, 0, 6 => 0x891e567d5b3c4d6289e24795a667d5b3c4a27892117959f56cf1289e247959f59d5b3c4a27891e56bd9f56cf1289e25891e567d5b3c4a270022467cf128833075a247959f5f55b3c4a27891e567d5b50cf1289c00001e567cc32880c5891e577d9f56cf1289e247959f56d523c4727892177959f56cf1289e2488de567d5b3c4a27891e567cf130ca224dc00891e572d9f30ca26
  | 6, 0, 7 => 0x8e2247959f56cc3289e247959f56cf1368a27891e56e19f56cf1289c00891e567cc32880c6891e556cf1364a21c9e247959f60d5b3c4a2700224861e556cf12898007959f56cf116c0c6891e567d433c4c3289c00891e567d5b30c5b600224794f1288330a5a247959f61d5b3c4a27891e567d5b4c0f1289e247959f56cf1288677891e567d7956cf1289c00891e556cf12c8296
  | 6, 0, 8 => 0x891e567d5b3c4e2289c008921b7955b3c4726891e567d5b3c472075e24795a367d5b3c4a278921b7959f56cc3289e24795c267d5b3c4a27891e567d5b3c4a2159e247959f56cf11c8297891e57659f56cf1289e247959f56d563c4a27892047959f56cc3289c008cde567d5b3c4936002247956b56cf1289800891f867d5b3c4886891e567d793c4c3289c00892137959f30ca26
  | 6, 0, 9 => 0x891e567d853c4c3289c00891e567cf11c83360023b7959f56ce8289800002247959f30ca25891e57219f56cf1289e33891e567d5b3c4937891e57099f3c4c3289e247959f6115b3c4a27891e57599f50cf1289e24795d967cf130ca27891e567d5b3c4721a5e247959f56d323c4a27891e56e19f3c4c3289e42891e567d5b30ca27891e567d5b3c4881c9e247959f6155b3c4a27
  | 6, 0, 10 => 0x8ee247959f56ce8289e2484d9f56d4b3c4a27891e567d793c4a21b5e247959f62d5b3c4a27891e567d5b3c4a20ddc00891e567d5b3c45b6002247959f30cbe289a2f891e567d5b3c4a27891e567d5b3c4a2179e247959f56cf13a8a2793e247959f56cf1289e247a5e567d5b3c4a27002247d5e567d5b3c5a247959f56cf1360a27891e567d5b30ca2195c00891e567cd930ca26
  | 6, 0, 11 => 0x8e2247959f3c4c3289e42891e567d5b3c4a278ce247959f56cc3289e247959f56cf11c86f7891e567d5b500c3289c00891e567d5230ca26891e567d9156cf1289e247959f56cf13b8a278921b7959f56cf1289c00891e567cf130c5b6891e567d5b3d4f1289e247959f56cf1288577891e567d7956d403c5e24811e567d5b3c4a27002247959f56cde289a38891e567d5b3c4a27
  | 6, 0, 12 => 0x891e567d5b3c4a2049e427959f56d523c4a27002247959f56cf1265a24849e567d5b3c4a27891e56d59f56cf1289c00891e567d5b3f4a26891e567d6956cf1289e24795cd67d5b3c4a278921b7959f3c4c3289e247959f5c95b3c4a27891e567d5b3c4a20a1e247959f56cf12881e791e247959f56cf1289e24809e567d5b3c4a27891e567d5b3c4a2001e24811e567cf130ca27
  | 6, 0, 13 => 0x891e567d5b530f1289c00891e567cc3288886891e567d5b3c4a2005e247e1e567d5b30ca27891e57259f56cf1289c00891e567cc32881d6891e567cf130ca2195e247959f56ce830ca27002247959f30ca20a5a247959f56cf11c8447891e57159f56cf1289e247959f64d5b30ca27912247959f56cf1289e247fde567d5b30ca2790a247959f3c4c3289e247959f56cf1288657
  | 6, 0, 14 => 0x8ce247959f3c4c3289c00891e567cf116c336891e567d5b3c4a2169e247959f500f130ca27891e567d5b30ca2139e24869e567d5b3c4a27891e567d5b3c4b2289e247959f56cf1398a27891e567d5b3c4a2061e33891e567d5b3c4a27891e567d5b500f1289c007959f56ca21100c6891e567d5b3c4a21b1c00891e567cc3288696891f77959f56cf1289e24795b667d5b3c4a27
  | 6, 0, 15 => 0x891f47959f56cf1289e27891e567d5b3c4a27891f37959f56cf1289e247959f56cf13a0a27002247959f56d2e30da247959f56cf1288257891e57599f56cf1215e24811e567d5b384a27891e556d404c8f1289e247959f56cf13b0a27942247959f56cf1289e247959f64d5b3c4a278ee247959f56cf11c9e247959f56d003c4a27891ff7959f56cf1289e247959f5f15b3c4a27
  | 6, 1, 0 => 0x91a247959f56cf11c9e247c1e567d5b3c4a27891f87959f3c4c3289c00891e567cfd2883368921c7959f56cf1289e4b891e567d5b30ca27891e567cf13a0c3289c00891e567d5b288446891e567d5b520f1289c00891e567d5b500696891e567d7956cd6289e247959f64cf130ca27891e567d5b3c4a2021e247fde567cf130ca27891e567d7056cf1289e247e1e567d5b3c4a27
  | 6, 1, 1 => 0x2247959f56cf123da24811e567d4e3c4a27002247959f56d2e3c5a24795cb67d5b30ca27891e567cf130ca2139e247959f56d4b3c47270024b7659f56cf1289a28891e567d5b3c4a27002247959f30ca21c9a247959f56cf130c727891e567d5b3c4a211de247959f56cf12884e7002247959f30ca2111a24839e567d5b3c4a27891e567d5b3c4a20b9e247959f56cc32e0a27
  | 6, 1, 2 => 0x8fe247959f56cf1289e46891e556cf12887270023b891e567cc3289a33891f87959f56cf17891e567d5b3c4d7289e247959f56d363c4a27891e567d5b3c4b8289e4b891e567d5b3c4a2792e247659f56cf1289e24795d667d5b3c4727002247959f4b8f130d8007959f56cc32880c68ea247959f56cf1289e26891e567d5b3c4a27891e567d5b3c47216de247959f56cf1288687
  | 6, 1, 3 => 0x89211795d967cf1289e247959f56cf12881a7891e567d7856cf1289e247959f56cf1288667891e567cf130cb8289e247959f56cf1288877891e567d5b3c4a2115e247959f56cf1288827891e567d5b3c4721b5e24795d567d5b3c4a27892137959f56cc3289e4b891e567cf130ca27891e567d5b30ca2031e247959f5ed5b3c4a278ca247959f56cf1289e247959f56cf12882d7
  | 6, 1, 4 => 0x2247955b3c4d91c9a247a1e567d5b3c4a27891e574d9f56cf1289e24809e57659f56ca27891e567d5b364c3289c007959f56cf12880c6891e567d5b3c4720cdc00891e567d5b30ca2600246891e567cc3289a247959f56d3b3c4a27891e567d6f56cf11c9c008921b6255b3c4a26002247959f288440cda24795cb67d5b3c4a27891e567d5b3c4a21ade247959f56cf33c4a27
  | 6, 1, 5 => 0x892137959f56cf1289e247959f56cf12882a7891e567d5b3c4a2031c00891e567d4b30ca260022456cf128829075a247959f56cf1288057891e571d9f56cf1289c007959f3c4c32880c600224795cb56cd9289a247959f56cc32f8a27892137959f56ce4289e247959f56cf1288437891e567d5b3c4a2181e24795cb67cf130ca27892167959f56cf1289e247959f56cf1288357
  | 6, 1, 6 => 0x892137959f52cf1289c00891e567d5b288406002247959f56cf1179a247959f6255b3c472700224795d667cc3289a2484de567cf130ca27891e567cf130ca2031e247959f56d4a3c4a27002247959f56ce4289a247959f56d5230ca27891e567d5b3c493221c00891e567cc32885b6002247959f30cbb289a42891e567d5b3a8a27891e567d5b508f1289e247959f56cf1288237
  | 6, 1, 7 => 0x2247959f3c4c3289a247959f56cf1288167002247959f30ca21b5a247959f56cf1288067891e57619f56cf1289e24795e167d5b3c4a270022467d5b3c472075a24799e567d5b3c4a27891e567d5b3c4a2275e247959f56cf12882b7892007959f56cf1289e247959f56cf1364a27002247959f5e4f11b5a46891e567d5b3c4997891e567d5b3c4a2105c00891e567d5b3c4a26
  | 6, 1, 8 => 0x2247955b4c8f1289a247959f56cf11c86a7891e567d5b30ca2221e247959f6655b3c4a278c6247959f56cf11c9e247959f56cc32881d7891e57599f56cde289e247959f3c4d930ca27891e567d9656cf1289e247959f501083c4a27002247955b3c4720a5a24795d267d5b3c4a27891e567d5b3c4be289e247959f56cf13847278ede567d5b3c4e8289e247959f56cc3288297
  | 6, 1, 9 => 0x891e567d7a56cf1289e247959f56cf1288207892107959f56cf1289e24795c367d5b3c4a27891e567d5b3c4de289c007959f3c4a20cc0c6002247959f550f1289a467959f64d5b3c4a27002247959f30ca20cda24795ca67d5b3c4a27891e567d5b548f1289c00891e5759433c4a26891e567cf130cbe289e24885e567d5b3c4a27891e567d5b30ca21a5e24855e567d5b3c4a27
  | 6, 1, 10 => 0x891e567cf130ca20a5c00891e567d5b3c4b26891e567d5b3c4a21a5c00891e567d8930ca26002247959f3c4a20bda247959f56cf1288887891e575d9f56cf1289e247959f56cf1288117891e567d5b3c4a2075e247959f56cf124c727891e567d5b3f4f1289e247959f56cf1288297891e567d5b3c4721c1e247959f56cf13a4a27891e567d6c56cf1289e247959f548f130ca27
  | 6, 1, 11 => 0x891e567d5b30ca21c9c0000224794c3288295002247959f384c3289a247959f56cc3288447902247959f56cf1289e247959f5e55b3c4727891e567cf130ca21a5c000022467cc32881d5891e567d5b50cf11c9e247959f3c4c3288887002247959f59ca2111a247959f56cfd288337891e567d5b3c4a2215c00891e567cf1288336891e567cf130ca2075e24795b067d5b3c4a27
  | 6, 1, 12 => 0x891e567d5b3c4a2035e247959f56cf1288027891e567d5b3c4a222de24795cb67d5b3c4827891e567d8556cf11c9e247959f56cf12886f7916247959f56cf1289e247959f5fd5b3c4a27002247955b3c45b0a5a24795d967d5b3c4727891e567d5b4fcf1289e24795aa67d5b3c4a27891e56e19f56cf11c9e247959f56d413c4a27891e567d7556cf1289c008919f56cf116c1d6
  | 6, 1, 13 => 0x891e567d5b3c4a2111e247959f56d403c4697891e556d433c4a21c9e247959f56cf12c82978ee247959f56cc3289c00891e567d4e3c4a26892037959f56cf1289e247959f56cf12881c700000891e567cc31c96247959f56cf12d0a27891e567d5b3c4a2099c008920467d5b384a2600000891e567ca2139400891e567d2e30ca26891e567d5b4b8f130de24805e567d5b3c4a27
  | 6, 1, 14 => 0x8921b7959f56cf11c9e4b891e567d5b3c49d7891e56e15b3c4a21c9e247959f56cf1288587002247959f56cd6289a24811e567d5b3c4727891e567cf130ca2111e247959f5ad5b3c4a27891e567d9456cf1289e24795795ad5b3c4a278ba247959f56cf1289e247959f56cf1288727892187959f56cf1289c00891e567cc3288936891e567d5b3c472179e49891e567d5b3c4a27
  | 6, 1, 15 => 0x90e247959f56cf1289e3b891e567d5b3c4a27891e567d7756cf1289e247959f56cf12880a7002247959f56cf1209800891e567d7930ca26891e567d5b4f4f1289e247ade567d5b3c4a27891f87959f56cf1221e42891e567d5b3c472700246891e556cf11c9a247959f56cf1288467002247959f50cc3289a46891e567d5b30ca2789218795d956cf1289e247959f3c4c3288727
  | 6, 2, 0 => 0x891e567d5b3c4a202de3b891e567cf130ca27891e567d5b3c4a209de247d5e57659f56cf17891e567d5b3c4a2259c00891e567d8530ca26891e567d5b30ca216de247959f56cc32eca27002247959f420f1289800891e57099f30ca2600224795d967cc3289a247959f56cf1288307891e567d5b3c4a203de247959f56d4b30ca27891e567d5b3c4a6289c00891e56e19f30ca26
  | 6, 2, 1 => 0x891e567d7956cf11b5e2486de556cf12887278ce247959f56cf11c9e247959f56cf12885c7891e567d5b4dcf1289e46891e567d5b3c4a270022467d5b28844075a247959f56d403c4727891e567d9b56cf1289e247959f56cf12885d7891e567d5b3c4a200de24795dc67d5b3c4a27891e57599f56cc3289e337959f56cf1288937002247959f56cea289a247e19f56cf1288887
  | 6, 2, 2 => 0x891f57959f56cf1289e247959f56d4b3c4a2700238891e567cc3289a247959f64d5b3c4727891e567d5b540f1289e247959f6055b3c4a27891e567d5b3c4c3289c00002247959f30c5b591a247959f3c4c3289e247959f56cf12882c7891e567d5b30ca21b5c00891e556ca2110296891e567d5b3c4a2089e3b891e567d543c4a2700224845e567cf1289800891e567d673c4a26
  | 6, 2, 3 => 0x891e567d4b3c4c3289c0090a247959f30ca26002247959f56cf1275a247959f56cc3288337891f87959f56cf11c9e247cde567d5b3c4727891e57595b50cf1289e247959f56cf12885b7891e572d5b3c4d9289e247959f56cf12eca27891e567d5b3c4e81c9c008921b7959f30ca2600224809e567d5b289800892047959f30ca26891e567d8256cf1289e2479de567d5b3c4a27
  | 6, 2, 4 => 0x92a247959f56cf1289e24795d667cf130ca27891e567d5d56cf1289e247959f57d5b3c4a27891e567d5b3c4a2231e247959f56cf12885f7891e567d5b3c4e4289c00891e567cc3288656891e567d6156cf1289e247959f56cf12cca27891e567cf130ca216de247959f3c4c32eca278920f7959f56cf1289c00891e567d5b1c8446891e57599f56cf1289e247959f56d543c4a27
  | 6, 2, 5 => 0x891e567d6f56cf1289e247959f56cf1288977891e567d8956cc3289e247959f56cf12882f793a247959f56cf1289e24795ae67d5b3c4a27891e567cf130ca21b5e247959f5d95b3c4a27891e567d5b3dcf1289e468921b7955b3c4a270022484d9f52cf1289a247959f56cf1288997891e567d5b3c4a2101e247959f56cf128842790a2484de567cf1289e247959f56cf12886d7
  | 6, 2, 6 => 0x2247955b30ca20a5a247959f56d363c4727891e567d5b384c3289e247959f3c4c3288337002427959f548f1289a4b891e567d5b3c47270019f56cf12881d0318008919f56cc32881d6891e567d5b3c4a2039e24795b767d5b3c4a27891e567d5b3c4a20cdc008ce247959f30ca26891e57399f56cf1289c00891e567d4030ca26
  | 7, 0, 0 => 0x90a247959f56cf1289e2486de567d5b3c4a27892047959f56cf1289c00891e567d5b3c45b600000891e567cc32896247959f6155b3c4a27891e57659f56cf1289e24795b867d5b3c4a27891e567d7956cf1289e247959f56d433c4a27891e567d5b3c4a224dc00891e567d5b3c4726002247955b3c4a20a5a247959f56cf1384a270022467d5b3c4a2075a247959f6255b3c4a27
  | 7, 0, 1 => 0x891e567d5b548f1289c00891e567cf130ca26891e567d5b3c4d9289c00891e567d5b3c4a26892137959f56cf1289e247959f56cf12880c7001e567d5b3c4a2031800891e567d5b30ca26891e572d9f56cf1289e4b891e567d5b3c4a27002247959f56ca2111a247e1e567d5b3c4a27891e567d5b3c4e8289e247959f64d5b3c4a278ce247959f56cf1289e247959f56d403c4a27
  | 7, 0, 2 => 0x2247959f56cf1288337891e567d5b3c4a21b5e24795d667d5b3c4a27891e567d5b3c4a216de247959f56d4b3c4a27891e567d5b3c4c3289e46891e567d5b3c4a278ee247959f56cf1289e247959f56cf1288727891e567d5b3c4a2111c00891e567cf1288336891e567d5b3c4a21a5e247959f56cf1288887891e567d5b3c4a2075e247959f56cf1288297
  | 8, 0, 0 => 0x891e567d5b3c4a26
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
  | 0, 0 => 0xfc0000001ce6eef8000007f8c64441c00001fffffffc00000071fc1fc300000003e0ff0fc000000007ffc00fc0000000000ffff
  | 0, 1 => 0xe3f83800003c3007c1fe000000fc000fff80000000fc00001fffffffff000007ffffc000000001fe000ffc000000707c03c0fc00000380f80f3f
  | 0, 2 => 0x1c07c0e03e03cfc701f0000000f3f0000000000000fc0000000000003f00e7300739bbbe0039cc00000eef8ff18c800000441fffffe00000ffc0
  | 0, 3 => 0x7f8003fc0003fffffffffffffffffff800003ffffffffe000000000ff0007f8003ff03fc00000000ffc0e0f80707c03c0ff83e0000000f03f
  | 0, 4 => 0x7ffc000003e0001f00003f0007c0003e000fc0000000000003f00e7300739800e00063200319000700fff807ffc000003e0e01f070000
  | 0, 5 => 0x1c07c0e03e03c00001cc000e60ec01f00c8f806404000c00e0600700c0fffff807ffffffc03ffffffffffff00fff807ffc00fc03ffe000000000
  | 0, 6 => 0xe3180f18c0440007fffe3ffff0ffffffff8f83fffffc7c1fffffffffff1f07f8f83fc3f007c1fe000000000000000f83fc00007c0003e0000fc0
  | 0, 7 => 0xe7300739bbbe0039cc01ce6eef800e7300739bbbe0039cc01ce6eec000000000003bb000380c01c06e0c0ffffffffffc44fffc633fe3191100
  | 0, 8 => 0xe3ffff1ffffc3fffffffc7f07ffffe3f83ffffffffff8fe0fc7f07f0c0e3f83800000000000001c7f070000e3000718003c30383e01c1f00f000
  | 0, 9 => 0xfffffffffffffffffffffffffffc0fffff800000000000001fffff0000000007ffffc0003fc001fe000ffc0ff0007f8003ff03fc001fe000ffc0
  | 0, 10 => 0xe0180700c00401c7003038018010700000000000001ffffffffffffffffffff800000000000001fffff0000fffffffffffffffffffe000000000
  | 0, 11 => 0xff1ffff8ffc7f1fffffffffff113ffffffff8c67fffffc633fffffffffff18cff8c64441ffc632000000000000007f8c640003fc001fe0001100
  | 0, 12 => 0x380000000000000000e000000000000000e00000000000000000000000000000000000000000000fffffffffffff1fffe3ffff1ff1c7
  | 0, 13 => 0x39c001ce0ee3800e0000700380e0038000000000000000000700000000000000000e0000007000038038e0001c0000000000
  | 0, 14 => 0xe73000003bbe000001fe000ffc000000000003bb000000001ce6eef800000000003ff000000000000eec000000000000000000000000000000
  | 0, 15 => 0x3bbe00000000000eec000000000003bb00039cc01ce6eec000e0300701bbb00001cc000e6eec0ff000000003ff000000000000eec0
  | 1, 0 => 0x39c001ce0eef800e00007003bbe00380000000eec000000007003bb00001c0000e0eef800070000003bb0000000000e0eec0
  | 1, 1 => 0x739bbb000000001ce6000000000000003bb000380001ce6e0380007000739838e00000001ce6003800e7300739bbb000000001ce60000
  | 1, 2 => 0xe7300700380e0039cc000e00e3800e7300000000e0039cc01ce6eec000e7300000000000380001ce6eef80007000739bbbe00000001ce6eef8
  | 1, 3 => 0xe7300739838e0039cc01ce6003800e730073980000039cc01c00eef800e73000383bbe0039cc00000eef800e73000003bb00039cc000000000
  | 1, 4 => 0xfff80739bbbfc039cdfffffffff00e7300739bbbfc039cc01fffeeff00e7300739bfffc039cc01ce6eef800e7300739bbb00039cc01ce6e038
  | 1, 5 => 0xff3007f9bbbfc039fc01cfeeeff00e7300739bbbfc03ffe01fffeef800ff3807f9fbbe0039fe01cffeef8fffff80739bfffc039cc01ce6eeff
  | 1, 6 => 0xfffffffffffffe38ffcfc7fe7fef81fe7f8ff3ffbfe003ffe01fffeeff00fff80739bbbe0039cc01fffeef8
  | 1, 7 => 0xe00000000000000000000000000000000000000000038000000000000000000000000000000000000000000e000000000000000
  | 1, 8 => 0x1c07c0000003cfc00001fffffffff00000707c03c0fc00000380f80f3f0000000000000fc0000000000000000000000000000000000000000000
  | 1, 9 => 0x38007003038018013f0300381801c03fc03ffe01fff003f00f80007c0000fc001f0000f8003ffffff800003ffff83e0000000f03f
  | 1, 10 => 0xe00000000001c0000e00e3f0007000000000fc00000000e0003f0000000000000fc00000000000e3f0000000000000fc0000000000003f
  | 1, 11 => 0x1c0700e03803cfc70000380000f3f1c00000000000fc0000038000003f0000000000000fc701c0380e00f381c0000e00003c0070000000000000
  | 1, 12 => 0x1c0000e03e03cfc70000380f80f00000700e03e038fc00000380f8003f0000000000000fc001c0380f80e38000000e03e0000000000000000000
  | 1, 13 => 0x1c07c0e03e000fc701f0380f800001c07c0e00003cfc701f0380000f001c07c00038038fc701f000000003f1c07c00038038e0701f0000000000
  | 1, 14 => 0x1cfff8e7ffc3cfc701fe380ff0f3ffffff8e03e3fffc7c1fe380f80fff1c07c7ffffffffc701f03e0ff0fff1c07c0e03e03cfc701f0380f80f00
  | 1, 15 => 0xff18cff8c6444ff80601c0300103f1f07f8f83fc3ffc7c1fe380f80f3f1c07c0f83fc3cfc7c1f03e0f80fff1c07f0e03f83ffc7c1f23e0f90f3f
  | 2, 0 => 0xe0000000000fc0000001c00003f0000000000000fc0000000000e03f0000000000000fc0000000000003f000000000038003fc7f3fe3f91f3f
  | 2, 1 => 0xe7300739bbbe00000000000eec00000000000000000000000000eec00000000000000000000000000eec00000000000000000380001c00e03f
  | 2, 2 => 0x3bb000000000000003f00000000003bb000000000000eec00000000000000fc0000000000eec000e7300739bbbe0039cc01ce6eef8
  | 2, 3 => 0xfc039cc01ce6eef800e7300739bbbe00000001ce6000000e00007003bbfc001c0000e0eeff00000000003bbfc0000000000003f
  | 2, 4 => 0xe7300000000fc039cc01ce6eef800e7300000000000000001ce6eeff00e7300739bbbe00000001ce6eec000000000003bb000000001ce6003f
  | 2, 5 => 0xfff807fffbbfc039cc01ce6eeff00e7300739800fc039cc01ce6eef800e730073980000039cc00000eeff00e7300739bbbe0039cc00000eec0
  | 2, 6 => 0xe73f80000701f0380f8efff1c07c0e03e03cfc701f0380f80f3f1ce730e739bbfe07000038000efc000000000003bb00739f039cf8ef3f
  | 2, 7 => 0x1ce7f0e03e03cfc739fc01ce6eef81ce7f0000000000039cc01ce6eeff1c07c0e73f83cfc701f0380f80f3f00e730e73fbbbe0039cc01ce6eef8
  | 2, 8 => 0xe000000000000fc00001c0000003f0000000000000ff83801c1c00f038e0000700003c00380000000000000000007000000000739fc39cfeefff
  | 2, 9 => 0xe00707c0380fc00001c1f00003f0000000000000fc03801c1f00e03800000707c00000000000000000000e0e00707003c0ff80001c0000f03f
  | 2, 10 => 0xe0f80700003c0ff83e01c0000f000e0f8000700380ff83e0000000003fe0f8000700380e383e00000000000e0000707c03c0ff80001c1f00f000
  | 2, 11 => 0xffffff07c03ffff8fe0fc1f00f0ffe0f807fffffffff83e01c7f07f0ffe0f80707c03c0ff83e01c1f00f000e0f80707c0000ff83e01c1f000000
  | 2, 12 => 0xe3f83f1fc1fc3ff8fe0fc1f00f03fe0f8071fc1fc0ff8fe01c7f00f0ffe0f83707c1bc3ff8fe03c7f01f03fe0ffff07fffc0ff83e0fc1f07f03f
  | 2, 13 => 0xe0f80707c03fbff83e01c1f00f03fe0f80707c03c0ff839cdc1ce6fef8e0000700003fb000000000000eec0e0ff0707f83f8ffffe33fff19f13f
  | 2, 14 => 0xe0ff300739bbbe383fcc000000000e0f80707f9bc0ff83e01c1f00f03f00e7300739bbbfc039cdc1fe6eef800e7300739bbbe000001c1fe60000
  | 2, 15 => 0x1c07c7e7fe03cfc701f0380f80f3f000007e7fe00003f3e01f9f00ff3ffc07c7e03e3fcfff0001f8000ff00e0ff3707f9bfbff83fcdc1f00f03f
  | 3, 0 => 0xfcfff7e7ffbfffff0001f8000ffc0fcffc7e7fe3fcfff3ff1c1f00f03ffcffc0e03e03cfff3ff0000000000e0f807e7fe3c0ff83e01c1f00f03f
  | 3, 1 => 0x7f8003bb000000000000eec01c0007f80003c0000001fe0000000000007f8003bb000000000000eec0000007f8000000000000000000000
  | 3, 2 => 0xff000000003bb03fc000380000f00ff0000000000003fc00000000eec0ff000000000000380001fe000fec0e00007f8003c00070001fe000efc0
  | 3, 3 => 0xff0007f8003ff03fc001fe000f000ff0007f80003c03fc001fe0000000ff0007f80000003fc001c0000fec0ff000700003c003fc00038000efc0
  | 3, 4 => 0xfffffffffffff03ffe0ffff07ffc0ff18cff8c67ff03fc603fe301ffc0ff07fff83ffff03fc033fe019ffc0fffffff8003fffffc001fffffffff
  | 3, 5 => 0xffe007ff003ffe3fc1c1fe0e0fff8ff0007f8003ffe3fc001fe000ffc0ff0007f8003ff03fc633fe319ffc7ff18cff8003ff03fc001fe319ffc0
  | 3, 6 => 0xffe737f8003ff03ff9cc01ce6eef8ffe730000000003fc001ffce6ffc0ff0007f8003ff00039cdffce6eef800e7300739bbbe000001ffce60000
  | 3, 7 => 0xff00000000000fffc000000000000ff0007f8003ff03fc001fe000ffc0000007f800000fc0000000000003f000007f80000003ff9cdffce6fff8
  | 3, 8 => 0xff0007f83e3ff03fc001fe000ffc01c07c7f83e03cfc701f0380f80f3f000007f83e00003fc001fe000ffffff0007f8003ff03fc001fe000ffc0
  | 3, 9 => 0xe0f80707c03c0fc00001fff000000ffe7f7ff3fbffffff9cdffce6ffffff07c7f83e3fffffc1f1fe000ffc0ff07c0e03e03cfffc1f0000000000
  | 3, 10 => 0xffff37fff9bffffffe01fff00fffffff807f8003ff03ffe01c1f00f03ffff800000000003fc001fff00ffc0ff0007f8003ff0383e01fff00f03f
  | 3, 11 => 0x707c0000000000039cfe000000000007398000000000380f800000000000000000000000001ce60000000000000000003ffff1ffff8ffff
  | 3, 12 => 0xffffffffc00fc00001fffffffff000007ffffc000000001fff000000000007f83e0000000001fe0000000000007f8000000000001c1fe60000
  | 3, 13 => 0x707ffffc38e000001fffff0038000007ffffc000000001fffff0000ff18cfffffc441fffffffffffffc0e3f83ffffffc3007c1fffffff0fc0
  | 3, 14 => 0xe737ffffc0000039cc01ce6eef800e7300739bbbe0039cc000000000000007fffffbb0000001fffff000000000000003bb0003801fffffe038
  | 3, 15 => 0x7ffffc00fc00001fffff0000000007ffffc00000000000000003f00000000000000000001fffff0000000007ffffc0000039cdfffffeef8
  | 4, 0 => 0x7fffffbb0000001fffff000000000000003bb00701f1fffff0f3f1c07c7ffffc0000701f0380f80f3f1c07c000000000070001fffff0f00
  | 4, 1 => 0xe00007fffffc000739fdfffffefff1ce7f0000000000039cdfffffeeff00e7300739bbbfc039cc01ce6000000e7300739bbbe0039cc000000000
  | 4, 2 => 0xff0000000000003f3ff1fffffff3fe0ff37ffffffbff83fcc000000000e0f807fffffc0ff83e01fffff0000e0f80707c03c0ff83e00000000000
  | 4, 3 => 0xff0007ffffffffffc001fe000ffc0ff0000000000003ff9cdffffffff8ff0007fffffff03fc001fffff0000ff0007f8003ff03fc001fe000ffc0
  | 4, 4 => 0xfffff8f83fc3f03ffffe01fff003ffffff800003ffffffffe000000000fff807fffffffffffe00000000000ff07c7ffffffffffc1f0000000000
  | 4, 5 => 0xfffff80700380e3ffffe000e00e38fffff80000000e3ffffe000000000fffff8000000003ffffffe3191107fffffffffffff03fffffc7f07f0c0
  | 4, 6 => 0xfffff8000000003ffffe000000000fffff8000000003ffffe000000000fffff80739bbbe3ffffe01ce60000fffff800003bb03ffffe000000000
  | 4, 7 => 0xfffff8e73fbbfffffffe01ce6eefffffff800003bb03ffffe000000000fffff8e03e03cffffffe380f80000fffff8e00003c03ffffe00000003f
  | 4, 8 => 0xffffffff39bffe3ffffffe000ffc0fffffff80000003ffffff9ff8ff3fffffff07f9bfbfffffffc1f00f03fffffff07c000003fffffc0000f000
  | 4, 9 => 0xfffffffffffc0ffffffffffff0f3fffffffffffc00ffffffffffffeef8ffffffffffc0003ffffffff00fffffffffff83e3ffffffffffe000ffff
  | 4, 10 => 0x3ffffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2414a0cc6c000004ac62665800000240420440c000004a84244400000010a0090100000000a0420440000000014a0004800000000003309
  | 0, 1 => 0x2140100000202001408400000088000294000000009000000dad6a775b0000036b5a9114800000da8427749000003434a1cc6c0000098568371b
  | 0, 2 => 0x4c2b42615a0fcfd30ad0000003b2d482942414a0ccfd20a5000000332d2563112b18bbbe0958c400000aaa848084000000441495084000008880
  | 0, 3 => 0x4a8002540001b5ad4dad6affff6d6b5000002eeb5b5ad40000088a46d42136a10bff25b508400000bb89686943434a3ccfda1a5000000b32d
  | 0, 4 => 0x94a805ef4004802e50017280036002dc0016e000d800a5000528003600a5200529000c0006320031900060094a804a5400000240a012050000
  | 0, 5 => 0x140680a034030001418c0a0c60cc01200889004400000c00e0600700c06dfff805ef6eefc02f7adbfff777f00bde805ef400d802f7a012950024
  | 0, 6 => 0x82100c1080400005effe2f7ff0cf67f6ff8b835effb45c1aefedff7fdb1706b8b835c33005c1ae2409508801204a8b835c11005c0842e0420cc0
  | 0, 7 => 0x25e7312f39b33c0979cc4b8c6eee825c6312f39bbb609718c4b8c6ccc02542112a10b33008700c43806c0c092bdec95ef400da48423242110000
  | 0, 8 => 0xa3fdfd1feff03dbbfedf47a07fbeda3d03f7fdbfdf6e8f40f47a07c0c0a3d03c1481602020a40b47a074040a340151a00b03028340141a00c000
  | 0, 9 => 0xb7d6bffffffff6edf5af6fad7ccc0b7d6bc94a5622024a52bfffff44529294adbeb5d1103fd0856e842ffc9b74217fa10bff26dd0856e842ccc0
  | 0, 10 => 0xc8184640c20441d60230b0118110748084240420441edffff6ffffccf6b7fffc94a5622924a52b6ffff4452fffffdbeb5fffb7fffff2529588a4
  | 0, 11 => 0xdf1efef8f7c771f6af7bb57bd1137ff7bded0c66eebf68633fef7b775fda18ced0c64441f6863324211000492108ed0c64000b68001b40001101
  | 0, 12 => 0x40021380104010080080402e080021000108088e00084000000002000000001080004000000000002208ffdefffef7f771fef63ff7b1fd1c7
  | 0, 13 => 0x12a1091100939c049ce0ee3820e1010708388e0838400100080200080010708100408100040800e20804270021380b8e0109c0000800820
  | 0, 14 => 0x2563112a10bbba095084da842ffc92542136a10bff24950844ac62eed82542112a10bff24950844a842eec82542112a10b330095084000008880
  | 0, 15 => 0x2563112b18bbbe0958c44a842eee82542112b18bbb609718c4b8c6eec825c2312e11bbb209518c4a8c6eec86d42112a10bff25b50844a842ffc9
  | 1, 0 => 0x8420042100000979c44bce2eef825e3112f18bbbe0978c44b842eee825c2112f18bbb60959c44ace2eef82567112a30bbba0951844ace2eed8
  | 1, 1 => 0x25c6312f39bbb609718c4bce6ccd025c6312e31bbb20839484bce6e67804a7212f399b9e0029484bce6667825c6312f39b3340021084bce64450
  | 1, 2 => 0x25e73107293aae0979cc094e4aeb825e73005292aae0979cc4b8c6cce025e730042122280979cc4bce6eef825e7312f39bbbe0979cc4bce6eef8
  | 1, 3 => 0x25e7312f39bbbe0979cc4bce6eef825e7312f39b33c0979cc4bce6eef825e7312f39bbbe0979cc4bce6eef825e7312e31bbba0979cc4b8c6cce0
  | 1, 4 => 0x25ef712f39bbbf0979ccdbdeefffb25e7336f7bbffec979cc4bdeeeefa25e7312f39bffe4979cc4bce6eef825e7312f39bbbe0979cc4bce6eef8
  | 1, 5 => 0x25ff712ffbbbbf897bfc4bdfeeefe25ef712f7bbbbf897dee4bef7eef825f7392fb9fbbe0979ee4bcf7eef86def712f39bfff5b7bdc4bce6fffd
  | 1, 6 => 0x48000000000000000000900000000b7f7bdbfbdfbbe29fdcf4fee7eef837e7b9bf3dfbbe097ffe4bfffeefe25fff92fbdfbbf097dee4bfffeefa
  | 1, 7 => 0x4829400108088f120a50000000024480002414a0cc6c0084090528223a000002414a000480000000000000048210241080cce520000900003309
  | 1, 8 => 0x4c2b42414a0ecfd20a50dad6a777f482943434a1ccfd20a5098568373f482942414a0ccfd20a5090528333f482942414a000d920a5090000332d
  | 1, 9 => 0x4c020260100fc2560a70b0538333f4b297a594bccffd22f7a917bd333f48b94245ca0ccfd20b70905b8333f6d6b52414a2eefda1a5090528b33f
  | 1, 10 => 0x100002e0100100130bd0985e83f3f4c2f42416a0ecfd20b50985e8373f482d42416a0ccfd30ad0985683f3f4c2b42414a0ecfd20a5098568373f
  | 1, 11 => 0x5c2f42e17a0fcfd70ad0b85683f3f5c2b42c14a0ecfd60a50b8568373f582942c14a0ccfd709c0b84e03f395c0202e0100fc2570080200000800
  | 1, 12 => 0x5c2fc2e17e0fcfd701a0b85f83f1b5c2fc2e17e0fcfd60b70b85f8373f582dc2c16e0ccfc509e0b85f82e3a100482e17e0104840120200900000
  | 1, 13 => 0x5c2fc2e17e0fcfd70bf0b85f80c365c2fc2e17e0fcfd70bf0b80d03f2d5c2fc2e17e0fcfd70bf0b05b83b3f5c2fc0a13c0b8f170bf0200900824
  | 1, 14 => 0x5cbfeae5ff4fcfd70bfab85fd3f3f7d6fd2e17e2fefd74bf4b85f83fbf5c2fc3eb7e9fdfd70bf0ba5fa3f7f5c2fc2e17e0fcfd70bf0b85f83f3f
  | 1, 15 => 0xda39ced1ce4ccff20e5190728333f5f2ffaf97fcfffd7cbfebc5fd3fbf5e2feaf97fcfdfd7cbf4be5fa3fff5d2ff2e97f8fffd78bf2bc5f93f3f
  | 2, 0 => 0x68e942454a2ccfd22a50d1d28733f48a942454a0ccfda1a50d0d28f33f686942414a2ccfd20a50d0d28733f68400342003cc2778ff3bc7f93f3f
  | 2, 1 => 0x25e7336f39bbbe1b5084da842ffc96d42136a10bff25b50844a842eec86d421000002220095084da842eec80000036a1091101a3a50d1d28f33f
  | 2, 2 => 0x6d6b536a10bffb5b5ad490528bbbf6d6b512a10bbbb1b5084dad6affdb4829436b5a9ddfc95084dad6aeeda6de7336f39bffe5b79cc4bce6eef8
  | 2, 3 => 0x48ad62456b0ccfc979ccdbdeeeefa25e7312f39bbbe002108dbdee44526deb536f5abfffdb5bd4dadeaffff6d6b536b5abfffdb5ad4dad6affff
  | 2, 4 => 0x6def72456b2eefdb7bdc4bce6eefc6def70042122291b7bdcdbdeeffff6de7336f7bbffedb718cdbdeeffdb6dc6336e31bff2522b58dbdee777f
  | 2, 5 => 0x6dfffb6fffffffdb7bdcdbdeeffff6def736f7bbfffdb7bdcdbdeeeefe6def736f7bb33d9b7bdcdbdeeffff6def736f39bfff5b7bdcdb8c6ffed
  | 2, 6 => 0x1084a3ef7f91149f5bf4fadfaffff7d6fd2e17e2fefd70bf0fadfa7f7f7de733ef39bffe5f5084fa842ffc97d4213ea10bff25f3bf0f9df8ff3f
  | 2, 7 => 0x7deff2e57f2fefdf7bfc6bcf6eefc7deff0842522291f7bfcfbdfeffff5cafe3ef7f9fdfd72bf8b95fc3f3f35e7b3ef7fbbbe8d79ec6bcf6eef8
  | 2, 8 => 0xe86946414a2ccff20a51d0d28733fc82946414a0ccffa3841d1c20f339e8400742003cc27a1001000008000800007420010001f7bfcfbdfeffff
  | 2, 9 => 0xe8f94747ca3ccff22e51d1f28733fc8b94645ca0ccfe83c41d1f28e23a80900747ca1004a02401012000000e8e947474a3ccffa1a51d0d28f33f
  | 2, 10 => 0xe8f94747ca3ccffa3e51d1a00f32de8f94747ca3ccffa3e5191728b33fe8f9450788388f3a3e51012008024e8f94747ca3ccffa3401d1f28f31b
  | 2, 11 => 0xedfb5747ca3eeffa7e55d1f28f3bfe8f9476fdabddffa3e51d3f2af37fe8f94747ca3ccffa3e51d1f28f33fe8f94747ca3ccffa3e51d1f28c036
  | 2, 12 => 0xebf97f5fcbfcfffafe5fd5f2df3bfeaf96f5fcbfcdffafe55d7f2af3ffe9f9774fcbbcfffabe53d5f29f33fe8fdef47ef7ccffa3e5bd1f2df33f
  | 2, 13 => 0xedfb576fdabffffb7ed5d1f28fbbfe8f9476fdabddffb79cddbce6fff9ed42176a10bff27b5085da842ffc9ecff4767fa3fcffebe73f5f39f33f
  | 2, 14 => 0xedff752fb9bbbf3b7fdd0128488a4e8fd676ffbbddffa3f59d1facf33fedff776ffbbfffe97dcddbfeeeefaa5f7352fb9bbbe202509dbfee4452
  | 2, 15 => 0xdcbfc7e7fe1fcff72ff1b97f83f3f909487e7fe1104bf3ed1f9f68ff3ffc6fc7e37e3fcfff1081f8840ff09edff776ffbbffffb7fddd1facfbbf
  | 3, 0 => 0xfdfff7efffbfffff5085fa842ffc9fcffc7e7fe3fcfff3ff1f1fb8fb3ffcffc6e5fe2fcfff3ff1212908824f8fdc7e7fe3dcffe3f71f1fb8f33f
  | 3, 1 => 0xff4217fa10bff27fd085fe842ffc9de0207fa109fd2768001fe8427749b74217fa10bbb22dd0856e842eec8920007fa109110248001240000000
  | 3, 2 => 0xff4217fa10bff27fd085bc040bf89ff4216d0002ee27fd0856e842eec8ff4214900022203fd085fe842ffc9fa4007fa10bdd27fd085fe842ffc9
  | 3, 3 => 0xff4217fa10bff27fd085fe842ffc9ff4217fa10bff27fd085fe842ffc9ff4217fa10b3303fd085fe842ffc9ff4217d2003ee27fd085fe842ffc9
  | 3, 4 => 0xffd6bffeb5fff27ff48fffa47ffc9ff529ffa94fff27fd487fea43ffc9ff46bffa35fff27fd0a7fe853ffc9ff6b57fa10bffb7fd085fed6affdb
  | 3, 5 => 0xffe317ff18bffe7fd9c5fece2fff9ff6317fb18bffe7fd8c5fe842ffe9ff4217fb18bff67fd6b7feb5bffcfff5adffa94fff37fd4a7feb5bffcb
  | 3, 6 => 0xffe737fe31bffa7ff9cd6fce6eef8ffe734942122283ff18dffce6ffd9ffc637fe31bff26df9cdffce6eef8b7e735bf39bbbe24a109ffce64450
  | 3, 7 => 0xff6b56d14a2eefffdad52400088a4ff4217fb5abff6ffd085fe842ffc9da2947fb5a9ddff68a51b4528333f920007fb5a9114bff9cdffce6fff9
  | 3, 8 => 0xff4697fb7ebff6ffd1a5fe8d2ffc9de2fc7fb7e9fdff78bf1bc5f83f3f920487fb7e9114bfdad5fed6affffff6b57fb5abfffffdad5fe842ffed
  | 3, 9 => 0xfaf947d7ca3ccfe4a401fff6a4452ffeff7ff7fbffffffbddffdeeffffff6fd7fb7ebfffffdbf5fe8d2ffedff6fd6f17e2fefffdbf52409088a4
  | 3, 10 => 0xffff77fffbbffffffed5fff6afffffffb57fe90bffb7ffed5f5f28fbbffffb54948022293ff485fff6affdbffd217fe90bff27ebe51fff6af77f
  | 3, 11 => 0x9294afd7ef5004a4a52bfffff44529294afffffd114a4a52bbd7fd04129294aed5ef4004a4a52b6fef744509294ac94a540003ffff5ffffaffff
  | 3, 12 => 0x92bdefffffd11da4a52bfffff775b9294afffffd114a4a52bfffff44529294afffffd114a4a52bfffff44529294affeb5d11024a52bfffff4452
  | 3, 13 => 0x96b7afffffdb9ea4ad6bfffff667a92b5afffffd11ca4a52bfffff665ada9cefffffd555edf5affffffccd2b3d4bffffff134a5e5affffff4cd2
  | 3, 14 => 0xb7f7bffffff33cadfdeffffffeefab7f7bdbfbdfbbe2dfdef2529588a0b7d6bffffffbb6adf5affffffccd2b7d6bdbeb5fbb22cbd6bfffffe67a
  | 3, 15 => 0xdabdefffffdddff6af7bfffff777fdabdefffffd11db6af7bb57bd333fdabdec94a5400936a52bfffff775bda94afffffd114adfdeffffffeefa
  | 4, 0 => 0xffd6bffffffff6fff5affffffccd2ffd6bffeb5fff277affbfffff7f7fdebfefffffd31db7affbbd7fd3f3fdebfec94a5420937a5abfffff7f5b
  | 4, 1 => 0xfad4affffffdd6ffffffffffffffffffffc94a562293fffffffffffffffffffffffffffffffffffffffccf6fffffdbfbdfbbf3fffff2529588a4
  | 4, 2 => 0xffd6bc94a562203fbffbfffffff7fffffffffffffffffffff2529588a4fafdeffffffddffebf7bfffffc476fafdefd7ef7ccffebf7b252958024
  | 4, 3 => 0xffffffffffffffffffffffad7ffedfffffc94a562293ffdefffffffffbffd6bffffffff6fff5affffffccd2ffd6bffffffff6fff5afffad7ffc9
  | 4, 4 => 0xfffffcbcb5e3393fffff257bd88b6fffffc94a56eeb7fffff2529588a4ffffffffffffffffffff2529588a4ffffffffffffffffffff2529588a4
  | 4, 5 => 0xfffffd97ad7aaf3fffff2d6f5aebcfffffc95ad6aaf3fffff256b588b4fffffc94a56aab3fffffb539d99a7fffffdbeb5f3393fffff67a97c8e4
  | 4, 6 => 0xfffffed5ef6eefffffffb57bd88b6fffffed4a56eeb7fffffb529588a4fffffdbfbdfbbf3fffff6fef7ccf4fffffdbeb5fbbb3fffff6fad7cce4
  | 4, 7 => 0xffffffffffffffffffffffffffffffffffffeb5fffb7fffffffad7cce4fffffef5ff6fefffffffbd7fd8cb6fffffef4b56feb7fffffb57bdbbbf
  | 4, 8 => 0xffffffffbdffff7fffffffad7ffedfffffffeb5f3393ffffffdffdffbffffffffffffffffffffff5fbdfbbfffffffd7ef722dbffffff5a95fbad
  | 4, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffeefefffffffffff33dbfffffffffffffffffffffffffffffffffffffffffff
  | 4, 10 => 0x3ffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 593 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 593 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 593 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 593 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 20 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 20 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 20 → Z 2 i = true := z2_b0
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
private theorem z3_c3 : span (Z 3) 14 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 110 → Z 3 i = true := span_ok z3_c3
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 110 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 110 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3 : ∀ i, 0 ≤ i → i < 110 → Z 3 i = true := z3_m1_0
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
private theorem z4_c16 : span (Z 4) 3 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 515 → Z 4 i = true := span_ok z4_c16
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 515 → Z 4 i = true := range_split z4_m3_0 z4_b16
private theorem z4 : ∀ i, 0 ≤ i → i < 515 → Z 4 i = true := z4_m4_0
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
private theorem z5_c32 : span (Z 5) 15 1024 = true := by decide +kernel
private theorem z5_b32 : ∀ i, 1024 ≤ i → i < 1039 → Z 5 i = true := span_ok z5_c32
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1039 → Z 5 i = true := range_split z5_m4_0 z5_b32
private theorem z5 : ∀ i, 0 ≤ i → i < 1039 → Z 5 i = true := z5_m5_0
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
private theorem z6_c19 : span (Z 6) 14 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 622 → Z 6 i = true := span_ok z6_c19
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 622 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 622 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 622 → Z 6 i = true := range_split z6_m3_0 z6_m1_4
private theorem z6 : ∀ i, 0 ≤ i → i < 622 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 15 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 47 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446720713025961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720713025961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446720713025961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107714__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446720713025961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446720713025961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107714__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107714__k10

theorem PEqualNP.Outside.V_meta_107714__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281935992386898615303564407701766144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107714__k10.Seven.upper, PEqualNP.Outside.V_meta_107714__k10.Seven.lower⟩
