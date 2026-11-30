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

namespace PEqualNP.Outside.V_meta_107382__k10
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
def goal_63 : Nat := 0xfffaf000c0000000fffaf000c0000000fffaf000c0000000fffaf000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (19, 51), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (33, 49), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 49), (48, 52), (48, 56), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 17, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 33, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 50, 50, 50]
def r2sG : List Nat := [44, 45, 30, 46, 31, 47, 49, 51, 52, 53, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 49, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 59, 49, 52, 56, 51, 54, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 15
  | 3 => 168
  | 4 => 818
  | 5 => 1703
  | 6 => 925
  | 7 => 51
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfc4cb990ec280a47e18e892dc577c1e0bd0f0f5abceb6f119313c5fb6c51d3b662e1caf55708e3bf2dc498ae27def6071134e4720773738f04b3d568
  | 3, 0 => 0x6a06135469971997691b157e673da1065e4eee345ada303a5a136be555a88f2855584ff254e9ef3e5430a3ce52c0a5cb52aa222e518696a25177170c510feace4fdd47be4f94b4204cc101964bb97ef74b167ec2494fae2448d84952488243ad4869f6084637aa5345e01aa843180aff40aa93673c264cc93b3f232c3aa56d8d39adf2263897d2dd37b09fd5351ec5f534ff5d8632e2c502326ca94f310626582d555b222a65b2fa2a078b4529129dc124719c791fff9c1d1bfa58d618e388ca1880e9b6178bb49016915059141669f51315db7c11ec2fbb0e8ec5010bba65dd0af83f740907f972087c5a62085619b507ef356505ac44bb04345961019518c7
  | 3, 1 => 0xd208adfdcfbe7d8fcedee634cdc16eeecbb7f2f3c9234442c79cc2a2c6b93670c60de0e4c4c6d1b5c069fc5fbf95cc4dbe62c28dbb147f54ba8caedcb98428b7b5835707b5488f64b0ee9b58b0147a21ae437bd0ac8eb8b2a8742f31a6581775a3c501dda3bede54a36ea4c9a19535b1a18b5c2fa138565da0f2c6ba9fba4bc59eb2bb359bd08f679b82b2dc9b66bd9698aab32596cb54a29361d28a933fa4eb90dd3d768f088c178859ae2c8818fed486677545853aea8a8392e5308311933181fe2ff2816b4f587f2419437d250b137926f9d578acf16c75be669f74e2185e73d7e01f73bd22cf7264f53d723c7c7271c7e9dd703251366b2748516a7d59d9
  | 3, 2 => 0xfefa56aefe25af81fd2135f3fcf9da65fcd2b80cfc5ebff8f9073f76f88327fdf7a0b6c1f67847eaf3e6ec3ef1e3061af1c3ab12f0ca88f3eea90443edc6197eed4a0342e9f28d41e7d61939e6c79f0fe66ce01ce618ce24e5411d6fe27abc25e24579b2e194fd31dfbbfdb8dc15755ad941e36ed9318266d8c73297d855f899d6cf76f9d679de68d521ea9cd513b8add475520cd463afead38f2f9dd29930f3
  | 4, 0 => 0x141ab14713a7b7b6139711f412e4ca1312c7a71512b5a84b11f7d8fe11d0c51f11aee3df11a56b331111275710d9913810a7993a104f0ba21036926c0ee44a400ea49ce70e45ba490e2060880e1cd7ad0e00de190dfc8dcd0ddc53a20da099c00d9792070ce953ea0c935a4f0c3635040c03e9b30bf6c5410beb89510bc8b1870b967a630b7168900b015b820a9218230a83756609ded51e095fc77f092b269908030c400790f91a06e9d4b306abd60d05f8873405613f3d054bdea20527338b04d8fb5404bcc705041f706803d718d50394f2be0380b80703555fc70230918b01a1f4ad018ad8a5013b8bd20115ab6a0115624900bbaf72007c54ae0035837b
  | 4, 1 => 0x26cf816626b8429426a353892670a53725c4998825a883e3258143f624bd0ebf24a8bd302449ec9d242a8570232089102279b789226bb9a9226510382249b8ef22119114215aa34421394d8b2137e34e2079b3852049e0b81fe7a92a1fc611111fa8801d1f7198d31f6cdf1a1f2873521f0cb2751ec8c3bf1dcb4df21d6caa251d530dc91d0280441ccc33791caa710f1c6693cf1c6103031bf0b7ec1bd4cbb11baaba561b92d1bc1b132f6e1af01c941ae708c01abf5c0e1ab2527919ef82ce1999d0c01932d76118b2f0391880e9b6185ddaf017ce3d3d17c45ffc178b94471743711d170a0ac61606bc0315bfb5fe155ba5e3154fbad61521d43214a2360b
  | 4, 2 => 0x3634e8db360ffa6535d607e035d1126435c6986c359dc4413519e2dd34d10ace34798dfe344b73af34259e8733cf035133bd0a6a33b5fa053398e6dd325dccd43213c84231fd5f3831d7d84f319e6e003156d97e3156c233312785d7311be75a310f3ee43101131630a6f1e8305fe348305319e13042c2112ff8937d2f777afb2f729eae2ef8c5682e8b56002e68585a2e5a08882e2e1f672e20c0c12dfc48fd2db269102d1088f02cd8b78d2cd7a5042cc13d4f2ba98ecb2b24bc362abbf0ae2aaf56d42a81371f2a31fc6c2a1132cb2984259d296d8a4429689f78293e1425291d4eae28c4dc2b289e6c61285f745c281efda127ce68182777187d26e06d52
  | 4, 3 => 0x4973567e48ed18da48a7cbe5483c158d47f0fd9747c9c1b547bd15d147a2a599479de19f471f135e47099a96470625e4468ff86046024e7745faefe045b2cbd9457fa444452aea97450f90164500298e4447ae564425ff71441b4d3c43c96c5e438b895342c9a8f84248828f4229cb8641e628d1418de9ad40b5ecdc401014763ff599c13f5f885c3f5180573f3482c13ed759563dfb49323dd729ca3dcf85383d88291b3d6a6bde3d1c56363ce51d673cc23d1c3cb5d4a63cb47fc93c753dcd3c684c523c1171bd3bf92fd93b56d3a53b5110143b18aed03b03197d3a9bec883a0f1a503952ce0938b0b1f2383a2527381e546b375509ce36c6c0a536b06951
  | 4, 4 => 0x5c93c4e35b6db2fd5b1e9d745a11cf9e5a08481d598eb69358f1630258c3a5d15844a7f7581d6c155818814957fdbe8057389a8356d9d7b356cb494956987cb956850123564e845355fc05c8556fe4b0554e8e31553fbfef54ffb5c654d11ce354296ade53fe10c553d0542053c393b553347a8f531c58a35310c1ed53038bc95301252e52f68e2652c8f6af526fadc8515ce98a50cf9c0c50c09e04501558814fd6700d4fcb89b14fa1e92a4f6caed84f2951874ea090294e8535de4e4f430f4d981e1b4cc9c46b4c7826b54c6d72b44c327fe44bf9d5084b56c3dd4b51d9114b3a25aa4b2e06564b1e9b184acddc7149f7ea5849dfdea649c4d2d8499bf07e
  | 4, 5 => 0x748682577477ff10740eb14373ec50a4738fd403735cef9e7225cbc47221a11b7208272d71804790717cec3870a6b8ff706284686ffe7c316ff1371d6f0007fd6ee2722c6e2b49386d674df76d1c41396c6b0e0e6c151a016bbcce896b2dc1866b0f1fe86aed05d86ad80d296a73c02069436d2768d3163167c75160668dba196684de416652a49265d6d8556576849b64ce8362649e20bc649241a76480433c63dff77d63a402236320c17463100cda6303f92362e2ef966206682761bca99c6122c75c6114a09a60e58a95609db1e9604d4be25f351cae5f32447a5ef877775e4eee345e3395865da631f15d76f5425ce59e575cb6fc035c9e57a35c9c3f56
  | 4, 6 => 0x8761980f86a18453867a81ed866be0db863f651b84fb3a3e84e5327884cd553b84b03c3a847e04f58438d13883fc862e83afc83583ac1cfc83aa817683a25af78346d39b832b9658831300fc8280e4ab819390cd81219f4680fae4e7809c5e79806409047ffbe5a27f29c0687e17f8107dfa551c7ded43c87dba11e07db3c38c7d9d26007d0ddb227cf5acb47bd020b97b9763e77b8de7af7b8bbd747b58e3de7b56ffe27b3a32957b2cc1bb7b1469487a7d5b9e7a7976237a0cf98079d826ed798d9a567973083c7904f90c79018fa8786ba74f784b2d197834920677fb1ce2778a990277607d8e770d8fb576f086da767ce2347602ed3675c91b8575510fb6
  | 4, 7 => 0x9ad7aa7a9a9a07819a8000629a45948f99cdb7df98d5409498ccae3798aab32598a41652985015fd976e07f8975c7e8796da6a6596cb54a296a0ce229622db8b95d438aa95ca8d4b94447ab6943d70f1943886259411f920940b503c93fb258a933e87ac93301d2492c292fb9245b5539213d10491c4434c91a3693f914b2c269113cf40910d6fae90a1a46d90865abf904dd12c8fd9a9348fa3744b8f96bd5b8f4e99818f085c4c8f014fdb8ee809da8ea2524a8e9a77c58e9344ac8e7934998dd0ceef8dc18d1f8db7d0438d7eec578d278fcb8cf745428c4b3e8e8c450c148c28610b8bc907fb8acff45f8a88da65897adad28935fe1087bac2898774e741
  | 4, 8 => 0xb10c8758b0d0bb57b08e6827b0295072afa7c44faf85afe1af1575a5ae94b2d8ae1a14f9adfbc0b8ad8df443ad7e0401ad791935ad638425ad55467aad385bb2ab7523c4aad3709daa9f31abaa0c5834a994602da9650e39a92e2e09a8e7009da8de1158a8c72b47a849ececa82345baa7d19724a7b2a786a75befa4a6c021c2a6428d60a5e31e51a5c00606a56357a7a4cd46c4a4c2bb9ca47fec38a445df20a32a892aa3249e7ea2f6bfa1a2bfbfffa22ea063a1e21715a18e6d7ea15245d9a11be134a0b75bc99f0c5d8b9eee5d939e95fa289e8f8c769e7145bc9e5b3fec9e0863d19df776bd9df2eb099da184839d61bcf59d3136889c7ac4db9adc7f3b
  | 4, 9 => 0xc3c808c7c39d5964c38a36e9c361bfe4c2c016d4c23c8c8cc222749dc1fae0b1c1adf110c1885755c152846bc07eb178c0527765c0447985c032aecabfa2d2f8bf542590bec597c7be8d7509be862892be6f36bdbdf53876bcaaaa18bc4f72f4bbff9ab9bbdf054abb4672fcbb2bcda5ba3f53abba0928f2b8f2896db8bfc89cb891f115b812e3b7b726f5eab721c3dfb71c6bfab6a83e16b6294222b5d4e474b59d1fd8b50b3385b4f0196eb4e83a35b4bc118bb4779b73b3b80940b3a6881eb38429aeb3703e02b33465bfb31f0247b316f51bb2fdf919b2fa940eb2cc4cb8b2c054b4b28ed349b1b0b315b193eefcb15091abb1499095b12d100fb112eee6
  | 4, 10 => 0xdbff6711db5888a8dacc3eccda9314b5da7d9bedda5bd22ada024639d9b3f0f3d958c376d87f43c6d81e424dd7dbc63cd7770d18d75bc975d6adc27bd66c05c7d625cf37d4c0c6c7d4362b4dd3f83a73d3a42c5cd28c9502d20766e8d0605371d0395319cf873fc0cf781fbbcf772ddccf5e30f3cf28f4a4cee6c793ced9d2f2ce199efecda1eb97cda09f43cd5501aacd0b21bdccd595e0ccbc6154cc9b4939cc9b0044cbf9809dcb847620cb31db76cae948cccab064e0ca891e83ca0d9d50c97a5d84c9408233c846dbefc8413774c77cdcc6c74f9255c6b9c1cfc6989ec2c64f2051c63471f4c62aa338c59fd1bcc54d5a23c4cf1711c4379ff6c41aee8c
  | 4, 11 => 0xeed2b98eee781642ee68d472ee04ae3eedef3576edc3e402ed711a38ecedbd56ecbf8b98ec68b3d6ec58ef91ebc999ddeaaf7c8aea5cd62ce9f89b8ce9d41f1ee8db61c9e8a69c4de89b1f80e7d0aa34e76dab14e7206019e7186c38e6f90ce7e6c79f0fe6c5d8b6e6b78388e682e345e63f97cae604f8c4e5aeb6f3e5a28191e57b6575e54d424be54aed57e5411d6fe53e010de4e0188be4bf054ce48d682de4478808e35017d9e339d649e3343455e322250be2ec10e5e224af99e1febf4de15dae82e05ac25edfd107bbdf9307c8df7359c4dec9fa36debfe607debf3f63de871f75de6daadfde615933dde8d452dd5401dfdce0e1c8dc71283cdc3dd614
  | 4, 12 => 0xfff28ff1fff18f5dffcf52b0ff02094ffeb922d9feaef001fdb02a01fda2f3ddfd8c4e33fd6ea8f9fcfeea9efcc026c6fc54a460fc2071adfc1b12d3fbf4f803fb8dfc69fa775621f989c035f90af676f8bf8240f887a2caf84a1baff759a8b1f7481575f709db77f64b208ff6329060f5df56d3f5d67e5cf42b12b4f407a750f3f60d4ef2c71af4f2751150f263cc81f1aa10fff1845793f17b752cf12f9c70f0e981c9f0a1b68bf09062d9f08884d7f0486da4efa20614ef3eb87eef2a7141ef295a3ceeff971d
  | 5, 0 => 0x92434f609183c7808df58de088fc13e088388f50865f24e084de90c084b23b007cec3ba07958bad0730c5e9071e494006fc084b06b688fe06aa428206a973f7067c6af7065d3d5905fac1fe05f6320805e226d20584448f05813e340578b830050bcd9904e8450f04c8704804bcc70504bb533904b2f78004acf974048465f5046f8cc10451737c03f7a40b039f2952036480d7035d80dc0358f4b00328857a02fce9d1027108da0268e32c02620266021ff313020c91750202a40101b052b501abc21301741f6c0170127f015e2b91015474d6014ac30900fa242900f5e29e00f0f7d200cf1e8e00cd251700853ea10076a123002290b300151d2800094a57
  | 5, 1 => 0x1388ab8e1333d470130c0ab7130408e812a0e526128804cf126d6a0c125b452f125b39d112572066123d7664123aa32011e323be11cf275211ce2b6711b9ae8a119f051411918cef11912a051188176a116e904710e1b16d10db8f9d10ce1ec310b445041094c6c3105afeac103b2bf6102c0afa0fb7f2f80fa83c4e0f812a900f7983f50f6b3a320f3882430f2d224d0f25242b0e62efad0e2060880de3c6b80dd5ef0e0dbc8ad60dbc86a40db7a00a0dafa35b0d9470d50d7d93350d28bfdc0ceed2df0c8f8fae0c6a680a0c2ff2a20be45d6c0be385490bbfb28e0b7c4e350af129fc0a9ed4870a9218230a27df5f09d6c381099cf1d00935e1c2092553ec
  | 5, 2 => 0x1d9b67cf1d9998ed1d93bedd1d8ed4111d795b491d6b01561d6ac6a41d41fc761d2ffa051d2a2b4e1d1bb8261d1a58771d059f1f1c3e218e1c2f2ca31c01cdd81bbf27551af864b31ae4c6e51ade1e521a9c97461a82105d1a749d371a3fb7261a2642291a00182819e1d7791993ecc7195d11de195ba19d1939724f1932d761190f85b21903006a18ed339c18e848d018dea1dc178f167e1789e2ee17746a26172fbdb516e6d74716de8eb416d798c416b599cd169c41ef168a56a8167e16f31658483c163a483215ffde3c15dab27a15ce9c81156585c315231f5a14e0b4fc14d9ca7014ba439b1495a714147ca21714732e6c14390a691412610513bea271
  | 5, 3 => 0x2703204026cf816626c65960269a6d5e26828970262c23dc262b12b026198b9e25ef2e3425d5c2eb25a9f5f825826ef3256dec5a254a09ad250324b124eaf54e24a9b954244ddf5e24233c5b2399e48a239104242375690e23708f742315683422ff1e5d22fc112422e375f822cbf1f522a98a43229bde5f226bb9a92253b8b0222d2bc322094a8b220256a921ca263b2197108521664c87215bed4a2152c2a221394d8b21128b9c20f75b5a20f4f61620cce0472083005a207d63962079e9312049e0b8203a2c2b202873352012dee11ffca32d1ff5872e1fec9ea41fc70c141fc37ff61fa0072b1f87832b1f06bf6b1f009b131eaa6db41e6f1d7b1e29996e
  | 5, 4 => 0x3058c0653055753d3052c7e9301ff0712fbb95322fb5b4b12f7745ae2f6f14e72f5edb232edb52a32e30d4252df3d72a2df173052ddc7acf2dd3b0c72daa50022d95a6d62d6cede02d5221432d40990a2cf8702f2cd7a5042cd656902cd4fb9f2c8a426a2c7466fb2be61b3c2bdc6d1a2bdbbb152bce28e12bc438932b74ada12b41de432b0d419d2af1dbac2af041a62aeeebb52ac2e44e2ab420572a81371f2a75b3bc2a3e78f42a25a1182a24ac592a10d2a929d6dfe129b13d0629acad442986c81e294708c5292639f42908444928cf55fd28be973528b8edb7287715412860e3f2281b66d42811473c27f57e6227f4bb4c27b20afd27717422271c0af9
  | 5, 5 => 0x38e1f44f38d17c2b38c5fb8638b0b1f23893d1623882791f387ed2f3385fc285382e59893804c23c37e7076937e0ef8137c9d8cf377d0ba43738c8fc36e8322c36b48a2a36a75b37369cb653369a03a83635d49735e5d4e335e098fc35dbd3b535bdf35535b53dc735a90238356243c9355b3b9c355a3f8f353e9fae350e620b34ff4d9c34cd8b4b349c22aa348f7f2d348b3214346b24743460a2d13435728c343038db3415c6bc33bb87563387ccc5336a647633593f693309e7f532f5c88c32a343cb32905c96323f48cf31cb3db9319e6e00316f0b9b315242993146f45731066b1730ee74cb30cbe07c309c702a3098a7a130843acc30790782305a5ddd
  | 5, 6 => 0x42c944d942692cb7424b954c41eccbc241ac7d964195fe3641676f024151da4c413175d04114ea4140ff4cb940fae40140d5c5d340af250440580065401014763fe514ea3fb6e1623f7dbf8b3f7734563f557e913f48fa0f3f447f863eb96c723ea7992d3e7307f63e34a48a3e275b273ddade863d796d1d3d6abc863d6a6bde3d6044f63d5d806d3d59fd5a3d45870e3d362a9f3d268b813d03a79b3cb0bb203ca52f1e3c8aadd03c87789d3c5ea9663c585c8b3c1dc3373c0eb80e3beae5fe3b3045fb3b2fc5ef3b1828e53b03197d3ae911df3ae393553aa761f83aa243643a9a58ff3a3fdc9e3a0d2d5f39d5d0ac396382223957c87e3918baac38e80502
  | 5, 7 => 0x4c90df3d4c78dc1e4c0777b84bd88e9d4bd252364bcfdd154bc1fa4c4b9a13a24b6f44bd4b6c7b0d4b56c3dd4b51d9114b46f0b24b3e7ce04b3cfb964b367c5a4b31b3d74b1d9a554affe19c4aee035f4a718d064a68bb704a5d6e934a1021ad49aa6efd498591be4919086e48f4880a48d5c2c7489bf11647f2fc0b47c02e22476781d1475281cd474ff06447424a364740b1e14732a8f046eacb6646e501f346c37d5746c276fb4684d0d54656d159462fc52f462a2a5a4618114d46073f5146024e7745ecefed455c568f455665ca45492157452dd6fb45003c4344a77b0d44a5e0ed44920245447fdc734447ae564426e43d43f18ef843b9e73842cb120c
  | 5, 8 => 0x56c5eb5c56a15ecf56864f1c5682a4bb55f3d46d55e5d68d55c1b5b755a79284559bd297558775be557ba2615545d1d354dbb4e454d6aa0e548d40e65485cacc546fa0ed542fa957540ce6b35346aa805325a3095310c1ed5300150a528a4b3b5205b3f851bbdbbf51b63498518d6b4f518c985251042cd050cd2aad50c3a06450ae1bbf50aa3b7a5076c93b50434ebe502fe964501631724fe0b0b34fae1cf24f6cd6a04f5a5bb44f4bea294f4337e44f2f846c4eaedbd34e9b2bc44e6a39784e6253334e6125a44e4335134e3e7f484e24dc4f4df9fd2c4def34be4d9404604d7f81104d69bcbb4d5c601a4d4e38404d0522bd4cf91bfc4cf69ca44cc97827
  | 5, 9 => 0x6294f66f628acc2c626a2d9462697a54621b66bf61e2753e619adda561522874614757af6145574c608aa5d46051c1e8603d4ddc603938155ff654bb5fdd95825f4cbe1b5f4090245f32447a5f23304a5e4a2fb15df0df425dda99f75dd646e05dc0b3195da12ae25d70589f5d6b6dd35d4e33cf5c8091a95c7be4695c6c3a955c52ff2c5c2c09995c2a66c35be575da5b2f8bbf5aee4f3a5ac537665a82c9205a4a35135a4708c05a3ab9d05a0550e5598f40cb598eb693593eb66c593620db592e034459261f81591e992e58c3bd3f589f88a7589808915888a78f5859ef635841d02f5821dcde5807fe7e575e0d34574a00f1574046525722f9d85709be00
  | 5, 10 => 0x6db550806d7ce4086d6ced206d186a206d14a57a6cfadccd6ce63a986cd739f56cccf6586c9a44756c18dd1c6bfb29a36bf218986bb9c79b6b6be00d6b3c3e996b254fb36b00f3086ae111526ad09ef86ab091766a8d10fd6a5b304c6a40dd896a4084ac69fd04f669cc9b3f69cb7c4969b78ab9696691be692d3cc668d60ea468d3848068b61b0c68aac3d46899b2cf68719e19685fd68b681424566806c50167bd8293679aee0e67143bbb668dba196659dae166484b3c662d86e86560cf946551e3f565188ae464f44b3164ab6b9c647b2ffa644cb143643bdc2a6403955063e127f563b5c28c63767e4c62d0424562c92c5362c73a6662afd9a962ac7ec5
  | 5, 11 => 0x76a6f2ed7697a14d763d172c75f1962675e3984675db4fb375becae675a19d7d75913b0e7571053f756cde63752839b4751c7cd175105a43750ac3d874d30c5974c310407484984c747d759a74650d0a7461430f745158a173b8cd1373ae345873aa2f2d738a315a736e908173174d6c72e1f487729315ae72352f7e71fdff9971df85a371df331c71dc0a2971cf7c7271bb60ef71a325ef715ea48a715731eb71546271714e82a67106eb0d70caec6670924b2e70778bd6704b9525703d8e66703d8d15700823b76fde726c6fbdcf506fbd4e816f7596346f6cfdc96ed9173e6eab58dc6ea7c7856e67fb316e5ee75d6e3f9ba66e24da886e0726606de88ffb
  | 5, 12 => 0x80d5da4680cad57e80b0176b8088678d8071f8738050d992804f83a1800976317fb6138e7f5baad87f382c117ed7a67c7eb3c24b7e9d8cbd7e7cbed17e5fea447e47f9557e30c5427dc42c327da707077d7629697d72073c7d0a11ae7c9d54fb7c8e1ee57c882c217c845a7d7c6735be7c2d91247c0f114a7bee8a7e7bd911b67bccf8cc7b77141a7b43de997b2a62617b1cc27d7aecbf2a7acce3327a873ff27a58040a7a33a75f7a3223ef7a2ec53579e345cd79aceaf179715e36793c78257928344578ef740f78c8c1117854bdc0784b9524783492067810c3237801950377c33c6177a01c55776f80417766c8287753e483771adf5077062fd076e3448f
  | 5, 13 => 0x8921a23c88f8e66888ed998488b532b688a54dd58884cad28878693b8854ec43883f737b87e214c487cc16fc87c9e39987bb5834877e497b876e7b37875f9e6c8759805b874a71048719c605870e083b86f4177c868aded186431393861533ad85e9caac85d23bc385b2a79685a6dfa285972e5d8587a68e857160bf853ca85885378f0e85164c9d84f2e7ad84d4a58184bd39b4847e04f58478f1b38441b93e84409d8383cd507783c2ec5183bd106a8399e02a833fd5168326b340831ffd5a831300fc82f63ec282d5c4b682d4731682cb632782b7807f82aa407e824bec8d81f8d22381e036f781989f5e819390cd818f83b580fae4e780dfe25880d625bd
  | 5, 14 => 0x9245b553923cc22591dcf4d591c45f66919d30bc919859b691434a0890fcbc9090be98c490958dd7908582799075958f9008da148ffae1398fd048e28fbce6fa8fbbc3c48f867e048f4780bc8ef934e88ee7445a8ed6d17a8eb0aeb68eaf431b8e35e5068e24b6c48de8cc398ddbb4038ddae9448dd142508dc931968db406bd8d7eec578d7d9de38d6c58bf8d68c8a58d162bd98cde14a48ca8ddc08c7c4eab8c6e553a8c6bdf208c5e07ce8bcca44d8bbae0788b9788f98b929e2d8b77db648b4211188b2a03508b1bebc08b05d7708ae92c2b8a9f379a8a9c06ef8a88cfe58a42a6f88a3e9f4289dbd341899c08d7899ad29d8950959a89409859893e7ae0
  | 5, 15 => 0x9a9a07819a6137be9a2c86ee9a11fa2699dd6bba9970388c992b6b7b990f725098fb09d6988e4ebc9846d49f98465a7d983d2dab982452f7980dc08497eb23e597cf08c697ae2fa897a3bd98979dde0e979724659758a7fa97393e35972b49bc970ee74596ffa62d96da11df969ade589667996496615042965d0c7a964765fe961a9013960467d69601fc7395f5585f95f2c4f695efeff195e0d62995da54649594b1119592d64095807f8d956870619555d814952d84f8949861fc94649efa945f04c8944b4dba9432c461938e4bc99387f313936c90fd9352764a9351870992f8097f92c07c28928174859279eafa92776726926bfbbd924d9c7592473095
  | 5, 16 => 0xa2dded46a2c27d31a2845312a2822732a269df26a25f8e54a258083ca2494682a236900aa22be5fda210f606a2035ab6a1f9219fa1f436d3a1d06418a1c19de8a1b428dca1a0e4a1a19eb014a10df591a10649c2a1050649a0c89a53a0b75bc9a074ef02a067309aa04e9b4b9ff8b2ef9fb2a57e9f8f36e59f4cdf489f0559399eaeb8c19e96ae629e7e13369e7a808a9e45bb0e9e367b9d9e0863d19dc023059d9fe5119d6fc8f59d0d9d9b9d098c519d079c7a9d03f6a79d0005a59ced5fe09ce920829cd7e7189cbc28c69c79a0d59c64f7779c4d33159c2f7d309b8b010e9b6f75cd9b41a0529b3daacc9b3834b99b1a84369ae3e8cc9ac80dcf9abdaafe
  | 5, 17 => 0xad7e0401ad791935ad6da70bad63e25cacf762b0accb79afac87f557ac772468ac49957eac24cd1dac11f89babf5954babb9407dab954ab2ab905fe6ab7f4411ab759d1dab565311ab326613ab3257b1aaf4a897aaf117deaa08b27ea99a8f05a93b8917a897ce4fa8860ce2a83fa4ada7ff474ca7af5e17a76625afa759f3f6a74832bda7352ac6a7277c67a71550b8a70a29ada6fe13c8a6f23cd6a6dc7b81a6d91a4fa6cf7934a6cc86e1a688a08aa6800c0ea66f52c2a640d54ca5f068aaa5eb7ddea5e78c65a5cbaf49a5c919e2a58a7978a5894032a5860be7a53c8a08a4cd46c4a45b54b6a445df20a4140be6a4105ff6a3711472a30fd076a2f7c798
  | 5, 18 => 0xb7bdb280b7b86075b7b2ee1cb7a9b469b7634e0bb755253db6ca632db68a4ec4b6820d2db668fd0ab65ace33b645556bb5c86647b5b62cdab5a724e5b57af67cb552fd2eb55163dcb527552eb5058be7b4de47eeb4a9ac4fb4a888c2b49aadc5b47a33c7b46aa33fb34f48c2b3487eb5b340b565b31d9618b319ff4bb310aa4eb3082e40b2f9fbd7b2f301d6b2c054b4b2ac420db2a3dd4cb24c9dceb2107fccb197cf92b19242abb19214f4b18fe8fcb179608bb1499095b1342ec4b0fce107b075012cb043c4f8b025cf52b010568ab0101bebafbdf924aebf4213ae9fcc4dae7def00ae761a3eae5f5ab6ae5a1c45ae335bf7ae1a46bfadfd30f1ad84b975
  | 5, 19 => 0xc155cd02c14aebd3c13baa03c1161de2c0fe225cc0ca83e9c0a03c2cc0447985c03451a2c029ab98c005eb9fc003e921bfd040cabfcef5f8bf8d17f3bf8cf89ebf3f03b7bf2582a5bed20191bebda37ebeb38962bea96116be251f1ebe01a4e6bdf53876bde7287ebda370fcbd41608fbd3fa096bd1e8435bd158f5ebcec778abce777c6bcb91070bcb88929bcb6816ebca2df68bc73d320bc6e8f66bc4af4cebc2a1707bc254964bc03baedbbff9ab9bb185cc9bb0ab1c1baee5013bae3974dba5d2546ba0da534b9e573e4b9cd3d68b9cbe278b9cb3344b93a9026b90136b6b8f9d63bb8d98466b8c2e8eab8ad7f39b8755722b80a1764b7ec09bbb7e78da5
  | 5, 20 => 0xcd5888fbcd4c8fd7cd1ac15ccd19dcd5ccc8eefccc8a6952cbf2dbcecb72cf32cb57fdbbcb50eaf2cb2ab6e6cb28e019caeed997cab064e0caaf166cca9bbd7dca55fbc5ca3d6618ca1aeb06c9936b82c965b441c937efe0c92249cbc9068fe8c8ff8727c8e55ee7c8d6c0e0c8d6b27ec8717483c85313d9c83b68bac81f49fac813795cc7f3b449c7d02735c7af3e81c6f8458ac6c8e2dfc6b6768ac69134bfc652b378c5a0bc33c59c8622c599f085c57a8edcc5769d1cc54c2219c535ef32c4fb1a9ec4f8b4ddc4bce472c4573584c4300942c413ad8fc353c618c346ac36c33d36f0c2ec9da0c28568a4c21fe8aec1d01f48c1a20377c183ea12c17f5225
  | 5, 21 => 0xd75cce08d75a51cbd6c76f17d6ae20bad63f1363d634f047d61a96fad6169237d6028c9dd5bfc745d59a6537d581b7a4d5620d4dd555cb80d53e8d90d5218509d503671cd4defac6d4d3708ad4c0c6c7d48eede0d468a389d4601466d459d9bfd42d2643d3bb1c89d3af3fd6d3a02b02d38e3526d36cc114d36b7282d3621b0ad34287d0d3011eefd2f8aa72d2e49aafd2ce36d3d2a19f05d28c9502d2867a6fd276c3c5d25e0e47d25d4ff0d2422f7ad21f51f7d1fba9c4d1cf1f7dd18fd6add1773c20d15bff66d15bca1bd131f07dd0b6f93bd00ca78ecff0f89bcfa1da8dcf772ddccf503e2ecf3c2a5fced6efc8ceb1e2f6ce2e3519cdbfb173cd7e04c3
  | 5, 22 => 0xe0c609b9e090f86de0580566e04e7595dffc9edbdfd113afdf662fe0df332520df2a9a28df147c1edf009a85de0051daddfb9ed0dde8d452ddaab533dd780f48dd5061ecdced4038dcd025a5dcc9f9a2dc7f442edc078996dc02d297dbe85d2edbd0fff0db8c67d2db8b834bdb70220adb6c606cdb07e93fdaef8b3adae18d5ddaaec096da85435ada80909dda7cb18ada7b5f73da6b1fe8da5bd22ada537008da499a3bd9fc28ebd9c9a431d9bcaa44d9b42b69d99fdf10d986f86ed9633a82d903c2e5d8e8d10dd8d3c869d8af0c8ed884918bd87318dbd85cf002d854fe22d8323b7ed8083e3fd7fa091cd7bafc23d7b87b32d7b0afd5d794942dd7766248
  | 5, 23 => 0xe8b1101ce83f6d4fe83b3bdfe80f1eebe8067cc0e78cb5d6e7661684e7653696e70e0fe7e6fe4692e6f02eeee6cb31f4e6c6a498e6b78388e6a3e1f4e68f825fe6742d63e64b72b9e64a2fcde5e3efabe5c42ea4e5c296c6e5aaba0ee59f57d4e597b23ee55cd9d3e5292aa5e50e0be0e50916fee4e2f30fe4d0671ae4caae8fe4bf5b63e49990a6e46f7484e46836a8e402ea36e3cd2715e3cbb7b2e3b0aa6ae3918820e35187d1e3489015e3451700e33fb3c4e32f9e38e321e133e2da49ffe28aa149e24d6482e20ecfbce1ed99ffe1d217a2e1c8b963e1bf96cce19ee6d7e190c29ee150b729e148ad8ce1396bbce11ef245e0f820e5e0f33619e0cf635e
  | 5, 24 => 0xf0026914ef924ed6ef493bb6ef102f1cef102adceef273bfeed42203eed23d48ee65d977ee37a30dee2db2ecee04ae3eee00b23fedf3e471edef1a14ede604ffedcfccbcedc88810edbec91dedbd732cedba53f4edb9de51edb37799ed6e989ded57a0a5ecfa83f3ecf0a546ecd5745becc5394decc34713ecb89817ec6ca651ec2b8227ec232a31ec084871eb956ce6eb955f74eb7972cceb735b7feb60b92eeae9ee4bead0603ceaaf7c8aeaadadfeeaa112ceea9fa95fea9f4a69ea58f01aea46da05ea2f76c3ea18acbfea04092de9f4eed3e9ce2205e9a89cf1e99f107be994e0d7e986245fe95c7a09e957ad7ee9578f3de939e943e928b7ace8ee5800
  | 5, 25 => 0xf88a61d5f81fc89cf80d2725f8083c59f7f7cad5f7de6ad3f7a7a401f6f43cdcf6d32e34f6cbef38f69be126f6782336f66d5357f66a53faf6678070f632af3ff630161df627c6e0f61a9dc8f60e5294f5bdf102f56d0fdef519062ef50128d5f500f331f4da5d5ff486daccf436bbf7f42acc85f4289207f3f2b1a4f3dafe7ff3c398d9f39aeafff39a7593f398ece6f3521ca4f32e181df308f2f9f2fe6c09f2ef1263f2ee77e8f2ecd598f2843c28f26d34e9f23fb4abf1e303e8f19d343af17add24f17a083cf15b797df14485cff1385405f0f24b23f0e324a5f0cc9062f0c0b67ef0bf849cf0642e4df05f4381f054d6b3f03b70c6f0354225f002f427
  | 5, 26 => 0xfffc916fffc422c2ffacf1c7ff63f199ff560014ff02094ffee8feb7fedd8bbafe96b7e0fe46eaa6fe3620d5fe0fd99afe08e54afdf1981bfde689cbfd4f77d8fd37faa6fd1cb711fcd77fedfcb0857bfc93b9f8fc7258b5fc5d8cbefc1d72a4fc0b271dfbd8b3b9fbbcf22efbb00253fb57f2b4fad88e56fac1ce00fa71191ff9e58821f9ba6bfdf9b6b9a3f9333df7f8c33da4f88ed988f88d4e8f
  | 6, 0 => 0x117a6ebe1162bb26110e5d16108d6dfb107e9cd91073d4a310645627104edd5f1032ba230ff961120f1d4f220ee46b7e0ec4739d0e7799c10e239eb20dd5ef0e0d8bff020cfc97570cee109c0cdc55ab0cb26ec30cb0c0710c6db15d0c6a680a0c1f0e000bbdcae60b9a8fd50b3298160b1211600a4423ee0a3b9de90a2d944909d6c38109252d2c08b8aa74089f33cb0889bb0307ca88f706fc084b068b880005fd5b9805963a6905314f570521868c04c8704804971f27040f9ee50298d1d7025ceb710232bda8021bc785020c917501f8b0d301f2afb10170127f0143c501010f494e00f5e29e00f0f7d200d2cec200cd251700c6acbb00bf5a2e00ab1040
  | 6, 1 => 0x216e0155216351582152c2a22151742e20e67c2620cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891f656e7a1e3fc1051e29996e1e268b4a1e19c6431dc4750a1d96888e1d8ed4111d793c9f1d51ade61cbeb3591babc2941b27ec1c1abf489a1ab8ea191a9ea57e1a8c5d501a6b01df1a44c5b719421b8b18cba8c41824b7dc182129ae18195e9a17a1d4e01789e2ee173d374316e6d74716d798c416be2ba416a993be16a8496116a29913162b8936157dfcbb14ba503713d3d5aa13d2224a13b45aae137a88fd1318f67212f56ad91252c7fe12518a1a123d766411f189ee11cf275211bc967a
  | 6, 2 => 0x317830773155c7bc30f9371a30da0ebd30cbe07c305e65283058c06530426352303dcaf1302f7f702ff722cb2f7ab1342e5ce8c32e33539c2dd3b0c72d85d3ab2d2b4a3a2d15b2c82c7a8afd2c79758c2c6225072c08f66c2bf829422b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a7002102a25a11829a703d029999734299687c829504b02293ab39028f9ea3a28b66c2d2844556e27f476ae27b687b82783a867271c0af926c4925a26198b9e25d677f7255e3d8d255d20cc253d100a24de895924d092db24b442f72458c7552427675d241d4e5323c76841237d110b23625cbf233e2fb223068a012284770821fac65c21bdd8fa21929846
  | 6, 3 => 0x40f7b01940cf7f42404afab3401014763faa0f863f904bf93f3fdaf63f08f0b43ef8d7bc3e3740d13e275b273e1787fc3e0563833dc3e2e03d624ab33c9f70d03c87552c3c118eb43beae5fe3bca0a203bb48dc83b4b41b53aca590b3ab4eac63a8189a339a906a33963822239084ce838f8099238ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e336e93c0f3635668a3626a5f9361062af35f3c47c359a0ff73542839335092c4e34ee3c5034c92e343499b06f348b321433efb1fa33cfe40333ab47e93399ddb3337bd49d335c07e333476ffd33201ef332fa1c9832e91e7332dbd398328c7aad3237c454323545cd3222731331c97665
  | 6, 4 => 0x5040efe94f161cee4ec2265e4e2b8c134e160cb64e0334ef4def34be4dbd02604cd50d014c94ff0a4c6f61cd4c2c42b44c0b7e384c06b8254bc1fa4c4bbb63f04bb7b2f94b238a544a3cd3554a3abaf44a1f669f4a13515249f6935349f314bd49aa6efd49a63be64964c3174926913c4919086e490ff18948f3301948509f2348476cbe47f8152347ce360e47cd49bb4769b00847262b3a470a126f46e95f6c46e268c9468a39f0467a579345ecefed455ae2854554486c45061d5f44a77b0d445a49b84426e43d4421c37643839dd5437ad2c4435117054318d0d442d74538425f623e422a5d574203767241b38e97416bc30e4136a7ba4131bcee4114ea41
  | 6, 5 => 0x626c9aee6244243961f8bec461ae9954613ba46160f571d2608d6d446059882c6058469f6051c1e8605073746018af035fa7d13f5f8f9c1d5f4cbe1b5ecc520e5ea5d7675e6e6bde5e4e28745e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5c04c5af5acdc93c5ab5643b5a9fccc95a2630c359f055ac59e8706d59cc82f1598f40cb591f854a58f343c758e8093e58c48c985800af9356d2657456b6aa0b56a42bcf566162e9561c13c355e5d68d55a748a75597d1b054ebfe0954d31b0053d9c15753a382e3532813f15283cb5c51940cc751554ac751362ac9511376e150c8629350b4682e509dca56507949fc5076c93b506dc0425063bd81
  | 6, 6 => 0x77255e1c77161f997608388a75e3984675cfafc575a50a60758f9198755bad6474cc0a5b74cbf7307484984c738a315a733b9f8972b5b2607235adef720dae277202970771dc8eb77189da487147ddb070caec667094e4686fde726c6fbdcf506fbc80dc6f222de16efccbdb6e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716d15c5bb6c6028536bd916aa6b61244d6af728886a7a24be6a154a5669312ed568d384806899b2cf6833eab168085fc3673363ea672bcafc66846b486645b3a5662d86e86628f90d65cf800f65b5203965a14d3b6551e3f565440bea65188ae46513560f64f44b31648dba396424cfef6403955063cf922162a9da60
  | 6, 7 => 0x89917c1f896d46be893bd29b88a54dd588a158da8854ec43871e73af86c24e33868fea9e865812738654e0008533794e851cbea085164c9d84b43a9184a986b684941f588438049883cd53da82f63ec28285997581e036f781a360e581989f5e819149778115ff068050d992804f83a1804e352d800c08e37fc9e4ab7f49f9f97ed86a567ebdc4967e6820437df672ba7dcd5ae67d934e117d483bb77ced3f907c8343cb7c70acdb7c4e6ee57c45ad7e7c26f14c7c12c6ab7bee8a7e7b3afd9f7b301d977ae1cc027acd31b57a6335f07a3e34e07a1b738279a4473e793c7825793b9221793b0ec878ed8fab78e5caf77826769477c869c377bc7acf77334466
  | 6, 8 => 0x9a14481b99a208f79949cbf999330d2b98c33da398c0fff498a7e00398995e8e98758bd3978f8c23977fb57d96d76d9f96a2744c961f70ec960124e295fd810195efeff195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139329d65f9306df0192f1772992b159669281748592808503926bdd139242e69f9186531290d6153c901a8c9090127627900c538b8f4780bc8ee8e5178eb607618eab8a668e2d73338dc125a48d8a8fee8d5e72bd8d13ca228ca123a68c2ce74c8c2983ba8c0f4c408bd40c478b9539878b5ee6068b5e8acf8af4ea418aba63368a9f379a8a3e9f4289fb9d2b89b7e9ab899b077d
  | 6, 9 => 0xab7f4411ab759d1daaca9169aab824efa9a272cca98c50e3a9578f43a9399454a7fcc245a792c680a732e9f7a727e641a6efb4ada66b02e7a60b22fda5e78c65a5499956a547fd17a4ce7f55a49b422ba4656b12a34c9010a33b3f73a264a4c8a2421a9da228bd1ea1f436d3a1b428dca19e916aa1537116a138e8c2a137a000a0da3fd3a0b75bc9a06b3019a05598a7a04e9b4b9fa82ea49f7e838f9f58456f9f4d40e79f47bbb29ee135369e7a808a9e45bb0e9dcdfd5f9d6fc8f59d60278a9d3c54cf9d2d330c9ced5fe09cec116c9cd7c86e9cc9eb919c467e799c296cd39ba29a059b4019af9b1a84369ac7edde9ab8b7ce9a8677eb9a2c86ee9a26709e
  | 6, 10 => 0xc1c7ad75c17f5225c167c752c11f18b5c0913df2c09048bdc05c9a54c021465fc0162ac8c003e921bf8b44f0bdc03678bdbcc3dcbdb3e450bd27e8bbbd1e4c92bc67b668bc4af4cebc2f4f9abc2d8309bc1b571dbbe6bb7ebbe597f1bb8024b6bb1d02e4b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7634e0bb74b3e38b74203acb69ef75fb65ace33b65a9a98b6245d62b5eea7e8b4b799afb43a8cbdb4368c92b3f83c3eb3df80e7b2c3e744b193d19cb190acfcb1679528b0e3d783b030705fb025cf52b01eb719b010568ab01037e0afa94676af455a95aed4c7cdadbee75dadb5adc4acc109e7ac0611deabd1ce00abadfb45aba19132
  | 6, 11 => 0xd4a036c4d4823c91d3c8b82fd36cc114d295d5b1d2869fc0d27b6f78d228d5a5d1fce127d1f6bef8d18fd6add14559c6d131f07dd0fa61ccd0bfbff8cffc5625cff0f89bcfab6502cf48df1fcf3c2a5fcf14380ccee2f620ce5e7691ce0cb97dcd974070cd28d144cd10d5feccae141fcc898f34cc35c40ccc3398d0cb54035dcaf3b50fcaeed997cadffcb6caae8294ca9bbd7dca821623ca5cc39cca063748c9b9ab2ec927175ac9202378c8fa9c71c86faa3fc81ab465c756012ec74e1866c730abb0c71353fdc5d77093c5c14d79c5906acac5622e4dc55711b9c5475b0fc532d206c4cc410ec4421c25c33703dec300d66fc25502c8c216fef1c200fca8
  | 6, 12 => 0xe4bbaa12e47e11c5e4716d0fe3ce87efe3b4f0e8e36a6108e3451700e334c597e30e0f1fe2da49ffe27d7739e26f020fe1c42e7fe194e30de1933521e16a1d4de148ad8ce1077c27e0f820e5e0f33619e090f86de08f6067df1ac6fddeee27ecde15aa77de00f521dde8d452dde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcaa4c93dc657821dc2d1153dbf59c9cdbcd980cdbacb6aadb8b834bdb44c7a0db399693dafbf2fedab80af6daa1994bda8c0862da86b7b4d9c9a431d94ee17bd8e0665fd8d3399bd8b486f5d8af0c8ed866a9d9d801bec7d78e28cad74d68bcd62ae13dd5bfeeb8d541c232d52d5ae1d5067746d4d32304d4c31f21
  | 6, 13 => 0xf78bea83f76d0a1af6fa4ecdf6a2d07af69b10b1f6782336f62e76c6f5ef3d0af566c459f50128d5f48b452bf365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f24db3b8f226975ef2184e9af1b57346f1365899f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef05f4381f002dfd9f0026914efee9e34efa6e514ef860791ef0e13f6ee4d150fee2bd2d8edb739eced80b709ed750da2ecb4ad0aec8750edec2db48eeafad8feeaddbe6fea351cafea18acbfea0da6b3e9e711a8e97bcb6ae909a3aee8f85e2ae8e3d4aae8a17212e8937318e766eb92e6cbbc2ce6c6a498e6a496e0e6a3e1f4e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966a
  | 6, 14 => 0xfffbb9aaffd2a1d6ffc22430ff63f199fe40c84dfda0718afd54fe89fd2be6b5fcf7cf8afcd77fedfc20ba72fbdf5e92fbd1083dfb579f69fa9f5b04fa5861d4fa2d8d55fa0a7bdbfa0265aef9ba6bfdf979ff51f91bc0fbf8dd09adf8d00aecf8c7eac5f85def00f80d7f7af7f7cad5f7d55f41
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da82f63ec2804f83a1804e352d75e3984675a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc0000
  | 0, 2 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0xaa000000aa000000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 4 => 0xf000f000f000f000000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa22aa22aa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00000000
  | 0, 5 => 0x30303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff33ff33ff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 0, 6 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a2a2a2a2a0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000505050505050505
  | 0, 7 => 0xf0f0f0f3f3f3f3f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 8 => 0x30303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff
  | 0, 9 => 0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300330033003300
  | 0, 10 => 0x55555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044444444cccccccc0000000000000000000000000000000000000000000000004444444444444444
  | 0, 11 => 0x888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff
  | 0, 12 => 0xa0a0a0a080808080000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088aa88aa88aa88aa00000000000000000000000000000000000000000000000088888888cccccccc0000000000000000000000000000000000000000000000008888888888888888
  | 0, 13 => 0xaa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0088008800000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 14 => 0xaaaa0000aa000000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000088000000000000000000000000000000000000000000000000000000aaaa000080800000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 15 => 0xaaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffffffff000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 0 => 0xaaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000aaaa888800000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800
  | 1, 1 => 0xaaaaaa00aa88aa00000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa8080000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a8a8a0a0
  | 1, 2 => 0xaaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa8800000000000000000000000000000000000000000000000000aaaaaa00aaaa0000
  | 1, 3 => 0xaaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a
  | 1, 4 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 1, 5 => 0xaaaaaaaacccccccc000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 6 => 0xaaaabbbbaaaabbbb000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee
  | 1, 7 => 0xaaaaffffbbbbffff000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee
  | 1, 8 => 0xbbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaaaffffffffffff
  | 1, 9 => 0xc0c0c0c0c000c000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c0c000c0c0c000000000000000000000000000000000000000000000000000c0c08080c0c08080000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c080c080c080c080000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000c0000000c0000000
  | 1, 10 => 0xc0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c8c0c8c0c8c0c8000000000000000000000000000000000000000000000000c0c0ffffc0c0ffff000000000000000000000000000000000000000000000000c0c0f0f0c0c0f0f0000000000000000000000000000000000000000000000000c0c0ccccc0c0cccc000000000000000000000000000000000000000000000000c0c0c0c0cccccccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c00000
  | 1, 11 => 0xc8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000c800c800c800c800000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0ffc0ffc0ffc0ff000000000000000000000000000000000000000000000000c0f0f0f0c0f0f0f0000000000000000000000000000000000000000000000000c0f0c0f0c0f0c0f0000000000000000000000000000000000000000000000000c0eac0eac0eac0ea
  | 1, 12 => 0xcacacacacacacaca000000000000000000000000000000000000000000000000c8fac8fac8fac8fa000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c8c8c0c0c8c8c0c0000000000000000000000000000000000000000000000000c8c8c0c0c0c0c0c0000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000c8c80000c8c80000
  | 1, 13 => 0xcc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000000000000000000000000000000000000000000000000000cc00cc00c000c000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc00c000cc00c000000000000000000000000000000000000000000000000000cc008800cc008800000000000000000000000000000000000000000000000000cc000000cc000000
  | 1, 14 => 0xcc880000cc880000000000000000000000000000000000000000000000000000cc80cc80cc80cc80000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc08cc08cc08cc08000000000000000000000000000000000000000000000000cc00ffffcc00ffff000000000000000000000000000000000000000000000000cc00ff00cc00ff00000000000000000000000000000000000000000000000000cc00cccccc00cccc
  | 1, 15 => 0xccc0c0c0ccc0c0c0000000000000000000000000000000000000000000000000ccc00000ccc00000000000000000000000000000000000000000000000000000ccaaccaaccaaccaa000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000cc88cc00cc88cc00000000000000000000000000000000000000000000000000cc88cc00cc00cc00000000000000000000000000000000000000000000000000cc888888cc888888
  | 2, 0 => 0xcccc0000c0c00000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc80000ccc80000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0ccc0cc00cc00000000000000000000000000000000000000000000000000ccc0ccc0c0c0c0c0000000000000000000000000000000000000000000000000ccc0cc00ccc0cc00
  | 2, 1 => 0xcccc8800cccc8800000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc0000cc000000
  | 2, 2 => 0xcccccc00cc00cc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000ccccc000ccccc000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc8888cccc0000
  | 2, 3 => 0xccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000
  | 2, 4 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0
  | 2, 5 => 0xccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 2, 6 => 0xcccfcccfcccfcccf000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffffcccccccc000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000cccccfcfcccccfcf
  | 2, 7 => 0xccffccffccffccff000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccff00ffccff00ff000000000000000000000000000000000000000000000000ccff0000ccff0000000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000ccddccddccddccdd
  | 2, 8 => 0xcf8acf8acf8acf8a000000000000000000000000000000000000000000000000cf0fcf0fcf0fcf0f000000000000000000000000000000000000000000000000cf00ff00cf00ff00000000000000000000000000000000000000000000000000cf00cf00cf00cf00000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ce0ace0ace0ace0a000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ccffffffccffffff
  | 2, 9 => 0xcfff0000cfff0000000000000000000000000000000000000000000000000000cfcfffffcfcfffff000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcfcfcccccccc000000000000000000000000000000000000000000000000cfcfcccccfcfcccc000000000000000000000000000000000000000000000000cfcf0f0fcfcf0f0f000000000000000000000000000000000000000000000000cfcf0000cfcf0000000000000000000000000000000000000000000000000000cfcccfcccfcccfcc
  | 2, 10 => 0xeaea0000c0c00000000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000eaaaeaaac000c000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000cfffcfffcfffcfff
  | 2, 11 => 0xeaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeac0c0c0c0c0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaeaaaaac0c00000000000000000000000000000000000000000000000000000eaea0000eaea0000
  | 2, 12 => 0xeeaa0000eeaa0000000000000000000000000000000000000000000000000000eeaa0000cc000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac8c8c8c8
  | 2, 13 => 0xeeaaeeaacc88cc88000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaacc00cc00cc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeaaaaaacc000000
  | 2, 14 => 0xeeeeaaaacccc0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eeeaeeeaccc0ccc0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 2, 15 => 0xf0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 3, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f050f050f050f050000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000c000c000000000000000000000000000000000000000000000000000f000f00000000000
  | 3, 1 => 0xf0f0f000f0c0f000000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000f0f0f000c0c0c000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f00000c0c00000
  | 3, 2 => 0xf0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f0c000000000000000000000000000000000000000000000000000f0f0f000f0f00000
  | 3, 3 => 0xf0f0f0f0c0c0f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c000000000000000000000000000000000000000000000000000f0f0f0f0c0c08080000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000f0f0f0f0c080c080000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000f0f0f0f0c0000000
  | 3, 4 => 0xf0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0f0c0f0
  | 3, 5 => 0xf0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 3, 6 => 0xf0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0faf0faf2faf2fa000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0faf0faf0f0f0f0000000000000000000000000000000000000000000000000f0faf0fac0eac0ea000000000000000000000000000000000000000000000000f0faf0fac0c8c0c8000000000000000000000000000000000000000000000000f0faf0f0f0faf0f0000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 3, 7 => 0xfaaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f500f500f500f500000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 3, 8 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaeaaaeaaa000000000000000000000000000000000000000000000000faaafaaac888c888000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000
  | 3, 9 => 0xfafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000eaea0000000000000000000000000000000000000000000000000000fafa0000c8c80000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000fafa000000000000
  | 3, 10 => 0xfafaf0f000000000000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000fafac8c8c8c8c8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaeaeaaaaa000000000000000000000000000000000000000000000000fafaaaaac8c88888
  | 3, 11 => 0xfafaf0f0f8f8f0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0f0f00000000000000000000000000000000000000000000000000000fafaf0f0eaeac0c0000000000000000000000000000000000000000000000000fafaf0f0c8c8c0c0000000000000000000000000000000000000000000000000fafaf0f0c0c0c0c0000000000000000000000000000000000000000000000000fafaf0f0c0c00000000000000000000000000000000000000000000000000000fafaf0f0aaaa0000
  | 3, 12 => 0xfafafafac0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaf0fafafaf0000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 3, 13 => 0xfafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaeaeaaaaa000000000000000000000000000000000000000000000000fafafafaeaaaeaaa000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafac8c80000000000000000000000000000000000000000000000000000fafafafac800c800
  | 3, 14 => 0xfafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00
  | 3, 15 => 0xfcfc0000cccc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc00cc00cc00000000000000000000000000000000000000000000000000fafafffffafaffff
  | 4, 0 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 4, 1 => 0xff000000cc000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fefafefacc00cc00000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 4, 2 => 0xff00f000ff000000000000000000000000000000000000000000000000000000ff00f000fc00f000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ff00f000cc00c000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00cc00cc00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000
  | 4, 3 => 0xff00ff00c0000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ff00fc00cc00cc00000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00f000ff00c000
  | 4, 4 => 0xff00ff00cf00cf00000000000000000000000000000000000000000000000000ff00ff00cc00ff00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00cc00c000000000000000000000000000000000000000000000000000ff00ff00cc008800000000000000000000000000000000000000000000000000ff00ff00cc000000000000000000000000000000000000000000000000000000ff00ff00c800c800000000000000000000000000000000000000000000000000ff00ff00c000c000
  | 4, 5 => 0xff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 4, 6 => 0xff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff33ff33000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000
  | 4, 7 => 0xff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0aff0aff2aff2a000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff0aff0aff00ff00000000000000000000000000000000000000000000000000ff0aff0ace0ace0a000000000000000000000000000000000000000000000000ff0aff0acc08cc08000000000000000000000000000000000000000000000000ff0aff00ff0aff00
  | 4, 8 => 0xffaa0000ff000000000000000000000000000000000000000000000000000000ffaa0000eeaa0000000000000000000000000000000000000000000000000000ffaa0000cc880000000000000000000000000000000000000000000000000000ffaa0000aaaa0000000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55
  | 4, 9 => 0xffaacc88cc88cc88000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000ffaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ffaaaaaacc888888000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 4, 10 => 0xffaaff00cc00cc00000000000000000000000000000000000000000000000000ffaaff00cc000000000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000ffaaff0000000000000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaacc88ffaacc88
  | 4, 11 => 0xffaaffa0ffaaffa0000000000000000000000000000000000000000000000000ffaaff88ffaaff88000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff88ff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaff00ff000000000000000000000000000000000000000000000000000000ffaaff00eeaacc00000000000000000000000000000000000000000000000000ffaaff00cc88cc00
  | 4, 12 => 0xffaaffaaeeaaaaaa000000000000000000000000000000000000000000000000ffaaffaaeaaaeaaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaffaacc880000000000000000000000000000000000000000000000000000ffaaffaacc00cc00000000000000000000000000000000000000000000000000ffaaffaac080c080000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 4, 13 => 0xffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa
  | 4, 14 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0c0c0c0c0000000000000000000000000000000000000000000000000ffaaffffffaaffff000000000000000000000000000000000000000000000000ffaaffaaffffffff000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00
  | 4, 15 => 0xffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc
  | 5, 0 => 0xfff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffeaffeac0c0c0c0
  | 5, 1 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 5, 2 => 0xfffa0000fff00000000000000000000000000000000000000000000000000000fffa0000ffea0000000000000000000000000000000000000000000000000000fffa0000ffaa0000000000000000000000000000000000000000000000000000fffa0000ff000000000000000000000000000000000000000000000000000000fffa0000fefa0000000000000000000000000000000000000000000000000000fffa0000fafa0000000000000000000000000000000000000000000000000000fffa0000f0f00000000000000000000000000000000000000000000000000000fffa0000ccc80000
  | 5, 3 => 0xfffaff0000000000000000000000000000000000000000000000000000000000fffafafafffafafa000000000000000000000000000000000000000000000000fffafafa00000000000000000000000000000000000000000000000000000000fffaf0f0fffaf0f0000000000000000000000000000000000000000000000000fffaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fffaf0f000000000000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000fffa0000fffa0000
  | 5, 4 => 0xfffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffafff0fffafff0000000000000000000000000000000000000000000000000fffafff000000000000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffaffaa00000000000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000fffaff00ff00ff00
  | 5, 5 => 0xfffafffafff0fff0000000000000000000000000000000000000000000000000fffafffaffeaffea000000000000000000000000000000000000000000000000fffafffaffaaffaa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafefafefa000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaccc8ccc8
  | 5, 6 => 0xffff0000c0000000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffecccccccc000000000000000000000000000000000000000000000000fffe0000cccc0000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffafffafffafffa
  | 5, 7 => 0xffff0000cfcf0000000000000000000000000000000000000000000000000000ffff0000ccff0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000ccc00000000000000000000000000000000000000000000000000000ffff0000cc880000000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000ffff0000c8c80000000000000000000000000000000000000000000000000000ffff0000c0c00000
  | 5, 8 => 0xffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000eeee0000
  | 5, 9 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff3333000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000
  | 5, 10 => 0xffffaaaacccc8888000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 5, 11 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00cc00cc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa
  | 5, 12 => 0xfffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc
  | 5, 13 => 0xfffffafa00000000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffffc0c0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000fffff0f000000000
  | 5, 14 => 0xffffff00ffccff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000fffffafafffffafa
  | 5, 15 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ffffff00ffff0000
  | 6, 0 => 0xffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000f0f000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000
  | 6, 1 => 0xffffffffc0000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333
  | 6, 2 => 0xffffffffccc0ccc0000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000
  | 6, 3 => 0xffffffffcfcfcfcf000000000000000000000000000000000000000000000000ffffffffccffccff000000000000000000000000000000000000000000000000ffffffffccccffff000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffccccc0c0000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffffffffcccc0000
  | 6, 4 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 6, 5 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2b88c5d73b26a6604f02a59813ad631764eba951aa3c0a90608eb5959aa3c0a98604ebda99823b262075ceb5889de3b2654664eb596d9b3c0a93604eb3a99823
  | 3, 0, 0 => 0xb26a66092a4ad6648c5aa4a9a986092a4b2621795aa4b26a68c59e4ba225624aa4b261d6649b4bd210678aa4c0a908c5aa4c0aba975aa4c0a968c59e4c0abd96daa4b26a6608d14ad6226a89c4ad6226a8784c0a98609054
  | 3, 0, 1 => 0xc0a98608ee4c4ac98c5d74c0ac9895de4b26a6609094c62b596daa4ba21b624aa4b261d664954c0ac98f19e4c0ac9881e04b26608c5994ae220658aa4c0ac995daa4ad63166c724c0ac98c5b24c0a98608c94a521d6a92a4
  | 3, 0, 2 => 0xae2718c5964b26a6608e54ad6317a5aa4ad631660aa4ae2317d9964b26b4a99824ad61f6a8aa4b26206589a4ade1d6a8aa4c0a98609034c0ac9895b54c0ac98e5aa4ae231658954b261d829aa4c0ab88c5de4ae231659614
  | 3, 0, 3 => 0xb269f6092a4bd20f6a8aa4bd2476a92a4c0ac9aad814ae231658aa4c0a956092a4b262a75d2a4ad63166c9c4ae231795aa4b26a6608fc4ad63166c784acea68c5aa4aea1d6a8784ad62266caa4b0a25658aa4b261d7a1aa4
  | 3, 0, 4 => 0xc0a157352a4b26a6609054b26608c59a4c0a916092a4ad6226a8954c7302a61824c0a48648ee4c0abd8c5de4c0ac9975994b26a6895aa4ae631795aa4c0ac98e9aa4ad667889aa4ae231658734c0a486392a4c0ac996d9e4
  | 3, 0, 5 => 0xc0a98609044b26a6608c94b26606392a4b2620658954c0a986092a4ad6226a8aa4b26628c5964c0a988c59e4ba2317312a4c0a93895aa4ad671889aa4c0a98608d14c0ac9ac1814a46316592a4ad6227d9aa4c0abd8c5b54
  | 3, 0, 6 => 0xc0ac9ab9814c0a98609094af6a68c5aa4b2620795aa4b26157952a4c56c9951aa4c0ac98c5da4a6a316252a4c0ac98c5b34aea1d6a89b4c0ac9aa1824c0a946092a4c62b58c5de4c0a197312a4b26a46092a4ad6317752a4
  | 3, 0, 7 => 0xaea1d7d9aa4c0a98608e54c0abd8f1aa4b161d678aa4ae231658784ad63166c954aea1d6a8954ad65a6a92a4b26a6609034ba231734d14b269f6a8ee4aea608c5aa4ad6317b19b4c0ac9895b64aea1d6a9704b26a6608ee4
  | 3, 0, 8 => 0xb0a3175d2a4b269a8c4d14ad625698aa4aee608c5aa4bd210650aa4ade31658aa4aea1d664aa4ad6718c59b4aea71875aa4aea1d6a8744c0a19734d14c0a98608fc4ad6226a8724ad62d7792a4ad6317d99b4c0ab88c5e04
  | 3, 0, 9 => 0xaea61875aa4a7e106a92a4c0a98895aa4ae231799964c0ac98f59e4b26a26092a4b269a6092a4ae2316589a4c0a926092a4ad62d678aa4b265468d2a4ad63166caa4c0aba96daa4c0a976092a4aea1d6a8aa4c0a476492a4
  | 3, 0, 10 => 0xba231620aa4b269d6092a4c0abdac1824ad65b6992a4b26808c5964bd2486a8ee4b16546a92a4c72c9a99824
  | 4, 0, 0 => 0xc0ac96a9452a96e88c5894a8aa5c0ac9a39812a9702b2631778e25b161d6a92a2556c9a99bc6a92a5c0a988c5aa425702bba25624aa5c0af6921aa4a9702b263c6a9435c72c5875aa2a9702b263179daa5c0ac08c59e2a9702af631735aa5ba231625152a96f4841aa3b8aa5
  | 4, 0, 1 => 0xc4ab88c5962a9702b26226a8785c0ac98c5aa399718ad6316a8aa5c7302b2631779702b2631781205c0a988c5844a9702b2631664955c4ac98c5961e16c9a9a316a8ee5c0ac9895c56a9702af6316a8335c0ac98c5aa55572bad6317792a5c0ac98b19e2a9702b16256a8aa5
  | 4, 0, 2 => 0xba23174d894a9702b2631784d15c0ac9895aa1e1712b26316a95d5b161d7d9aa4a9702b26b0895aa5c0ac98c5e7679702b263167caa5c0ac98c5942a9702b26226a89c5c8ec9895962a9702b26316a96f5c0ac9895f66056b58a5aa4a8aa5c0ae98c5892a9702b2620678aa5
  | 4, 0, 3 => 0xb26a68c5aa40d6b5889aa424aa5c0ac98c5f6665702b2631829aa5b1671875aa4a9702b264e8c59e5c0ac9922256a96c9a25824a8955c0ab88c5aa1e1702b26317d9855c0ae0b265b6a9702af6316a8885b161d6a8d12a96bd895aa470aa5ad6316992a1c9712c0ac98c5e05
  | 4, 0, 4 => 0xc0ac9895e06a9702b26316a96e5c7302b26316d5400b26a66092a4c0ac99c631665702b26257bdaa5c0ac99b231679702b26716a9645c0abd972316a96c1875aa4a8aa5b261d795aa3b9702bd6106a8aa5c0ac98c59e5c1702af6317d9825c0ac98c59e2f96fb922316a92a5
  | 4, 0, 5 => 0xc0ac98c59e249702af6316a8a15c0ac9995aa6096e8865894a8aa5c0ac98c59e5856e5841aa4a8aa5c0abd8c5ee6a9702af6316a88f5c0ac9ac182415702af6316a8725c0ac9895a12a972bad631678aa5c0ac98959e1e1702b26316595f5bd2c99c5aa3b9702b2631778d15
  | 4, 0, 6 => 0xc0abd8c5aa2b96e88c589424aa5b161d6a92a2a9702b0a317792a5c0ac98e1aa4a9702b26658c5aa5ba231735aa4a96b58b5aa4a8955c0ac9a99824a96c9ab21d6a92a5c0ac9895aa211702ade316a8aa5c0afa921aa3b9702b26648c5aa5c0a988c5aa39571cad62d6a8aa5
  | 4, 0, 7 => 0xc0ac98c5992a9702b26316d5395b0a316592a255702b26af6092a5c0ac9976316796e0ad631698aa5c0ac98f1aa3b9702b2625644aa5c5ac9982316a971cb0a31658aa5c0abd8c5a62a9702a62316a8fc5c0ac98bd9e2a9702b2631678955c0ac596daa4a96b58c5a6498aa5
  | 4, 0, 8 => 0xc0abd8c5aa209702b26317792a5ad62d7d9aa4a9712b26316589a5af631815aa2a9702aea256a8aa5c0aba8c5aa1e1714b261d6a8aa5ad6316992a299702b2631751aa5c0abe8c5aa2a970fb26316a8aa5c0ac98c5b5345702b26317a1aa5c0ac998e256a9702bde0f6a8aa5
  | 4, 0, 9 => 0xb26608c5a44a96b59c62d6a92a5c0ac9895a82a9702bea10678aa5c0ac98c5c3679712b2631799965c0ac99c59e6096f4b26256a8aa5c0abd895aa255702b26658c59e5ad62d6a8d12a9702b26317d99e5ba2c98c5f6345702af6316a8215c0ac9a6e314a9702b26996092a5
  | 4, 0, 10 => 0xba2c98c5de4a96f6b26606a92a5bd24e841aa4a9702b26718c59e5c0a988c5824a96b58c5aa66caa5c0abd8c5a32a9702b26317b4675b0a317d9964a9702b2628678aa5b26b0a99824a9702b262a7812a5c0a987d9824a9702865cd6a92a5c0abd8c5ad2a96b58c6226a8aa5
  | 4, 0, 11 => 0xc0ac9aa9824a9702b26b0608c95b0a718c5964a9710b261d6a8aa5ad6316412a2a9702af63177daa5c0a989c5824a96c9ad6226a8aa5c0abd8c5aa299702b2625799aa5c0a978c5aa4a9702b265d68d2a5c0ab88c5aa2696c28c596344aa5b1661875aa4a96dbb2631658aa5
  | 4, 0, 12 => 0xc0abd8c5d16a9702be60f6a8aa5c0ac98c4da2a9702a4a316a92a5b0a31795aa4a9702b26316d53f5c0ac9895aa275702af6316a8bf5c0ac98f1aa535702b26ad6092a5c0ac98c5b54a96b58c6036a8aa5c0abd895f66a9702b26256a8b45c0ac28c59e2a9702b26986092a5
  | 4, 0, 13 => 0xad6316992a1e1702841cd6092a5c0ac98c59e22971cbd2106a8aa5b26a28c5aa4a970eb26256a8955b161d6a9092a9702af631729aa5c0ada895aa1e16b58b5aa4a8aa5c0ac9865f6345702af671895aa5c0ac9951aa3b96c9a6a316a92a5ad6316892a2a96f4841aa4a8925
  | 4, 0, 14 => 0xaea1d6a92a2a9702b2631780c95bd2c99adaa4a9702b165d6a92a5b0a316592a2a9702b26688c59e5c0abd8c5c56a9702b26256a8755c0a986092a2a9702b26808c5aa5ad631658cb2a9715b261d6a8785c0ac98f1aa3cd6f4841aa4a8955ad61d6a8e82a9702b2631678aa5
  | 4, 0, 15 => 0xc0a9c8c5894a9702b2631678a75c0abd889aa2a9718ad6316a8725c0ac98c5a1275702b26256789d5b26608c5963456e8b2631678aa5b96316252a2a9702b2631779095c0ab58c5de4256b58c59b4a8aa5c72c9a9a316a9702b26317a9aa5c0a106492a1e1702b2631674aa5
  | 4, 1, 0 => 0xc0ac98c5aa581702af6316a89c5c0ac98c5aa361702af62a6a8aa5b269d8c5aa4a96f4841f66a92a5c0abd895aa2a9702af6316a8785bd2c996daa4a9702af6b08c5aa5c0ac9aa5824a9702b26608c59e5c0ac98c5d3679702b265d6a9235c8ebd8c5962a9702b261d6a96e5
  | 4, 1, 1 => 0xc0ac9a85824a9702b2631660aa5c0ac98c5ea679702b26618c59e5c9ebd875aa2a9702b26316a9425bd271841aa4a9702b261f6a8aa5c0ac99c5f96a9702b26217d9aa5c0a988c5aa415702af668895aa5c0abd922316a96f4841aa344aa5ba2316252a219702b26716a8f15
  | 4, 1, 2 => 0xc0ac98c5b5359702b26a56092a5b26a68c5aa345702b26146a8aa5c0ac98c5b5425702b26716a9815c0abd8c5ef6a96c9981966092a5c0ac9955aa3b9702b26317a5aa5c0ac48c59e2a9702b26b0608ee5b26a98c5964a9702b26256a88b5c0ac98c5ed679702b26458c5aa5
  | 4, 1, 3 => 0xb96316a9092a9702b263166c785c0ac9895aa281702b26317a8685ad62d6a9092a9702b26316a95f5c0ac9895e56a9702b262266caa5c0abd8c5a12a9702af625678aa5c0abd8c59e1e1702b2619678aa5c0ac9875992a9702b26256a8a35c0abd8c5e06a96c98ade56a92a5
  | 4, 1, 4 => 0xad631795aa425702b265b6a9795b0a31659092a9702b264f8c5aa5c0ac9ac18240d702b26256a89b5bd2106a92a2a9702b265b6a8ee5002b88c5962a9302b1e256a8aa5c0ac99ae256a9715aea1d6a8aa5c0ac98c59b271702b26316a96a5c0abd8c5aa211702b26256a8a45
  | 4, 1, 5 => 0xc0ac98c5c26a9712b2620658aa5bd2106492a2a9702ae231658aa5c0aea8c5cd4a96a6a62316a92a5c0ac9975aa3a171cc0ac98f1aa5c0ac9975aa3256b58c59b424aa5b7ec98c59e2a96c9a99aa6092a5c0ac9885aa2a9702b26317359e5c0ac99c59e605702b02256a8aa5
  | 4, 1, 6 => 0xc0abd8c58f2a9702b25f66e52a5c0a488c5924a9702b26718c59a5c0ac9881aa1e1702b3231678aa5c0abd8c5a82a96f4af6316a8aa5c0ac98c5f654d702921896092a5c0ac9895aa089702af6716a86e5c0ac98edaa4a9702b2631678335c0ac99a1aa6056c9a9a316a92a5
  | 4, 1, 7 => 0xc0abd8c5aa2d16c5875a34a8aa5c0ac98c5aa55d702b263c6a8d15ad631698ee2a9702b264e895aa5ba2316252a1e1702b268f604aa5c0ac999a206a96c9a9a8f6092a5c0abd8c5e66a9702b268a608aa5bbe31735aa4a9702ae2206a8aa5c0ac9899aa2a96b585daa4a8aa5
  | 4, 1, 8 => 0xc0ac98c5aa565718ad6316a89c5c0ac999e226a9702b26316c52a5c0ac99b2256a9702b264b8c5aa5c0abd8c5aa275718ad6316a8785c0ac9895a52a96b58b5aa3b4aa5c0ac98c5aa39d712b2631659615b262a6592a281702b26256a9705c0ac9895aa2f9718ad6226a8aa5
  | 4, 1, 9 => 0xc0ae0b2631779702b26256a9615c4ac98c5962556f4841aa424aa5caeb5895aa2a9702b2631668aa5c0ac99c5834a9702a11824a8785c0ac98619e2a96bd9f2316a8aa5c3abd8c5aa2556b58b5aa4a8725c0aba8c5aa26d6c6982316a92a5c0ad88c5aa1d5702af6346a8aa5
  | 4, 1, 10 => 0xb26ba875aa2a96c9a9a316a9095c0ac9895aa255702865894a8785c0ac9975aa3b9702bba317312a5c0abd8c5aa1d5702ae2316a9615c0ac9889aa2556c28c606658aa5c0ac98c59e285702b26317b99e5c0ac9895aa2496ba8c61d6a8aa5c0ac98c59e1c96c59f61d6a8aa5
  | 4, 1, 11 => 0xc4ac98c5f6659702ae2316a8955c0ac988daa2a9702b265d895aa5c0ac98c5aa56d702af6316789d5c0ac9962316a96c9ad63166caa5c0ac9a7231345702b263c6a92a5c0ac98c59e2b9702b265b6a97d5c0a488c5934a96b58b5a64a8aa5c0a986f1aa4a970294a316252a5
  | 4, 1, 12 => 0xc0ac98c59e085702af631678755c0ac9996256a9702b26257d9aa5ad62d6a9262a96ddb261d6a8aa5b0a31659202a9702bea0f6a8aa5c4ac99c631659702bea476a92a5c0ac9889f66a96c5875aa48caa5c0ac99c58e4a96c9a9a316112a5c0a988c5aa3b9702b26a36092a5
  | 4, 1, 13 => 0xbaac98c5e54a9702ae2317d9aa5c0ac98c5ea6096e0ad62d6a8aa5c0abd8c5aa22d702b2625678955b26698c5964a9702b2671889aa5c0ac9966256a9702af62d6a8aa5c0ac9895c36a9711b2631658aa5b161d6a92a1e1702b02316a89d5ba2c98c5ee4a9702b26206a89a5
  | 4, 1, 14 => 0xc0ab89c6316a96b58c5a6340aa5c0a988c5aa40d702b2625664aa5c0ac98c5991e1702b2671648ee5c0abd8c5aa28d6b58b5aa4a8a65c56c9875aa26d702b2631729aa5c7302b26b0609702b2671895aa5c0ac98c5aa5a1702b269c6092a5c4ac98c5e56a9702aea316a9705
  | 4, 1, 15 => 0xc0abd9ae316a9712b2631658aa5c0ac996daa3e5702b26257d99e5c0abd8c5aa29172bad65b6a92a5c0ac9979aa3b9400c0a986092a4c0abd8c59b2a9702af6316a8a05c0ac2895aa2a96c9ad2a68c5aa5c0ac98c5aa3f5400ad6226a8aa4c0ac98c59e299702af631795aa5
  | 4, 2, 0 => 0xc0ac98f1aa425702b26256a8aa5c0ac99c625679702b26197b92a5c0ac98c5f6605702b26317459e5b262a6592a255702aea316a8955c0ac9889aa2a971cc0ac996daa5c0ab5889aa2a96c9a9a316a8e55c8ec98c5d74a9702b26316a9665c0abc8c5aa2a96f4b2631650aa5
  | 4, 2, 1 => 0xc0ac98c5c5679702b26317ad995ba231624ee2a9702b268c604aa5c0ac99a2256a9702b26276a8aa5c0ac58c59e2a9702ae2316a8aa5c0ac98c59c2a9702af62c6a8aa5b26a68c5aa3f1702b269e6092a5c0ac9ac182345702b2646895aa5c0ac9895f61a16c9875f06a92a5
  | 4, 2, 2 => 0xc0ac9982256a96b58b5aa4a8785c0ac9895d36a9715b261d6a9705c0ac9895aa29d702b26a16a8ee5c0ac98c5b44a9702a56316a92a5ae2316a9962a9702aea317d9aa5ba2c9895aa2a9702b26ac6092a5b06316592a2a9702afe316a8aa5c0ac9895922a96b59ea316a8aa5
  | 4, 2, 3 => 0xc0ab88c59e2a9702ac2986092a5c0abd93a316a96c9a99f66092a5af6316791c2a9702aea31664aa5c56c9982316a9702b262a678aa5c0ab98c5f66a96b88c596344aa5c0aba9c6316a9702b2625678aa5c0ac98c59e1e1702b265b6a8d15c0ac9ac231679702aea316a8745
  | 4, 2, 4 => 0xc9ec98759e2a9702b26257a9aa5c0abd8c5aa5c16c98a9e56a92a5c0ac9986256a9702869cd6a92a5c0abd8c5aa2f96c28a9964a8aa5c0ac9ac1824a971cad631698aa5b0a316592a1e1702b26688959e5c0ac992231679702b2631780d15b26a68c5824a9702b2631634aa5
  | 4, 2, 5 => 0xc0ac28c5e04a96c9a7e316a92a5c0ac98c5ef6796e88c5894a88b5c56c9875aa255702b2631780cb5c0ab88c5aa1cd702841924a8925c0abd9b2316a9702bba31734d15b26a69c5824a96b58c5a64a8955c0abd8c5a52a9702b12256a8aa5c0ac9895ed6a96b5982316a9095
  | 4, 2, 6 => 0xad6317d9a64a9702b2631678845ae2316592a2a9702b26286a89d5c0ac99ad924a9702b265b6a92a5c0ac9a81aa4a9702b26317b9535c0aba8c5aa2a9702b2631678345c0ac9995aa1b9702af6316a8925c0abd8c5aa585702b26638c5aa5c0ac98c5e0679702af6256a8785
  | 4, 2, 7 => 0xb7ec9895aa2a9702af65d8c5aa5c0ac9895cd6a96c9a99824a8aa5c0ac9932256a96c5875aa3b8aa5bd2106a9192a96b58c5a6344aa5c0ac986daa2a9715b261d7d9aa5c0ab98c5aa2a9702b26257b59e5c0abd8bdaa2a9702af6316a8955c0ac9881962a96c9875e56092a5
  | 4, 2, 8 => 0xc0ac9895aa0cd6e8b261b6a8aa5c56c9875992a9702841e26a92a5c0a196252a22d702b26316a8af5c7302a62316a9710b2631658aa5c56c99c61d6a9702b2631680aa5b261d68d2a28d702b26317b19b5c62b58c59b2a9702b26317b5815bd2106a92a2356b59c6316992a5
  | 4, 2, 9 => 0xc0aeb8c5882a9711ad6316a8aa5c0ac98c5de5e56f4b2631678aa5c0abd8c59e255702b263176daa5c0acc895aa2a96f4841aa4a8785c0ac99c59e1b9702af6716a9825c0ac98c5de3b9702a46316a92a5c0abd996316a9702af6317d9aa5c0ac98c5d8345702aee718c5aa5
  | 4, 2, 10 => 0xc0a988c5aa345715b261d6a8aa5b161d6a92a1dd6febd2106a8aa5c0ac98c5e66796b58c5a64a8aa5b0e31795aa4a9702b263166c955ad6317cdaa4a9702b26316789a5b26a68c5aa415702af6718c5aa5c0ac9ac182425702b26246a8aa5c0aed8c5882a9702af6286a8aa5
  | 4, 2, 11 => 0xc0ac98d19e2a9702b26206a9615c0ac98c5f666d702b265b6a9095c0ab596daa425702b26316789d5c0ac98c5f6351702b26316d4ee5c0ac998a316a9702aee316a8aa5c0ac9895f66096c28c5e66592a5c0abd8c5f66796c5875aa4a8a35c0ac98c59e2d1702b26316a9475
  | 4, 2, 12 => 0xc0ac9881aa255702af6166a8aa5c0ac9895aa285702b26718c59b5c0aa1841aa4a9727b26546a92a5c0abd8c5f61a1702b26257b9aa5ad66e8c5aa4a96b58b5aa3b8aa5c0ac9895aa1c9702af6316a8aa5c3ac98c59e255702b6a31678785c0ac9aba31679702af6718c59e5
  | 4, 2, 13 => 0xba2bd8c5aa2a9702b26316649b5b0a31658ee2a9400aea1d6a8aa4c0ad78c5aa1e1702b26256a8ae5c72e88c5892a9702af631648aa5b0a31659072a96c28c5964a8765c0a986a9824a96f4841aa3a0aa5c0ac98c59e1d5702b266b6a9645c0ac98c5d7345702af6688c5aa5
  | 4, 2, 14 => 0xc0abda3d822a9702af6608c5aa5c0ac99a1aa1b5702af63174daa5c0a316a94f2a9715b2661875aa5ba2316252a255702b2625698aa5002b58c59b2a9302af6316a8a75c0a988c5aa4a96ba875aa3b8aa5bcae88c5892a9702b26317719e5c0ac9a9d824a9702af6256a89d5
  | 4, 2, 15 => 0xc0ac9aae256a9702b26256a8215c0abd895aa1d5702b263166caa5c0ab58c59b2a96b58c5f46992a5c4ec98c5e56a9718ad6316a8955c0a988c5aa411702aea1d6a8aa5c0ac98c5aa5cd702b26207d9aa5c0abd8c59e2a96c99823168d2a5c0ac9855f64a9702b26b0608e55
  | 4, 3, 0 => 0xc0ac98c59e22d6c9875a34a8955c0a98a3d824a96e88c5f66252a5c0ac9aa2316a9702b262d678aa5c0abd8c5ed6a9702af6317a9aa5c0ac99c6206a9702b26317797d5c0abd986316a9702a52316a92a5c0aee8c5882a96b58c5a6424aa5c0ac9ac1823f16c9a92316a92a5
  | 4, 3, 1 => 0xba231624cb2a9715b26316a96c5c52b58c5aa2a9715c0ac9975aa5c0ac98c5e5679718ad6317d9aa5c0ac9895aa2996b5889aa4a8aa5ba2718c5894a9702b2631678a35c0ac98c5d06a9702af6196a8aa5ba231624d12a96f4922316a92a5c0ac9895a32a9702b26256b4aa5
  | 4, 3, 2 => 0xc0ac996dde4a9702b26206a8aa5ad66f8b5aa4a96c28c5964a8a05c0abd8c5ed679702af6458c5aa5c0ac78c59e2a96c5875aa420aa5c0ac99ae31679702b263172d9e5b26b88c5962a9718ad6718c5aa5c0ac98c5995c1702b2631678a45b16608c5aa4a9702b2631678a05
  | 4, 3, 3 => 0xc0ac9895aa245702af64c8c5aa5
  | 5, 0, 0 => 0xc0ac98c5aa344846c0ac98c59e5f8aa6c0ac98c5aa2a8096c7302b26316a0aa6c0ac98c5f86a92a6c0ac9921aa6092a6c0ac98c5cd6092a6c0ac9895aa4a8aa6c0ac98c5aa4a8786c72f4b26316a8aa6c0ac9ac2316a92a6c7302af6316a8956c0af9b26256a8aa6c0ac98c5aa568d16c7302b26716a86e6c0ac98c5aa4a89f6
  | 5, 0, 1 => 0xc0ac98c5aa57caa6c0ac98c5f66a8e86c0ac98c5aa4a8c56c0ac98c5f66a8c96c0ac98c5a3424aa6c6302b26718c5aa6c0ac98c5aa4fc786bd2c98c5aa4a8956b26a69c6316a92a6c0ac98c5aa518aa6c0ac98c5aa4a89c6c0ac99f6618c5aa6c3b02b2631678aa6c0ac98a9aa4a8aa6c0ac98c5f6608e56c0ac98c5ce6a92a6
  | 5, 0, 2 => 0xc0ac98c5aa43caa6c0ac98c5f66192a6c0ac98c5aa5a4e86c0ac99be2d6a92a6c0afa841aa3a0aa6c0ac98a9aa3b0aa6c0ac98c5aa568cb6c0af6841aa4a8aa6c0ac99a2256a92a6c0ac99c5aa608c96c0ac9922316a92a6002e88c5894a8aa5cb702b26256a8aa6c0ab5922316a92a6c0ac9a3dc56092a6c0ab88c5aa4a8aa6
  | 5, 0, 3 => 0xc0ac98c59e604aa6c0ac99c6316a8e86c0ac98c5aa4a8976c0ac98c5fb6a8aa6ba2c98c5aa4a8786c0ac99c6316a8c96c0afeb26316a8aa6c0ac98c5aa4d4aa6c0ac9895aa2a83e6c0ac98c5924a8786c0ac993a316a8ee6c7302b2631799aa6c9ec9875aa4a8aa6c0ac98c5aa424a66c3ac98c5e56a92a6c0ac98c5aa2a8396
  | 5, 0, 4 => 0xc0aee865894a8aa6c4302b26316a8aa6c0ac98c5e06a92a6c0ac98c59e470aa6c0ae88c5894a8aa6c0ac9a3d824a8786c0ac9ac28f6092a6c0ac98c5aa438aa6c7302af6317d9aa6c0ac98c5ef6a92a600318ad6316a8aa5c7302b26316a8b46c0ac98c5aa5c0ee6c0ac98c5aa3b8be6c0ac9975aa4a86b6c0ac98c61d678aa6
  | 5, 0, 5 => 0xc7302b26346a8aa6caeb58c5aa3b8aa6c0ac98c5aa5e85e6c0abd8c5aa2a84b6beaf4841aa4a8aa6c0ac9a16314a8aa600302b26256a8785c0ac98c5a14a8aa6c7302b26316a89d6c0ac98959e4a8aa6c0ac38c5f66a92a6c0ac98c59e4a8786b2631875e56a92a6bd2c98c5f66a92a6c0adab2631678aa6c0ac98c5e46a92a6
  | 5, 0, 6 => 0xc0aee8c589424aa6c0abd8c5aa2a86e6c0ac9926316a92a6c0ac98c5e04a8d16b26a68c5aa4a8aa6c0ac98c5aa584ee6c72c99f2316a8aa6c730eb26316a8956c0ac98c5aa5692a6c0ac98c5aa50caa6c7302b6a316a8786bd2c98c5aa344aa6c0aee8c5cd6a92a6c7302af6718c5aa6ca702af6316a8aa6c0ac99c5aa3446e6
  | 5, 0, 7 => 0xc0ade8c5aa424aa6c0ac98a5aa4a8aa6c0ac98c5de4a8726c0ac98c60f6a8aa6c5b02b26718c5aa6c0ac991e316a92a6c0ac98c5aa3449a6c0ac98c5aa4a8b76bd2c99c6316a92a6c0ac98c5aa4b0aa6c0ac98c5aa4a8846c0ac99c6406a92a6c0ac98c5aa4a8ba6c6302b26316a8aa6c0ac98c5aa3b8926c6302ad6316a8aa6
  | 5, 0, 8 => 0xc0ac98c5c56a9096c0ac9af6316a89d6c0ac990e316a92a6c0ad7b26316a8aa6c0ac9896106a8aa6c0ac98c5aa52caa6c0ac98b9aa4a8aa6c0ac98c5a333caa6c0ac98c5c66a92a6c0ac98d9aa4a8aa6c0ac58c5aa424aa6c0ac98c5aa4a8366c0ac98c5aa38c786c0ac9975aa4a86e6c0ac98c5e06252a6c0acd8c5aa424aa6
  | 5, 0, 9 => 0xc0ac98c5aa460aa6c0ac98c5aa5e4956c5702b26256a8aa6c5702b26316a8786c0ac9865aa4a8786c0aedb2631678aa6c0ac98c5aa3a0aa6c0ab58c5aa3a0aa6c0ac9875a34a8aa6c0ac98c5aa3b8956c0ac98c5aa3b8806c0ac98c5aa324aa6c0afa922316a92a6c7302b26316a8756c0ac98c5e66a8d16c0ac99ae316a97d6
  | 5, 0, 10 => 0xc0ac98c6256a8956c0ac9869f66a92a6c0ac9889aa424aa6c72c98c5aa470956c7302b26316789d6c0ac9976316a8fa6c0ac98c5aa5b8ee6c0ac9976316a8ee6c8ab58c5aa4a8aa6c0ac994a316a92a600302895aa2a8185c0ac98c5aa344b46c0ac98c5aa4a88c6c9ec99861d6a92a6c2ec98c5aa4a895600302b26316a96e5
  | 5, 0, 11 => 0xc0ac98c5aa4a8b66c0ac98c5aa428aa6c0ac9895aa424aa6c0ac98c5aa424786c0ab58c5aa424786c0ac9ac2316a9096c0ac99c6316912a6c0ac98c5aa3449d6c0ac99d5aa324aa6c0ac98f2316a92a6ad6316a9a64a8aa6c0ac98c5f66a8e06c0aeeb26317d8d16c0aba8c5aa4a8aa6c0ac98c5ee6092a6c8ec98c596424aa6
  | 5, 0, 12 => 0x302b26658c5aa5c3ac98c5aa344956c0ac99b6316a92a6c0ac99c5aa4a86e6c0ac98c1aa4a8aa6c0af6b26716a92a6c0ac98c5e06a8e36c0ada8c5aa344786c0ac98c5aa4a83b6c0ad8af6316a8aa6caeb58b5aa4a8aa6c0ac98c5aa4249c6c0ac9af6316a8756c0ac98a9aa424aa6003028c5aa2a8195c7302af6316a8aa6
  | 5, 0, 13 => 0xcaf02b2631678aa6c0ac99c5bc6a92a6c0ac99c61e6a92a6c0ac9a3d82324aa6c0af08c5cd6a92a6c0ac9922316a9096c0ac98c5a84a8aa6c0ac98c5f66a8ee6002c5875aa4a8aa5c5b02b26316a8aa6c0ad98c5aa4a8786c0ac38c5aa4a8aa6bd2c98c5aa4a8aa6c0abd8c5aa4a8956c0ac98c596584d16c0ac98c5e04a8686
  | 5, 0, 14 => 0xc7302b262d6a8aa6c0ae0b26316a8726c0ac98c60b6a8ee6c9ec9875aa424aa6c0ac98c5aa4a8c66c0ac9ac2316112a6c0ac98c5aa40c956c0abd8c5aa2a89d6c0ac98c5aa4a89a6c0ac98c5aa5a4ee6c0afa841aa3b8aa6c0ac98c5aa5c0606c0ac98c5834a8aa6c0ac99c5aa608ee600302b2631678955c0ac98c5aa4e8aa6
  | 5, 0, 15 => 0xc0ac98b5aa4a895600302b2631664aa5c0abd8c5aa2a8036c0ac98c5aa5b4ee6c0ac98c596344956c0ac98c5aa4a8a56c0ac98c6257d9aa6c0ac99c6316a8ee6c7302b26316a88b6c0ac98c5aa5e0606c0ac98c5d86a92a6c0ac98c5aa4a8966c8302b2631678aa6c72c98c5f66a91c6c0ac98c5aa4a8ad6c0ac98c5aa6789d6
  | 5, 1, 0 => 0xc0ac98c5a6498aa6c0ac28c5aa4a8766c4f02b26317d9aa6c0ac98c5e06a9096c0ac98c5aa5acee6c0ac98c5aa3b8456c0ac98d5aa3b8aa6c0af7af6316a8aa6c0ac5875aa4a8aa6c9f02af6316a8aa6c0ac98c5993b8aa6c0ac98c5aa540aa6c0ac98c5aa44caa6c0ac98c5aa5c4956bd2c98c5924a8aa6c0ac98c5e66a92a6
  | 5, 1, 1 => 0xc0ac28c5aa3b8aa6c0ac9a3a31678aa6c0ac99c631895aa6c7302af631678aa6c0abd8c5f66a92a6c9f02b265d6a92a6c0ac98c5aa4a8c0600302b26317792a5c0ac98c5aa4a8bb6c0ac28c5aa41caa6c0ac98c5aa4a8b46c0ac98cdaa4a8aa6c72c99c6316a91c6c0ac98c5aa584606c0ac98c5aa4a87e6c7302b26316a8a36
  | 5, 1, 2 => 0xc0abd8c5aa344aa6c0ae28c5aa424786c0ac98c5aa569096c0ac9875aa48caa6c0ac9a32256a8aa600302b26317d99e5c0ac99fe31678aa6c0ac9a35824a8aa6c7702b26316a8aa6c0ac9975aa3b8aa6c0ae7841aa4a8aa6c0ac98c5a44a8aa6c0abd8c5aa2a8756c0ac98c5aa4a8b26c7302b2631795aa6c0ac98c5aa534956
  | 5, 1, 3 => 0xc0ada8c5aa4a8786002c98c59e2a80d5c0ac98c5aa380aa6c0abd8c5aa624aa6c0ad48c5aa4a8786c0abd9c6316a92a6c0ac98d1aa4a8aa6c7302b26316a8a46c0ac98f1aa4a8aa6c0ac98c5aa424846c0ac9869aa4a8aa6c0ac9895aa2a8956c7302b26316a8a06c0ac98c5f66a9036c0ac98c5aa4a89d6c0ac99ce316a92a6
  | 5, 1, 4 => 0xc0ac99c6316a9036c0ac98c5aa4a8766c0ac98c5aa59d2a6ad61d841aa4a8aa600302b26718c59e5c0ac98b5f66a92a6c0ac98c5b54a8216c0ac9936316a92a6c7302b1e316a8aa6c0ac98c5f6658d16c3ac98c5aa4a8956c0ac98c5aa4a87c6c0ac98c58e4a8aa6c0ac98c5f16a92a6c7302b266b8c5aa6c0ac98c5a64a8a66
  | 5, 1, 5 => 0xc56c9875aa4a8aa6c0ac98c5aa3e8aa6c0ac98c5aa3447f6c7302b02316a8aa6c0ac98c5aa3b8aa6c0ac9952316a92a6c0ac98c5aa5d12a6c5702aea316a8aa6c0ada922316a92a6c0ac98b5aa344aa6c0ac9a9e316a92a6c0ac98c5aa41caa6c0ae0b26316a8826c0abd8c5aa2a8566c0ac98c5aa330aa6beec99c6316a92a6
  | 5, 1, 6 => 0xc0ac98c6226a8aa6c0ac98c5aa5e4aa6c0ac9a25824a8aa6c0ac98c5aa4a8756c0ac99c62d6a92a6c0ac9895aa608aa6c0ac98c5f66a94d6c0ac98c5aa2c0096c0ac99c2316a92a6c0ac99c631658d16c0ad38c5aa4a8786c0ac98c5f63b8686c0ac98c5aa3448b6b26316a92a254556c0abd8c5aa678aa6b26b5982316a92a6
  | 5, 1, 7 => 0xc0ac98c5aa5dc956c0ac98c5aa2a8076c7302b262c6a8aa600302b26316d52a5c0ac98c5aa66caa6c72c98c5aa470aa6c0afc922316a92a6c0ac9895f66a8aa6c0ac98c5aa528aa6c0ac98c5aa394786c0aeeb2631678aa6c0ac9ac2316a8e56c0ac98c5aa350aa6c0ac98c59e2a80d6c0ac98c5aa3d8aa6c0abda3e316a8aa6
  | 5, 1, 8 => 0xc0ac98c5e56a8d16c0ac98c5923b8aa6c8ec98c606658aa600302b26256a89d5c0ac992a316a92a6c0ac99d5aa3b8aa6c0ac99c6316a94d6c0ac98c5f56a92a6c0ac98c59e4a89d6c0ac9875aa5c0ee6c0ac98c6096a92a6c0ac98c5aa498a66c0ac98c6256a8aa6c0ac98c5aa50c336c0ac98c5aa344a36c0ac98c5aa4f0aa6
  | 5, 1, 9 => 0xc0afab26716a8ee6c0ac98c5aa344a06c0ac98c5aa3f0786c0ac98c5d76a92a6c0ac9ac2316a8fc6c0ac99c6256a8aa6c0ac98c5904a8aa6c0ac99c5aa4246e6c0ac98c6066a8786c7f02b26316a8aa6c0abd8c5aa2a8686c4f02b26316a8aa6c0adf8c5aa424aa6ba2c98c5aa3b8aa6c0ac98c5aa4c8aa6c0ac98c5aa5f4956
  | 5, 1, 10 => 0xc0ac99ae316a8d16c0a98a3e316a92a6c0ac9a3d823b8aa6c0ac98c6036a8aa6c0ac98c5aa36caa6c0ac9982316a8ee6c0ac98c5aa4ecaa6c0ae28c5aa424846c0ac9ad6256a8aa6c0ac98c5d36a8ee6c0ec98c5aa4a8aa6c0abd8c5aa4a8aa6c0ac98c5aa4d0aa6c0ac99a231895aa6bd2c98c5aa424aa6002b58b5aa4a8aa5
  | 5, 1, 11 => 0xc0ac99c5966092a6bb2b58c5aa4a8aa6c0ac9ae2316a8aa6cb702af6316a8aa6c0ac98c5aa4548b6c0ac997e316a92a6beec98c5aa4a8aa6c0ac98c59e3b8aa6c0ac9922316a8fc6c0ac98c5aa40caa6c0ac9896086a8aa6c0ac98c5aa344466c0ac98c5aa444786c0ae18c5aa424aa6c0ac99f1aa3b8aa600302b2631678aa5
  | 5, 1, 12 => 0x302b26317a9aa5c0ac98c5aa4a88b6c0ac98c5aa4c4aa6c0ac98c5aa5c4aa6c72c98c59e470aa6c0ac98c5aa4a87f6c0abd8c5aa2a83e6c0ac98b5aa4a8aa6c0ac28c5aa4a8a06c0ab58b5aa4a8aa6c0ac99adaa4a86c6002c28c5964a8aa5c0ac98c596344aa6c0ac98c5a24a8aa6c0ac98c5e66a9096c0ac98c5de4a8786
  | 5, 1, 13 => 0xc8ec98c596480aa6c0ac98c5ee4a8666c0ac9875aa3b895600302b25aa2a82c5c0ac9875aa324aa6c0ac98c5a64a8786c0ac9986316a8ee6c0ac98c5aa450aa6c0ac98c5aa424b46c0ac88c5aa4a8aa6c0ac98c5aa4a8776c0ac98c5f66a97d6c7302b264e8c5aa6c0ac98c625678aa6c0ac98c608344786c7308b26316a8aa6
  | 5, 1, 14 => 0xc0ac996daa4a8956c0ac99c6316a97d6ca2c9982316a92a6c0abd8c59e4a8aa6c0ac98c5aa4249d6c0ac9ac1f66092a6c7302b2631694aa6c0ac98a9aa480aa6c0ac98c5aa4a8a36c0ac98c59632caa6c0ac98c5aa534aa6c0ac98c5aa480786c7302b26316a9706c7302b26316a8be6c0ac9875aa3a0aa6c0ac9855aa4a8aa6
  | 5, 1, 15 => 0xc0ac98c5aa4acaa6c0ac9865aa3b8aa6c0ac9a3d8240caa6c0ac99c6316a91a6c0ac9956316a92a6c0ac98c59e658aa6c0ac98c5e56a92a6c56c98c5aa3acaa6c0ac28c5964a8aa6c0ac9ac2316092a600302af6256a8aa500302af6316a878500302b26256a8565c7302b266c8c5aa6c0ac9a21824a8aa6c0ac58c5a34a8aa6
  | 5, 2, 0 => 0xc0ac98c5b54a82b6c7302b26256a8786c0ac98c59b4a8aa6c0ac98c5f6608c96c0ac98c5aa488aa6c4b02b26316a8786c0ac98c5aa4a8a06c0ac98c5aa4a8376ba2c98c5aa4a88b6c3ac98c5aa424956c0ac9895aa2a82c6c0ac98c5aa4a8906c0ac98c5ac4a8aa6c0ac99adaa6092a6c0ada8c5aa424786bf6c98c5aa4a8aa6
  | 5, 2, 1 => 0xc0ac98c5aa498786c0afab26256a8aa6c0ac99ae316a92a6c0ac98c5aa4d8786c0ac98c5aa4b4aa6c0ac98c5a348caa6c7302b26316a9616c0ac99a2256a8aa6c0ac98c5aa4a8a46c0ac98c5aa520aa6ba2316a9894a8aa6c0ac9946316a92a6c0ac9ac2716092a6c0ac9881aa344aa6c0ae2b26256a8aa6caf1cad6316a8aa6
  | 5, 2, 2 => 0xc36c98c5aa4a8956c0ac98c5a34a8786c0ae0b26316a8786c0ac98c5954a8aa6c0ac98c5cd6a8e0600302b26317b59e5c0abd8c6106a8aa6c8f02b26256a8aa6c0ac98c5aa4a89b6c0ac9875f66a8ee6be2b58c5aa4a8aa6c4b02ae2316a8aa6c0ac98c5aa4a8466c0ac78c5aa4a8aa6c7302b26316a8926caeb58c5aa4a8956
  | 5, 2, 3 => 0xc0ac98c5aa340aa6c0ac996e316a92a6c0ac98c5aa5dcaa6c0ac99c61d6a8ee6c7302b262f6a8aa6c7302b26316a8956c0ac98c59e2a82b6c0ac9976106a92a6c0ac993a316a8d16c0ac98c5aa334aa6c0ac98c5aa4a8246c0ac98c5d66a92a6c0ac98c5f66a9216c0ac99be316a92a6c0ac08c5aa4a8aa6c0afa93a106a92a6
  | 5, 2, 4 => 0xc3ac9982316a92a6c0ac98c5aa42caa6c0ac98c5aa3a4aa6c0ac98b1aa4a8aa6c0ac98c5aa378aa6c0ac99f5aa3b8aa6c0ac99aa2a6a92a6c0ac98c59e2a8786c0ac98c5aa5c0d16c0ac98f1aa4a8336c0ac98c5aa344be6c0ac98c5cd6a8ee600302b26312a83f5c0ac98c59e2a8186c0ae78c5894a8aa6c0ac98c5e06092a6
  | 5, 2, 5 => 0xc0ac98c5d56a92a6c0ac98c592334aa6c0ac98c5e0344aa6c0ac9ad65b6a92a6caeb58c5f66a92a600302af5aa2a82b5c0abd8c5aa424aa6c0ac98c5aa4a8c16c0ac98c5aa468aa6c0ac98c59e2a8606c9ec9875a34a8aa6c0ac9aea316a8aa6c0ac98c5aa5f4aa600302b26316a95f5c7302b265d8c5aa6c9702b26256a8aa6
  | 5, 2, 6 => 0xc0ac98c5aa584d16c0ac9881aa4a8aa6002f4841aa4a8aa5c0afa841aa4a8926c0ac9af6316a8956c0ac99fdaa5c0ee6c0ac9865aa4a88b6caeb58c5aa344aa6c0ac98c5be6a92a6c0ac9ac1824a8aa6c0ac99f6256a8aa6c0ac99f6316a8786c0ac98c5aa3b8336c0ac98c5aa4a8856c0ac99c5aa3f06e6c0ac98c5aa4a8816
  | 5, 2, 7 => 0xc6702b26316a8aa6c0ac98c5aa4248b6c0aee8c5894a8786c0ae3b26316a8aa6c0ac9895aa5f8aa6c7302bea106a8aa6c7302b26716a9826c0ac98c5aa320aa6c0ac58c5aa48caa6c0ac98b5aa424aa6c7302b26658c5aa6c7302b26317d9aa6c6b02b26316a8aa6c0ac98c5aa344926caeb59c6316a92a6b26898c5aa4a8956
  | 5, 2, 8 => 0xc0ac98c5aa344956c7302b26718c5aa6c0ac9875aa3b8aa6c0ac98c5aa584cb6c7302b26286a8aa6c0ac98c5aa4a8896c0afa841aa4a8956c0ac98c5aa5f8606c0ac98c5aa464786c0addb26316a8aa6c9ec99f61d6a8aa6c0ac98c606799aa6c0ac98c5aa3fcaa6c3b02b26256a8aa6c0ac9939aa6092a6c7302b2631678956
  | 5, 2, 9 => 0xc0ac98c5aa5c12a6c0ac9af6317d9aa6c0ac9976316a8d16c0ac98c5aa4a8be6c0ac69c6316a92a6c0ac98c5e56a9096c0ac98c5aa484aa6c0ac98c5e36a92a6c0afab266b6a92a6c0ac98c5aa4a0aa6c0abd8c5aa2a8196002c9a9a316a92a5c0af4841aa4a8aa6c0ac98c5aa424a36c0ac993a316a92a6c0ac58c5aa4a8786
  | 5, 2, 10 => 0xc0abd8c5aa2a8956c0ac99fdaa3b8956c0ac98c59b424aa6c62b58c5aa4a8aa6c0ac98c5aa32c956c0ac98c5aa424a06c0ac98c5a54a8aa6c7302b0a316a8aa6c0ac98c5aa48c786c5702b26316a89b6c0ac98961d6a8aa6c0ac9895aa604aa6c0ac9ac2316a9056c0ac98c5e16a92a6c0ac98c5aa4f4aa6c0ac996daa4a8aa6
  | 5, 2, 11 => 0xc0ac9a9a316a92a6c0ac9af6718c5aa6c56c98c61d6a8aa6c7302b26317d99e6c0ac99ae316a9096c0ac98c5aa678956c0ac98c5aa534636c0ac9895aa470aa6c8ec98c5964a8786c0ac28c5aa4a8956c0ae78c5aa424aa6c0ac99c5aa4a8646c0ac98c5f6608ee6c0ac98c5aa384aa6c9ec5875aa4a8aa6c0ac99b2316a92a6
  | 5, 2, 12 => 0xc0ac98c5aa2d0616c4b02b26316a89a6c0ac98c5aa5852a6c0ac98c5f66a8d16c0ac98c5aa420aa6c0ac98a9aa4a8786c0ac98c5aa614aa6c0ac98c5aa1e0096c0ac98c5e36492a6c0afa841f66a92a6caeb58c5aa4a8aa6c0ac9895aa4a8786c86c98c5964a8aa6c0adab26256a8aa6c0ac98c5aa4a8bd6c8ec98a9964a8aa6
  | 5, 2, 13 => 0xc0ac98c5cc6a92a6c7302b26718c59e6c0ac98c5aa534336ca702b2631678aa6c0ac98c5e66092a6c0ac98c5aa454956c0ac98c5aa664aa6c0a316a9092a8496c0ac98c59e2a84b6c0afa841aa344aa6c0ac99c5aa608d16c0ac98c5aa4a8926b26b58c5a64a8aa6c56c98c5aa470aa6c9ec9875aa48caa6c0ada8c5aa444786
  | 5, 2, 14 => 0xc0ac99edaa3a0aa6c0ac99c6316a8d16c0ac9abe316a92a6c9ec9875aa4a8786c7302b26317d8686c0ac98c5aa5e4726c0ac98c59e2a86e6c8f02b26317812a6c0ac98c5aa4f8aa6c7302b26316a8aa6c0afa9c6106a92a6c0abd8c5aa608aa6c0ac98c5aa558c96c0ac98c5ee6a8ee6c0ac98c5aa3b8726ad631875aa424aa6
  | 5, 2, 15 => 0xc0ac98c5aa440956c0ac9841924a8aa6c0ac985daa4a8aa6c0ac98bdaa4a8aa6c0ac98c5aa4a8956c0ac98c5aa4a8806c0ac9975aa6092a6c0ac98c5d36a8e16c0abd8c5f66a8aa6c0ac98c59e2a8676c0ac99fdf66a8ee6c0ac99c6316a8f76c0ac98c5f66a8cb6c0ac98c5de6a92a6c0af2b26316a8aa6c0ac98c5aa5d4956
  | 5, 3, 0 => 0xc0ac98c5aa434aa6c0ac98c5aa4ccaa6c0ac9a66316a92a6c0adbb26316a8aa6c0ac98c5aa4fc95600302af6316a89d5c0ac98c5f06a92a6c0ac98c5aa4a8796c0ac98c5aa4a8a26c7302b26688c5aa6c0ac98c5924a8926c0ac98c5f66a99e6c0ac99861d6a8ee6c0ac98c5aa4a87d6c0ac28c5f66a92a6c0ac68c5aa4a8aa6
  | 5, 3, 1 => 0xc0ac29c6316a92a6c0ac98c5c06a92a6c7302b26256a89d6c0ac99c6316a8ca6c72e8b26316a8aa6c0ade8c5aa3a0aa6c0ac98c5a63b8aa6c0ac99c6316a9386c0abd9c6316a8aa6c0ac99fe716a8ee6c0ac98c5aa4a8b16c7302b2631648aa6c0ac99c6316a8cb6c0ac28c5aa344aa6c0ac98c5aa5b92a6c0ac9976316a92a6
  | 5, 3, 2 => 0xc7302b26608c5aa6c0abd8c6086a8aa6c0ac98c5aa4c0aa6c0ac98c5aa3a8aa6ba2c98c5aa4a8956c7302b263174daa6c0ac98c5c56a8c96bcae8b26316a8aa6c6302b26226a8aa6c0ac98c5924a8956c0ac98c5aa500aa6c7302b26316a8a76c0ac99c6316a99e6c0ac98c5f66a9156c0ac9af6316a8aa6c0abdad6316a8aa6
  | 5, 3, 3 => 0xc0ac99c6316a9156c5702b26316a9706c6302b26316a89c6c0ac9996316a92a6c0ac98960f6a8aa6c7302b2631678aa6c0ac98c5f66a92a6c0ac993a316a8f86c0ac994e316a92a6c0ac98c5aa390956c6302b26316a8786c0aeeb26317b92a6b26b0a9a316a92a6c0ac98b5aa3b4aa6c7302b268f608aa6c0a988c5f66a92a6
  | 5, 3, 4 => 0x302b26256a8955c0ac98c5aa344aa6c0ac98c5e56a8e56caf02b26256a8aa6c0ac993a316a9096c0ac98c5f66a93f6c0ac98c59e4a8956c0ac98c5aa3b8216c0ac98c5aa5a52a6c0afa841aa4a8aa6c0ac99c5aa6092a600302b265d6a8ee5c0ac98c5aa4e4aa600302af6316a8755c0ac99ae1d6a92a6c0ac9a3d824a8956
  | 5, 3, 5 => 0xc0ac98c5aa424be6c0ac99c6316a92a6c0ac98c5aa3a0786c0ac98c5aa4a8b86c0ac9a62316a92a600302b263c6a92a5c0ac98a1aa4a8aa6c0ac9aaa316a92a6c0ac98c5aa324786c0ac98c5f6344686c0ac98c5f168d2a6bd2c98c5aa464aa6c0ac98c5aa3dcaa6c0ac98c5b56a92a6c0a989c6316a92a6c0ac98c60b6a92a6
  | 5, 3, 6 => 0xc0ac98c5aa3c0aa6c7302b12316a8aa6c0ac98c5aa37caa6c0ac98c5994a8aa6c0ac98c5f66492a6c7302b26317b5aa6c7302b26317a9aa6c8302b26256a8aa6c7302b26618c5aa6bd2c98c5aa4a88d6c92c98c5e56a92a6c0ac98c5cf6a92a6c0ac98c5aa5b52a6c0ac98c6016a8aa6c0ac98c5aa5c1096c0ac98c59e2a89d6
  | 5, 3, 7 => 0xc0ac98c5aa4a8ac6c0ac98c5aa4e0aa6c0ac98c59e2a8036c0ac9af631678aa6c0ac99fdaa3b8aa6c0afa841924a8aa600302af6316a8565c0ac98c5aa32caa6c0ab58c5aa32caa6ba2c98c5f66a92a6c0ac98c5aa5ad2a6c0ac98c5a33b8aa6c0ac98c5aa4a8456c0ac99c6316a93f6c62b58c5aa424aa6c0ac9ab6316a92a6
  | 5, 3, 8 => 0xc0ac9a3df66092a6c0ac98c605344aa6c0ac98c5aa3b8a66caeb58c5aa424aa6c0ac98b5a64a8aa6c0ac98c5aa678aa6c0abd8c5aa620aa6ba2c98c5aa344aa6c9f02b2631678aa6c0ac28c5aa4a8aa6c0ac98c5e26a92a6c0ac98c5aa328aa6c0ac98c592344aa6c0ac98c604344aa6c0ac99c5896092a6c0ac98c5aa5b0ee6
  | 5, 3, 9 => 0x302b26257d9aa5c0ac99fe256a8aa6c0a31841cd6a92a6c0ac98c5aa424926c0ac98c5f66792a6c0ac98c5d36a8d16ba2c99c6316a92a6c0ac98c5aa585096c0ac98c5aa5f45f6c0ac98c5aa370aa6c0ac99c63e6a92a6c0ae2af6316a8aa6c0ac99c6316492a6c7302af6256a8aa6c7302af6316a8786c7302b26196a8aa6
  | 5, 3, 10 => 0xc8f02af6316a8aa6c0ac98c5aa530aa6c0ac98c5aa454aa6c0ac98c5aa5f89d6c0ae68c5aa4a8aa6b0a316a9964a8aa6c7b02b26316a8aa6c0ac98c60432caa6bd2c98c5aa4a8786c0ac99c5aa5952a6c0ac9a3d82344aa6c0afaaf6316a8aa6c5702b26316a8956c0ac9865aa4a8956c62c98c5aa418aa6c0ac9982316a8d16
  | 5, 3, 11 => 0x302b2671895aa5c0ac98c5d36a8cb6c0ac99c6316792a6c0ac99edaa3b8aa6c0ac98c5aa5e8606c0a988c5aa4a8aa6c0ae0af6316a8aa6002c9895aa2a80d5c0ac98c60c795aa6c0ac98c5aa558ee6c0ac98c5f66dd2a6c0ac997a316a92a6c0ac9a3e716092a6c0ad28c5aa424aa6c0ac98c5f26a92a6c0ac98c59e344aa6
  | 5, 3, 12 => 0xc0ac98c5f64a8686c0ac98c5aa440aa6c0aea8c5894a8aa6c0ac98c5fe324aa6c0ac98c5aa4a8aa6c0ac98c5aa354aa6c0ab68c5aa424aa6c7302b26317b59e6c8ec98c5e66592a6c0ac98c5ee6592a6c0ac98c5aa424956c0ac98c5aa4a8bc6c0ac98c5aa5d4aa6c0ab58c5aa424956c0ac98adf66a92a6c0ac98c59e624aa6
  | 5, 3, 13 => 0xc0acb8c5aa4a8aa6c0aee8c5893b8aa6c0ac98c5aa4bcaa6c0ac98c5c46a92a6c0ac98c5aa480a06c0ac98c5aa4fcaa6c0ac98c5ae344aa6c0ac9976316a9096c0ac9865aa3a8aa6bfaf4b26316a8aa6c0ac98c59e2a8566c0ac98c5aa4a8b36c0ac9986316a8d16c0ac98c5c16a92a6c0ac99e2316a8aa6c0ac98b5aa498aa6
  | 5, 3, 14 => 0xc0ac98c4d12a8476c0ac98c6206a8aa6c0ac994e196a92a6c0ac99a2316a92a6c0ac98c5ee6a97d6c0af8841aa4a8aa6c0ac98c5aa5f4726c0aca8c5aa4a8aa6c0ac98c5aa4a8996c0ac98c5aa3b0aa6ba2c98c5aa454aa6c72dfb26316a8aa6c9702af6316a8aa6c0ac98c5e56092a6c7302b2631735aa6c0ac98c5aa578d16
  | 5, 3, 15 => 0x312b2631658aa5c0ac98c5aa4a8696c0ac98c5924a8aa6c0ac98c5aa34caa6c0ac9975aa3b8786c0ac98c5aa4a8236c0ac9aa6316a92a6c0ac9a3e31678aa6c0ac58c5aa3b8aa6c0aeeb26256a8aa6c5702b26317d9aa6bc6c98c5aa4a8aa6c0ac9865f66a92a6c0ac9895aa2a80d6c0ac98c5aa2d0096c0ac99c6116a92a6
  | 5, 4, 0 => 0xc0ac98c5a34a8a36c0ab58c5f66a9096c0ac98c596480aa6c0ac98c5aa4a88e6c0ac98c5aa4a8a76c7302b26316a8336c0ac96a8ee2a8486c0ac98c5aa4a8316c0ac98c5aa400aa6c0ac9895aa4a89d6c0ac98c5f66a9166c0ac98b5aa4a8a66ba2c98c5aa4a8aa6c0ac9865aa344aa6c0ac9981aa6092a6c0ac98c5c56a8ee6
  | 5, 4, 1 => 0xc0ac98c59e2a8686c0ac98c5aa5a5096c0afa841aa424aa6c0ac9a3d824a8aa6c0ac9982316a92a6c0ac99c5aa60909600302b26226a8aa5c0ac9ac1bc6a92a6c0ac98c5ed6a99e6c0ac98c5d36a92a6c5702b26718c5aa6c0ac98c5bd6a92a6c0ac98c5a6340aa6c0ac99c6196a92a6c0ac98c5aa390aa6c0ac98c5f66a9096
  | 5, 4, 2 => 0xc0ac99c6316a9096c0ac9a21aa3b8aa6c0ab59c6316a9096c0ac9a86316a92a600302b263c4a83e5c0ac98c5aa590956c0ac98c5aa4a898600302b26256a8aa5c0ac98c5aa45caa6c8ec98c5963b8aa6c0ac98c59e4a8aa6c3b02af6316a8aa6ad631659894a8aa6c7302b32316a8aa6c0abd8c5aa5f8aa6c5702b2631664aa6
  | 5, 4, 3 => 0xb26608c5aa6592a6ba2c98c5894a8aa6c0ac98c5aa2a8266c2ac98c5aa4a8956c0ac9985aa6092a6c0ae28c5aa424956c0ac98c5a74a8aa6c0ae9b26316a8aa6c0ac98c5aa3e8786c0ac98c5aa254516c0ac98c9aa4a8aa6c0ac99c63164d2a6c0ac9895aa3b8aa6c0ac98c5aa3b8786c0ac9ac2316a8ee6c4b02b2631658aa6
  | 5, 4, 4 => 0xc72c98c5aa470786c0ac9986316a92a6c0ac9922316a8ee6c0ac98c5cd6a8d16c0ac98c5f66a9416c4ac98c5aa470aa6c0ac98adaa4a8aa6c0ac98c5aa5c0fc600302b2668895aa5c0ac9a96316a92a600302ae2316a8aa5cb702b2631678aa6c0ac98c5aa5e4786c0ac98c5aa5e05e6c0ac98a9aa3b8aa6c0ac98c5f66112a6
  | 5, 4, 5 => 0xc0ac48c5aa4a8aa6c0ac9865aa454aa6c0ac98c59e2a83e6c0ac9871aa4a8aa6c0ac98c5aa38caa6c0abd8c61d6a8aa6c0ac98c5aa584e56c0ac28c5aa424aa6c0ac98c5aa5792a6c0ac98c5aa478aa6c0ac98c6256a8786c0ac98c5ed6a92a6c0ac996daa4a8726c0ac98c5aa5b8956c0ac98c5ea6a92a6c72c9895aa470aa6
  | 5, 4, 6 => 0xc0ac9865aa4a8aa6c0adaaf6316a8aa6c0ac98c5aa588956c0ac98c5aa54c956c0ac58c5aa4a8776c7302b26317d9826c0abd8c5aa470aa6c0ac98c5aa510aa6c0ac98c5aa57cd16c62c9ad6316a8aa6c72c98c5aa5ecaa6c0ac98c5aa4a8326c9ec9875aa3b8aa6c0ac99f9aa3b8aa6c0aee8c5894a88b6c0ac9841f66092a6
  | 5, 4, 7 => 0x302b2625678aa500302b2631678785c0ac98c5e06a8ee6c0ac98c5aa3e0aa6c0ac98c5aa394956c0ae28c5f66a9096c0ac98c5aa62caa6c0ac9895aa658aa6c4b02b26206a8aa6c0ac98c5aa570d16caeb58c5aa4a8726c0ac9a11824a8aa6c0ac98c5aa344336c0abd895aa4a8aa6c0abd8c5aa4a8786c5702b26316a8aa6
  | 5, 4, 8 => 0xc0ac98c5934a8aa6c0ac98c5aa494aa6c0ac98c5aa424aa6c0ab58c5aa424aa6c0ac98c5aa4a81b6c36c98c5aa4a8726c0ac98c5f46a92a6c0ac98c59e2a83f6c0ac98c5aa40c786c0ac98c5aa458aa6c0ac98c5e04a8656c0ac9ac2316a9036c0ac99ae316a8fb6c0ac58c5aa4a8a36c0ac99ea316a8aa6c0ac98c5d26a92a6
  | 5, 4, 9 => 0xba2c9865aa4a8aa6c0ac98c5aa48ca36c8302b26316a89d600302b26b06092a5c0ac98c5f665d2a6c7302b26316a8a16c0ac98c5aa3f0956c0ac98b5aa4a8786c0ac98c6066a8956c0ae29c6316a9096c7302b26317b9aa6c0ac98c596344786c12c98c5aa4a8aa600302b2631780d15c7302b26316a8726c0ac98c5f6424686
  | 5, 4, 10 => 0xc0ac98c597344aa6c0ac98c5f64a8646c0ac98c610678aa6c0ac98c608584d16c9ab58c5aa4a8aa6caeb58c5a64a8aa6ad6316a996424aa6c0aebaf6316a8aa6c0ac98c5af4a8aa6c0ac98c5aa544aa6c0ac98c5ed6792a6c0aec8c5894a8aa6c0ac98c5aa3b8846c0ac9865894a8aa6c0ac99d2316a8aa6c0adc8c5aa32caa6
  | 5, 4, 11 => 0xc0ac98c5de4a8956ba2c98c5aa424aa6c7302b26316a8ae6c0ac98c5aa574d16c0ac98c5f66a8e56c0ac98c5aa4a8636c0ac98c592424aa6c0ac9a2d824a8aa6c0ac98c5aa534786c0ac9895aa2a82b6c0ac98c5cd6a92a6c0ab58c5cd6a92a6c0ac98c5aa44495600302b25b54a82b5c02c98c5aa4a8aa6c0ac98c6126a8aa6
  | 5, 4, 12 => 0xc0ac98c5f6608d16c0ac98c5d36a9096b1631875aa4a8aa6c0ac98c5aa57d2a6c7302b2631698aa6c8ec98c5964a8a06003028c59e2a8185c0ac9895aa2a8786c0a488c5aa6252a6c0ac98c5aa2a8146c0ac98c5aa504aa6c0ac98c60d6a8e56c7302af6316a89d6c0ac98c5aa404aa6c0ac98c5aa4d8be6c0ac9895aa2a8186
  | 5, 4, 13 => 0xc4b02b26316a9616c0ac99c6658c5aa6c0ac98c5f66a8fc6c0ac98c5aa5712a6c0ac98c5aa4a8946c0ac98a9aa4a8a06c6302af6316a8aa6c0ac98c5aa4a8336c0ac99c6316a8e56c0ac98c5a64a8956c0ac98c6067d9aa600302aea316a8aa5c0ac9a3d82424aa6c0ac98c608344956c0ac9895aa2a8606c0ac9982316a9096
  | 5, 4, 14 => 0xb26c5875aa4a8aa6c72c98c6056a8aa6c0ac98c5c56a8de6c0ac98c5aa4a8286c0ac9a2a316a8aa6c0ac98c5aa590aa6caeb58c5aa498aa6c0ac99c5aa608fc600302b265b6a92a5c0ac98c5aa480956c0abd8c60f6a8aa6c0aba8c5aa3b8aa600302b26252a83e5c9ec9875aa4a8a3600302b259e2a82b5c0ac98c59e424aa6
  | 5, 4, 15 => 0xc0ac9942316a92a6c7302b26316a8216c7302af6316a8756c0ac99c5aa3b86e6c0ac98c5ee6a8d16c0ac99c631819aa6c0ac98c5aa34472600302af6316a8955c0ac98c5f66a9116c0ac98c5f66a8dd6caf02af6316a8aa6c0ae28c5aa424aa6c0ac98c5aa2a8516c0ac98c5f66e92a6b26a6a3e316a92a6c0acc8c5aa4a8aa6
  | 5, 5, 0 => 0xc0ac99c6316a9116caeb58c5aa4a8a66c0ac98c5f65512a6c0ac98c5aa4a8a96c0ac9ac6316a8aa6c0ac98c5aa5b8aa6c7302b26256a8956c8302af6316a8aa6c0ac98a9964a8aa6c4b02b26316a8956c0ac9986316a9096c0ac98c5ff6a8aa6bd2c98c5aa3b8aa6c0ac98c5aa33caa6caee0ad6316a8aa6c0ac99c6316a8fc6
  | 5, 5, 1 => 0xc0ac9865aa424aa6c0ac98c5aa4a8b06c0ac98c5aa2a8086c0ac98c5aa4a8a86c0ac98c5aa5f4786c7302b263168caa6c6f02b26316a8aa6c0ac98c5f66992a6c0ac98c5aa5845c6c0ac98c5aa498956c0ac98c5aa4a89e6c7302b26316b4aa6c0ae08c5aa424aa6c0ac98c6087d8d16c0ac98c60c7d9aa6c0ac98c5aa4d8956
  | 5, 5, 2 => 0xc0ac98c5aa364aa6c0ac99c631820d16c7302b26316a8a66c0ac98c5e0344786c0a848c5aa4a8786c0ac98c5a6344aa6c0ac98c5a34a8956c0ac9a1a31344aa6c0ae0b26316a8956c0ac98c5aa5f4606c0ac98c5aa588aa6c0ac98c5aa54caa6c0ac9ad6317792a6c0ac98c5f66a9206c0ac98c5aa5752a6c0ac98c5e66a8ee6
  | 5, 5, 3 => 0xc4b02b26317d9aa6c0ac98c59e2a8956c0ac9a0a718c5aa6c0ac99c6316a9206c0aeab26317d92a6c6302b263166caa6c0ac96e5aa4a8aa6c0ac98c5f6394686c0ac99c6316992a6c0ac99da316a8aa6c0ac9996316a8aa6c0ac98c5aa3b8b46c0ac98c5f66092a600302af6317d9aa5c0abd9fe316a8aa6c0ac98c5aa394aa6
  | 5, 5, 4 => 0xc0ac9879aa3b8aa6c0ada8c5aa3b8786c0ac98c5aa4a8936c0ac98c5aa4a8726c0ac98c5aa344216c0ac98c5f66a9266c0ac98c5aa3f0aa6c0ac98c5f66a936600302af6718c5aa5c0ac98c5aa4e4216c0ac98c6066a8aa6c0ac98c5aa3b89d6c0ac99c5f66092a6002bd8c5aa2a80d5c7302b26257d9aa6c0ac98c5aa3b4aa6
  | 5, 5, 5 => 0xc0ac98c5aa59cee6c0ac98c5a94a8aa6c0ac98c5cd6a9096c5f02b26316a8aa6c72c98c5aa4709d6c0ac98c5aa4a8a16002b58c5a64a8aa5c7302b2671895aa6ca702b26256a8aa6c0ac99f6316a8956c0ac9875aa3b8786c0ac28c5aa480aa6c4b02b26718c5aa6c0ac9895aa2a84b6c3ac98c5aa3b8956c0ac98c5ee6a92a6
  | 5, 5, 6 => 0xc7302bba31624aa6c4702b26316a8aa6c0ac99c6316a926600315b261d6a8aa5c0ac98c5aa49caa6c0ac99c6316a9366c0ac9895aa2a86e6c0ac98c606344aa6c0ac58c5aa420aa6c0ac98c5aa464926c0ac98c6256a89d6c0ac98c5aa3ec956c0ac98c5f668d2a6c0ac98c5aa444aa6c0ae0b26317d9aa6c0ac98c5aa374aa6
  | 5, 5, 7 => 0xc0aee8c5894a8956c0af5b26316a8aa6c62c98c5aa470aa6c0ac98c5c96a92a6c0ac996daa4a8786c0ac98c5a3344aa6c0ac9a19824a8aa6ad6318b5aa4a8aa6c56c9875aa3b8aa6c0aeeaf6316a8aa6c0ac99a6316a92a6c0ac9a8e316a92a6c0ac98c5de4a8aa6c0abd8c5aa2a80d6c0ac98c59e608aa6c0ac98c5aa4a8356
  | 5, 5, 8 => 0xc0ac98c5aa2a8066c0ac98c5aa424336c0ac98c5aa464956c0ac98c608344aa6c0ac98c60c6a8aa6c0abd8c5aa4a89d6bbec98c5f66a92a6c0ac99c63168d2a6c0ae0b26718c5aa6c0ac98c596324aa6c7302b16316a8aa6c0ac98c5e6658d16c0ac98c5f6678aa6c0ac98c5aa4a8ae6c0ac98c5aa35caa6c0ac98c5f36a92a6
  | 5, 5, 9 => 0xc0ac9982316a8fc6c0ac98c5aa4a8626c0ac98c5aa4dcaa6c0ac99c6316a9246c0ac9a0e316a8fc6c0ac98c5c86a92a600302b26316789d5c0ac58c5aa4a8956c0ac98c5aa4a8876c0ac98c5aa4a86f6c0ac98c5a64a8aa6c7302b2631715aa6c0ab58c5a64a8aa6c0ac98c5aa2a8616c0ac98c5aa344a66c0ac98c5aa560d16
  | 5, 5, 10 => 0xc0ac98c5aa4a8866c0ac98c5aa4fc626c0ac98c5aa4a81f6c0ac99f6317d9aa6c0ac99c631678aa6c0ac98c607344aa6c0ac98c606678aa6c5702b261d6a8aa6caeb58c5aa4a8786c0ac9a0a316a8aa6c0ac98c5aa480aa6b26b58b5aa4a8aa6c8ac98c5964a8aa6c0ac98c5ee6a8e46b26b58c596344aa6c0adc8c5aa424aa6
  | 5, 5, 11 => 0xc0ad28c5aa4a8786c4b02b26316a8aa6c0ac98c608678aa6c0ac98c5aa4a8826c0ac98c5aa620aa6c0ac9a72316a92a6c8f1cb2631658aa6c0ac98c5aa48c956c0abd8c5aa3b8aa6c4ac98c5aa338aa6c0ac98c5aa558d16c0ac9ad631678aa6b96c98c5aa4a8aa600302af6316a8aa5c0ac98c5f67a9aa6c86c9875aa4a8aa6
  | 5, 5, 12 => 0xb26b58c5e56a92a6b26c28c5964a8aa6c7302b262a6a8aa6c0ac98c5aa5d1036c0ac9975aa4a8ee6c0aee8c5f66252a6c8ec98c5964a8956c0ac98c5aa5f85e6c0ac99f6718c5aa6c9ec9982316a92a6c0ac98c5aa4a8216c0abd8c5aa4a8756c0ac98c5aa5f8e56c7302b26256a8aa6c7302b26316a8786c7302b26b08c5aa6
  | 5, 5, 13 => 0xc0ac58c5f66a92a6baac98c5964a8aa6c0aee8c589344aa6c0ac98a9aa4a8956c0abd8c6256a8aa6c0ac98c5bf6a92a6c0ac98c5aa254096c0ac98c5aa4fc216c0ac98c5b54a8aa6c0ac9895aa4a8956c0ac98c5f76a92a6c0ac98c5aa498aa6c0ac98c5f66a9196c0ab58c5aa498aa6c72bd8c5aa470aa6c0ac98c5aa4d8aa6
  | 5, 5, 14 => 0xc0ac98c5aa5f8fc6c0ac98c5fd6a8aa6c0ac9a0a608c5aa6c0ac9895aa2a89d6c0ac99ba316a92a6c0ada8c5cd6a92a6c0ac98b5aa3b8aa6c0ac98c5ee4a8686c0ac98c5ad4a8aa6c9ac9875aa4a8aa6c4ac98c5aa658aa6c7302b2668895aa6c0ac98c5aa430aa6ba2c98c5aa4a8866c0afa841aa464aa6c7302b26488c5aa6
  | 5, 5, 15 => 0xc0ac98c5aa448aa6c0ac98c5aa4a87b6c0ac98c5aa5b12a6c0ac98c5d36092a6c0ac99c6316a9196c0ac98c5f6609096c0ac58c5aa344aa6c0ac98c5aa3c8aa6c0ac98c5aa3f8aa6c9f1cb261d6a8aa6c0ac98c5aa3b88b6c0ac98c5aa57c956c0ac98c5a34a8aa600302a62316a92a5c0ae0b26316a8aa6c0aee9c6316252a6
  | 5, 6, 0 => 0xc4ac98c596344aa6c0ac993a316a8e86c0ac98c5aa4a8a66c0ac99aa316a92a6c0ac98c5aa5612a6c0aee8c58932caa6c0abd8c5aa658aa6c0ac98c5f66a9236c0ac9895aa2a8036c0ac59c6316a92a6c0ac9af6256a8aa6c9ec9875aa4a8956c0ac9af6316a8786c0ac98c5f66a9056c0ac98c5c56a8d16c0ac98c5aa490aa6
  | 5, 6, 1 => 0xc8ec98c5f66592a6c0ac98c5aa5c0c96c0ac98c5aa4a87a6c0ac98f1aa4a83e6bbec98c5aa4a8aa6c0ac9a06316a8d16c0ac99adaa4a86e6c0ac98c5aa4a8c36c9f02b26256a8aa6c0ac98c5aa348aa600302af631678aa5c0ac98c5aa3b8a36c7302b26317bdaa600302b2631678565c0ac9895aa2a86d6c0ac98c5aa3d4aa6
  | 5, 6, 2 => 0xc0ac98c5aa424726c0ac18c5aa4a8aa6c7302b2625678aa6c0ac9895f66a92a6c0ab58c5aa424726c7302b2631678786c0ac99ca316a92a6c0ac98c5cd6a8e56c4b02b2631678aa6c0ac98c5aa5d8606c32c98c5aa4a8956c0ac98c5aa5c0e86c0ac98c5e56a8ee6c0ac98c59e620aa6c0ac98c5aa538aa6c7302b2631781aa6
  | 5, 6, 3 => 0xc0ac99f6316a8aa6c0ac98c5aa5592a6c0afa841aa4a8786c0a316a92a1e0546c0ac98c5aa4a8836c0ac98c5aa3b8a06c0ac98a9f66a92a6c8ec98c596344aa6c0ac99c6316a9236c0ac98c5f66a8096c0ac98c5ee6a909600302b263166caa5c0ac99c6316a9056c0ae2b2631678aa6c0ac98c5bb344aa6c7302b2631684aa6
  | 5, 6, 4 => 0xc0ac98a9aa344aa6c0ac99ae316a8ee6c0ac98c5aa5c05d6c0ac98c5aa3ecaa6c0ad98c5aa4a8726c8ec99c6316592a6c0ac98c5ea6a8aa6c0ac9a7a316a92a6c0aee8c589454aa6c0ac98c5aa4a8206c0ac9895aa344aa6c0ac98c5aa344786bdac9875aa4a8aa6c0ac9ac2316a8d16c0ac98c5aa408aa6c0afab2631678aa6
  | 5, 6, 5 => 0xc9ec9875f66a92a6c0ac99c62a6a92a6c0abd8c5aa2a82b6c0ac98c5aa524aa6c0ac98c5aa46caa6c0ac98c5aa584c96c0ac98c5aa3b89b6c0ac99c6316a8096c0ac9a1daa4a8aa6c0ac9895aa624aa6c0ac98c5f66292a6c0ac99c6256a92a6c0ac98c5aa47caa6c7302b26316a8846c8f02b2631678aa6c0ac98c5aa4a8b56
  | 5, 6, 6 => 0xc0ac9ab2316a92a6c0ac9895aa2a8566c8ec28c5964a8aa6c0ac99fdaa3b8786c0ac98c5aa32c786c0ac98c5aa3c4aa6c0abd8c5aa2a8186c0aee8c5894a8aa6c0ac98c5f46992a6c0ac9922316a8f76c0ac98c5aa4a8b96c0ac9922316a8d16c6302b26316a8956c0ac98c5aa3d0aa6c0ab88c5aa344aa6c0ac98c5aa5f49d6
  | 5, 6, 7 => 0xc9ec99c61d6a92a6c0abd8c5aa2a8606c0ac9895aa678aa6c0ac98c5aa678786c0ac58c5aa4a8aa6bd231841aa4a8aa6c0ac28c5aa4a8786c0ac98c5f96a8aa6c3ac98c5aa5f4956c0ac98c5ab4a8aa6c0ac9912316a92a6c0ac98c5aa464aa6c8ec98c5e56a92a6c9ec9875aa344aa6c0ac98c5a6424aa6c0abd8c5aa2a8786
  | 5, 6, 8 => 0xc0ac99c5fa6a92a6c0ac9a06316a92a6c0ac98c5e06a8d16b26b5875aa3b8aa6c0ac98c5aa3bcaa6c0ac9875f66092a6c4ac98c5964a8aa6c0ac98c5aa4a8ab600302af6312a83e5c0ac98c5aa3a0956c0ac98c5c56a92a6c0ac9a3e256a8aa6c0ac98c5aa324956c0ac28a9aa4a8aa6c9702b2631678aa6c0ac98c5aa4a88d6
  | 5, 6, 9 => 0xc0ab0a62316a92a6c6302b26317d9aa6c0ac9889aa4a8aa6b26a68c5f66a92a6bd2c98c5aa4a8926c0ac98c5aa4a4aa6c0ac98c5ed678aa6c0ac98c5aa424216c0ac9ac1aa6092a6bd2c9841aa4a8aa6c0ac98c592464aa6c0ac98c5aa48caa6c0ac98c5aa454786bbae88c5894a8aa6c0ac98c5aa414aa6c0ac98c5aa604aa6
  | 5, 6, 10 => 0xc5302b26316a8aa6c0ac9905aa3b8aa6c0ac98c5fe344aa6c8ec98c5964a8aa6c0ac9895aa2a868600302b26206a8aa5c0aee8c5d36252a6
  | 6, 0, 0 => 0xc0ac98c5aa625092a9f02b26316a92a3b878700302b26716a92a0ad800c0ac98a9aa4a8aa6c0adab26316a8ee2a9f02b26718c5aa4a909700302b26316a8aa025b02b26316a92a2a8407c0ac98c6046a9092a9c00c0ac9895aa4a8aa600302b26316a92a1e1800b25aa4a8aa0ac0d600302b26b08c5aa4a9b1cc0ac98c5aa2a8957c0ac98c5aa6112a2a9f02b26316a91c3b8aa7
  | 6, 0, 1 => 0x302b26316a9703b9b02b268f8c5aa424aa7c7302b26316a9822a9f02b2631841aa4a8aa7c0ab58c6106a92a2a9f02b26316a92a2a83d700327b261d6a92a2a9b23c0ac98c5964a8aa7c0ac98c5aa4a8aa111f02b26316a9092a8567c0ac98c5aa424cb2a9f02b26106a9824a8aa700302b26488c5aa4a9b02b268b8c5aa4a8aa7c2702b26316a92a2a9f02b26316a92a2546c7
  | 6, 0, 2 => 0xc0ac98c5f66a92a255f02b26316a98c4a8aa700308c0ac98c5aa2a9b02b26316a8ee2a84e7003028c5aa4a8aa061b02b26316a9964a8787caec9ad6316a92a2a9c00c0ac98c5e06a92a6c0ac98c5aa4a8aa0f1f15c0ac98c5aa4a8aa700302b26316a8aa139b1cc0ac98c5f66a8aa7c0ac98c5aa6092a255f02b26316a97c4a8aa700302b26316a8aa13db02b26316a961344aa7
  | 6, 0, 3 => 0xc7302b26b58c5aa2a9f02b4ac98c5aa4a8aa7c0ac993a316a92a2a9c00c0ac96a92a2a82b6c0ac98c6136a92a2a9f02b26316a9974a8aa7c0ac98c5aa4a9092a9f02ad6316a92a424aa7c0ac98c5aa344aa255f1cc0ac99c6316a8aa700302b26316a85612db02b26316a97e2a8607c0ac98c5aa424aa1a1c00c0ac9902316a92a6c9f02b261d6a92a2a9c00c7302b26316a89d6
  | 6, 0, 4 => 0xc0ac98c5aa4a8780adf02b2631821aa4a8957c0ac98c5f66a9824a9f02b26b68c5aa4a8aa7c0ac9ad6316a92a255f1cc0ac98c6086a8aa7c0ac98c5aa5c12a2a9f02b26316a92a2f8aa7c0ac98c5aa4a8aa191c00c0ac96a93f2a82b6c0ac99c6316a92a255f02b26316a92a2a81c700302b26316a92a211b02b26316a92a2a86a700318c0ac98c5aa2a9b0cc0ac98c5aa4a8aa7
  | 6, 0, 5 => 0xc0afa8c6106a92a2a9c00b26316a92a2d00d6c0ac99c6316a9824a9f02b2631835f66a92a7c0ac98c5aa3b8e82a9f02b26316a982344aa7c0ac98c5aa4a878061f02b26316a8ee324aa7c0ac98c5f66a92a395c00c0ac98c5aa3a0aa6c0ac98c5aa424aa0f9c00c0ac98c5aa3b895600302b26316a8c92a9b02b26316a9784a8aa7c0ac98c5aa4a9062a9f2bc0ac98c5aa3b8aa7
  | 6, 0, 6 => 0xc0ac99c6316a8d12a9f02b26b58c5f66a92a70031cc0abd8c5aa2a9b02b26316a92a2a80a70031cc0ac98c5aa159b02b26316a92a2a8427c0ac98c5ba6a92a2a9c00c0ac98c5aa42478600302b26314a8780f9b02b26316a8ee2a85d7c0ac99c6317d9aa4a9f02b26316a92a2a8927c0ac98c5aa4a878181f02b26316a9614a8aa7c0ac98c60e6a92a2a9f02b26317d9aa344aa7
  | 6, 0, 7 => 0xc7302b8ac98c5aa2a9f22c0ac98c5aa4a8aa700302b26317d9aa3b9b02b267f8c5aa3b8aa7c0ac9ad6316a8d12a9c00bd2c98c5aa4a8aa6c0ac98c5aa4a8aa255f02beac98c5aa4a8927c0ac98c6087d9aa4a9f02b26358c5aa4a8aa7c0ae28c5aa4a9092a9f02b26316a92a2a86c700302b26716a92a1b9b02beac9841aa4a8aa7cb302b26316a92a2a9f02b26316a92a2a8547
  | 6, 0, 8 => 0xc0ac98c6106a9092a9f02b26378c5aa4a8aa7002c98c5aa3b8aa035b02b2631781aa4a8787c0ac98c5aa6992a2a9f02b26868c5aa4a8aa7c0ac9976316a92a2a9f02b8ac98c5aa4a8957c7302beac98c5aa2a9f02b26316a92a0f8337c0ac98c6086a8d12a9f02b26b59c6316a92a7c0ac98c5aa5512a2a9f02b26758c5aa344aa7c0ac99c6316a92a3f1f02b26316a92a2d00d7
  | 6, 0, 9 => 0xc1702b26316a92a2a9f02b26316a92a1e06b7003028c5aa424aa061800c0a314a8aa0f8186c0ac98c6006a92a2a9f02b26316a9824a8aa7c0ac9b0a316a92a2a9f02bd2c98c5aa4a8aa7c8f02b26316a92a255f02c06c98c5aa4a8aa700302b2631799aa4a9b2bc0ac98b5aa4a8aa700302b26718c5aa3b9b02beac98c5aa4a8957c0ac99c631821aa4a9f23c7302b26316a8aa7
  | 6, 0, 10 => 0x302b25aa424aa0ad800c0ac94a8aa0f82b6c0ac98c60d6a92a2a9f02b26716a9824a8aa7c0aeeb26316a8ee2a9f25c7302b26316a8aa7c0ac98c5aa3b8aa035f02b26316a9634a8aa7c0ac98c5aa4a8aa179f02b26317d9aa4a8aa7c0ac98c5aa4a8e52a9f02b263f8c5aa4a8aa7c0aeab26316a92a2a9f02b26316e1aa4a8aa700302b26316a92a2d1b02b26428c5aa4a8aa7
  | 6, 0, 11 => 0xc0ac9ad6316a92a2a9f02b26316a9a34a8aa7c9f02b263168d2a2a9f02b8ac98c5aa344aa70030eb26316a92a255b02b2631625824a8aa700302b6a316a92a1e1b02beac98c5f66a92a7c4b02b26316a8d12a9f02b26316a92a3f0aa7c0ac99c6316a92a2a9f02b2631819aa4a8aa7002c98c5aa4a856035b02b8ac98c5f66a92a700302b26316a92a275800c0ac98c5aa344566
  | 6, 0, 12 => 0xc0ad9b26316a92a255f02b2631821aa4a8aa7c0ac98c5aa4a9112a9c00c0ac98c5aa2a8486c0ac98fa316a92a2a9f02b26316a978424aa7c0ac98c5aa425062a9c00c0ac98c5aa4a8576c0ae2b26718c5aa4a9f02beac98c5aa344aa7c0ac98c5e66a9964a9f02b26758c5aa4a8aa7c0ac98c5aa4a8aa141f02b26316a92a1e04b7c8f02b26317d9aa4a9c00c0ac98c5aa4a8586
  | 6, 0, 13 => 0xc3b02b26316a92a255f02b26316a97e4a8957c0ac98c6076a92a2a9f02b268f8c5824a8aa7c8f02b26718c5aa4a9f02b26316a92a25466700302b26316a92a079ac9ad6316a9964a8aa7c0adeb26316a8ee2a9f1cc3b02b26316a8aa7c0ac98c5aa5952a2a9f02beac99c6316a92a7c7302b26316a97e2a9f23c0ac98c5aa344aa7c0ac98c5aa4a8781b9c00c0ac98c5aa3b8aa6
  | 6, 0, 14 => 0xc0ac98c5aa4a8aa165f23c0ac28c5aa4a8aa700302b26316a97d255b02b26316a92a480aa7cbb02b26316a92a2a9f02b42c98c5aa4a8aa7c0ac98c5aa4a8eb2a9f02b2671982316a92a7c0ac9a0e718c5aa4a9f02b26316a8d12a85c700302b2631895aa2a9b02b261d841aa4a8aa7ca302b26718c5aa4a9f02b26318212a344aa70031cb26316a91c2a9b02b267c8c5aa4a8aa7
  | 6, 0, 15 => 0xc7302b6ac98c5aa2a9f12c0ac98c5aa4a8aa7c0ac98c5aa658ee2a9c0000302b2631678aa5c7302b26316a91c2a9f02bba316a9894a8aa7c0ac98c5f64a8aa1a1f02b2631845aa4a8aa7c0ac98c61d6a92a255f02b26316a92a2a843700302af6316a92a2a9800c0ac98c5aa4a8566c2f02b26316a92a2a9f02bbac98c5aa4a88b7c0ac98c5aa424aa255f1cc0ac98c61d6a8aa7
  | 6, 1, 0 => 0xc0ac98c5aa5f8d12a9c00c0ac98c596344aa6c0ac98c6196a92a2a9f02b26316a92a498aa7c0afab26316a92a2a9f02b6ac98c5aa4a8957c0ac98c5aa4d92a2a9f02b26316a92a2a8527c3b02b26317d9aa4a9f27c0ac58c5aa4a8aa7c0ac98c5aa4a91c255f02b26317d9aa5f92a7c0ae2b26316a92a2a9f1cc0ac9895aa4a8aa7c7302b26316a92a1e1c00c0ac98c5aa40caa6
  | 6, 1, 1 => 0xc0ac98c5aa4a8aa0a9f02b26316a9092a85e7c0ac98c5f66a9092a9f02b26316a92a2a81a7ca302b26316a92a2a9f0ec0ac99c6316a92a7c9f02b26316a9232a9c00c0ac98c5aa2544b6c0ae0b26316a92a2a9f02b26316a92a2a8007c0ac99c6316a97e4a9c00c0ac98c5aa4a88b6c8f02b26316a92a2a9f02b26316a982424aa7c3b02b26316a8d12a9c00c0ac98b5aa4a8aa6
  | 6, 1, 2 => 0xc0adcb26316a8d12a9f27c0ac98c5aa4a8787c0ac98c5aa3b8aa0adf02b26316a92a2a85c7c0afab26316492a2a9f02b26316a92a1e0587c0ac98c5aa4a8aa049f23b26316a9964a8aa700302b26316a92a28db02bb2c98c5aa4a8aa7c0ac98c61d7d9aa4a9f02b26608c5aa4a8aa700302b26316a94d2a9b02b26316edaa4a8aa7c0ac9a0e316a92a2a9f02b263174daa4a8aa7
  | 6, 1, 3 => 0xc0ac99f6316a92a2a9f02b26316a91c344aa7c0ac98c5aa3b8aa181f02b26718c61d6a92a7c0ac9ad6316a9092a9f02b26317d9cd6a92a700302b26316a92a281b02b6ac98c5f66a92a7c0ac98c5aa3b8aa1e1f02b26718c5aa424aa7c0ac98c5f66a92a471f02b26798c5aa4a8aa7c0ac98c61d6a8d12a9f25c0ac98c5aa4a8aa700302b2631795aa4a9b02b26316a8ee2a8187
  | 6, 1, 4 => 0x2c98c5aa2a84b035b02b26316a92a2a8667c0ac98c5aa4a89517df02b26316a9894a8787c0adab26718c5aa4a9f02b66c98c5aa4a8aa700302b26317d9aa12db02b26718c5aa4a91c700302b26313b8aa0f9b02b26618c5aa4a8aa7c0ac98c5aa6292a2a9f02b26316a92a344787c0ac98c5aa4a8aa005c00c0ac99ae316a92a6c0ac98c6086a9092a9f02b6ac98c5aa344aa7
  | 6, 1, 5 => 0xc0ac9ac28f8c5aa4a9c00c0ac98c5aa5f4aa6c0ac9875aa6092a2a9f02be2c98c5aa4a8aa7c831cc0ac98c5aa2a9f02b26316a92a308aa7caf02b26316a92a255f02bf2c99c6316a92a7c0ac98c5aa4a9192a9f02b26316a92a2a8157c0ac98c5aa4a878159c00c0ac99c6316a84b60031cc0ac98c5aa255b2bc7302b26316a8aa7c3b02b26316a92a2a9f02b26316a97e4a8aa7
  | 6, 1, 6 => 0xc0ac98c5aa4a8aa095f02b26316a92a25472700302b25aa4a82b085b02b8ac98c5aa424aa7c0ac98c5aa4a9232a9f2fc0ac98c5aa4a8aa7c0ac98c61d6a92a2a9f02b26316a9524a8aa7c0adcb26316a92a2a9c00c0a316a9362a8186c0ac98c5fe6a92a2a9c00c0ac98c5aa42456600302b26314a8560f9b02b26316a92a2a8557c0ac9a3e316a92a1e1f02b26316a8d12a84f7
  | 6, 1, 7 => 0xcaf02b26317d9aa4a9f02b26317d9aa394aa7c8f02b26316a9092a9f02b26316a92a2a8097c0ac98c5cd6a92a2a9f02b6ac98c5aa4a8aa7c0ad5b26316a92a2a9f07c0ac98c5aa4a8aa7c0ad4b26316a92a2a9c00c7302b26317d9aa6c7302b267f8c5aa2a9f02beac98c5aa424aa7c0ac98c5aa4a91c2a9f02b26316a92a1e068700302b26316a961345b02b26317b9aa4a8957
  | 6, 1, 8 => 0xc0ad3b26316a92a2a9c00c0ac993a316a92a6002c98c5aa4a895035b02b26316a8ee2a84b7c0ac98c5f66a92a0c1c00c0ac98c54d2a83e600302b26316a8d1255b02bf2c98c5aa4a8aa70031cc0ac99c6316a9b2bc0ac98c5aa344aa700302b261d6a8ee2a9800c0ac98c5aa2a84b6c0ac98c5aa6192a2a9c00c0ac98c5aa5f86060031cb26316a8aa035b02b267f8c5aa4a8957
  | 6, 1, 9 => 0xc2302b26316a92a2a9f02b267f8c5f66a92a7c0ac99c6316a8fc2a9f02b26316a92a2a84e7c7302bbac98c5aa2a9f1cc0ac98c5aa2a80d7c0ac98c5aa4a8aa13df02b26316a9704a8ee7c0ae4b26316a92a2a9c00c0ac98c5aa5c12a600302b26316a92a2f9b02b26316a8ee2a86e7c0ac98c5aa4a8780f9f2bc0ac99c6316a92a7c0ac98c5aa4a8aa0cdf02b26316a8d1324aa7
  | 6, 1, 10 => 0xc1b02b26316a92a2a9f02b267f9c6316a92a7c0ac98c5aa5f9092a9f02b26316a92a2a85f700302b26316a92a249800b26317d9aa4a80d600302b26316a9614a9800c0ac98c5f66a8d16c0ac99fe316a8d12a9f02b26b58c5aa4a8727c0ac998631875aa4a9c00caeb58c5aa4a8aa6c7302b26316a92a275f02bbac98c5aa4a895700302b26316a8aa135b02b26316a92a2540d7
  | 6, 1, 11 => 0xc0ac98c5aa4a8ee255f02b26316a92a324aa7c0ac98c6106a92a1e1c00c0ac98c5aa4a8956c0ac98c5f66092a2a9f2bc0ac98c5aa4a8aa7caf02ad6316a92a2a9c00b26718c5aa4a80d600302b26316a92a151b1cc0ac98c5aa3b8aa700302b26718c5aa345800c7302b26316a8aa6002c98c5aa344aa035800c0ac98c5ba6a92a6c3b02b26316a9092a9f18c0ac98c5aa4a8aa7
  | 6, 1, 12 => 0xc0ac98c5aa4a8aa1c1f02b268d8c5aa4a8aa7c0aeeb26316a8d12a9f02b26316a8d12a80d7c0ac98c5fc6a92a2a9c00c0a316a92a1e0186c7302b2631895aa2a9c00c0ac9976316a92a6c3702b26316a92a2a9f02b2631875aa424aa7c0ac98c5aa4a8aa0c1f20c0ac98c5aa4a8aa7c0aeeb26317d9aa4a9f02b26316a92a3a0aa7c0ac98c5f66a92a035f02b26316a9724a8aa7
  | 6, 1, 13 => 0xc0ac98c5aa4b92a2a9f27c0ac98c5aa3b8aa7c7302af6316a92a2a9c00c0ac96a92a1e02b6c0ac98c5aa4a9091e1f02b6ac98c5aa424aa7c0ac98c5aa4a8aa059f02bbac99c6316a92a7c0ac99c6316a92a035f02b26317b9aa4a8aa7c0ac98c5aa4a8aa175f02b26316a91c424aa700302b26316a8aa00db02b26316a92a2a872700302b26bd8c5aa2a9b02b26316a92a2a84c7
  | 6, 1, 14 => 0xc0ae0b26b58c5aa2a9f02b26316a8ee344aa7002c98c5aa4a8aa035800c0ac98c5aa344aa6c0ac98c5aa5e92a2a9c00c0afa841aa4a8aa6c0ac98c5aa6592a255c00c0ac99c5aa6092a6c0ac98c5f66a92a3b9c00c0ac98c4aa12c3e60031cc0ac98c59e2a9800c0ac98c5f66a92a6c0ac99fe316a92a2a9f02b26316a92a2a8657c0ac98c5aa4a8be061f1cc0ac98c5aa658aa7
  | 6, 1, 15 => 0xc0af0b26317d9aa4a9f02b267b8c5aa4a8aa7c7302b26316a8aa0adc00c0ac99fdaa3b8aa6c0ac98c5aa344ce2a9c00c0ac98c5aa32caa6c0aeeb26316a9152a9f02b26316a9893b8aa7c0ac98c5aa4a8aa129f02b26718c5aa4a8ee7c0ac98c5aa4a8aa16df02bcec98c5aa4a8aa7c0ac98c5aa4a8aa105c00c0ac99c6316a92a6c0acfb26316a92a2a9f02b26898c5aa4a8aa7
  | 6, 2, 0 => 0xc0ac98c5aa4a895061f02b2631841aa3a0aa7c0ac98c5aa6012a2a9f02b26316a92a2a8217c0ac98c5f66a9964a9f1cc0ac98c5aa2a8787c0ac98c5aa4a8950adf02bbac98c5aa4a8aa7c0ac98c5aa4a8aa0b5f02b26316a92a2a80d7c7302b26316a8aa061c00c0ac98c5aa678aa600302b0a316a92a2a9b02b26316a8ee2a8567003026a92a2a82b061b02b26316a92a2a8047
  | 6, 2, 1 => 0x302b26316a8aa125800c0ac98c52a2543e6caf02b26316a9092a9f02b265d8c5aa4a8787c0ac99c6316a9964a9f02b26316a92a2546070031cc0ac98c4aa0f9b02b26316a9874a8aa700302b26316a9152a9b02b2631715aa6092a7c0ac98c5aa658d12a9f18c0ac98c5aa424aa7c0ac98c5aa4a8951e1f1cc0ac98c5aa2a8607c0ac9a3e316a8ee2a9f23c0ac98c5aa480aa7
  | 6, 2, 2 => 0x302b26316a93f2a9b02b36c98c5aa4a8aa7c0ac98c5aa4a8aa299f02b26316a92a2a82e7c0adeb26316a92a2a9f02b26316a92a3b8aa7c0ac98c5aa424e82a9c00c0ac98c5f64a8686c9f02b26316a92a28df02b26316a92a2a848700302b26316a92a2a9b02b26316a8ee2a8687c0aeeb26316252a2a9eeeba2c98c5aa4a8aa700302b26316a8aa11d800c0ac98c5aa424956
  | 6, 2, 3 => 0xc0ac9a3e316a9032a9f02b2631895aa4a8aa7c0ac9a22316a92a2a9f02b26316a92a338aa7c0ac98c5aa4a878179f1cb26316a92a470aa7c0ac98c5aa344aa0adf02b26317d9aa4a8787c0ac9ac2317d9aa4a9f02b26316a92a2a8137c0ac98c5f66a92a061f02b26316a92a2a8057c0ac9aca316a92a2a9f02b26316a9824a8787c0ac98c5f66a92a0adf02b26c58c5aa4a8aa7
  | 6, 2, 4 => 0xc0ac9ac2718c5aa4a9f02b26316a8d12a860700302b26317d9aa425b02b267f8c5aa424aa700302b26317d92a0f9b02bc2c98c5aa4a8aa7c0ac99c6316a92a061f02b26316a97d4a8957c0ac98c5aa3b8aa0f9f02b26316a8d12a8787002e8b26316a92a2a9b02b26718c5aa4a82b7c0ac98c62a6a92a2a9f02b26317d9aa4a860700302b26316492a2a9b02b26316a8d12a8187
  | 6, 2, 5 => 0xc0adab26316a9112a9c0000302b26256a8aa5002c98c5aa424aa035800b26314a8aa0f80d600302b26316792a2a9b27b2631875aa4a8aa700302b2631344aa0f9b02b267e8c5aa4a8aa7c0ac99c6316a92a181f02b26316a9964a8aa7c0ac9ad6316a92a1e1c00c0ac9a3d824a8aa600302b26608c5aa4a9b02bfec98c5aa4a8aa700302b263174daa4a9b02b26718c5aa4a8787
  | 6, 2, 6 => 0xca71cc0ac98c5aa2a9f02b26316a92a474aa7c7302b26316a8aa12df02b2631715aa4a8aa7c0ac98c5964a8d12a9f02bbac9865aa4a8aa7c0ac98c5fa6a92a2a9f02b26316a92a2a81d7c0ae8b26316a92a2a9f02b26778c5aa4a8aa700302b26316a8ee1e1800c0ac99c6316a909600302b26718c52a0f9b02b26316a92a40caa7c0ac98c6086a92a1e1f02b2671922316a92a7
  | 6, 2, 7 => 0x315c0ac98c5aa2a9800c0ac9865aa4a8aa6c0ac98c5aa4a8aa045f02b26316a92a2a8187c0ac98c6106a8ee2a9f02b26316a92a2546e7c0ac98c5aa5352a2a9f02b26316a92a2a82b7c0aeeb26316a9092a9f02b26316a9092a80d7c7302b26316a8aa1b9f02b26316a92a2544b7c0ac98c5966252a2a9f02beac98c5aa464aa7c0ac99ee316a9092a9c00c0ac9986316a92a6
  | 6, 2, 8 => 0xc0afab26316a92a1e1f02b26316a94d2a83e700302b26316a9092a9b02b26316a92a2a871700302ad6316a9092a9800c0ac98c52a2a83e6c0ac9922316a92a2a9c00c0ac98c5aa4a8556c0ae2b26316a92a1e1f02b26316a92a2a8607003028c5aa3b8aa061b15c0ac98c5aa3b8aa7c0ac98c5aa608c92a9f02b26316a92a2a8787c0ac9ac2316a92a2a9f02b26316a93f2a82b7
  | 6, 2, 9 => 0xc0ac98c5e06a92a2a9c00c0a316a92a158186c0ac98c5aa344aa1b9c00c0ac98c5cd6a92a6c0ac99c6316a92a12df1cc0ac98c5aa4a8957c0ac98c5f66f1aa4a9f02b26316a9703b8aa7c0ac98c5aa344aa12df21c0ac98c5aa4a8aa7c0ac98c5f66a92a1b9f23c0ac98a9aa4a8aa7c8f02b26316a92a1e1f02b26317d9aa4a84b700302b25aa3b8aa0adb02b26316a9093b8aa7
  | 6, 2, 10 => 0xc7302b26316a8aa00dc00c0ac98c5aa4a8336c7302b26bd8c5aa2a9f02b26316a92a2a86b7c9b02b26316a92a2a9f2bc0ac98c5a64a8aa7c0ac98c5aa659092a9f02b2631809aa4a8aa700302b25aa4a8560adb02b26316a97d4a8aa7c0ac9902316a92a2a9f02b267d8c61d6a8aa7c0ac99c6316a92a1b9f1cc0ac98c5aa2a89d7c0ac98c5aa5fd2a2a9c00c0ac98c5f66a8e56
  | 6, 2, 11 => 0xc0ac98c5aa3b8aa255c00c0ac99c6316a8fc6c9302b26317d9aa4a9f02b26316a92a31caa7c0ac98c5aa4a8aa09df1cc0ac98c5f66a92a7c0ac98c5aa4a89515df02b8ac98c5aa4a8847c9f02b26316a92a255c00c0ae28c5aa424aa6c0ac98c5aa5852a345f02b7ec98c5aa4a8aa7c9f1cc0ac98c5aa2a9f02b26316a92a2a80e7c0ac98c5aa4a8aa009f02b26316a92a2a8847
  | 6, 2, 12 => 0xc0ac98c5aa4a8aa1b9f02bdac98c5aa4a8aa7c0ac98c5aa424aa0adf1cc0ac98c5aa624aa7c0ac98c5aa4a8d1255f2bc0ac98c5aa498aa7c7302b26718c5aa4a9f29c0ac98c5aa4a8aa7c0ac9875aa4a8ee2a9f02b26316a92a2a84b7c0ac98c5aa5f92a181f1cc0ac98c5aa344aa7c3b02b26316a92a1e1f02b26316a97e4a8787c0ae1b26316a92a2a9f02b26316a92a2a8177
  | 6, 2, 13 => 0xc0ac99c5aa4a8aa1b9c00c0ac98c5f66092a6c7302b26316a99e2a9f02b26316a92a2a853700302b26316a8e52a9b27c0ac98c5f66a92a7c0ac98c5aa424aa181f02b2631875aa4a8787c0ac98c5aa608ee2a9f02b26316f1aa4a8aa7c0ac98c61e6a92a2a9f1cc0ac98c5aa2a8567c0ac98c5aa424aa1e1f02b26316a9894a8957c0ac98c5aa424aa061f0ac0ac98c5aa4a8aa7
  | 6, 2, 14 => 0x302b26316a8fc2a9b02b26316a97b4a8aa7c9f02b26718c5aa4a9c00c0ac98c6066a8aa6c0ad1b26316a92a2a9f02b268f8c5aa4a8957c0adab26316a92a1e1c00c0ac98c5aa4a8306c0ac98c5aa4a8aa135f27c0ac98c5aa344aa7c0ac98c5aa4a91c1e1c00c0ac98c5092a83e6c7302b268f8c5aa2a9f2bc0ac98c5aa4a8a67c0ac98c5f66a8ee2a9f02b26316a92a254567
  | 6, 2, 15 => 0xc9302b26316a92a2a9f02b26316a92a254687c7302b26316a92a2a9c00c0ac98c5aa444aa6c0ac99c6316a92a079f02b26317d9aa6252a7c0ac9ad6316a8ee2a9f1cc0ac98c5aa2a8687c0ac98c5e66a92a2a9c00c0ac98c5aa1e04b600302b26317b9aa4a9b02b26316a92a2a80b700302b26316a92a1c9b02b26718c5aa3b8aa7beaf4b26316a92a2a9f02b26317d9aa4a8d17
  | 6, 3, 0 => 0xc0ac9a3e317d9aa4a9f02b26316a92a2a829700302b26314a83e0cdb02b26316a92a2a89d700302b2631820d12a9b02b26316a8d12a8567c0ac98c5aa344cb2a9f2dc7302b26316a8aa7c0ac99c6316a9894a9f02b26316a92a2a83a7c0ac98c5f66a92a159f02b26316a92a2a8107c0ac98c5aa624d12a9f02b26316a92a2d0aa7c0ac98c6086a8ee2a9f02b26718c5aa4a8d17
  | 6, 3, 1 => 0xc0ac98c5aa4a8950f9f02b26316a92a2a8587c0ac98c5aa4a8aa00df02b26bd8c5aa4a8aa7c0ac9a3e316a8d12a9f02b26316a8ee3acaa7c3ac98c5aa4a8aa255c00c0ac98c5aa480aa6c0ac993a31841aa4a9f02b6a316a92a2a8787c0ac98c6066a9962a9f02b26316a92a2a80c7c7302b26316a8aa0f9f02b26316a98932caa7c0ac99c6316a92a159c00c0ac98c5a64a8aa6
  | 6, 3, 2 => 0x302b26316a92a085b02b26316a92a2a81e70031cc0ac9895aa2a9800c7302b26316a878600312c0ac98c5aa2a9b1cc0ac98c59e4a8aa700302b26316a8ee159b02b26317d9aa4a8687c0ac9a3e718c5aa4a9f02b26316a92a2a857700000c0abd8c5aa2a9702b26316a9764a8aa7c9f02b26316a92a2a9c00c0a316a8aa12c186c0ac99ae316a92a255f02b26318b5aa4a8aa7
  | 6, 3, 3 => 0xc0ac98c5aa6492a2a9f02beac98c5aa3b8aa7c0ac98c6046a92a2a9f02b26316a9092a86e7c0ac99c6316a92a1a1f02b26317d9e56a92a700302b26316a9262a9b02b26316a92a344aa7caf02b26316a92a1e1c00c0ac98c5aa4d8aa6c0ac98c5aa4a8aa0bdf02b8ac98c5aa3b8aa7003028c5aa4a8be061b02b26316a8d12a868700302b25aa2a84b0adb02b26316a9092a84b7
  | 6, 3, 4 => 0xc0ac9a3daa6092a2a9f02b26316a92a2a8567c0ac99fdaa4a8ee2a9f1cc0ac98c6106a8aa7c0ac98c5aa4a8cb2a9f02b26317d9aa4a83e7c0ac98c5aa5f4aa255c00c0ac98c5a34a8aa6c3702b26316a92a1e1c00c0ae0b26316a8aa6c8f02b26316a8ee2a9f02b2631815aa4a8aa7c0aceb26316a92a2a9f02b5ac98c5aa4a8aa7c0ac98c5aa6252a2a9f02ad6316a9894a8aa7
  | 6, 3, 5 => 0x3028c5aa4a895061b02b26316ddaa4a8aa7c0ac98c5aa4a8c42a9f02b267f8c5aa4a8787c0ae7b26316a92a2a9f02b26316a92a1e06570031cc0a316a8aa061b02b268f8c5aa4a8aa7c0ac99c6316a92a0f9f02b2631841aa4a8957c0ac98c5aa6792a2a9f02b26316a9092a84d700302b26316a92a299b02b26316a8d12a83e7c0ac98c5966092a2a9f02b26316a92a1e0727
  | 6, 3, 6 => 0xc0ac99c6316a9844a9f02b26316a92a2a8687cab02b26316a92a2a9c00b26316a8aa034096002c98c5aa4a878035b02b26316b9aa4a8aa7c0ac98c5b06a92a2a9f02b26316a92a2a88b70031cc0ac96a8aa0adb1cc0ac98c5aa424aa700302b26316a8d11e1b02b26316a92a2a85a700302b267d8c5aa2a9b02b26316a97a4a8787c0ac98c5d36a9894a9f02b26316a92a454aa7
  | 6, 3, 7 => 0xcb702b26316a92a2a9f02b26418c5aa4a8aa7c0ac98c5aa4a82b085f02b2631795aa4a8aa7c3b02b26316a8ee2a9c00c0ac98c5aa464aa6c0ac98c5aa4fd2a2a9f02b26316a97e3b8aa7c0ac98c6107d9aa4a9c00c0aee8c5894a8aa6c0ac98c5aa4a8aa28dec9ad631875aa4a8aa7c0ac98c5aa4a8aa11dc00c0ac96a92a2542b6c0ac98c5aa4a909255f02b26316a92a2a8497
  | 6, 3, 8 => 0xc0ac99ae316a92a2a9f02b26316a92a2a83e7c9f02b26316a9092a9f02b26718c6106a92a7c0ac98c5aa4d8aa061f02b26848c5aa4a8aa700302b2631715aa4a9800c0a317d9aa4a8186c0ac98c5c76a92a2a9f02b26316a8aa034097c0ac98c5aa4a8aa281f02bbac98c5aa4a8787c0ac98c5aa4a878035f02b2631841aa344aa700302b16316a92a2a9b02b26316a92a2a8387
  | 6, 3, 9 => 0xc0ac96a8d12a82b6c0ac98c5aa424d12a9f23c0ac98c5aa4a8a0700323b26316592a2a9800c0a718c5aa4a8186c0ac98c61d6a8ee2a9c00c0ac97d9aa4a82b6c0ac98c5f66a92a425c008c5aa4a8aa0600d600302b26316a9232a9800c0a316a8d12a8186c0ac98c5aa4a8aa03df02b26317f9aa3b8aa7
  | 7, 0, 0 => 0xc8f02b26316a92a2a9f02beac98c5aa4a8aa7c0ae2b26316a92a2a9c00c0ac98c5aa4a856600302b26316a8ee2a9b02b2631821aa4a8aa7c0ac9ad6316a92a2a9f02b26718c5aa4a8aa7c0ac98c5f66a92a2a9f02b26316a9824a8aa7c0ac98c5aa4a8aa255c00c0ac96a92a2a82b6c0ac98c5aa4a9092a9c00c0a316a92a2a8186c0ac98c6106a92a2a9c00c0ac98c5aa4a8786
  | 7, 0, 1 => 0xc0aeeb26316a92a2a9f02b26316a92a2a80d700302b26718c5aa4a9800b26316a92a2a80d600302b26316a8d12a9800c0ac98c5f66a92a6c0ac99fe316a92a2a9c00c0ac98c5aa4a8956caf02b26316a92a2a9c00c7302b26316a8aa600302b26316a8aa12db02b6ac98c5aa4a8aa7c0ac98c5aa4a91c2a9f02b2631875aa4a8aa7c3b02b26316a92a2a9f02b26316a97e4a8aa7
  | 7, 0, 2 => 0xc0ac98c5aa4a8aa159f02b26316a9894a8aa7c0ac98c5aa4a8d12a9f27c0ac98c5aa4a8aa7c7302b26316a92a2a9f02b26316a92a2a86e7c0ac98c5aa4a8aa12dc00c0ac98c5aa424aa600302b26314a8aa0f9b02b26316a92a2a8607c0ac98c5aa4a8aa1e1f02b26316a92a2a8187c0ac98c5aa4a8aa0adf02b26316a9964a8aa7c0ac98c5aa4a8ee2a9c00c0ac98c5aa4a8aa6
  | 7, 0, 3 => 0x302b26316a92a2a83e7c0ac98c5aa4a8aa1a1f02b268f8c5aa4a8aa7
  | 8, 0, 0 => 0xc0ac98c5aa4a8aa6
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
  | 0, 0 => 0xf003c000000003c3c000000ccb2f2000000334d0d000000f0c3430000000fc0c0000000003fc000000000003f
  | 0, 1 => 0x3fc030000000003ff000000000000ffffff000000ffffc0000000ffc03f000000f03f3f0000000f3cbc0000000f3c80
  | 0, 2 => 0x3ffff00000003fc0000003f0003fc00003f03c3c20f3cbc03c3c200003c03333300003200cccc00000d003c3d000003
  | 0, 3 => 0x32c0fc00cc000d001c003d000340fc00030000c00000030000c003ffffffffff03fffff0c37f03ffff00003f
  | 0, 4 => 0x3fc003f00e003c20f3cbce003c2003c800333330032f2000333ccb2f2000333c0b2c20003330032c0000333000000
  | 0, 5 => 0x1c3c0100c040ffffff003ffffc03fffffffffc03fff0ffc3fc03ff003fc0fc03ff000000fc0000003fc00003ff003fc0
  | 0, 6 => 0x333330cb2c00333330c80f2033003ccb2f2033003cc82c20330030c80c00330030000000000000c80c0fccc00034000
  | 0, 7 => 0xfffc03ffc3c3fffc030fc0c0fffc03000000fc00000fc0c003fc030fc0c003fc000fc000e3c0020f3cbce3c0020f0080
  | 0, 8 => 0x3cf00303033033cc82c2003333c0b2c2003031c082421c0c0c304101ffffff0fffc0ffffff0fc0fffffc03ffffff
  | 0, 9 => 0xfffc3fffc3c3fc3ffff0ffc31ffffff0c37f1c3c3dffffff1c3c3df0c3431c3c3d0000001c0000f0c340003c00f0c003
  | 0, 10 => 0xfcccccfffffffccccc334d0dfccccc000000fc0000334d0000cc0033400d0000cc300d0de0c0c00f3cbce0c0c0030c0c
  | 0, 11 => 0x303020000000000000c30800300000c0030000300003030fcfcfdf3cf4ffffccf3fcdcdfccfff337fcdffffff334d3f
  | 0, 12 => 0x330003030000330000000000000c03200000000c000320333030cb0f00303330c32f00303020f3cbc0303020c30b0
  | 0, 13 => 0x33003cc80f2033000cc80320330000c0030033000000000000000cc8000030332cc32b2000333c032f2000330c03232
  | 0, 14 => 0xcc8000000000c032000000000c30800000000c0000000000003000000000000000033330ccb232033302ccb0b2
  | 0, 15 => 0x300ccb2f0003031ccb2c2033003ccb2c0000333ccb2c0000000ffffff000000ffffc0000000ccb2f2000000ccb2c0
  | 1, 0 => 0x330c03232000330000000000000ccb2f2030302ccb2f0030302ccb2c00303020c30b0030302000000030000ccb2f0
  | 1, 1 => 0x33000ccb0b2033000cc8032033000000000030332ccb2f2000330ccb2f2000330ccb2f0000330ccb2c0000330cc32b2
  | 1, 2 => 0x333330032c0033333000032033333000000033330ccb2f2033302ccb2f2033000ccb2f2033000ccb2f0033000ccb2c0
  | 1, 3 => 0x33333c03200033333c000320333330c30b00333330c30800333330c0030033333003030033333c082420333330c80c0
  | 1, 4 => 0x33333ccb2f0033333ccb2c0033333ccb232033333ccb0b2033333cc8032033333cc8000033333cc32b2033333c03232
  | 1, 5 => 0x333330f3cbc033333fcf3f3033333cff2f2033333ccbff2033333ccb2ff033333ccb2f2033333ccb2f2033333ccb2f2
  | 1, 6 => 0x33f3fccb2f303ff33ccb2f20333ffccb2f2033333ffffff033333fffff2033333fff2ff033333fcbfff033333cfbefe
  | 1, 7 => 0x3fffffcf3ff03ffffccb2ff03ffffccb2f203ffff00003f03ffff00000003ff33ccb2ff0333ffccb2ff03f3f3ccb2fe
  | 1, 8 => 0x1f3f3ffcf3f3033f33fcf2f303333ffcb3f3ffff33cff2f203ff33cff2f2ff33ffccbff20333ffccbff203ffffffffff
  | 1, 9 => 0x3c000003c0003c0000000000000003c3c000300003c30000000003c0000030000303c00000000003c000000000000
  | 1, 10 => 0xe003c2003cbc0003c2003cbc03ffff003c3f0003fc003c3f03c3c2003c3c0003c00f3cbc0003c0003c3c0003c0003c00
  | 1, 11 => 0x303c00c3c3c0303020c30bc0300000c003ce0c3c0033c3cfc03ff003ffc0003fc003f3f0003fc003f3c0003f3003efc
  | 1, 12 => 0x333c30cbcfc0303ff0c3ffc0303c20c3cbc0303c2003c3c0003c00c3cbc0003c0003c3c0303020c3cb00000000c3c80
  | 1, 13 => 0x3c0000f3cbc03c0000f003c03c0000f000003c00000003c03c0000000000000000f003c0300000f00300000000f0000
  | 1, 14 => 0xf308003c3000f303ce3c0c00f0c3ce3c0020f00bc03c0020f00bc03ffff0f003f03fc000f003f03c3c20f003c
  | 1, 15 => 0x3c00f3c3c0000000f3c0003c3330f32fc03c3020f30bc03c3020f003c03c0000f30bc03c0000f003c0303020f30b0
  | 2, 0 => 0xe00000003c00e0000000000003c3c20f3cbc0000000f3c8003c3c00f3c3c03c3c00f003c03c3c0003c3c03c0000f3c3c
  | 2, 1 => 0xe300000f3cb0e003000f3cb0e0c0c00f3c8ce3c0020f3c80e003c20f3c80e000000f3cbce000000f3c80e000000f0000
  | 2, 2 => 0xe3c0000f003ce303c20f3cbce003c00f3cbce003c00f3c80e003c0003c3ce000000f3cbce303020f3cb0e303020f3c80
  | 2, 3 => 0xe3c3c2003c00e3c3c200003ce3c3c20c30b0e3c3c2000000e3c3c00f3cbce3c3020f3cbce3c0000f3cbce3c0000f3c80
  | 2, 4 => 0xe3c3c20f3cb0e3c3c20f3c80e3c3c20f3c3ce3c3c20f30bce3c3c20f003ce3c3c20f0000e3c3c20c3cbce3c3c2003c3c
  | 2, 5 => 0xe3c3ff0f3cbce3c3c2ffffffe3c3c20ffcfce3c3c20f3ffce3c3c20f3cbfe3c3c20f3cbce3c3c20f3cbce3c3c20f3cbc
  | 2, 6 => 0xffc3c30f3cfce3ffff0f3cbfe3ffff0f3cbce3ffc20f3cbfe3c3fe0f3cbfe3f3f30f3cbee3cfce0f3cbde3ffc30f3cbc
  | 2, 7 => 0xffc3ff0f3ffcffc3ff0f3cbcffc3c20f3ffcfc03ff0f3fc0fc00000f3fc0e3c3fe0f3fbce3c3f30f3efcffc3ce0f3dbc
  | 2, 8 => 0x3ff030ff0fcfffc030fc0fc03fc000fc03f03fc000fc03ce3f3c30fbcfc03f0030f80fcffcfc20f7cbcffffff0f3fff
  | 2, 9 => 0xfc00000fffc0ffffff0ffcffffffc30ffcfcffffc30f3cbcffc3c20ffcfcfffc030ffcc0fc00000ffcc0e3ffc20ffcbc
  | 2, 10 => 0x3c00033333ccb2fe03333300003c0003f0c03e3e0003f0003c3cffcfce3f7dbdffcfce0f3cbcffffff0ffffc
  | 2, 11 => 0x333f3003c3c0333f3ccb2f20333f30000000003c0ccbefc0003c0003c3c033333ccbef2033333003c00000000ccbec0
  | 2, 12 => 0xcfb2c00000000f000003f000cf803e03f0000f003ce3c3f2cf3ebee3c3f20f3cbc0333f3ccbefe0333f30c3cbc
  | 2, 13 => 0x3f3330f30bc03f3330f003c03f333ccb2f203f33300000003c000cfb2fc03c0000f003c033333cfb2f20333330f0000
  | 2, 14 => 0xe333330f3c80e00000cfbec0e000000f3c8003f3f3cfbefe03f3f30f3c3ce3f3c2cfbcbee3f3c20f3cbc03f333cfb2fe
  | 2, 15 => 0xf00000e3f3f3cfbefee3f3f30f3cbce3f3f3ccb2f2e3f3f3000000e3c3c2cfbefce3c3c20f3cbce33333cfbef2
  | 3, 0 => 0x3c0f03c3f0003c0003c3c000330f0323f0000ccf00d3f000000f0003f00000000003c000000000000
  | 3, 1 => 0xf03c3f000000f0003f000000003c3c0003c0f03f3c0003c0003c3c000330f03f32000000f03f00000000003c00
  | 3, 2 => 0x3fcc032320003fc0000000003c0f03f3f0003c0003c3c000330f03f3f000000f03f3f000000f03f3c000000f03f00
  | 3, 3 => 0x3fc003c3f0003fc003c3c0003fc003c3c0003fc003c300003fc003c000003fc00303c0003fc00003c0003fc000000
  | 3, 4 => 0x3fcf03f320003fcf03f000003fcf03c3f0003fcf0323f0003fcf0003f0003fcf000000003fcc03e3e0003fc003f3c
  | 3, 5 => 0x3fff03f3f0003fcffffff0003fcf0ff7f0003fcf03fff0003fcf03f3f0003fcf03f3f0003fcf03f3f0003fcf03f3c
  | 3, 6 => 0xfc03fff03fff0003fff0bfff0003fff03fff0003fff03f3f0003ff003efc0003ff003cbc0003fcf03fff03fffff03f3f
  | 3, 7 => 0xfcb2ff033333fcb2f2000000fcb2c0033000fc803f0303fefc3fbffccffcf37f3f00cc00f3403f1c3ffdf0ff7f
  | 3, 8 => 0x333fcfcbf3f0333f3fcbeff033333fcb2ff033333f0003f033333ccb2fe0333330c30bc033333ccb2f2033333000000
  | 3, 9 => 0x33333ccb2f2033333000000000000fcbfc0000000f03f00000000ccbec00000000c3c80000000ccb2c0000000000000
  | 3, 10 => 0x3fc0000000333f3fcbffe0303c2fcbffc0303c20c3cbc033333fcbff2033333f03f00033333ccbef20333330c3cb0
  | 3, 11 => 0x3fcfc3fbf0003fcf03f3f0003fcf03f000003fcccbefc0003fc0c3cbc0003fc003c3c0003fc003c000003fcccb2c0
  | 3, 12 => 0x333ff003c3c0333ffccb2f20333ff0000000333fcfcbfff033333fcbfff033000fcbfff0303fefcbfff0003fcfcbfff
  | 3, 13 => 0x333fffc3fbf0333fff03f3f0333ffccbefe0333ffccbef20333ffccb2fe0333ff0c3cbc0333ff0c3c800333ff0c003c
  | 3, 14 => 0x333ffffffff0333fffcbfff0333fffcbfff0333fffcbff20333fffcbfc00333fffcbf3f0333fffcb2ff0333fffc803f
  | 3, 15 => 0xe000000f3c8003c3fcff3f3f03c3fc0f003ce3c3c2ff3cbfe3c3c20f3cbc03c000ff003f03c0000f003c03fffffcbfff
  | 4, 0 => 0xe3c3fef03f3fe3c3fe0f3cbce3c3fe000000e003fcff3fbfe003fc0f3c80e3c3c2ff3fbce3c3c20f3cbce00000ff3f80
  | 4, 1 => 0xf0000000000000000e3f3ffffbfffe3f3ff0f3cbc03f3ffffbfff03f3ff0f003c03f333ffb2ffe3c3feff3fbf
  | 4, 2 => 0xffc000000000ff003f000000f0003f0000000f003c03c000ffc03c03c0000f003c033000ffc032000000ffc000
  | 4, 3 => 0x3fc0000000003fc00cc803203fc0000000003c000ffc03f03c0000f003c033000ffc03f000000ffc03f000000ffc03c
  | 4, 4 => 0x3fc000fc03c03fc000f003f03fc000f003c03fc000f003c03fc000f003003fc000f000003fc000c003c03fc0000003c
  | 4, 5 => 0x3fc00ffc03c03fc00ffc03203fc00ffc00003fc00ff003f03fc00fc803f03fc00f0003f03fc00f0000003fc00cf803e
  | 4, 6 => 0x3ffffffc03f03fc03ffc03f03fc00ffffff03fc00ffc37f03fc00ffc0ff03fc00ffc03f03fc00ffc03f03fc00ffc03f
  | 4, 7 => 0x1ffc3dffc37ffffc03ffc0ff03fc03ffc2ff03fc03ffc0ff03fc03ffc03f03fc030f80fc03fc030f00bc03fc00ffc0ff
  | 4, 8 => 0xffc000000000cfb2c00000000f3080000000ccb2c000000000000003ff30fff23f03ff02fff0bffffcccffcd3f
  | 4, 9 => 0x3c3020f30bc033333fff2f2033333ffc000033333cfb2f20333330f30b0033333ccb2f2033333000000000000fff2c0
  | 4, 10 => 0x3fc000f003c03fc000f000003fc00ccb2c003fc00000000033333fff2ff000330fff2ff03f333fff2fe03c302fff2fc
  | 4, 11 => 0x3ff30fff2ff03ff02fff2ff03fc00fff2ff03fc00fff0bf03fc00ffc03f03fc00ffc00003fc00cfb2fc03fc000f30bc
  | 4, 12 => 0x3ff33cfb2f203ff33ccb2fe03ff330f30bc03ff330f308003ff330f003c03ff3300303c03ff33ccb2f203ff33000000
  | 4, 13 => 0x3ff33fff2f203ff33fff2c003ff33fff23f03ff33fff0bf03ff33ffc03f03ff33fcb2ff03ff33f0323f03ff33cfb2fe
  | 4, 14 => 0xe00000fffc80e000000f3c8003ffc0fffc3f03ffc0003c3c03fffffff2ff03ff33ffffff03ff33fff2ff03ff33fff2ff
  | 4, 15 => 0xe3ffc2fffcbfe3ffc2ffc03fe3ffc20f3cbce3ffc2000000e3fc00fffcbfe3fc000f3c80e3c3c2fffcbce3c3c20f3cbc
  | 5, 0 => 0x3fc00ffc03f0003fcffff3f0003fcf03f3f000000ffff00e3fff3fffeffe3fff30f3cbc03fff3fffeff03fff3003c3c
  | 5, 1 => 0x3fffcffff3f03fffcfffc3f03fffcffc03f03fffcff3f3f03fffcf03f3f03fffc0f3c3c03fffc00000003fc00ffff3f
  | 5, 2 => 0xffff00000000fffec0000000fff2c0000000ffc000000000ffbfc0000000fcbfc0000000f03f000000000f3c80
  | 5, 3 => 0x3fc000000000333ffffffff0333ff0000000003fcffffff0003fcf03f3f0003fc000000033333fffff2000000ffffc0
  | 5, 4 => 0x3ffffccb2f203ffff00000003fffcffffff03fffc00000003ff33ffffff03ff3300000003fc00ffffff03fc00ffc03f
  | 5, 5 => 0x3ffffffff3f03fffffffeff03fffffff2ff03ffffffc03f03ffffffbfff03fffffcbfff03fffff03f3f03ffff0f3cbc
  | 5, 6 => 0xfc0000000000fc0000ccb2c0fc0000000000e3ffff0f3cbce000000f3c80e3fffeffffbfe3fffe0f3cbc03ffffffffff
  | 5, 7 => 0xfc00000ffcc0fc00000f3fc0fc00000f3c80fc00000f3c00fc00000f3080fc00000f0000fc00000c3c80fc0000003c00
  | 5, 8 => 0xfc0000fffc80fc0000fff2c0fc0000ffc000fc0000ff3f80fc0000fcbfc0fc0000f03f00fc0000f00000fc0000cfbec0
  | 5, 9 => 0xfffc03ffffc0fc03ffffffc0fc0000fffffffc0000ffffc3fc0000ffffc0fc0000ffffc0fc0000ffffc0fc0000ffff00
  | 5, 10 => 0xff33330f3cb0ff3333ccb2f2ff3333000000ff3000fffff2fc0330fffff2ff0302fffff0fcccccffffcdfc3c3dffffc3
  | 5, 11 => 0xffc3c2000000ffc000fffffcffc0000f003cfc03c0fffffcfc03c0003c3cff3333fffff2ff3333ffffc0ff3333cfbef2
  | 5, 12 => 0xfc0000fffffffc0000ffffc0fc0000000000fff3f3fffffefff3f30f3cbcffc3c2fffffcffc3c2ffffc0ffc3c20f3cbc
  | 5, 13 => 0xff33ff000000fc03fcfffffffc03fcfffffcfc03fcffffc0fc03fcff3fbffc03fcf03f3ffc03fc0f3cbcfc03fc000000
  | 5, 14 => 0xfffc00fffcbffffc00ffc03ffffc000f3cbcfffc00000000ffc3feffffffffc3fe0f3cbcffc3fe000000ff33ffffffff
  | 5, 15 => 0xffffc2ffffffffffc20f3cbcffffc2000000ffff33ffffffffff33000000fffc00fffffffffc00fffffcfffc00ffffc0
  | 6, 0 => 0xffffff0fc0c0ffffff003fc0ffffff00003fffffff000000ffffff000000ffffff000000fffffcfffffffffffc000000
  | 6, 1 => 0xffffff000000ffffffccb2f2ffffffccb2c0ffffffcc8032ffffffc03232ffffff0c30b0ffffff334d0dfffffff0c343
  | 6, 2 => 0xffffff0f3c3cffffff0f30bcffffff0f003cffffff0f0000ffffff0c3cbcffffff003c3cffffff003c00ffffff00003c
  | 6, 3 => 0xffffff0ffcfcffffff0f3ffcffffff0f3cbfffffff0f3cbcffffff0f3cbcffffff0f3cbcffffff0f3cb0ffffff0f3c80
  | 6, 4 => 0xffffffffc03fffffffffc000ffffffff3fbffffffffcbffffffffff03f3ffffffff03f00fffffff0003fffffffcfbefe
  | 6, 5 => 0xfffffffffffffffffffffffffffffffffffcfffffffffff2ffffffffffc0ffffffffff3ffffffffffcbffffffffff2ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x551414000000551414000000441010000000110404000000000000000000000000000000000000000000000000
  | 0, 1 => 0x551414000000551414000000551414000000551414000000551414000000551414
  | 0, 2 => 0x1555400002b01555400002b01555400002b01414055143c014140000028011110000022004444000009001414000003
  | 0, 3 => 0x2402230022c04800880009000c00290003402400030000c02400030000c001555455143f01555400002b01555400002b
  | 0, 4 => 0x4802a8002b00600282553c946002820028802513330022e22402234432d02402230022c02402230022c02402230022c0
  | 0, 5 => 0x14280100c0406d57ff002beb6c02ab553fd46c02ab002bc06c02ab002bc06c02ab002bc06c02ab002bc06c02ab002bc0
  | 0, 6 => 0x26222308a2c02731130880e22620034c90d02620030880c02620030880c02620030880c02620030880c0908800024000
  | 0, 7 => 0xb6a8030ac0c0b6a8030ac0c0b6a8030ac0c0b6a8030ac0c0b6a8030ac0c092a8000ac000a280025f1494a280020a0080
  | 0, 8 => 0x8143ca003032630338882c224323380a2c2043031808242180c0c204101feaaab0aebc0b7fd570ac0ebb6a8035fd4d4
  | 0, 9 => 0xbebc3faac3c37c3ebfa0ebc31d7d7da0c36b1c3c3df5d7571c3c3da0c3431c3c3da0c3431c2829a0c340103c14a0c003
  | 0, 10 => 0xd8cccc775d1dd8cccc334d0dd8cccc224909d88888334d0490cc4433440d4844cc310d0dc0c0c0571c1cc0c0c0130c0c
  | 0, 11 => 0x2303020820a02202024c30900301004c1030010300443030dcfcfdb3cf4ffeeccf3bcdcdfcceef336fcdd9dddc334d2f
  | 0, 12 => 0x11330c43232011330802222000220c43210011110c410322723034cb0f02703234c32f02303025d34b42303024c30b0
  | 0, 13 => 0x273113cc90f2033110cc9032033110cc9032033110888022022000cc9010231332cc32b2251333c432f2011330c43232
  | 0, 14 => 0x262223ccb2d0262223ccb2d0262223ccb2d0262223ccb2d0262223ccb2d026222388a2c0033330ccb232233312ccb0b2
  | 0, 15 => 0x272323ccb2f0263233ccb2d2262223ccb2d0262223ccb2d0262223ddb6d4262223ddb6d4262223ccb2d0262223ccb2d0
  | 1, 0 => 0x273333ccb2f227333388a2e2273333ccb2f2272323ccb2f0272323ccb2f0272323ccb2f027232388a2e0272323ccb2f0
  | 1, 1 => 0x273333ccb2f2273333ccb2f227333388a2e2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2
  | 1, 2 => 0x27333388a2e227333388a2e227333388a2e2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2
  | 1, 3 => 0x273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f227333388a2e227333388a2e2
  | 1, 4 => 0x273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2
  | 1, 5 => 0x273333ddb6f6273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2273333ccb2f2
  | 1, 6 => 0x273737ccb2f3273333ccb2f2273333ccb2f2273333ddb6f6273333ddb6f6273333ddb6f6273333ddb6f6273333ddb6f6
  | 1, 7 => 0x277777ccb2fb277777ccb2fb277777ccb2fb27777788a2eb27777788a2eb277777ccb2fb277777ccb2fb277373ccb2fa
  | 1, 8 => 0x3f3f3fecf3f3373f37ecf2f32f373fecb3f3b7bb33cef2f2b7bb33cef2f26f33bbccbbf26f33bbccbbf2277777ddb6ff
  | 1, 9 => 0x4143c0553c3c4143c00028284143c0553c3c410380553c34400280553c1401434055343c01414055143c000000551414
  | 1, 10 => 0x6143c2553cbc6143c2553cbc4157d4553c3f4157d4553c3f4143c0553c3c4143c0553c3c4143c0553c3c4143c0553c3c
  | 1, 11 => 0x4343c05d3c3c2343425d34bc0341405d143cc1c3c0573c3c6d43eb553ffc4957fc553f3f4943e8553f3c6543e3553efc
  | 1, 12 => 0x6763c35dbcfc6f43eb5d3ffc6343c25d3cbc6343c25d3cbc6343c25d3cbc6343c25d3cbc6303825d3cb46202825d3c94
  | 1, 13 => 0x83c1405f143c83c1405f143c83c1405f143c83c1405f143c83c1400a002883c1405f143c8381005f14348280005f1414
  | 1, 14 => 0xa282025f349483c3405f343cc3c1c05f1c3ca3c1425f14bca3c1425f14bc83d5545f143f83d5545f143f83c1405f143c
  | 1, 15 => 0xc3c3c05f3c3cc282805f3c14a7c3635f36fca3c3425f34bca3c3425f34bca3c3425f34bca3c3425f34bca383025f34b4
  | 2, 0 => 0xe282825f3c94e282820a2880e3c3c25f3cbce282825f3c94c3c3c05f3c3cc3c3c05f3c3cc3c3c05f3c3cc3c3c05f3c3c
  | 2, 1 => 0xe383825f3cb4e383825f3cb4e2c2c25f3c9ce282825f3c94e282825f3c94e282825f3c94e282825f3c94e282825f3c94
  | 2, 2 => 0xe3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce383825f3cb4e383825f3cb4
  | 2, 3 => 0xe3c3c25f3cbce3c3c25f3cbce3c3c24e38b8e3c3c20a28a8e3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbc
  | 2, 4 => 0xe3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbc
  | 2, 5 => 0xe3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbce3c3c25f3cbc
  | 2, 6 => 0xe7c3c35f3cfce3d7d65f3cbfe3d7d65f3cbfe3d7d65f3cbfe3d7d65f3cbfe3d3d25f3cbee3c7c65f3cbde3c3c25f3cbc
  | 2, 7 => 0xefc3eb5f3ffcefc3eb5f3ffcefc3eb5f3ffcee82ab5f3fd4ee82ab5f3fd4ebc3ea5f3fbce7c3e35f3efcebc3ca5f3dbc
  | 2, 8 => 0xb7eb435ff4fcb7e9435fd4fc93fd545fd43f93e9405fd43ce7e3c35fbcfca7e1435f94fcf3cbc25f7cbcefd7ff5f3fff
  | 2, 9 => 0xfeaaab5fffd4f7ffd75ffcfff7ebc35ffcfcf7ebc35ffcfcf7ebc35ffcfcf6aa835ffcd4f6aa835ffcd4f3ebc25ffcbc
  | 2, 10 => 0x6622a3ddbed4277373ddb6fe277373ddb6fe4153f0d53e3e4153f0d53e3efbcfce7f7dbdfbcfce7f7dbdffebeb5ffffc
  | 2, 11 => 0x6773f3ddbefe6773f3ccbafa6773f388aaea6763e3ddbefc6763e3ddbefc6733b3ddbef66733b3ddbef66622a3ddbed4
  | 2, 12 => 0xa6a223dfb6d4a6a223dfb6d483f150df943e83f150df943ee3d3f2df3ebee3d3f2df3ebe6773f3ddbefe6773f3ddbefe
  | 2, 13 => 0xa7f373dfb6fea7f373dfb6fea7f373ceb2faa7f3738aa2eaa7e363dfb6fca7e363dfb6fca7b333dfb6f6a7b333dfb6f6
  | 2, 14 => 0xe7b3b3dfbef6e6a2a3dfbed4e6a2a3dfbed4e7f3f3dfbefee7f3f3dfbefee3f3d2dfbcbee3f3d2dfbcbea7f373dfb6fe
  | 2, 15 => 0xf51414e7f3f3dfbefee7f3f3dfbefee7f3f3cebafae7f3f38aaaeae7e3e3dfbefce7e3e3dfbefce7b3b3dfbef6
  | 3, 0 => 0x4802a8a02b004157d4f53c3f4157d4f53c3f015774f5363f4955dcf51d3f015554f5143f015554f5143f015554a0002b
  | 3, 1 => 0x4957fcf53f3f4957fcf53f3f4957fcf53f3f4943e8f53f3c4943e8f53f3c4913b8f53f364802a8f53f144802a8f53f14
  | 3, 2 => 0x4957fce43b3b4957fca02b2b4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f
  | 3, 3 => 0x4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f
  | 3, 4 => 0x4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f
  | 3, 5 => 0x4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f4957fcf53f3f
  | 3, 6 => 0x6d57fff53fff6d57fff53fff6d57fff53fff6d57fff53fff6d57fff53fff6d57fff53fff6d57fff53fff4957fcf53f3f
  | 3, 7 => 0x277777fdb6ff273333fdb6f6262223fdb6d4037554fd943f6b57fefd3fbfd9dffcf77f3f91dd54f7543f5d7ffdf5ff7f
  | 3, 8 => 0x4b77fcfdbf3f6777f7fdbeff277777fdb6ff277777fdb6ff277777fdb6ff277777fdb6ff277777ecb2fb277777a8a2eb
  | 3, 9 => 0x6f33bbecbbf26f33bba8abe26e22abfdbfd46e22abfdbfd46e22abfdbfd46e22abfdbfd46e22abecbbd06e22aba8abc0
  | 3, 10 => 0x6f77ffa8abeb6f73fbfdbffe6f63ebfdbffc6f63ebfdbffc6f33bbfdbff66f33bbfdbff66f33bbfdbff66f33bbfdbff6
  | 3, 11 => 0x6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77ffecbbfb
  | 3, 12 => 0x6f77fffdbfff6f77ffecbbfb6f77ffa8abeb6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff
  | 3, 13 => 0x6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff
  | 3, 14 => 0x6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff6f77fffdbfff
  | 3, 15 => 0xea82aaff3f94cbd7fcff3f3fcbd7fcff3f3fe3d7d6ff3cbfe3d7d6ff3cbf83d554ff143f83d554ff143f6f77fffdbfff
  | 4, 0 => 0xebd7feff3fbfebd7feff3fbfebd7feaa2babebd7feff3fbfebd7feff3fbfebc3eaff3fbcebc3eaff3fbcea82aaff3f94
  | 4, 1 => 0x92a800ffd41492a800aac000eff7ffffbfffeff7ffffbfffeff7ffffbfffeff7ffffbfffa7f777ffb6ffebd7feff3fbf
  | 4, 2 => 0x93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93e940ffd43c93e940ffd43c93b910ffd43692a800ffd414
  | 4, 3 => 0x93fd54ffd43f93fd54eed03b93fd54aac02b93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f
  | 4, 4 => 0x93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f
  | 4, 5 => 0x93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f
  | 4, 6 => 0x93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f93fd54ffd43f
  | 4, 7 => 0x9ffd7dffd77fb7fd57ffd4ffb7fd57ffd4ffb7fd57ffd4ffb7fd57ffd4ffb7fd57ffd4ffb7fd57ffd4ffb7fd57ffd4ff
  | 4, 8 => 0xb6aa23fff6d4b6aa23fff6d4b6aa23fff6d4b6aa23eef2d0b6aa23aae2c093ff74fff63fb3ff56fff4bfdbfddcffdd3f
  | 4, 9 => 0xb7eb63fff6fcb7bb33fff6f6b7bb33fff6f6b7bb33fff6f6b7bb33fff6f6b7bb33eef2f2b7bb33aae2e2b6aa23fff6d4
  | 4, 10 => 0xb7ff77fff6ffb7ff77fff6ffb7ff77eef2fbb7ff77aae2ebb7ff77fff6ffb7ff77fff6ffb7fb73fff6feb7eb63fff6fc
  | 4, 11 => 0xb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ff
  | 4, 12 => 0xb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77eef2fbb7ff77aae2eb
  | 4, 13 => 0xb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ff
  | 4, 14 => 0xf2aa82fffc94f2aa82fffc94d3ffd4fffc3fd3ffd4fffc3fb7ff77fff6ffb7ff77fff6ffb7ff77fff6ffb7ff77fff6ff
  | 4, 15 => 0xf3ffd6fffcbff3ffd6fffcbff3ffd6fffcbff3ffd6aae8abf3ffd6fffcbff3ffd6fffcbff3ebc2fffcbcf3ebc2fffcbc
  | 5, 0 => 0xdbfffcffff3fdbfffcffff3fdbfffcffff3fdaaaa8ffff14f7fff7fffefff7fff7fffefff7fff7fffefff7fff7fffeff
  | 5, 1 => 0xdbfffcffff3fdbfffcffff3fdbfffcffff3fdbfffcffff3fdbfffcffff3fdbfffcffff3fdbfffcaaeb2bdbfffcffff3f
  | 5, 2 => 0xfeaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4
  | 5, 3 => 0xffffffaaebebffffffffffffffffffaaebebffffffffffffffffffffffffffffffaaebebffbbbbfffff6feaaabffffd4
  | 5, 4 => 0xffffffeefbfbffffffaaebebffffffffffffffffffaaebebffffffffffffffffffaaebebffffffffffffffffffffffff
  | 5, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 6 => 0xfeaaabffffd4feaaabeefbd0feaaabaaebc0fffffffffffffeaaabffffd4fbfffeffffbffbfffeffffbfffffffffffff
  | 5, 7 => 0xfeaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4
  | 5, 8 => 0xfeaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4
  | 5, 9 => 0xfeaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4feaaabffffd4
  | 5, 10 => 0xffbbbbfffff6ffbbbbeefbf2ffbbbbaaebe2ffbbbbfffff6ffbbbbfffff6ffababfffff4feeeefffffddfebebfffffd7
  | 5, 11 => 0xffebebaaebe8ffebebfffffcffebebfffffcffebebfffffcffebebfffffcffbbbbfffff6ffbbbbfffff6ffbbbbfffff6
  | 5, 12 => 0xffffffffffffffffffffffffffffffaaebebfffbfbfffffefffbfbfffffeffebebfffffcffebebfffffcffebebfffffc
  | 5, 13 => 0xffffffaaebebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaebeb
  | 5, 14 => 0xffffffffffffffffffffffffffffffffffffffffffaaebebffffffffffffffffffffffffffffffaaebebffffffffffff
  | 5, 15 => 0xffffffffffffffffffffffffffffffaaebebffffffffffffffffffaaebebffffffffffffffffffffffffffffffffffff
  | 6, 0 => 0xffffffaaebebffffffaaebebffffffaaebebffffffaaebebffffffaaebebffffffaaebebffffffffffffffffffaaebeb
  | 6, 1 => 0xffffffffffffffffffeefbfbffffffeefbfbffffffeefbfbffffffeefbfbffffffeefbfbffffffbbefefffffffaaebeb
  | 6, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 816 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 816 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 816 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 816 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 15 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 15 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 15 → Z 2 i = true := z2_b0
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
private theorem z3_c5 : span (Z 3) 8 160 = true := by decide +kernel
private theorem z3_b5 : ∀ i, 160 ≤ i → i < 168 → Z 3 i = true := span_ok z3_c5
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m0_2 : ∀ i, 128 ≤ i → i < 168 → Z 3 i = true := range_split z3_b4 z3_b5
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3_m2_0 : ∀ i, 0 ≤ i → i < 168 → Z 3 i = true := range_split z3_m1_0 z3_m0_2
private theorem z3 : ∀ i, 0 ≤ i → i < 168 → Z 3 i = true := z3_m2_0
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
private theorem z4_c25 : span (Z 4) 18 800 = true := by decide +kernel
private theorem z4_b25 : ∀ i, 800 ≤ i → i < 818 → Z 4 i = true := span_ok z4_c25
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
private theorem z4_m0_12 : ∀ i, 768 ≤ i → i < 818 → Z 4 i = true := range_split z4_b24 z4_b25
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 4 i = true := range_split z4_m0_10 z4_m0_11
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 4 i = true := range_split z4_m1_4 z4_m1_5
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m3_1 : ∀ i, 512 ≤ i → i < 818 → Z 4 i = true := range_split z4_m2_2 z4_m0_12
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 818 → Z 4 i = true := range_split z4_m3_0 z4_m3_1
private theorem z4 : ∀ i, 0 ≤ i → i < 818 → Z 4 i = true := z4_m4_0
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
private theorem z5_c53 : span (Z 5) 7 1696 = true := by decide +kernel
private theorem z5_b53 : ∀ i, 1696 ≤ i → i < 1703 → Z 5 i = true := span_ok z5_c53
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
private theorem z5_m0_26 : ∀ i, 1664 ≤ i → i < 1703 → Z 5 i = true := range_split z5_b52 z5_b53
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
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m2_6 : ∀ i, 1536 ≤ i → i < 1703 → Z 5 i = true := range_split z5_m1_12 z5_m0_26
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 1703 → Z 5 i = true := range_split z5_m3_2 z5_m2_6
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1703 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5 : ∀ i, 0 ≤ i → i < 1703 → Z 5 i = true := z5_m5_0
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
private theorem z6_c28 : span (Z 6) 29 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 925 → Z 6 i = true := span_ok z6_c28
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
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 925 → Z 6 i = true := range_split z6_m1_6 z6_b28
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 925 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 925 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 925 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18445319109861179392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445319109861179392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18445319109861179392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (30 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107382__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18445319109861179392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18445319109861179392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107382__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107382__k10

theorem PEqualNP.Outside.V_meta_107382__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256080977513252784203424989259497472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107382__k10.Seven.upper, PEqualNP.Outside.V_meta_107382__k10.Seven.lower⟩
