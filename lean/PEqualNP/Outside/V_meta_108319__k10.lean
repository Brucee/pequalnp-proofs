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

namespace PEqualNP.Outside.V_meta_108319__k10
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
def goal_63 : Nat := 0xfffffff0fee00000fffffff0fee00000fffffff0fee00000fffffff0fee00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (24, 25), (24, 26), (24, 28), (24, 56), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 24, 24, 24, 24, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [36, 21, 37, 22, 38, 23, 39, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 25, 26, 28, 56, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 6
  | 3 => 75
  | 4 => 684
  | 5 => 1652
  | 6 => 836
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6f28ec2c6ec3ec895bf74a5e4a78b7173a001b4d2e31f6a1
  | 3, 0 => 0xd021abc1cfb121bccb09102acb026796cabe7db2c4bb898cc44ff467bb622c21bb3264dbb7c99dedb5938d59b4cf2592b3a7caa3b27faf92abca8c5ea7633afea38047e19ea61b71995da47a8faf95018e50cee48dab8e628d5c90d18c6d892c84f2c9527ee0ff2976b30f596e1511ac6d62bf2b6cfc5ceb6ad9b186674489a2671853a56257a6e65948f339584a0dd4583df90c56d3238556946d475571376b53764f4f4c9999054c51fe704ac56f9b4778906c4595733f42be72f642111a403f8ade3e3aac406d39f0caef33cf8ad72bd786f61f4a6a1a1efceff517399dbf10f5747710af1c2a08733ec30521b70703bc4f75026b0e5501f59a4b00ba5764
  | 3, 1 => 0xfa8d6bddf90c5140f72fa409edb75bc8e6a2da6de6333601e5fb3682df29f164d741de1ad49ef856d04e6179
  | 4, 0 => 0x17eb9cc217bd65e31790db0017741f9a171210cd16db62a216915c18167ce1e41641a69c15726ef0152f9aef150c9b6914adcde613ac90e7135a33be1335892812cda0ae12b6d5f2124577031244b9cf121b7dfa11f72fe210db2c980f8d9c1d0f5f35b20f582fd00f4aacb00eed5eec0e824c200e3702290e0e9f230dad72770d394c950cd952850c2061ee0b9ecea10afb647e0a9119770a67153f098012db096fc0fc093c1772091ceacc0911b905090d3fc608a5a8850877b5df077b9a0f076ed10806f49dc7067360210614de5005e0ce3205d408aa05af934e04565222041a3b0402ccf52a027c30d40254576e022b583c018e2d090179b040011eb20d
  | 4, 1 => 0x30b8f05f308ce84e3072f4712ec4d1b62e1d2e1a2d405aea2cc81c7e2c3644192be046de2b8afb302b36e70b2a9070412a8ac50f28e93e8d28e80a1e28c33cb8289d6a282885c46c281d3d7f27aa87f726a860d326a37965264e245c263f27c725d1279024fa106124aca9242439ab3c240cad4723b9e74623b761482399901d230158c022ebc41022b8a7b722a9ac1e2251c388220a788d21d3161f2193e5872171423f21153758209bbbb71fcacef91f5706bc1f3cfb041f1abc971f171fa51ee5f5ee1e5fc9061e5a4a631e0832a71d14b0241d0b77881c4d9b3f1b4943731b28ef5b1add849d1a9d6fcc1a809cda19dab089197effff1947019e190540c7
  | 4, 2 => 0x4bcb00e94b5936a54aa22dc149cca10649259d854915a2bc48a67612481825224814d9ac4770f2ed473f8b6a46e23d3d4637a4e145ce4ade4563cc51454ea1a4452bf24d4526cd6144dc542c439b30ad42c7a34d4296a57f428bcec14205899041c665e1412dda1e40acdd0340916cfd4027610a3ffc24573f6c73553f6b54d93f6564ca3f1569993e9f8e2f3de9ba373d2737893ce03a823cd5b44f3be569b03b45ff923aa1d5bc399e08ee3824e4ea38171a4f3733676b36cce921366b1f6636266be536067801356025e93559bc32354f9e2235195cfc346facf7343cc56b3420319733ed7e8f33334ae1330fcaf63304692932287dfb321ed791312546f2
  | 4, 3 => 0x62dc10c46212601d61e533ad61db53d7604cf6385fc81d8a5faced2c5f4e476d5d84d9215d73e8be5d67afe55d5e8a0c5d13cf895ca6637f5c1eb1d85a6a6e375a4c813759ed0d5f59ea02a659d3ac5559913b72589cb62f585c06b35855a3f9581839fc5813c170575fe26d5720fc4656c5025a565a0914560e285a55a1f1ff553e533954caee7a54bf2e7d5450d52853d100025343f23b5332cfc0532ea1a352a9fe8f52464490523dcf8251e07fbf50d8cf0150301107502502474fd127204f80bea14f7a42ae4f462a2f4f0dc0e84ef7752f4e8be00a4df3f8ee4da6a2fe4d9d55ed4d201f924cbdd8f04cb7c4554cb458034c8a7f5d4c5789c04c082f47
  | 4, 4 => 0x7d49836d7c96831d7c7b6bcc7c5685af7c3759407b2f37a778ce410c78b8fb6b78b65f21788e8d6077abfcaf777acd2777663c7276b30f597680b24576295f5d7536811774f355c274d926d6745a8aee741ecf35740f1f1172fabdda72aa942c7208f1f971f8975971833fc371323b8e7126147f7113d2247073c1fe704ca9f6700d18097001fc356f9c5fba6f7e805a6efbd1ee6eb5be896dc66df46da2ca3a6d1f6a736d1804636ce055c96ca8f4ea6c2879cc6bebd2d86bb11aa46b3958586aee5a426acd82ca6ab58412698d2ca86986d1c768fa87d268c2d61f68bb288f6894552967b52d74667eca2165c88ecb65be805664d14bca63a10af9634ce55b
  | 4, 5 => 0x9576934a952c087c9484d8e09458cf02944676e493f4f2429362ef2c92f3a12f92833fbf926ae73692120d6091b26c6f91b10e5f9167907890355c0b902d923f900e52248fe1de7c8fc3c2688f7ecf198f5a9b4b8f323b978e78a1d68e3c3eb58ce75f1c8c569e9c8c1c5c998bcc6c4d8ba6bb408b9707fd8b7e92488b373e748adb9b868aa81fae8a9ddecd8a3645c789f85e3089e9281589dd356c8945cce288cb18b888a670168897fa63885581a687437521861f9482860699af85df009b85c62bdf854c2fa283e317a383c58e8583ac1cfc8329734b82d8f3d6828600cd8258c9e9815938ec80230e9b7f1313787f12e3d97dd7e3407dd60b4b7dbe9db3
  | 4, 6 => 0xab9f27d7ab71cb59ab45d6c8aa45ddceaa3f94c9aa0c25fbaa00669da96d9756a933c056a83ff3bca826e4cba7b82237a7b38b2ba6fe801da6f2cad7a689a3baa67e0932a6514ce3a64de4b9a6484f29a646f730a60cc6c2a5f190bca5ddd013a59b3d73a586cb7ca557514da4b71ea8a3dce369a37e07cea2c2497ca2817df2a24ed86ea0b45486a06044f2a03ef7a4a0224c979f936a3d9f6930ad9f50d3879ecbd6fa9dee38ee9de645629ddb5ad69d20f70f9cabeaf79c81411d9c1da7d49bb7019f9bad1ecd9ba500029ba187c69b8d9eec9b0a6a909a8ee68e98ed22b0987a539c97b2447e97ac58a79782ebfd9664492896460c6195c303609593b9e0
  | 4, 7 => 0xc4d44f6cc4bb898cc4a79da0c45106bcc3dfa7cdc312b955c1d527c4c1c6d95ec158c1fac142327dc11bd38dc115dbb2c0e2c6f3c01774c2bf8be3b5bf4e2f4abeed1e80bedad103bec7d3debe85249bbe732ef4be72e73fbe0b767abddb5f4ebda7ed90bd40b63ebcbe569bbc74208abb7c4e24bb440694baa918e2ba3fd94fb94cbfbab94056acb8a2fe77b7ffe274b7d063b9b79a7e5ab7477904b6b582a3b6588084b5a89f8cb53986d0b4467071b41e7834b4081f12b3a222c5b298a190b28c165fb28a3cbbb092e643affa632caff06583afd141bcaf785f36af3332adaefcd9adaeea1d77ae7c98ccada397c7ad71db53ad109d2bac9acaa2ac40e52a
  | 4, 8 => 0xd8c223f5d896ad5bd7a09b3dd6f1962ed6cc055bd68dea13d66b64a6d646a90ad6415120d5ced8a4d5cc311ed5b8fb72d5a76500d5464ea1d4c8b5c9d4221bfcd411bb37d384c776d30a948bd2c38fa9d27c7774d255e102d1f3d832d1e1d7ded1b662e6d1740b4fd12a5d6bd109fd9ed0a4047bd04e6179d0367a0dcfdc3966cf4401c3cf3fa3b6cf35a9f2cefd1f04cec589ffcdf96dabcdce13b7cdc13233cd684a45cd0cdaaccbbab56ccb67cd4dcaba927bca88019fca2009aeca1fc8e9ca0a2b13c97a3bd8c928fffbc9157941c90d7183c89c5136c8717178c8044202c7f7ffe3c7a76b5ec75108e9c6c17a1ec683540bc637a2cbc613ef08c5833220
  | 4, 9 => 0xedcb1d04edc83a6dec295a82ebbef9e8eba1083ceadf1f47eadc2250eada51aaea887f32ea7d20f9e9df8eebe9b3a589e96ddbfae78a3c20e7739a0fe7710f4fe714327ae7019790e6ea18eee67ed6bfe635bdbae6110dd0e54d0a6be4abdb97e4a650c6e4688272e43a9927e42fea0ce3f8f64de3c0bf2ee3423af8e2a1a978e285f977e20eb36ae20d253be20ab5cee1554205e13a832ce136cd0be12921d2e0d058eae0b97773e0a6e5c2e03f4ee2df60d508df14a973dea9b76fde8f7f74de8939f1ddb61d20dd33a3dedd022f57dc12d51cdb5340d8da7a7d3dda5d6d82da4c90b0d9a26c7ad965cc71d91bf0ead8fc97acd8eb82aad8e3f85dd8df7234
  | 4, 10 => 0xffbe2863ffbe1feafe3026b0fdea4465fd7f4db4fd2cc727fd0724eefd060db4fcf3676ffcc3a00afc3b77cffb9a682bfb94fc90fb20eedafaec2900fab51574fa940596fa4f1f38fa292a31fa0e65b9f9f71285f9439899f8f12b18f826d85df8219d0bf7c2e33ef7945b56f751b3def6940331f63127f8f612444df5f63b52f52fd9aaf47a35d2f41cef77f3c18880f38a14faf2c9f331f261338ff24d052ef125390ef05b52e2efa1150eef619a3b
  | 5, 0 => 0x8aec0ce089473b0088fc13e0883171b0854beec084de90c084b23b008464833082aa6b307fb97b207d8baba07856f10076ed108076544d307495913073d06f207317183071e4940070d108606fc084b06f9162106d8340c06bdf7ef06b905de06b688fe06aa83e806aa428206a973f706859ddc067c6af7066c48460590eacd056ed4b0055c00da053de0eb04acf97404a2b7d3045dd3cc041a3b040413b4fd0407dda40375c194032bb4cc030bc5cf0300d05102fc949b02f4e70e02ccf52a02b0cb4f0270f0a702620266025e5084024b6618022b583c01f5d5e301bb34810184224c0170127f015e2b9100f0f7d2007f68e7003b41460037c2b000151d28
  | 5, 1 => 0x125b452f123d766411f10a2211e323be11cf2752119f0514117c6c9f1165b80e1162bd6b115fa04f1112772f10e1b16d10db8f9d10ce1ec310b4450410a964f9109795471094c6c3107ccc2b106adeb6105b8025105afeac103ea61810306e620fb221f80f80fe740f3e842d0f3882430f37f1ba0f0ea32e0f093a8b0ee701980eb797cf0e842a880e696beb0e62efad0e0e5ee40da72ba50cfb57fe0ce8d9c20ce0e7820ce094770cc609db0c94b58c0c8d6adc0c4e1af20c3031440be385490bdc7fa30bb6ab580bb5193e0b9ecea10b845d9d0b7c4e350a67153f0a608e050a359dac0a1e6f4a0a0fcb2e09b87a77094735c2093c17720935e1c20900ea4a
  | 5, 2 => 0x1bf5a2961baa3def1b88b9dd1b2d80241aea0eee1ae79fb71a697de21a5f56881a38121c19ffae0b19c2bfe6195d11de195ba19d190f85b219098a7918ff53d018a74422189f1aee1875bbb217febdff17f3474717ae2d6217805254177c84401768039c175e9740173a1fc517239c5216f4bd9116d21b3716c82cb916c66d2e16ade642169e361f169cf4921692fa08168272041658483c15ec7f3215e7266115dab27a15c7d8c5155679d615231f5a14ea855a14d9ca7014b3a507144353ac14390a69141710ed13d56c2a139bfebd1388ab8e135ab4b513558516133dc03b130454c512e4520812e25bb912e1e07c12c4e72912a2e18d129603a2128e153d
  | 5, 3 => 0x25ef2e3425e2689325d5c2eb25a9f5f8254d6443254a0c6d24faabc824f23b8224aca92424a9b9542418bf8f23e8a98e23b9e7462399e48a23714564235d44952331aafa22cf007d227d76022270622d2251ff68224712a0221dc49d22094a8b220256a921dbbd2a21a82ae9215bed4a215529a221506fe2214f135720f75b5a20f6fdc920ee334f20bed2b1208757682079e93120428baf203cf2842012dee12001fb171ffca32d1fd42bf01f995d661f87832b1f75dcc81f01a0ae1e2b10ba1de9dcf51de6b7ab1db94da51d9b67cf1d9998ed1d8ed4111d7f3d131d7078ef1d137f341cf6222b1c8a61981c827abb1c57ee821c37c9811c1311bc1c01cdd8
  | 5, 4 => 0x305a5ddd3058c065302d05d02fd64c912fbb95322f8040142f55cd232f323d9e2f2a78ea2f085c782edb52a32e81f2c72e672da42e61a2d32e23c6002e0d17b62df5eb342db4485a2d7c113b2d77f2592d6cede02d5acd8c2d5221432d2179d62cdc82572c8a426a2c5227c92be9b8532bd43f8b2bc607db2bc2ed832b7395ee2a97bfe12a5e4fbe29faa0ef29b13d062986c81e297ec3c129392be4291e187f29136dc028fe2fc1286fe8c12856925a28525c1a284744fa2833fac02827136e281d3d7f2806c1a427e2d51727b45f2b27aa87f7278c8ba3277100c2276dae8727591c23272c99c1271c0af926c1dae026bd07f926453306262c23dc262903e8
  | 5, 5 => 0x3ae911df3ae7d0a73ae393553a477b043a3ec4f93a362ae53a1201cd3a0d2d5f39f7657e39e64c2039daf79a39d5d0ac39761b0f3974e3e63961e96c38ca4768388b2fbb3882791f3824e4ea37866f1136dbad6a36a75b373692e3203650b6d6361bb3a535dbd3b535adb6fc35a90238355c5a49351d184935171bf535073c9e3460a2d1343649c533bb875633a982f9339ae0f8338ce9aa3383f744336ef79633334ae133292e07331d4d4f3317e3ce3315412c3302167e32b55ace32b164bd32931cd83257749e323f48cf31f96855317fab923174cb8a316ac360316233f4312eb67a312679f530cf848730cbe07c30a56afb309c702a30843acc3082e2d3
  | 5, 6 => 0x452dd6fb44ea626c44d3bb3144a77b0d448d16c043d9018d43c9b7c643b9e73843861a9e436fa9b6435b29ca42f3cced42e0304d42cb120c4271953f426e31ad41eccbc241ac7d9641a393f941a338c2417e354b417553e0413998344126e28f4114ea4140d85b2b40d5c5d340af2504407b7be84075203a4074900e3ffc979e3fdfb5703fb1f4b13fa14d473f7734563f658c073f62423e3f47873e3f349da03eeb2bb73eb96c723e43c55a3de479643ddade863dd6e1d83d6580593ce31c9c3cd498913cb0bb203ca52f1e3c998df33c5ea83a3c0eb80e3b7b85d23b7827413b616c933b33ecb33b1ec3b13b1828e53b1789a53af8e8843aef28523aee34a9
  | 5, 7 => 0x4f46d5654f05ade74ef7752f4ea95e284e6a39784e11a42f4dd43a164da31faa4d9404604d6a632d4d69bcbb4d4e38404d201f924d1c1b924cf69ca44ce7223f4c90df3d4c422ef44c0777b84bee0b594bdf93bd4bd252364b9a50bd4b6b2a514b3e30e04b3c5ae14b35336e4b0e66dc4b0509e34ad83fdc4a93c7734a6883bb4a1d127b49f22c5e49dbb85049cca106497971f7494b8cf448ee2f9648d5c2c748cf0f1c489bf1164863e41a47dad06147b220e447abf32c476d4b82473f8b6a4732a8f046e501f346e23d3d46c276fb466e751a4651017e4618114d46073f5145ecefed45d0138645ae1bfe45aa01d44596361345849e59455c568f455665ca
  | 5, 8 => 0x59261f81591381dd58cc3dc558a952bb5886c890586d6b115843f2b05841d02f581edb6c57feee5a57fa8e3b57981f095785ace656f7c4d656dca13856d28a06569a469a5694a49256864f1c5626acf655f9c83a55f3d46d55ecdc9755d16123559cf362558c69a5554adbb155203926550758cb54da236d54c6fa2254bf2e7d546fa0ed54526b0954454ddb5412ab52540ce6b353ea0d6b530e998452d83cd952aa8e41529fba645290449e5257248351fdf42c51df564b51a518dd518c985250fd65c150cd2aad50ae1bbf50434ebe502502474fe6b6ea4fe385414fe0b0b34fc90a914fbb12c84fb1818e4fa0289b4f9ff2bd4f9eaa684f8e79ec4f77bb1e
  | 5, 9 => 0x6294f66f628acc2c626a2d946269df1162697a54624a6bf462167bf361f2a93861e533ad61e2753e61c634c661c0139e6145574c610f3f5c610f39b860fcd2e260cd62da60aa4ea6608975ba603d4ddc600baa4f600ac44760000b0a5ff1100a5f9c3d365f7e42475f634dc05f5243e45f23304a5f2224a25efd949a5e5a3ae25e55bd145e0bcebb5df0df425dd5eac05dc0b3195dba53a35d73e8be5d6b6dd35d69a1635d3462a05d19db805c88489d5c8091a95c47a1dc5c1c1f025bd6837c5b8cab0a5b4ba1255b2aafd55b1c856a5af8c0355adff01e5a8cb00e5a4a351359deb6dd59d783b5599f16e6598f40cb598353bf597fed665948ee2a592e0344
  | 5, 10 => 0x6e9c42ba6e67fb316e421b4e6e34e1f06e0726606dc66df46da4fc4c6d8fec2b6cccf6586c73f9c46c0d15956bdd55766bb627936b912da86b8e682c6affceb06af2ab856ae2d1656aa59c146a7b3a856a6bf6656a4c2ad36a3d72ec6a2cb86969d97a09697a9e47696f57ee68d60ea468d3848068bb288f6899b2cf68218c6c67f208c367b8c61867b52d7467ab9d39679aee0e667eca216663650c6654e5d365edf46965c88ecb659d60e76589ef1065336522652362f064e4416864d14bca649e2c7b6458c1d9644cb143642c7e8c642654726403955063ea524263e127f563d9825e63c71e9c63767e4c6361f676630b7bff62e3a66862d0424562c92c53
  | 5, 11 => 0x771adf5076d5ebe576836e8b7636d3ad7630cf6775f1962675db4fb375c9bd8f75b15e1c750ac3d875009f1774fb71a574f355c274c3104074b3d2c8747e202974650d0a7461430f7449d6047404e46b73f8924373e083d873aa2f2d738a315a737be103736c96ae7362fa85730b809972ff7ad572b63692727e8ec5727230fc72600510722b69717205819071f8f1c771c4d2a971642a39715731eb71323b8e70fd1bbe70e8ab1970d4f27770caec6670be493a70b3cd0d7094df4c7071a95d704ca9f6703d8e667026107b701bfd67701275936ffa79d46ff6330b6fde726c6f9d1de26f7e805a6f7dafcd6f3d2f656f32bf616f0833ca6ed9173e6ed333a0
  | 5, 12 => 0x83c726c483be585883b2c97183780f358326051182b66f5a829c18fb825fcbe281f8d22381e036f781ac586b818f83b581831c8581386302811c9b5980fb55b980f3308780b60f5980a75fa4803226f5800b503b7fa98bf77f8677f87f6bc54d7f64d16b7f382c117f37193f7f02f22a7e7cbed17dc42c327dc26e057da7aad77da465d77d92c6597d7559a37d72dd677d5801f07c6735be7c6543ea7c0d23d87c0129ff7bee8a7e7b8c09027b10ef017ae098ff7a74ad4e79e2929b7986369379283445790614fe78ef740f78b0297e78a80248785bace47845aa9b7801950377e9886277e7b0be77bc3d6277ba61a977a01c5577663c727763c6a8776215b8
  | 5, 13 => 0x8d7d9de38d68c8a58d17ddb38c7c4eab8c6f8f308c6bdf208c17a3398bd2ffb38bcca44d8ba2c4018b8670258b4b25398b263dd18b05d7708ae92c2b8ae4e4b78ab939c98a4eb2c18a3645c78a0d662289e2b31789c8b02889867d528950959a891f5a3588a54dd588a44989887b31b5885bc45488418f1a882eccaf87fd623e87e90ecc87cc16fc87bb5834878a07b98768b2ca87613c0287253b7a868aded186775648861048e185f012f585e9caac85d3b55585baf51a85a6dfa285972e5d859703a08587a68e857160bf8558e5ff854c2fa285378f0e85266f5f84f69fd084eb2ff984d4a58184c94a5184967f1b845dc2508405773d83f86e1b83dbee63
  | 5, 14 => 0x969ade589673166296460c619601fc7395f60e669593b9e0952f0602952d84f894f5fefd94d36e46949861fc94947bb794649efa945f04c8944b4dba9445a31494279a9f93ff338893ee813f93984f599387f3139362ef2c931d92ed92fa961a92f8097f92eefa8692e0ef9292b72fbd92aa26149282c7b6927767269271bf469254703d91f1649d91d1ef2c91d02bb991c45f66919d30bc917e4486915fe6f39141237990fcb8e990fadd77900e52248ffae1398fc3c2688fb0175f8f8cb1c58f867e048f6eaea38f5a9b4b8f4780bc8f2514528ef934e88ee7445a8ec06f4c8eaf431b8e966e4e8e8edc1e8e57380e8e24b6c48e03bf888dc931968d827fa6
  | 5, 15 => 0xa00bcc689fd456449fd1d4cb9f85d5f09f5d440c9f4e51a19f3d0c1d9f28829d9f0abbef9ee36dd59edd19789ed8210b9ed573109eb5cfe19e96ae629e7e13369e7a808a9e3889469dee38ee9d961f619d960a8f9d8c520f9d4209bd9d098c519d07c8ca9cee21cd9cc6615d9c8f88b89c64f7779c2b36049c0d54c89c03bd259bd8cf1f9bd032639b8d9eec9b6f75cd9b3834b99b2987979b0058059aefcbe29ab61b029a9316049a6f9d909a0a3a4a99e054549979738a9970388c996f2f4d9941429c990f3f6698db4a0298c2252c987a539c987a046798636bbf98594b8497af4afb979dde0e9758a7fa974c2a1a9716d45f970ee74596d8946696cdb80d
  | 5, 16 => 0xa98f0c05a98378aca9348e2ea903b9cba8e76047a8d7a505a8aa8a6da8a6cc2ba897ce4fa8860ce2a86ccb6ba86b4551a85cfc8da829e5e6a80dfe59a77e123fa76625afa7465b91a7402b2ea72ab8daa720c412a719dc19a712740ea6fe801da6d91a4fa68fadf3a68f083fa688a08aa676892ba6478dcca5eb7ddea5e78c65a5de2fb5a5ccff2ea5cab584a4ec446aa4bd820da491c302a47080cba43a1c3ba4105ff6a405b46ea3c564fca38efe62a37fa95fa3711472a35e9e59a347355da2f7c798a2cbfee0a2c2497ca2845312a258083ca2541340a2494682a210f606a174d95fa16f2691a1226c62a0fc95f1a0cd47bba07da0d4a0310e68a01af761
  | 5, 17 => 0xb48fef3cb46aa33fb41ceda0b367b997b34e70ddb3487eb5b33c7d7db321e34fb2f301d6b2cad819b2bfd4dbb2ac420db24fa736b2240c85b2107fccb19c4d5cb10f5cc3b0fce107b0e408f7b063891cb057b1efb04713a1b043c4f8b025cf52b01d5eb6afe7dc87afbdf924af606eeeaf35fc04af14b8dfaedeb1a5ae8c9dd7ae7def00ae761a3eae5f5ab6ae5cfa3aae1a0d34ae073310adfd30f1adf0db2aadd09876adb1b80dadadcb58ad98b9b6ad5ea667ad3d4463ad0c2e6aace77e6dac7324b9ac425f7eabe6bf91abc22377aba085baab45ece0ab45d6c8ab0ef50faacff31eaab6fb82aa932108aa73f7dbaa0ff801aa0b27dba9e9dfe3a9e6382c
  | 5, 18 => 0xbeb38962beaea7cfbe8ce2f2be251f1ebe0f36eabdcb9d46bdb26f93bd734078bd71be13bd6784debd40b63ebcd035f3bcc6e9c0bcb6816ebca2df68bc82cd3abc7a805dbc42098bbc2a6125bbfb204bbbdb6806bb91ae52bb185cc9baed8d9bbae1668cbadbcd1abab9bbc6baa918e2ba544cd8ba0da37eba07fc03b9cbe278b98710abb9829e9cb92ef723b91faa85b8d98466b8b723fbb821678db8139d58b7f90076b7ec09bbb7e9bb8ab7a7018eb78872f4b7177cb5b7040821b6a3f302b67fa4cfb67e3093b66b8c34b5eb318bb5a988f9b5a89f8cb5a724e5b58fea87b547eb6db53c229cb5058be7b4ff49ecb4fdb552b4e42c5fb4e0a6f6b4a9ac4f
  | 5, 19 => 0xc7af3e81c7a76919c754d7c1c7530b09c71c2625c7130ef6c6f8458ac6d21beec6c5cbcec6c34accc6bd50f6c6b88296c6b6768ac6b1f2e9c6a9041ac683540bc60715a0c5db3828c5bba646c5938cacc58cf4bec51c3950c50fd29fc4f8b4ddc4bce472c4684ca5c4573584c4310020c4300942c3de076dc38f6332c341454ac336d90bc308f070c2f71cb6c2cf8e29c2b25f50c28568a4c263bbf3c237e3f0c223ba82c21fe8aec20278d9c1c1360bc198cef4c183ea12c0a8c041c088d1e1c08895f2c07d2ccfc06c5395c005eb9fc003e921c0039cb5bffd8a13bfe4b16abfd040cabf8b158dbf89d1c3bf8278e6bf2582a5bf17dff2bf0941aabee3e1be
  | 5, 20 => 0xd21c960ad1f93d7fd1f07087d1ca6564d170c263d15bca1bd1370472d103f68dd0fec72ed0fd980cd0d10b43d08b30cbd0659a4ccf8d7f52cf7e45bacf62b904cf3c2a5fceef3b3ece9bae59ce9abd74ce5abbf3ce04f4c9cdaead3ecd4d26edcd02d997ccee41b1ccd6a789ccd171f3cc679555cc65123fcc22c925cbf93cb1cbf8d5b8cbdf713acbcb2035cb50eaf2cb357b69cb2a7a16cb222afccafefe2acab28baeca9a829cca3086d7ca28ab72ca1fc8e9ca1aeb06c9f908a1c9bf36f0c99d5891c95da465c9064c17c8f9af64c8d6c0e0c8ce6585c8ab33dbc896380dc8951560c83e61f9c83637e1c801446dc7f3b449c7d02735c7c519e1c7bb4f3f
  | 5, 21 => 0xda6c1550da61fc46da52e58cd9ecb7c5d9e9be6fd9e8e44cd9c9a431d9bcaa44d99fdf10d90c4d60d8c924fbd8b11a7ed8af0c8ed884918bd833f3e3d7beaccdd7a7ff4bd7a4c347d78b69dad75a51cbd732f190d7091c67d6c76f17d6c66b00d6ae20bad6a68302d6a5d842d6871de9d681da97d63f1363d62dfe99d62a9b16d617b895d604e0bdd5f18e7cd5c70b38d5620d4dd539e455d531dc97d5218509d503671cd4ef34d5d4ddd5e5d4c8b5c9d4b40e17d48eede0d46b393dd4221bfcd40922fdd405557fd3db3681d3bb1c89d3b30d2cd3988779d36cc114d369c5ffd350b339d3011eefd2fe13add2e49aafd2c38fa9d28b5e25d276c3c5d2534c70
  | 5, 22 => 0xe5c9c5e3e5bf5f27e58ab677e58a3785e55cd9d3e54b2cabe5401f32e5268ffae50916fee4d0671ae4c5bc9de4abdb97e4ab34e7e425ee49e3cd2715e35a60bbe3451700e305bb18e2ddaeace2da49ffe2cf14f5e2bf38f0e2a1a978e251336be235a5a9e1ed99ffe1a55fc4e19ee6d7e1971ddfe17507c2e16d968be136cd0be11ef245e0f33619e0f0fd7ae0d52f85e0c609b9e0b4b003e0580566e0015e6edfebb1c3dfde4527dfb2d70adf8e6396df7f6183df662fe0df3e982ddf31e557df076dcfdefb1a20de890361de835848de7da463de3924a1de14210fddc8565add09404ddbd0fff0db8c67d2db6c606cdb23374cdae18d5dda9d7548da80909d
  | 5, 23 => 0xef4cfadbef4bd476ef4a3ae5ef493bb6ef324156ef102f1cef102adceef8cb18eeafbebbee4595b0edbbe5eeed9ca36ded6d0efeed6b54d6ecfa83f3ec7d7d2aebf69771ebbdf64feb873186eb0d6a96eaf89832ead0603ceacbe8dceab24f84eaa2d108ea9bc983ea74cc9cea58f01aea2489b5ea18acbfea1769f3ea1491f6ea04092de9f4eed3e9f3c185e9eff5dce9dd9ea4e9c08290e9b3a589e9814875e970e734e9578f3de92845eee90e92ede8d128a0e8b1101ce87c7247e87530eae7d46da2e7bcde6ae79a75afe7739a0fe754bd06e74fbb2ce7250ec4e70e0fe7e6fe4692e6f0e9a4e6dc491ce6a3e1f4e6742d63e66b32cee63bd0bee5d8f9e1
  | 5, 24 => 0xf86510bbf800f5c0f7b07101f76392edf73066ddf7142d35f6e61aa1f6d32e34f6cbef38f69be126f6940331f6849336f6782336f6678070f6561caff628e998f60e5294f5d4f9ecf5d240b5f58488e9f55b3fc5f55a79e4f54d9ea7f50128d5f4ad7734f486daccf47beec4f46bb75af44a1176f4429f86f3a17601f3521ca4f2ef1263f2cdc63ef2cc031ff28f741ef261338ff23fb4abf2206198f20eb813f203aea1f1f93bbbf1e236d8f1c3136bf19d343af18fefa8f12f73a6f10f06fef0f8aca0f0c0b67ef0b9d819f090b822f04cd8f9f040e45ff0310809f006a9ecf0026914f002493defe54278efdf4551efde14fdef992220ef924ed6ef5b5839
  | 5, 25 => 0xffeae9d9ffacf1c7ffa004abff6b3f2fff63f199ff549f7cff37de0cff328f26fed381e8fe954d16fe8c1ab1fe63e236fe2cbfc3fe11f7aefe08e54afdd331f3fdd2ea63fdcd9111fdae5dfbfd2716bcfccee7e3fcc2f1e9fcb0857bfc9f3aadfc9d3e49fc7258b5fbe42f68fbcc25c1fbb00253fb9f9078fb62decafb05d875fb02e955faec2900fac1ce00fa741f6ffa667169fa4e3850fa3df938fa118583fa09526ef9d84b5df9c84bc8f9bf80b7f9ba6bfdf964ae18f95d7ec7f95285f0f91bf32bf8b8da71f88ed988f884ccac
  | 6, 0 => 0x12518a1a123d766411f189ee11cf275211ce637311bc967a11806bee117a6ebe1162bb261135bc0111228fcc110e5d16108d6dfb107e9cd91073d4a310645627103ea6180ff961120f1d4f220ee46b7e0ec4739d0e45b9e50e239eb20cfc97570cf752210cee109c0cb26ec30cb0c0710c6db15d0c1f0e000bdda9100bdc7fa30bbdcae60b9ecea10b3298160a5f18750a4423ee09559fcd09252d2c08b8aa7408a9cc26089f33cb07ca88f706fc084b068b880005fd5b9805963a69053de0eb05314f5704971f27040f9ee503b6595c030a85b5025ceb710232bda80170127f0143c501010f494e00f0f7d200d2cec200c6acbb00bf5a2e006d3fd300276699
  | 6, 1 => 0x27935e962783a8672769a896271c0af92710a2c326e78aef26c4925a25f1c52f255d20cc253d100a24de895924b442f72458c7552427675d241d4e5323e17732237d110b233e2fb22335a38b22847708224712a0216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21fce3c3a1face0891f75dcc81f2268931e268b4a1e19c6431dc4750a1d96888e1d8ed4111d793c9f1cbeb3591babc2941b27ec1c1abf489a1ab8ea191a8c5d5019ffae0b18a74422182129ae173d3743173a1fc516f4bd9116be2ba416a993be16a2991315ec7f3214ba503713d2224a13b45aae137a88fd1318f67212e1e07c
  | 6, 2 => 0x3882791f3800e7bd37f376e33747a33c3728610b3726a6e3370213113692e320359a0ff73542839334ee3c503499b06f33cfe40333ab47e9337bd49d335c07e333476ffd3317e3ce3302167e32dbd398328c7aad3237c454323545cd31c97665317830773155c7bc30d0e92330cbe07c3058c065302f7f702ff722cb2fd64c912f7ab1342f2a78ea2e672da42e5ce8c32d2b4a3a2d15b2c82c7a8afd2c224c902c08f66c2be9b8532be958a62b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a70021029c0cf4729a703d029999734299687c829504b02293ab39028f9ea3a28b66c2d28562fd12844556e27f476ae27bc766a27a2dd12
  | 6, 3 => 0x4926913c490ff18948f3301948a738e648509f2348476cbe47fb653f47f8152347ce360e47cd49bb4769b00847262b3a46e4935346e268c9468a39f0467a579345ecefed455ae2854554486c44a77b0d445a49b84421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e42401eb941b38e9741a393f9416bc30e413998344131bcee4114ea4140f7b01940cf7f4240a16cae3fe5749c3faa0f863f904bf93f3fdaf63f39a0f53f08f0b43f0870cd3ee009b63e3740d13e1787fc3e0563833dc3e2e03d624ab33c9f70d03c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3a90ed8d3a1201cd39a0948539084ce83907abd038ed9363
  | 6, 4 => 0x5e3d3ec55e099f4d5d1606c25cf912485c9d32895c89eaf45c5e339a5c49674a5c04c5af5bde174d5bc4df255b1c856a5acdc93c5ab5643b5aa9db335a9fccc95a2630c359fe078c59f055ac598f40cb592ec8b758f343c758e8093e58c48c98589acb7d57eef7d656b6aa0b56a42bcf566162e955a748a75597d1b0558c69a554ebfe0954d31b0054ba759953d9c15753cb1d3b534c1b7f532813f151940cc750c8629350b4682e509dca56507949fc506dc0425040efe94e160cb64dacd50e4c94ff0a4c2c42b44c06b8254bc5b85b4b238a544b0e66dc4afeec724a9d762e4a5318cb4a3abaf44a1de24b4a13515249f6935349f314bd49cca10649a63be6
  | 6, 5 => 0x76d6d9ae762b06077608388a75a50a60758f919874cc0a5b74cbf73073cc3af8738a315a732067517235adef720dae277202970771b2f21c7189da487147ddb070caec666fde726c6efccbdb6e67fb316dd7f2e46dc66df46d58b99b6d2c97716c1b06786bdd55766bd916aa6b61244d6af728886a7a24be6a154a5669d97a0969c4b7ec69312ed568d384806899b2cf68085fc3672bcafc6654e5d36645b3a565440bea648dba396424cfef6403955063cf922162167bf361f8bec461ae9954613ba46160fcd2e260f571d260e091e0608d6d446059882c6058469f605073746018af035fa7d13f5f8f9c1d5f7e42475f7664e15f634dc05ea5d7675e98b877
  | 6, 6 => 0x89b7e9ab899b077d896d46be893bd29b88a54dd5887b31b5879233e5871e73af868fea9e8654e00085f012f58533794e851cbea084b43a9184a986b684941f58843804988402cd1183cd53da83a9fb29831d3b798285997581e9f29581e036f78115ff06804e352d800c08e37fc9e4ab7fb4639d7f49f9f97ed86a567df672ba7df19bd27dcd5ae67da465d77d934e117d7559a37d483bb77c88d2687c70acdb7c4e6ee57c45ad7e7c26f14c7c12c6ab7bee8a7e7bbcc2a87b3afd9f7b301d977b10ef017aee79cd7ae1cc027a3e34e07a1b738279a4473e793b9221793b0ec878ed8fab78e5caf778247a4177c869c37778a69a77663c727733446677161f99
  | 6, 7 => 0x9ab8b7ce9a5088a29a14481b99e0545499a208f79979738a9949cbf999330d2b98c33da398c0fff498995e8e978f8c23977d3d9c96d76d9f96d169f596a2744c966807b4961f70ec95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994664602945f04c894279a9f93ff338893d864889387f31393566aa39306df01929db498928085039242e69f91865312911ca6ec90fadd779014d36690127627900c538b8fb0175f8f68ffbf8f4780bc8ee8e5178eab8a668e2d73338dc125a48da00f1e8cd412cf8c60d3658c55ddf08c2ce74c8c2983ba8c283f288bd40c478b5ee6068b5e8acf8af4ea418aba63368ab939c98a0d662289dbf04e
  | 6, 8 => 0xb01eb719b01037e0afa94676af2e2725aed4c7cdae8c9dd7ae073310adbee75dabf8c158abd1ce00abadfb45aba085baab4cedb1aaca9169aab824efaab6fb82aa18b43aaa0b27dba9578f43a9399454a86b4551a7fcc245a792c680a732e9f7a6efb4ada68066a6a66b02e7a60b22fda5e78c65a5499956a547fd17a4ce7f55a4a056e5a49b422ba33b3f73a2cbfee0a291472fa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e21acea1781f09a1537116a138e8c2a0da3fd3a0ca0feca06b3019a05598a79fa82ea49f5cc4f29f58456f9f47bbb29f3d0c1d9ee135369e7a808a9e0dbd169dcdfd5f9d60278a9cec116c9cc9eb919c03bd259afc5c49
  | 6, 9 => 0xc6936ca8c5d77093c5c14d79c5622e4dc5475b0fc4edefccc4cc410ec4421c25c33703dec300d66fc2f71cb6c25502c8c21af5f3c216fef1c200fca8c1e72d5ec13b59b7c11f18b5c0cd5560c0913df2c0689cc3c0579f48c021465fc003e921bfbcc91cbf8b44f0bee3e1bebdc2b6aabdc03678bdbcc3dcbdb3e450bd27e8bbbd1e4c92bc770586bc67b668bc2f4f9abc2d8309bc1b571dbbe6bb7ebbe597f1bb8024b6bb1d02e4baed8d9bba07fc03b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7604e59b74b3e38b74203acb6bd55d1b67fa4cfb676c421b5caf07ab4368c92b2c3e744b17d5d6cb1679528b0e408f7b0e3d783b025cf52
  | 6, 10 => 0xdbfb497ddbacb6aadb4f75d6db399693dafbf2fedab80af6dab722bfdaa1994bda0b4f18d9c9a431d8e0665fd8d80e0bd8c924fbd8b486f5d8af0c8ed7a4c347d78e28cad7091c67d6ca8e81d62ae13dd541c232d5067746d4a036c4d3c8b82fd36cc114d2c38fa9d228d5a5d1fce127d1f93d7fd1f6bef8d14559c6cfab6502cf764727cf3c2a5fcf14380cce5e7691ce5abbf3ce04f4c9cd974070cd10d5feccae141fcc898f34cc576b08cc35c40ccb222afccaf3b50fcadffcb6caae8294ca5cc39cca56b2f6ca063748c927175ac9202378c8fa9c71c8f26b4cc86faa3fc756012ec754d7c1c74e1866c73f404fc730abb0c71353fdc6d21beec6a9041a
  | 6, 11 => 0xebf69771ebcf3f33eb873186eaf7c09eeaddbe6fea4becf7ea351cafea18acbfea1491f6e98d26d8e97bcb6ae909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e7bcde6ae6cbbc2ce6a496e0e6a3e1f4e64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e4f2d7fbe4bbaa12e4716d0fe3ce87efe3638e9fe3451700e334c597e30e0f1fe2da49ffe2bf38f0e27d7739e235a5a9e2355674e1c42e7fe1933521e17507c2e173b94ee16a1d4de1077c27e0f33619e04f2be7e0015e6edefb1a20deee27ecdeba314fde5fb41fde00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc3bf838dc2d1153
  | 6, 12 => 0xfcf7cf8afcee17a1fc4243fafbdf5e92fb9f9078fb579f69fa9f5b04fa63ce06fa5861d4fa0a7bdbfa0265aef9bf80b7f9ba6bfdf9b7fa5ff91bc0fbf8dd09adf8d00aecf8c7eac5f85def00f7d55f41f7b07101f78bea83f76d0a1af6a2d07af6782336f62e76c6f5ef3d0af5013eedf50128d5f4e98e04f4ad7734f48b452bf47beec4f4662174f43dba5df42f49e8f2efe03bf2bf0bd8f2a2b254f226975ef2184e9af1b57346f1365899f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef04a5a4cf002dfd9f0026914efee9e34ef9981c2ef860791ee4d150fee2bd2d8edf56e48edb739eced80b709ed750da2ecb4ad0aec8750edec846a27ec1a6e62
  | 6, 13 => 0xffd2a1d6ff7b92f2ff63f199ff37de0c
  | 7, 0 => 0xfa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efaab6fb82aa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000000000000000000000000000000000000000000000000000044444444000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000222222220000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa0000
  | 0, 2 => 0x333300003333000000000000000000000000000000000000000000000000000011110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 0, 3 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555
  | 0, 4 => 0x11001100110011000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0
  | 0, 5 => 0xee00eeeeeeeeee00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033
  | 0, 6 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f0
  | 0, 7 => 0xc0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000101010101010101
  | 0, 8 => 0xf0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000e0e0e0eeeeeeeee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc
  | 0, 9 => 0x110011001100110000000000000000000000000000000000000000000000000010f010f010f010f000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00000000
  | 0, 10 => 0x11ff11ff11ff11ff0000000000000000000000000000000000000000000000001111ffff1111ffff0000000000000000000000000000000000000000000000001111555511115555000000000000000000000000000000000000000000000000111133331111333300000000000000000000000000000000000000000000000011111111ffffffff000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000001111000011110000
  | 0, 11 => 0x22aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222eeeeeeee00000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000022220000222200000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000001f001f001f001f00
  | 0, 12 => 0x3333333333333333000000000000000000000000000000000000000000000000333333332222222200000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a
  | 0, 13 => 0x44444444cccccccc000000000000000000000000000000000000000000000000444444444444444400000000000000000000000000000000000000000000000044440000444400000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f003f003f003f0000000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff
  | 0, 14 => 0x5555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050f050f050f050f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444eeeeeeee
  | 0, 15 => 0x5f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000005f005f005f005f0000000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000055555555444444440000000000000000000000000000000000000000000000005555555500000000
  | 1, 0 => 0x88888888aaaaaaaa0000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000006666666666666666
  | 1, 1 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0a0a0a0aaaaaaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a00000000000000000000000000000000000000000000000000088888888cccccccc
  | 1, 2 => 0xaaa0a0a0aaa0a0a0000000000000000000000000000000000000000000000000aaa00000aaa00000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000
  | 1, 3 => 0xaaaa0000eeeecccc000000000000000000000000000000000000000000000000aaaa0000eeee0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00
  | 1, 4 => 0xaaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa
  | 1, 5 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000
  | 1, 6 => 0xaaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa22222222
  | 1, 7 => 0xaaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaaeeeeaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00
  | 1, 8 => 0xaaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeeeeeeeee000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb
  | 1, 9 => 0xafafafafaaaaaaaa000000000000000000000000000000000000000000000000aeeeaeeeaeeeaeee000000000000000000000000000000000000000000000000aeaeaeaeeeeeeeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaeeaaeeeeeeeeee000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee
  | 1, 10 => 0xc0c0c0c0cccccccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbbbbbaaaaaaaa000000000000000000000000000000000000000000000000afafafafafafafaf
  | 1, 11 => 0xcc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4
  | 1, 12 => 0xcccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0cc00ccc0cc00000000000000000000000000000000000000000000000000ccc0c0c0ccc0c0c0000000000000000000000000000000000000000000000000ccc00000ccc00000
  | 1, 13 => 0xcccc8888cccc0000000000000000000000000000000000000000000000000000cccc8800cccc8800000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000eeeeaaaa000000000000000000000000000000000000000000000000cccc0000eeee0000
  | 1, 14 => 0xcccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000ccccc000ccccc000000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 1, 15 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0
  | 2, 0 => 0xccccccccffffffff000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000cccccccceeeecccc000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888
  | 2, 1 => 0xccccffffcccccccc000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeeeeeeeeee000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccffccccccff
  | 2, 2 => 0xcecececeeeeeeeee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000cceecceeeeeeeeee000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000cccfcccfcccfcccf000000000000000000000000000000000000000000000000ccccffffccccffff
  | 2, 3 => 0xe0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcfcfcccccccc000000000000000000000000000000000000000000000000ceeeceeeceeeceee
  | 2, 4 => 0xeaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0eeeeeeee000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0
  | 2, 5 => 0xececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeeeeeeee000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa
  | 2, 6 => 0xee00ee00eeeeeeee000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ececececeeeeeeee000000000000000000000000000000000000000000000000ecececececececec
  | 2, 7 => 0xeeccaa00eeccaa00000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000eeaaeeaaeeeeeeee000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeaa0000eeaa0000
  | 2, 8 => 0xeee0e0e0eee0e0e0000000000000000000000000000000000000000000000000eee0ccc0eee0ccc0000000000000000000000000000000000000000000000000eee0aaa0eee0aaa0000000000000000000000000000000000000000000000000eee00000eee00000000000000000000000000000000000000000000000000000eecceecceeeeeeee000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc
  | 2, 9 => 0xeeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eeeaeeaaeeeaeeaa000000000000000000000000000000000000000000000000eeeaeaeaeeeaeaea000000000000000000000000000000000000000000000000eeeaccc0eeeaccc0000000000000000000000000000000000000000000000000eeeaaaaaeeeaaaaa000000000000000000000000000000000000000000000000eeea0000eeea0000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000eee0ee00eee0ee00
  | 2, 10 => 0xeeee0000aaaa0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeceecceeeceecc000000000000000000000000000000000000000000000000eeecececeeececec000000000000000000000000000000000000000000000000eeeccccceeeccccc000000000000000000000000000000000000000000000000eeecaaa0eeecaaa0000000000000000000000000000000000000000000000000eeec0000eeec0000
  | 2, 11 => 0xeeee8888eeee8888000000000000000000000000000000000000000000000000eeee4444eeee4444000000000000000000000000000000000000000000000000eeee2222eeee2222000000000000000000000000000000000000000000000000eeee0e0eeeee0e0e000000000000000000000000000000000000000000000000eeee00eeeeee00ee000000000000000000000000000000000000000000000000eeee0000eeeeeeee000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000
  | 2, 12 => 0xeeeeaaaaeeeeeeee000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaeeee0000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeeeaa00eeeeaa00000000000000000000000000000000000000000000000000eeeea0a0eeeea0a0
  | 2, 13 => 0xeeeecccceeee0000000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000eeeecc00eeeecc00000000000000000000000000000000000000000000000000eeeec0c0eeeec0c0000000000000000000000000000000000000000000000000eeeeaeaeeeeeaeae000000000000000000000000000000000000000000000000eeeeaaeeeeeeaaee
  | 2, 14 => 0xeeeeeaaaeeeeeaaa000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeee0e0eeee0000000000000000000000000000000000000000000000000000eeeee000eeeee000000000000000000000000000000000000000000000000000eeeececeeeeecece000000000000000000000000000000000000000000000000eeeecceeeeeeccee000000000000000000000000000000000000000000000000eeeecccceeeeeeee000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | 2, 15 => 0xeeeeeeaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeee00eeee0000000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeececeeeecccc000000000000000000000000000000000000000000000000eeeeeccceeeeeccc000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeeeaeaeeeeaaaa
  | 3, 0 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeeceeeeeeec000000000000000000000000000000000000000000000000eeeeeeeaeeeeeeea000000000000000000000000000000000000000000000000eeeeeee0eeeeeee0000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeecceeeecccc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa
  | 3, 1 => 0xeeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 3, 2 => 0xeeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec000000000000000000000000000000000000000000000000eeeeeeeeeeeaeeea
  | 3, 3 => 0xeeeeefefeeeeefef000000000000000000000000000000000000000000000000eeeeeeffeeeeeeff000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeeeee00
  | 3, 4 => 0xefefefefeeeeeeee000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eeffeeffeeeeeeee000000000000000000000000000000000000000000000000eeefeeefeeefeeef000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeffffeeeeeeee000000000000000000000000000000000000000000000000eeeeffeeeeeeffee000000000000000000000000000000000000000000000000eeeefefeeeeefefe
  | 3, 5 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef
  | 3, 6 => 0xf0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 3, 7 => 0xf0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0e0f0e0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0
  | 3, 8 => 0xf1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000
  | 3, 9 => 0xfaaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000faa0faa0faa0faa0000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 3, 10 => 0xfafa0000aaaa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaf000faaaf000
  | 3, 11 => 0xfafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 3, 12 => 0xfcccccccfccccccc000000000000000000000000000000000000000000000000fccc0000fccc0000000000000000000000000000000000000000000000000000fcc0fcc0fcc0fcc0000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea
  | 3, 13 => 0xfcfc0000cccc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccf000fcccf000
  | 3, 14 => 0xfcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 3, 15 => 0xfee0fee0fee0fee0000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec
  | 4, 0 => 0xfeeefaaafeeefaaa000000000000000000000000000000000000000000000000feeef000feeef000000000000000000000000000000000000000000000000000feeeeeeefeeeeeee000000000000000000000000000000000000000000000000feeeccccfeeecccc000000000000000000000000000000000000000000000000feeeaaaafeeeaaaa000000000000000000000000000000000000000000000000feee0000feee0000000000000000000000000000000000000000000000000000feecfeecfeecfeec000000000000000000000000000000000000000000000000feeafeeafeeafeea
  | 4, 1 => 0xfef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0f0f0f0f0000000000000000000000000000000000000000000000000fef0fcf0fef0fcf0000000000000000000000000000000000000000000000000fef0faf0fef0faf0000000000000000000000000000000000000000000000000fef0f0f0fef0f0f0000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeeeeeeeeee000000000000000000000000000000000000000000000000feeefcccfeeefccc
  | 4, 2 => 0xfefef0f0f0f0f0f0000000000000000000000000000000000000000000000000fefef0f0eeee0000000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee000000000000000000000000000000000000000000000000fefecccceeeecccc000000000000000000000000000000000000000000000000fefeaaaaeeeeaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefe0000eeee0000
  | 4, 3 => 0xfefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefefcfceeeecccc000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefefafaeeeeaaaa000000000000000000000000000000000000000000000000fefef0f0fefef0f0
  | 4, 4 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000f00ff000f00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefeeefeee000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee
  | 4, 5 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00
  | 4, 6 => 0xff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fe00fe00
  | 4, 7 => 0xff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000ff00ff00ffffffff
  | 4, 8 => 0xffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000aaaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 4, 9 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaff00aaaa0000
  | 4, 10 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 4, 11 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccff00cccc0000
  | 4, 12 => 0xffee0000ffee0000000000000000000000000000000000000000000000000000ffee0000eeee0000000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffe0ffe0ff00ff00000000000000000000000000000000000000000000000000ffe0ffc0ffe0ffc0000000000000000000000000000000000000000000000000ffe0ffa0ffe0ffa0000000000000000000000000000000000000000000000000ffe0ff00ffe0ff00000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 4, 13 => 0xffeeffaaeeeeaaaa000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00000000000000000000000000000000000000000000000000ffeeff00eeee0000000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffeecccceeeecccc000000000000000000000000000000000000000000000000ffeeaaaaeeeeaaaa
  | 4, 14 => 0xffeeffeefeeefeee000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffeeffccffeeffcc000000000000000000000000000000000000000000000000ffeeffcceeeecccc000000000000000000000000000000000000000000000000ffeeffaaffeeffaa
  | 4, 15 => 0xfff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeff00ff00
  | 5, 0 => 0xfff0fff0fef0fef0000000000000000000000000000000000000000000000000fff0fff0fee0fee0000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0faf0faf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0eee0eee0000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000fff0fff0aaa0aaa0
  | 5, 1 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000fffafffaeeeaeeea000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ffe0ffe0000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000fff0fff0ffa0ffa0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 5, 2 => 0xffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe000000000000000000000000000000000000000000000000fffefffeeeeeeeee000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffceeeceeec000000000000000000000000000000000000000000000000fffcfffccccccccc
  | 5, 3 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffee0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fefe0000000000000000000000000000000000000000000000000000ffff0000feee0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000eeee0000
  | 5, 4 => 0xffffa0a0ffff0000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff
  | 5, 5 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 5, 6 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000ffffccccaaaa8888000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 5, 7 => 0xffffeeee00000000000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffee00ffff0000000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffe0e0ffff0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccceeeecccc
  | 5, 8 => 0xfffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa
  | 5, 9 => 0xfffffafaeeeeeaea000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0eeeee0e0000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0
  | 5, 10 => 0xffffff00aaaaaa00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefeeeeeeeee000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfceeeeecec000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa
  | 5, 11 => 0xffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaeeeeeeaa000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00eeeeee00000000000000000000000000000000000000000000000000ffffff00cccccc00
  | 5, 12 => 0xfffffff0ff00ff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000ffffffeeeeeeeeee000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcceeeeeecc000000000000000000000000000000000000000000000000ffffffcccccccccc
  | 5, 13 => 0xffffffff22222222000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000
  | 5, 14 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffffffff33333333
  | 5, 15 => 0xffffffffaaaaffff000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaaaa00000000000000000000000000000000000000000000000000ffffffffaaaaa0a0000000000000000000000000000000000000000000000000ffffffffaaaa8888000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaaa0aaa0000000000000000000000000000000000000000000000000ffffffffaaa00000
  | 6, 0 => 0xffffffffcccc8888000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffccc0ccc0000000000000000000000000000000000000000000000000ffffffffccc00000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000
  | 6, 1 => 0xffffffffecececec000000000000000000000000000000000000000000000000ffffffffeaeaeaea000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffe0e00000000000000000000000000000000000000000000000000000ffffffffccccffff000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffccccc0c0
  | 6, 2 => 0xffffffffeeeceeec000000000000000000000000000000000000000000000000ffffffffeeeaeeea000000000000000000000000000000000000000000000000ffffffffeee0eee0000000000000000000000000000000000000000000000000ffffffffeee00000000000000000000000000000000000000000000000000000ffffffffeecceecc000000000000000000000000000000000000000000000000ffffffffeeaaeeaa000000000000000000000000000000000000000000000000ffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffee000000
  | 6, 3 => 0xffffffffeeeeeeaa000000000000000000000000000000000000000000000000ffffffffeeeeee00000000000000000000000000000000000000000000000000ffffffffeeeeecec000000000000000000000000000000000000000000000000ffffffffeeeeeaea000000000000000000000000000000000000000000000000ffffffffeeeee0e0000000000000000000000000000000000000000000000000ffffffffeeeecccc000000000000000000000000000000000000000000000000ffffffffeeeeaaaa000000000000000000000000000000000000000000000000ffffffffeeee0000
  | 6, 4 => 0xfffffffffaaafaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeffff000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeeeecc
  | 6, 5 => 0xffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffeeefeee000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffcccfccc000000000000000000000000000000000000000000000000fffffffffafafafa
  | 6, 6 => 0xfffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffccffcc
  | 6, 7 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc96ca8d8eeaa6e8b3baa9aa30eeaa7e863cb6d9704eeaa76873
  | 3, 0, 0 => 0xcbb21b6dc14baaca8d9b04a56316f19b4baa9fa32224baa988cdc14baa9f98a1a4ccecbb0a364c62998d9c14baa9fa32014c9acca219b4cb721b71c14baa9f9ba0b4c9721b36364c9acc8da204baa988d1c14c329f8da184
  | 3, 0, 1 => 0xbaa9f9ca0d4baa9f9ba0f4cba9f9b1c14baa9fa32064baa988d9bd4baa9b8d9b94baa9fa32054baa9fa09ab4baa9f9960f4baa9f98e1c4baa9fa32074c629f9b5c14baa9f8b9bb4ccf21b69c14cc6eaa7e874cbadba0d9b4
  | 3, 0, 2 => 0xbaa9f8c1b94baa9f986184baa9fa32084baa988d9bc4c629f8da174baad9895c14c9a9f8da164cbadb9d9c14c629c8d9c14c8e9fa319b4baa9f996234ccedab2d9b4ccedab09c14c62cba7e364cb6988d9c14baa9f996184
  | 3, 0, 3 => 0xc96988d9c14baa9fa32044baa988c9c14baa9fa32024baa9fa31ff4baa9fa320a4baa9fa32034c62daa7dc14c429f9b9c14caeeaa7e8c4baa9d8b9c14baa9fa32004baa9fa2e234cb2eaa7e8b4baa9fa32774baa9fa1e794
  | 3, 0, 4 => 0xbaa988c5c14cb69fa0d9b4ccf21b2e364baa9f9c20c4baa988d9bf4baa9a8d9c14c9b21b32364c529f8d9c14baa988d9be4c969fa219b4baa9f9e60f4
  | 4, 0, 0 => 0xbaa9f941d640d71bbaa9f8d9c15baa9f8d9c16816eaa7e367042f5baa9f989c15996eaa7e36704705baa9f99623489726a7e886d99b5baa9f981ee2e56eaa7e367057e5baa9f8d9c127d6eaa7e347059b5baab08d9c15656eaaaa36705595baa9fa31ea2656eaa7e43759035
  | 4, 0, 1 => 0xbaa9f969ee2e56eab72317059b5c329f8d9c15656eaa7e36705665c86eaa7e366fd6eaa7e36705755baac48d9c1565725c2acd8d8b95be29f8d9c140d6eaa7e36705825c8e9f8d9c166d6eaa7e43705665bea9f8d9dc40d721baadaa7dc15baacd8d9b05e56eaaa236705595
  | 4, 0, 2 => 0xbaa9fa31ce40d733b6aac705035baadaa7dc15c16eab6e36705815baa9f8d9c10396eaa7e53705665baa9f8d9c13396f6a7e367059b5baa9f9963688d702a7e367059b5baa9fa320a7056eaa7e537053c5c86eaa7e3070572dc2adc704b95cc2eaa7e852e5721baa9f995c15
  | 4, 0, 3 => 0xbaa9f8d9bb66d6eaa7e3682d9b5baa9f9420f40d6eaa7e59705665baa9f8d9c466d6eaac2988d9c15baa9fa31ab599706a7e59704b95baadea7e367056eaa7e36705915baa9f905dd40d6eaa7e36705a45baa9f8d9d45c16fab2e9f8d9035baa9fa31fc66d70abaa9f90de35
  | 4, 0, 4 => 0xc86eaa7e31705706a7e367d0b95c969fa21032e5721baa9fa12365baae1a7e367056eaa7e8c748e35baa9f8da107056febaa9f981ee5cced68d9c166d6eaa7e7983dc15baa9f981ee66d6eaa7e36705695baa9f8c5c16516eaa7e36705475baa9f8d9c16956eaa7e366f1595
  | 4, 0, 5 => 0xc9eeaa7e8c40d726bfacc8d9035cbaeab6dc166d6eab3236705755baadb8c5c166d6eaa7e367054e5cbaeaa7e8366d6eaa7e6588cb95baa9fa21c15656eaa7e617059b5baa9f8d9c16156eaa7e36704805baa9f8d9f45996eab2e9f8d9595baa9f925c166d6eab12988d9c15
  | 4, 0, 6 => 0xbaa9f98dc15c16eaa7e31705705baa9f8d9c1525718baa9f8d9c15baa9fa2dc166d6eaa7e36759665c86eaa7e347056eaa7e397059b5baa9f8d9c15e16eaa7e8c829035cce958d9c166d6eaa7e367050c5baa9f941d63996eaae29f8d9c15baacc8d9c15996eaa7e36821c15
  | 4, 0, 7 => 0xc7eeaa7e367056eaa7e7983d035baadab0a9f7056eaa7e798b9c15cba9f9da2b7056eaa7e36859c15baa9fa31ac66d6eaa7e337059b5baa9f941c1525733baa988d9c15baa9f8d9c1551720baa9f8d9c15baabb8d9c166d6eaa7e657ecb95baa9f8d9c110d733baada7059b5
  | 4, 0, 8 => 0xbaab48d9c15656eaa7e778d9c15baa9f8d9c156d6eab0e36705595baa9f8d9c15856eaa7e8978d035c5eeaa7e367056eab36366c1595ccefeb2e3640d6eaa7e36705a75baa9f90de340d6eaa7e8c6ad495baadb8d9c15996eaa7e36705435baa9fa0e365996eab6acba7d9b5
  | 4, 0, 9 => 0xc76eaa7e367056eaa7e938d9c15c9a9f8d9b65656eab3236705785bda9f8d9c15c16eaa7e8c79cb95baa9f8d9bc64d721baa9f8d9bb5baa9f8d9d64c16eaa7e6a8d9c15baa9f9c9c14d16eab72257059b5baa9f9962366d6eaa7236705595baa9f995e366d6eaa7e36865c15
  | 4, 0, 10 => 0xbaac58d9c166d6eaa7e8c798b95baa9f9e5c1525733a5636705945cb69fa0d032e56f4a7e36775035baa9f8da0f48972bbaa9f8d9c15baa9f8d9c14f56eaa7e316f19b5c96feb363640d6eaa7e3685d595baa9f949c166d6eaa7e537d4b95baa9f995fb66d6eaa7e36835705
  | 4, 0, 11 => 0xc669f8d9c1589733c2ada704b95c86eaa7e8b7056eaa7e367059b5baa9fa25c166d6eaa7e367b1665ccf21a56367056eaa7e36704e95baa9f7059b089726b32367dcb95baa9f90dc166d6eaa7e79705365cba9f8adc15656eaa7e367058f5cb6feb71c140d72ec2adb704b95
  | 4, 0, 12 => 0xc2aeaa7e8c7496eaa7e367b9595baad9a7e367056eaa7e31705925baa9f8da0a7056eaa7e3680dc15baa9f7059b1ad6eaa7e367040c5baadb895c166d6eaa7e367040f5baa9f8d9c12ed6eaa7e838959b5baa9f925c15c16eaa7e8c9e6235baa9f8d9c16556eaa7e878d99b5
  | 4, 0, 13 => 0xbaa9f8da027056eaa7e36705655baa9fa31ab66d716baa9f8d9c15baa9f8d99b1896eaa7e3683d495baa9f8d9b166d6eaa7e36705175baabe8d9c1565733a5636705705baa9f8d9c15cd6eaa7e366f1665baa9f8d9ee53d721baa9f8cdc15baa9f94dc166d6eaa7e4378ce65
  | 4, 0, 14 => 0xbaa9fa21c15996eaa7e36811c15baa9fa320a6ad6eaa7e3f7059b5baa9fa31d040d6eaa7e366f59b5cba9f961c12e56eaa7e377059b5baacba7e365996eaa7e36705905baad2a7e36705706b2e9f8d8b95c429f8d9c15656eaa7e36861225c0a9f969c12e56eaa7e597059b5
  | 4, 0, 15 => 0xbaa9f8da184796fab6a9f705035baacc8d9c166d6eaa7e8e8d9c15c56eaa7e367056eaa7e8c939035cdaeaa62367056febc69f8d9c15baa9f8d9f466d6eaa7e367057c5baa9fa32368296eaa7e8c6e99b5baa9fa31fa2e5718a7e36705865c86eab7225705726b328840cb95
  | 4, 1, 0 => 0xcce958d9bc66d6eaa7e4378d305cbb18a7e367056eab32366c19b5baa9f90dc15096eaa7e798da0f5baa9f8d9c13096eaa7e36705945baa9f941d666d6eaa7e36704bc5baa9f8d9c15d96eaa7e3688d225baadc895c15c16eaa7e367599b5baa9f9a2367056eaae636705595
  | 4, 1, 1 => 0xccecbade362e5721baa9fa1e365baa9fa320a2e56eaa7e8c749035baa367059b0cd6eaa7e36705185c86eaa7e367056eab6a9f705595c86eaa7e897056eab36366c1665baae3a7e367056eaa7e36705135baabd8d9c166d6e5a7e367059b5baa9f94dfb4a5721baa9f90dc15
  | 4, 1, 2 => 0xbaa9f8d9e35256eaa7e3683d9b5baa9f90dc15c16eaa7e367055f5c86eaa7e537056eaa7e6d7059b5baa9f8d9c10796eaa7e65705595baa9f9e60f4d96eaa7e698d9c15baa9f981ee2716eab6e367059b5ccecba563666d6eaa7e3684dc15ccec2a56367056eaa7e838d99b5
  | 4, 1, 3 => 0xbaa9fa31ae66d721baa9f8d9bd5cbafeb6dc140d6eaa7e36705835baa9f981c15256eaa7e7983cb95cce958d9c1649721baa9fa31ab5baa9f9420f66d6eaa7e36705525cbadb931c140d726a7e366d9665baa9f8d9c15c1400baa9f996234baa9f8da235256eaa7e267059b5
  | 4, 1, 4 => 0xc9a9f8d9db40d71abaa9f8d9c15baa9f8c5c15656eaa7e367054a5a56316f1032e570ca7e367059b5baa9f8da1a47d733bfada705035baa9fa31ab5c16eaa7e668d9c15baa9f8d9c16896eaa7e367299b5cba9f8adc15996eaa7e4a751035baa9f8d9fb5256eaa7e53705705
  | 4, 1, 5 => 0xbaa9f941d65096eaa7e36704cd5baa9fa31d340d6eaa7e36881c15baa9f8da1b7056eaa7e36851c15baa9f8d9ed66d6eaa7e367019b5c86eaa7e367596eaa7e8c7f8b95cbad6a7dc166d6eaa7e367b9665baa9f8d9ec66d6eaa7e8c8299b5baa9d8d9c166d721baacc8d9c15
  | 4, 1, 6 => 0xbaa9f8d9bc66d6eaa7e367057d5baa9fa31ea2e56eab3236705705baa9f94dfb2e572dc869f8d9c15baae6a7e3666d6eaa7e36705535baa9f8d9c159d6eaa7e367b9295baa9fa31d239972eb6e8340cb95baa9f8d9dc66d6eaa7e36704c95baa9fa163666d6eab3e9f8d9c15
  | 4, 1, 7 => 0xccec78d9c166d721baadb8d9c15baa9f8da236b96eaa7e4378d9b5c86eaa7e838d96ea8d9c1564645baa9f8d9c168d6eaa7e368399b5baa9f8d9c16616eaa7e36759705baa9f8d9c16696eaa7e7983d9b5c969f8d9b666d6eaa7e36705445baa9f8d9c14c56eaa7e8c6b59b5
  | 4, 1, 8 => 0xbaa9f8da236e56eaa7e367057f5baa988d9c16c172da7e2b7059b5baa9f8d9c1419726a7e7f8d99b5cb2eaa7e366e5721baa9f8da0f5baa9fa21c166d6eab6e838d99b5baa9f8d9c14156eaa7e36705845baa9f8d9c15356eab2e9f8d99b5baa9f8d99b1396eab0a9f8d9c15
  | 4, 1, 9 => 0xbaacc8da207056eaa7e3682d595baa9f7059b1616eaa7e367057a5baa9fa21b066d726a7e367ccb95baa9f8d9c165d726b323677d035baadb8d9c15c16eaa7e36705925baa9fa0e365c16eaa6e367059b5baa9f905c166d6eaa7e84941035bea9f925c140d6eaa7e8a7059b5
  | 4, 1, 10 => 0xbaadaa7dc15996f6a7e4a705035baa9f8d9c15416eaa7e8c789035baa9fa31ea66d700a7e36705665c86eea7e367056eaa7e537ed9b5baa9f8d9c152d706b6a9f704b95baa9f8d9c15156eaa7e36705375baa9f945c15996eaa7e828d9c15c869f8d9c16196eaa7e36849c15
  | 4, 1, 11 => 0xbaab38d9c166d6eaa7e8c829ea5baacd8d9b066d6eaa7e36831665baa9f8d9c10356eaa7e61705595c86eaa7636705729baa9fa30b95baa9f9f5c166d6eaa7e367054c5baacc8d9bc66d6ea8d9c1564505baa9f8c5c164d6eaa7e36705795bfaeaa7e8c7a96febaa9f94dfb5
  | 4, 1, 12 => 0xbaa9f8d9c16656eaa7e6083cb95baacca21c166d6eaa7e36705775baa9fa46367056eaa7e8c7f5035c86eaa7e858d96eaa7e367059c5baa9f8d9bc6516eaa7e6c8d9c15baa9f8d9c14a9733a5636705595cd6eaa62367056eaa7e367099b5baa9f8d99b081721a7e36875c15
  | 4, 1, 13 => 0xbaa9fa31e52e56eaa7e36771705c9ac7a7e3666d6eaba2367059b5ccedab2d032e56eaa7e3685d9b5baadb8d9c15f56eaa7e718d9c15baa9f94dee2e5726a7e366d99b5baa9f8da097056eaa7e70705335cbeeaa7e8440d721baa9f8d9bc5baa9f8d9c15ed6eaa9a36705595
  | 4, 1, 14 => 0xbaacd8d9b05f171cbaa9f8d9c15baa9f8d9c15716eaa6236895c15c629fa5636705733b6ab7704b95baa9f8da22705718a7e36705565baa9f8d9bc5c172ea7e2b7059b5baa9f8c5c1599721baa9fa21c15baa9f8d9c15816eaa7e36705965baa9f9da36705721baacba7e365
  | 4, 1, 15 => 0xbaa9f8d9c13a1400baa9fa320a4baa9f9ee3666d733b2eac8d9035baacba7e365c16eab6e367057f5c86eaa6e3670572eb6e5c704b95baa9f991c166d6eaa7e6588dc15baadc895c15656eaa7e8c735035baa36705591dd721baa9fa29c15ccedaa55c166d6eaa7e43775035
  | 4, 2, 0 => 0xbaa9f995c14d96eaa6636705595c9aeab323666d6eaa7e85980b95baa9f9820f66d723a7e8c40cb95c8aeaa7e367056eaa7e65705495baacd8d9b05d96eaa7e3666c755baa9f9b9c14c96eaa7e8c8bd9b5baa9f8d9ee66d6eaa7e36705515baa9fa21c15c16eab729c7059b5
  | 4, 2, 1 => 0xbaa9fa31e466d721baacd8d9b05baa9f8d9c16856eaa7e367055a5baa9f9be367056eaa7e5a7b0b95c429f8d9c166d726b32366d99b5baa9f7059b1f96eaaa6367059b5baacc8d9c15ed6eaa7e327059b5baa9f905c15c16f4a7e367059b5cc6eaa7e2e7056eaaba9f8d9c15
  | 4, 2, 2 => 0xc029f8d9f52e56eaa7e8c73d035baa9f8d9c15c56eaa7e36705595baae7a7dc166d726c629f8d9c15c6a9f8d9c15b16eaa7e517d4b95c86bfa7e36705733a5636705935c0a9f8d9c15996eab2a9f8d9c15baa9fa31d266d400baa9f9e60f4baa9f90dc15656eaa7e36705725
  | 4, 2, 3 => 0xbaa9f8d9d566d6eaa7e3666c315baa9f8d9be66d6eaa7e6588d035baa9f7059b1156eaa7e3681dc15baa9f8d9c148d6eaa9e367059b5baa9f8d5c166d6eaa7e8c829d25cce958c5c166d734baa988d9c15baa9f995e340d6eaac6367059b5c66eaa7e367056eaa7e367054f5
  | 4, 2, 4 => 0xca2eaa7e8940d6eaa7e8c6ad595baa9f8d9c12796eaa7e367056b5baa9f8d9c15bd6eaa7e8a7ecb95baa9f94dc153d733baacb8d99b5baabc8d9c1565726c869f8d9b65baa9f981ee4f16eaa7e53705595c869f9ce367056eaa7e6e705365baa9fa22207056eab36366c1705
  | 4, 2, 5 => 0xbaa9f8da067056eab6e768d9c15baacbb0a9f8d96eaa7e517059b5baa9fa31e82e572ec869f8adc15baa9f8d9c15556eaa7e839da365baa9f8da057056eab7225705805baa9fa31eb2e5724baa9fa319b5baad4a7e367056eaa7e8c6ad4f5baa9f90dc15556eaa7e367045d5
  | 4, 2, 6 => 0xbaa9f8d9d466d6eaa7e366fd9b5c96eab363666d733a5636705665baa9fa325e2e56eaa7e36704425cba9f9fdc166d6eab6a9f7059b5cbadb8adc166d6eaa7e36871205c029f8d9c166d6eaa7e366f1925baa9fa31a966d72ea7e838ad9b5c9a9f8d9b65c16eaaea36705595
  | 4, 2, 7 => 0xbaacda663666d6eaa7e36759595baa9fa31ab555726c2acc8d8b95cb6eab71c166d6eaa7e36705815baacc8d9c156572ea7e2b705705baa9f8c1c166d721baa9f8d9ee5baacd8d9bc66d6eaa7e657059b5baa9f909c166d6eaa7e36705485baa9fa623670570abaa9f941d65
  | 4, 2, 8 => 0xbaa9f8d9c164d72ea7e48705035c9a9f8da206d96eaa7e8c7a9d25baa9fa31cc66d725c869f8d9c15baa9f8d9ee5c1704a7e36704b95caaeaa7e8a2e56eaabe36705595baa9f8d9c16016eaa7e367059e5baadc895c15f96eaa7e36705745c2aefa7e36705721baa9f8c9c15
  | 4, 2, 9 => 0xbaa9f929d640d6eaa7e36705465baa9f8c5c166d6eaa7e367056a5c7aeaa7e367056eaa7e36705685baadb8d9c15656eaa7e848d99b5baadc895c15996eaa7e838d9595baa9f9e5fc7056eaa7e367059f5bd29f8d9c15c16ea8d9c166c475baadc895c16096eaaea988d9c15
  | 4, 2, 10 => 0xbaa9f8d9c1579726baa9fa219b5baa9f8d9c15756eaa7e3683d595baab28d9c15656eaa7e8c7a89c5baa9e8d9c166d6eaa7e6d705595ccf0ab2e362e56eaa7e537ec9c5baa9f8d9d6555721baa9f8d9be5
  | 5, 0, 0 => 0xbaa9f90dc140c996baa9f95e367059b6baa9f9724c8d9c16c9ac7a7e3640cb96caaeaa7e367059b6002eaac236705595baa9f8d9c166c386baae88d9c140cb96baa9f96a36705666baa9f8d9c12e40b6c2aeaa7e366f8b96baa9f8d9c140c9c6baa9f8d9c166c826baa9f8d9c166c196c9a9f8d9c16d99b6c2aeaa7e50704926
  | 5, 0, 1 => 0xc86eaa7e3678dc16baa9f981ee370b96baa9f8d9c140c996baa9fa31d26ad036baa9f8d9c15c0af6c2a9f8d9c161cf96002eaa7e607b8b95baa9f99e367059b6baa9f8d9c1564676baacda7e36705666baab6a7e36705036baa9f8d9c1598136c869f8d9c1619036baa9f8d9c15e4f36c86eaa7e36705ab6002eaa7e367057e5
  | 5, 0, 2 => 0xbfaeaa7e5c8d9c16c2aeaa7e3677dc16baa9f932367059b6cba9f8adc140cb96baa9f8d9c16c99b6baa9f8d9c14b89c6baa9f8d9c166c016c86eaa7e3688dc16baa9f8d9c1398b56baa9f8d9c140ccc6bfa9f8d9de705036baa9f8d9c12e43f6baa9f972367059b6baa9f8d9c13b8b96baa9f8d9c1564926cb321baa9f8d9c16
  | 5, 0, 3 => 0xbaa9f8d9c140c086baa9f8d9c1398096baa9f8d9e9704b96baa9f94236705426baa9f8d9c15f0b96baae0a7e36704b96baa9f8d9c143cb96baa9f9e5c166d366baa9fa3236749036baa9f92a36705706baaafa7e367059b6baa9f8d9c16b99b6002eaa7e50759035baa9f8d9c140cc86baa9f94dc140c9c6baa9f8d9c15e5036
  | 5, 0, 4 => 0xbfaeaa7e367059b6c86eaa7e958d9c16bf6eaa7e36705036002eaa7e36705665baacd8d9b066d036baa9f8d9c13b4b96002eab1236705595c2aeaaba9f8d9c16c86eaa7e508d9c16baa9f8d9c166c8b6c9aeaa7e8c8d99b6baa9f8d9c155d036ccedaa55c140cb96002eaa7e36705825baa9f929c140c906baa9f941c140c996
  | 5, 0, 5 => 0xbaa9f8d9c16e59b6baa9f8d9c166c0f6c2aeab6a9f704b96baa9f9ee3640cb96c86eaa7e367edc16bfaeaa7e36704f66baa9f8d9c166cf66baa9f8d9c166c1f6baa9f8d9c158d036baa9f8d9c1598dc6baacc8d9c166cb96baa9f8d9c16ad706002ea8d9c168c245bf2eaa7e36705036bfaeab36366c1036baa9fa31ab40c9c6
  | 5, 0, 6 => 0xbaa9f8d9c14f8b96baa9f8d9c1458b96baa9fa322f40cb96baa9f8d9c166c786baa9f8da0a7059b6c2aeaac2367049c6baa9f8d9ee40cb96baa9fa31ab40c996baa9f8d9d666cb96c86eaa7e36705366baadca71c140cb96baa9f8d9c15c0846baadba7e367059b6baa9f8d9e3705706baa9f8d9c166ccb6baa9f8d9c1619596
  | 5, 0, 7 => 0xbaa9f8d9c140cc06baa9f8d9c140ca66baa9f8d9c15c1346baa9f8d9c140cc46c1aeaa7e36704b96baacd8d9b0398b96baa9f8d9c140c8e6cbafaa7e36705036baa9f8d9032e4756baa9f8d9c15d8b96baa9f8d9ee7059b6baa9f8d9c14a4dc6c2a9f96e36704b96c2afea7e36704af6baa9f8d9c1499036baa9f8da23488b96
  | 5, 0, 8 => 0xbaa9f929c140c926bfaf2a7e36705036baa9f94236705706baa9f8d9c1650b96baab48d9c1398b96baa9f8d9c166cfd6baa9f8d9c168cc66ce2eaa7e367059b6c2aeaa7e36705596c9aeab323640cb96baa9f8d9fe704b96baa9f8da2b7059b6baaaea7e978d9c16baa9f8d9c166d1c6baa9f8d9c12f0b96baab2a7e367059b6
  | 5, 0, 9 => 0xbaa9f8da0f66d366bb6eaa7e367059b6baaaaa7e367059b6c9afea7e366d9036baa9fa0e5c8d8b96baa9f8d9d2704e66baa9f8d9c166cf96c9a9f8d9b666d036baaada7e36704b96cceaca5636705036baa9fa5636705706baa9f8c9c140cb96baa9f8d9c166c2c6baa9f8d9d3705036c86eaa7e36704036bd29f8d9c140cb96
  | 5, 0, 10 => 0xc86eaa7e36704b96bfaeaa7e367040b6c86eaa7e36704526baa9f8d9fb488b96baa9f8d9c166c0b6baa9f8d9fb705706baa9f8d9d87059b6c9acc8d9b640cb96baadb97236704b96baa9f8d9c16d9666baab0a7e367059b6baa9f705032e47e6baa9f8d9c1508b96baaaba7e367059b6baaa98d9c140cb96bbeeaa7e36705036
  | 5, 0, 11 => 0xbaa9f8d9d640c9c6c86eaaea9f8d9c16baadfa7e367059b6baa9fa0e3666cb96c2aeaab29f8d9c16baa9f9da36705036baa9f8d9c16b59b6baa9fa31d240cb96baa9f9ba36705596baa9f8d9ea704b96baa9f90dc140c926baa9f8d9c140caa6cba9f9322b705036baa9f8d9c13d4b96baacc8d9c140c9c6baa9fa31e440cb96
  | 5, 0, 12 => 0xbaa9fa21f7704b96c2aeaa7e36704046c86eab729f8d9c16baa9f8d9c140cbf6baa9f8d9c139cb96baa9f8d9c13989c6cba9f8adc166d036baa9f8d9c166c3b6baa9f8d9c14b0b96cbaeaa7e36705596baaa8a7e367059b6baa9f8da117059b6baa9f8d9c140c966baae7a7dc140cb96baadb8d9c166cb96c9a9f8d9b6398b96
  | 5, 0, 13 => 0xbaa9f8d9c16d19b6baa9f8d9c1500b96baa9f8d9c166c6c6baa9f705032e4456baa9f8d9dd40c8c6baa9f8d9d640c996baa9f8d9c166d896baa9f941c140c926baaa78d9c140cb96baa9f8d5c140cb96baa9f8da0f66cb96c9b21baa9f8d9c16cce958c5c140cb96baac4a7e367059b6baab18d9c140cb96cbafea7e2b705036
  | 5, 0, 14 => 0xc86eaa7e798d9c16baa9f8d9c1598246baa9f8d9d540cb96baa9f8d9c1564d66baa9f8d9032e4316baa9f8d9c15c0b96baa9f8d9c166c6a6baa9f941cc705036baa9f9422c705036baa9f8d9c1398996cbf21baa9f8d9c16baa9f8d9be40cb96c3aeaa7e36705036baa9f8d9c1598356baa9f8d9c166c4d6baaaf8d9c140c9c6
  | 5, 0, 15 => 0xc2aeaa7e36704a96baa9f8d9e366d226baa9f8d9c1598866baa9f8d9db705036baa9f8d9c140cca6baabaa7e36705706baa9f8d9c16c1596baa9fa31ea6acb9600333a56367059b5c2aeaa7e31704b96cceeab2e3640cb96baa9f8d9c15989c6002eaae29f8d9c15cba9f8adc1398b96bc2eaa7e367059b60029f8d9c1148135
  | 5, 1, 0 => 0x2eaa7e36705495baa9f94e367ecb96baa9f8d9c166d766c2aeaa7e988d9c1600318baa9f8d9c15baa9f8d9c166c856baa9fa0e3640c9c6bfaeaa7e367b9036baadca7e36705706baa9f8da2366d226baa9f8d9df705036baa9f8d9ee66d036baa9f9ca36705706cab21baa9f8d9c16baa9f8d9c140cb46baa9f8da207ddc16
  | 5, 1, 1 => 0xbaa9f8da157059b6baaaea7e36705036c92eaa7e8c40cb96baa9f8d9c140ca26baa9f8d9bc3fcb96baa9f8d9c158ce66c9aeaa7e36705706baa9f981c14d8b96baa9f8d9c162cb96c1afebaa9f8d9c16baa9fa32367a8b96baadb8d9c140c9c6c1aeaa7e367059b6bb2eaa7e367059b6baa9f8d9c15647a6002eaa7e36598495
  | 5, 1, 2 => 0xc029f8d9c140cb96baa9fa31a940cb96cba9fa0e2b40cb96baa9f8d9c166d426baaba8d9c13989c6baa9f8d9c166cd36baa9f8d9c1498e66baa9fa32367054f6baa9f8d9ee398b96c2eeaa7e36704b96bfaeaa7e32705036cceeaa7e367059b6cceeaa56367059b6baa9f945c140cb96baa9fa3236705596baa9f8d9c166c276
  | 5, 1, 3 => 0xbaa9f8d9bc40cb56baab08d9c140c9c6c6aeaa7e36704b96c86febaa9f8d9c16baaaa8d9c140c9c6beaeaa7e367059b6002eaa7e36704035baa9f8d9c166c3a6c86eaa7e367059b6cba9f9fdc140cb96baa9f8d9c1398a66baa9f8d9fb66d226baadaa7dc140cb96cbadb8adc140cb96bfaeaa7e36705426baa9f8d9c166cda6
  | 5, 1, 4 => 0xbaa9f8d9c166c836baa9f8d9c166c9b6baa9f8d9c14e1036baa9f8d9d6508b96baa9f8d9c166c686baa9f8d9c166c956c96fea7e36705036baa9f8d9c15648c6bfaeaa7e367a9c16baa9fa22367059b6baa9f8d9d440cb96bfa9f8d9c140caf6c96eab363640cb96baa9f8d9c140ca06baa9f8d9e2705036baa9f8d9ea7059b6
  | 5, 1, 5 => 0xbaa9f8d9c153d036baacba7e958d99b6baa9fa3636705036ca6eaa7e36704b96baacd8d9bc40cb96baa9f8d9c166c216baac2a7e958d9c16baa9f995c140cb96002eaa7e4378d035baa9f909c140cb96baacbade9f8d8b96002eaa7e36704525baa9f8d9c166d356baa9f8d9c1565036baa9f8d9e17059b6c86eaa7e36705b96
  | 5, 1, 6 => 0xbaa9f8d9c14c09c6c2a9f8d9c13e4b96002eab72257059b5baacda663640cb96c86eaa7e368adc16baa9f8d9c15b8b96baa9f982367059b6baa9f8d9c166c8a6baa9fa32607ecb96baa9f8d9c12f00b6baa9f8da0a7a9c16baaa88d9c140c9c6cb6eab71c140cb96baa9f8d9c166d076baa9f8da20704b96c66eaa7e36705036
  | 5, 1, 7 => 0xbaa9f91a36705036baaaca7e36705036baa9f94dc1370b96baadb8da2b7059b6baa9f8d9c140c5e6baa9fa32367055560029f8d9c166c135baa9f8d9fd705036baa9f8d9c13e8b96c86eaa7e36704f96baa9f8d9c1564496baa9f8d9c13fcb56bfaeaa7e36705706cbeeaa7e2c705036baa9fa0e368ad9b6baa9f8d9c166d706
  | 5, 1, 8 => 0xbaa9f8d9c166c656baa9f941c1398926baa9f8d9f77049c6baa9f8d9c166c816baa9f8d9c1564566baa9f8d9c142cb96baa9f8d9c12e4066baad3a7e367059b6baa9f8d9c166c4b6c86eaac29f8d9c16c2aeaa7e367045b6c9a9f8d9f76d8b96baa9f941d640c926baaa2a7e367059b6baa9f8d9bc66cb96baa9f9fe367059b6
  | 5, 1, 9 => 0xbaa9f8d9c166c076baa9f96a367059b6baa9f981c166d366baa9f8d9f3704b96c2aeaa7e36705876baa9f8d9c12706e6baa9f8d9c1598926baacc8d9df705036baa9fa31cc40cb96baaba8d9c1398a66baa9f8d9c168cb96baa9f8d9c140c046baa9f8d9c1438b96cceeab72367059b60029f8d9c104c0f5baa9f8d9c1598676
  | 5, 1, 10 => 0xcd6eaa5e36704b96baa9f8d9c13cca96baacda7e367059b6baa9f8d9c166c366baa36705032e4476baa9f8d9c1555036baa9f8d9c166c136baacba7e3666cb96baa9f8d9c138cb96bfa9f8d9c166d866baa9f8d9c13c09c6baab98d9c1398b96baa9f8da2b705706baadb8d9c13d4b96baac2a7e36704b96002ea7059b0d4245
  | 5, 1, 11 => 0xbaa9f8d9c140ca36baadaa7dc166d036baab0a7e36705706baa9f8c5c140cb96baa9f8d9c104c0f6baa9f8d9c16999b6baa9fa123640cb96baa9f8d9df704e66baa9f8d9c15c0f96c86eab129f8d9c16baa9fa21c166cb96baa9f8d9c168d106baaba8d9c1565036baa9f8d9dc40c9c6baa9f8d9c16a99b6baa9f8d9c166c2a6
  | 5, 1, 12 => 0xbaa9f8d9bc40c9c6baa9f8d9c13c8b96002eaa7e79705365baa9e8d9c140cb96baa9f8d9c1418b96baa9f8d9c16bd9b6baa9f8d9fb3589c6c2af0a7e36704b96baa9f8d9c140ca96002eaa7e36704555baa9f8d9c1598696baa9f8d9c12e4726bfaeab6a9f705036baa9f8d9c166c516baa9f8d9c1428b96baa9f8d9c1504b96
  | 5, 1, 13 => 0xbaa9f8d9c166c636baa9f995c166d036c2aeaa7e968d9c16002eaa7e367059b5c9aeaa7e8840cb96baacda7e366c19b6baac2ade9f8d9c16c2aeaa7e367053c6baa9f8d9c1648b96c2aeaa7e36704c66baa9f945c1398b96baa9f8da25705596baa9fa6236705036baa9f9d236705036baa9f94dc138cb96002eaa7e437059b5
  | 5, 1, 14 => 0xbaa9f8d9c1410b96baa9fa72367059b6baa9fa31ab38cb96002ea8d9c1564245c2aeaa7e36705666baa9f92236705036baa9f8da207059b6baaa0a7e367059b6baa9f8d9c166cb56baa9f8d9c166c376baab4a7e367059b6baa9f8d9c166cdc6baadaa7dc1398b96cceeaa7e36705946c029f8d9c1398b96baac3a7e367059b6
  | 5, 1, 15 => 0xbc6eaa7e36704b96c2a9f8d9c166cf96002eaa7e36829c15baa9f981ee704b96ccf0aa5636704b96c9a9fa21b640cb96baa9f8d9c166c1b6c869f8d9c1618b96baa9f8d9c140c3d6baacba7e3640c9c6bfa9f8d9c1398af6baa9f8d9c140cab6002eaa7e367040f5baa9f8d9c166c096baab08d9c13989c6baa9fa4a367059b6
  | 5, 2, 0 => 0xbaa9f8da2f7059b6c2aeaa7e36704ac6baa9f8d9c13fc9c6baa9f8d9c14409c6002eaa7e537059b5baa9f8da2d7059b6ccf21baa9f8d9c16c2aeaa7e36705296002eaa7dc1564355baa9f8d9c140cc76c2afea7e36704f96002eaa7e36148495baa9f8d9c1564e66baa9fa21c140c9c6baa9f9fa367059b6baa9f8d9c166cd56
  | 5, 2, 1 => 0xbea9f8d9c140caf6cbaeaa7e8c7059b6baa9f905c140c9c6baae2a7e367059b6baab7a7e367049c6baa9f8d9c14c0926baad0a7e367059b6c8e9f8d9c140cb96bfaeaa7e36704066baa9f8d9c1601036baa9f8d9c14acb96baa9f8d9e340c996baa9f941d6705036baa9f8d9c15e4b96c66eaa7e36704e66baa9f8d9c140c606
  | 5, 2, 2 => 0x29f8d99b124135baadc8c5c140cb96baa9f8d9c1590b96baacd8d9b066cb96baa9f8d9c1599596c2aeaa7e33704b96cba9f8da2b7059b6cbaeaa7e36705666baa9f97e367059b6baa9f8d9c16d99b6baacda7e367057c6baa9f8d9c77059b6baa9f8d9c16759b6cbb06a7e36704b96baa9f8d9c168d9b6002eaa7e8c6ad9b5
  | 5, 2, 3 => 0xbaa9f8d9c13a8b96c0a9f8d9c140cb96baa9f8d9c166c4f6baa9f8d9c166c286baac7a7e367059b6baa9f956367059b6bfaeaa7e36704e36baa9f8d9c14f0d66cd2eaa5a36705036c66eaa7e367056660029f8d9c12f0135baa9f8d9c166ce36baaaca7e36704e66baac2a7e367059b6baa9f8d9c13985e6baa9f8d9c164d036
  | 5, 2, 4 => 0xbaa9f8d9c166cfb6baa9f8d9c1598d66baa9f8c5c166d036baa9f8d9c140c5b6bfaeaa7e848d9036baa9f8d9d27059b6c86eaa7e608d9c16baa9f8d9c13dcb96baa9f8d9c102c096baa9f8d9c140cd16baa9f8d9fb6b4b96baa9f8d9c1620b96cceeaa7e36705706baa9f8d9e47059b6bda9f8d9c140cb96bfa9f92e36705036
  | 5, 2, 5 => 0xbaacda7e3670576600321a7e36704135baa9f981c14f0dc6baa9f8d9c16c1666baa9f8d9cf705036baa9f8da297059b6002eaa7e367057c5baa9f972367049c6baa9f8d9c15b5036baa9f8d9b66c19b6beaeaa7e36705706baa9f8d9f5705666baa9f8d9c140ca76baa9f8da18705596ca2eaa7e366dd036bfaeaa7e31705036
  | 5, 2, 6 => 0xbaa9f8d9c440cb96baa9f8d9c1598d46c9a9f8d9b666cb96c22eaa7e36704b96cdaeaa7e367059b6baa9f8da0a749c16baa9f8d9c1564af6baa9f8d9c15c09b6baa9f8d9c166d1a6baa9f8d9c166c356baa9f8d9c161d036baa9f8d9c166d926baadc895c140cac6baa9f8d9c12f0136baacc8d9c13c8b96baa9f8d9c166c1d6
  | 5, 2, 7 => 0xc1eeaa7e36704b96baa9f8d9c1398a96baacd8d9b040c9c6baab08d9c1565036baac1a7e36704b96baa9f8d9d640c8c6baa9f8d9c166c9c6baa9fa3e367059b6002eab32367059b5c2aeab7225704b96baa9f8d9c166c416baa9f8d9c1565226baa9f8c5c1398b96baa9f8d9c166c186baa9f8d9c15987a6baa9f8d9c166c246
  | 5, 2, 8 => 0xbaa9fa3236705666baa9f981ee40cb96baa9f8d9c140ca86baa9f98236705706c869f8d9c166d866baa9f8d9c166c866baa9f8d9c15c08a6baa9f8d9c13d89c6c86eaa7e36704076baa9f8f2367059b6cba9f9722b704b96baadda7e36705036baa9f8d9c15f9036baa9f8d9c1565326baa9f8d9f777dc16baa9f8d9c1384b96
  | 5, 2, 9 => 0xbaa9f8d9c16ad596baabea7e367059b6002eaa7e36704bc50029f8d9c15c0135baa9f8d9c1404b96002eaa7e36705765baa9f8d9c166c996002eaa7e3666c495baa9f916367059b6002eaa7e3688d225c86eab369f8d9c16baa9f9da36704b96c86eaa7e36704136bea9fa5636705036cced68d9c140cb96002eaa7e367599b5
  | 5, 2, 10 => 0xbaa9f9c236705666baa9f8d9eb704b96baac48d9c1565036c92eaa7e367059b6baa9f8d9e3705596baa9f8d9c12e4796baa9f8d9c15988c6baa9f8d9c1650b56baa9fa5a36705036baa9f8d9c1609036baa9f8d9c15991f6baa9f925c140cb96baa9f8d9c14f1036002eaa7e36705945baa9f8d9c140cc66cba9f8adc166cb96
  | 5, 2, 11 => 0xbaa9f8d9c140c8d6cce958d9c140cb96baa9f8d9c15651e6baa9f8d9c16a59b6baa9f8d9c140cc5600321baa9f8d9c15baacc8d9c16d99b6baa9f8d9dd7059b6c9a9f8d9b640c9c6cbaeab6dc140cb96baadb8c5c140cb96baa9f8d9c1599036baa9f8da23705596baa9f8d9e8704b96cbaeaa7e8340cb96c6afabaa9f8d9c16
  | 5, 2, 12 => 0x2eaa7e838d99b5baab08d9c13c09c6baa9f8d9c14fcb96baa9f8d9c1565566baa9f8d9c166d886baa9f8e5c140cb96baa9f8d9f8704b96baa9f8d9c14a5036baa9f8fa367059b6002eaa7e8c749035baa9fa0236705036baacda7e36705706baa9f94236705596c86eaa7e36704dc6baa9f8d9c12700b6baa9f8d9c15c0136
  | 5, 2, 13 => 0xcb6eaa7e367059b6cceeaa7e366f19b6c62eaa7e36705596be6eaa7e36705036baa9f8d9f27059b6baa9f8d9ee66cb96baa36704e62e4646002eab6e367059b5c2aeaa7e43704b96baa9f8d9c140c9a6baa9f8d9c1599336baa9f8d9c140cac6bfaeaa7e36705886baa9fa5636705596bfaaba7e36705036baa9f97a36704b96
  | 5, 2, 14 => 0xcba9f8adc140c9c6c2aeaa7e3678c8c6c6aeaa7e36705706baab5a7e367059b6baa9f8d9c166c146c86eaa7e368b5c16baa9f8d9c1450b96c2aeaa7e36704b96baac0a7e36705036baa9f8d9c166c026baa9f8d9c166ca66baa9f8d9fb705596c870aa7e36704f96baa9f8d9c1598496cceeab69c140cb96baa9f8d9c166c906
  | 5, 2, 15 => 0xbaa9f8d9c140ca16baa9f8d9c166c306baa9fa31ac40cb96baa9f94dc14a5036baa9f8d9c1638b96baa9f8cdc140cb96baa9f8d9c140ca46baa9fa21df705036c0a9f8d9c1398b96baad1a7e36704b96baaaea7e36704b96baa9f8d9c140ccf6002eaa7e3683d9b5baa9f969c1368b96baadb8d9c140cab6baa9f8d9c1565366
  | 5, 3, 0 => 0xbaa9f8d9c13b0b96c9afaa7e36705036baa9f8d9c1434b96baa9f995c166d226baa9f8d9c15c0dc6baab9a7e367059b6baa9f8d9c166c236baa9f8d9c140c9d6baa9f9da4c8d9c16baa9f8da217059b6baaa3a7e367059b6baa9f8d9c13985b6c2aeaa7e4d8d9c16002eaa7e36705705baa9f8d9c166cd26baa9f9da5c8d9c16
  | 5, 3, 1 => 0xbaa9f8d9c1564b96bceeaa7e367059b6baa9f8d9c166c926baa9f8d9c1564526baadaa7e367059b6c2aeaa7e36704b66baacc8d9c140ca86baa9f9da367059b6baa9f8d9c161ce66baa9fa5e36704b96cc2eaa7e367059b6baa9f8d9c166c676baadab2e9f40cb96c4aeaa7e36705036c2aeaa7e53704b96c86eaa7e36705b66
  | 5, 3, 2 => 0xbaa9f8d9c166c766baa9f8da25705666baabaa7e36705596baa9f8d9ea749c16cceeaa7e36705926c66eaa7e36704b96c86eaa7e36704fb6baa9f8d9cc7059b6baa9f8da2c7059b6c1aeaa7e367049c6baa9fa32257059b6baa9f8d9c153cb96c2aeaa7e8c6acb96baa9f8d9c1424b96baa9f90de3705036baa9f8d9ee40c9c6
  | 5, 3, 3 => 0xbaa9f8d9c166c2e6baa9f9da368adc16baa9f8d9c12e4736c86eaa7e36704356baa9f8d9c16d9706baadca7e36705596baadaa7e957059b6baa9f996367059b6baa9f8d9c14e5036baadc895c140cb96bd29f8d9c140c9c6baa9f8d9c1448b96baadaade9f704b96baa9f941c166c926baa9fa3236705496baad7a7e36705036
  | 5, 3, 4 => 0xccefea5636705036baa9f8d9f1704b96baa9f8d9c14f0e66baaa5a7e367059b60031abaa9f8d9c15baa9f8d9c1398c66baa9f8d9c12e4716c86eaa7e36704246cce958d9c166d036baa9f8d9c140cc16002ea8d9c1598245c9aeaa7e36705596baa9f8d9c15089c6cdb21baa9f8d9c16baab8a7e36705036baa9f8d9c166c696
  | 5, 3, 5 => 0xc62eaa7e36705036baa9f8d9c14e9036baa9f8d9c140c5f6baa9f8d9c166c116baa9f8d9ea7049c6baacbab29f8d9036bfaeaa7e367e1c16c2aeaa7e36781c16baa9fa5a36704e66c86eaa7e367049c6baa9f8d9c166d866c2aeaa7e4c8d9c16c4eeaa7e36704b96cceeab36367059b6baa9f8d9d9705036baa9f8d9c14ed036
  | 5, 3, 6 => 0xc2afebaa9f8d9c1600321baa9f8d8495002eaa7e36881c15c2aeaa7e367059b6baa9f949c140cb96baa9f8d9c1599626baa9f8d9c1635036baa9f8d9f5358b96bbaeaa7e367059b6baa9f981c1370b96002eaa7dc1598355baa9f8d9c1598e66baa9f8d9c1525036baa9f8d9df7059b6baa9f9e636705596c86eaa7e36704866
  | 5, 3, 7 => 0xbaa9f9822d704b96baa9f8d9c1398ac6baa9f8d9c15c0356baa9f8d9c14a4e66baa9f8d9c166c446baa9f8d9c1360b96baa9f8d9c1554b960029f8d9c1418135baabaa5e36704b96c2aeab3236704b96baa9f8d9c166c176baa9f8d9c166cbd6c36eaa7e367059b6cce958d9c1398b96baa9f8c5bc40cb96ca2eaa7e367059b6
  | 5, 3, 8 => 0xbaa9f8d9c1464b96baa9f8da1d7059b6002eaa7e537ecb95baa9f8d9c13ccb96baa9f8d9c166c326baa9f8d9c166cb16baac58d9c140cb96baa9f8d9c1598e56baa9f8d9f5350b96baa9f8d9c15c0246c2aeaa7e36758b96baa9f8d9c15009c6baa9f941c14d9036baab7ab29f8d9c16c1a9f8d9c1394b96baaba8d9c1564b96
  | 5, 3, 9 => 0xbaa9fa6236704b96bfa9f8d9c166caf6baa9f90de340c8c6baa9f705032e4226baa9f969c1370b96baa9f8d9c15c0866baab08d9c166c9c6baa9f8d9c1608ac6baa9f9ba367059b6baa9f8d9c166c126baa9f90dc140cb96002eaa7e366f19b5baaa68d9c1398b96002eaa7e8c7a8b95baa9f8d9c15c09c6baadaa7dc166cb96
  | 5, 3, 10 => 0xbaa9f8d9c166d596cbaeaa7e367059b6002eaa7e365c0495baa9f8da317059b6baa9f8d9c140cb96002eaa7e36705a35bfaeaa7e978d9c16baa9f8d9c1418136c9a9f8d9df6d9036baa9f8d9c166c7c6baa9fa25c140cb96baa9f97636704b96baa9f8d9c166c056baa9fa325078d036baa9f8d9c1560b96baa9fa5e367059b6
  | 5, 3, 11 => 0xc2ab5a7e36704b96baa9fa0e2540cb96002eab2e9f8d99b5baa9f8d9c1420b96baa9f8da20705b66002eab0a9f8d9c15baa9f981c138cb96baa9f8d9d1705036cb70aa7e36704b96bfaeaa7e36705596baa9f95a36704b96baa9f995c166cb96baa9f8c5c13fcb96baa9f8d9e340c8c6baa9f8d9c13bcb96baa9f8d9c166c7b6
  | 5, 3, 12 => 0xbaab0a5a36705036bfaeab7225705036baa9f8d9c1598af6baa9f8d9c166c396002eaa7e887059b5baa9f8d9d666c926baadc895c166d036baaba8d9c1598e66baa9f705032e46b6baa9f93636705036baadb895c140cb96baa9f8d9c166c296baa9f981e4704b96baa9f8d9c140cb06c66febaa9f8d9c16baa9f8d9fb38cb96
  | 5, 3, 13 => 0xbaa9f8da2b705596baadaa7dc140c9c6002eaa7e36705065baa9f8d9c1388b96baa9f8c5c140cb56baa9f8d9dd705706baa9f8d9c16d59b6c2aeab6e36704b96baa9f8d9f57059b6cc6eaa7e367059b6baa9f8d9c1629036c2aeaa7e838d8b96baa9f94dc140cb96baa9f8d9c166cd66baa9f8d9c140c2b6baa9f8d9c14b8b96
  | 5, 3, 14 => 0xbaa9fa31ab40cb96baa9f8d9d440c9c6002eaa7e36705925baa9f8d9fc7059b6c6aeaa7e367049c6baa9f8d9032e4626baa9f8d9c1600b96baa9f8d9ce705036baa9f8d9c140c986baa9f8d9b140cb96baa9f982367b8b96baa9f8d9f67059b6baa9f8d9c140cb66baaa1a7e367059b6baaaca7e367059b6baa9f8d9c16c19b6
  | 5, 3, 15 => 0xbaa9f8d9c15c0906bfaeaa7e60704dc6baa9f94dc166cd66cc321baa9f8d9c16baa9f965c140cb96baa9fa31c16ad9b6baa9f8d9c166c7a6baa9f981c166cdc6c86eaa7e36704676baa9f8d9c1564f96baa9f8d9c1418096baa9f8d9c166cd46baacda7e36705796baa9f8d9c140c946baa9f8d9c14e4e66baadc895c1398b96
  | 5, 4, 0 => 0xbaa9f8d9e36b1036baa9fa32367059b600321a7e36705865baa9f8d9c12e42d6baa9f8d9bd40cb96baadca7e36705806baac9a7e36704b96baa9f8ddc140cb96baa9f8d9c164cb96c86eaa7e36704926baa9f8d9c16e19b6baa9f8d9c15c0a66baa9f8d9c16ad666baa9f8d9c166c596baab0a7e36705596baa9f94236759036
  | 5, 4, 1 => 0xbaa9f90dc166c8c6baa9f8c5c166cb96baa9f8d9c166cf36baab8a7e968d9c16baa9f9ae367059b6baa9f8d9c67059b6baa9f8d9c166cd06baa9fa21c16d99b6baa9f8d9c15b89c6baaba8d9c166d596baac6a7e367059b6baa9f8fdc140cb96baa9f941c1508926baa9f8d9c1598846c86eaa7e368b1c16baa9f8d9e3705666
  | 5, 4, 2 => 0xbaacd8d9b040ca96baa9f8d9c37059b6baa9f8d9f440cb96baa9f8d9c57059b6baa9f9e5c14d9036baa9fa31ba40cb96baa9f8d9c166ca96002eaa7e36705795baa9f8d9c14a1036baa9f8d9c164cff6baa9fa32507059b6baa9f8d9e0705036bfaeaa7e36704f36baa9f8d9c166c7f6c2a9f8d9c13e49c6baa9f93236705036
  | 5, 4, 3 => 0xbaa9fa5636705666bfaeaa7e988d9c16baa9f8d9c166c616baa9f8d9c166c646c9aeab369f8d99b6baa9fa62367059b6baa9f8d9c15c0676baa9f8d9c14b4b96c1a9fa5636704b96c2a9f8d9c1618b96baac4a7e36705596baa9f8d9c166c8c6ccaeaa7e367059b6bfaeaa7e43705036baa9f94236705666baa9f90dc166d036
  | 5, 4, 4 => 0xbaa9f8d9c166d156002ea8d9c1148245baa9f8d9fb705666baa9f8d9c1598f06baacc8d9c140cb96cbaeab729f7059b6002eab36366c19b5baa9f8d9c15c0926baa9f8d9c166cb36bfaeaa7e36705036baa9f8d9c168c246baa9fa32366c19b6bfaeaa7e89705036baa9f8d9c166d036c86eaa7e36705866bfaeaa7e5d8d9c16
  | 5, 4, 5 => 0xbaa9f8d9c138c9c6baa9f8d9c13d0b96baa9f8d9dd40c8a6c2afabaa9f8d9c16baa9f8d9c166c3e6c870abaa9f8d9c16baa9f96236704b96cceeaa5a36705036cd6eaa7e367059b6baa9f902367059b6baa9f8d9c15f8b96baa9f90dc1398b96baa9f8d9c140c0f6c9eeaa7e36705036baab08d9c1564b96baa9f8d9de7059b6
  | 5, 4, 6 => 0xbfaeaa7e53705036baa9f8d9e33988c6baa9f8d9c166c496baa9f94dc166d036baa9f8da23705226baa9f9ea367059b6baa9f8d9c13f8b96baa9f8d9c1398b96002eaa7dc1148355baa9f8d9fb705296bea9f8d9c140c9b6baa9f8d9d67059b6baa9f8da0a705036baa9f8d9c166cb26ca321baa9f8d9c16baa9f8d9d640cb96
  | 5, 4, 7 => 0xbaa9f8d9c166c166baa9f8d9c146cb96baa9f8d9c1608b96baa9f8d9c166c566c6706baa9f8d9c16baacc8d9b040cb96002367059b090135baa9fa52367059b6c86eaa7e36704b16baa9f8d9c138c996baadca7e367057e6baa9f8d9e36dd036baa9f941d640cb96baa9f8d9c166c156baa9f8c5c140c9c6baa9f93e367059b6
  | 5, 4, 8 => 0xbaa9f8d9c1598b96baa9f94dc1398b96c86eaa7e978d9c16c86fea7e36704af6bfaeaa7e8c6ad03600326a7e366d99b5b969f8d9c140cb96baa9f8d9c1600f66baac48d9c1564b96c2aeaa7e858d8b96baa9f8d9fb4a4d66baac8a7e36705036baa9fa31ab66d036baabfa7e367059b6cceeaa7e36705596cce958d9bc40cb96
  | 5, 4, 9 => 0xbfaeaa7e366f5036baabaa7e36705666baadca7e36705826baa9f8d9c14d9226baa9f8d9c12e41c6baa36705032e4336c86eaa7e36705596bfeeaa7e36705036cbb21baa9f8d9c16baa9f8d9c1440c66baa9f8d9e3705306c2aeaa7e36705706baa9f8d9c166c4a60029f7059b0d4135baa9f8d9c16b19b6c86eaa7e36704056
  | 5, 4, 10 => 0xc9b06a7e36704b96baa9f8d9c166c5b6baa9f9ce367059b6baa9f965c1398b96beeeaa7e36705036baadca7e36705666baa9fa31ab398b96baadb8d9c140cb96ccecba563640cb96baa9fa0e367059b6baa9f8d9c15f0a96002eaa7e768d9c15bcaeaa7e367059b6baa9fa31d2705036baa9fa0e3640cb96c2aeaa7e366f0b96
  | 5, 4, 11 => 0xbaa9fa0636704b96baa9f8da0f40cb96cc721baa9f8d9c16cce958d9c13fcb96baa9f8d9c166c486baa9f8d9ee38cb96baa9f8d9c15f1036c86eaa7e36704d66c9aeaa7e36705666baa9f8d9c140c6660032ea7e2b7059b5c9aeaa7e366d99b6baa9f8d9c166c506baa9f8d9c149d036baa9f8d9c140cae6baa9f8d9c140c976
  | 5, 4, 12 => 0xbaa9f8d9c15c07c6baa9f8d9c140c936baa9f8d9c15c1206cceeaa5e36704b96baaba8d9c1398b96c2aeab2e9f8d8b96c86eaa7e36705b06baa9f899c140cb96baa9f8d9c12e46f6baa9fa32797059b6baa9f98236705596baa9f8da0f7059b6c2a9f8d9f6704b96baab08d9c15c09c6c2a9f8d9c166d866baa9f8da257059b6
  | 5, 4, 13 => 0xc86eaa7e367047a60029f8d9c1564135002ea8d9c166c245bfaeab3236705036cce9fa56367059b6baa9f93236704e66baa9f8d9c166c466c2aeaa7e88704b96baacc8d9c166d036baa9f8d9ef704b96c0eeaa7e367059b6baa9f8d9c15c1596cbaeaa7e36705706cceb7a5636704b96baa9f8d9c166d1d6baa9f8d9c166d876
  | 5, 4, 14 => 0xbaa9f8da23489036c2aeaa7e8a704b96bfaeaa7e36759036baa9f8d9c140c1a6c6b0abaa9f8d9c16c86eaa7e36705b86baa9f8d9d666d036cce958d9c140cb56baa9f8d9e3489036cbaeaa7e2b7059b6baa9f8d9c140cb86baa9f8d9c166d7e6baa9fa4236704b96baa9f8d9f4398b96baab08d9c166d596baa9f8d9c16cd9b6
  | 5, 4, 15 => 0xbaa9f8d9c140cb76baaa6a7e367059b6bfaeaa7e36704e66baa9f91e367059b6baa9f8d9e7704b96baa9f8d9c15c0d66baa9f8d9c16209c6002eaa7dc166c355c86eaa7e8c8d9c16baa9f8da287059b6baa9f8d9c15d9036baa9f8d9c16dd9b6c26eaa7e36704b96bda9f8d9c140c9c6baa9f8d9c166ce66002eaa7e367b99b5
  | 5, 5, 0 => 0xbaa9f8d9c16c1706baa9f8d9c166c896baa9f8d9c1598556baa9f8d9c1651036baa9f8d9c14bcb96baa9f8d9ca40cb96baa9f8da2077dc16baa9f8d9c166c266baa9f90dc14c0b96baacc8d9c1398b96baa9f8d9c166c8f6bdeeaa7e367059b6baa9f8d9c140cbc6baa9f8d9c12e40a6baa9f8d9ee66cdc6002eebaa9f8d9c15
  | 5, 5, 1 => 0xc2aeaa7e36704096baa9f90e3678d036baac48d9c166d596baa9f95236704b96baa9f8d9c15c16c6baa9f8d9d6398b96baa9f8d9c14c0b96baa9fa5a367059b6baa9f8d9c15088c6baacda7e36705596baa9f8d9c1564136baa9f8d9c166c536002eaaba9f8d9c15c2aeaa7e36704b56baa9f8d9c166d3c6baa9f8d9c166cc66
  | 5, 5, 2 => 0xbaa9f8d9f7704b96baa9f8d9c166c576baa9f8d9c140c5a6baab8a7e36704b96beaeaa7e36705036c86eaa7e36705036bfaeaa7e36705666baadb93236705036baa9f8d9c166d666baa9f8d9c166ce56baa9f8d9c15c07a6c86eaa7e988d9c16baa9fa0e4c8d9036c86eaa7e367048c6cb6fea7e36705036baa9f8d9e34c08c6
  | 5, 5, 3 => 0xbfaeab6e36705036baa9f8d9c12e46e6baa9f8d9c166cac6cd721baa9f8d9c16baadb8d9c166d036baa9f8d9c140cad6bfaeaa7e838d9036baa9f8d9c166d296baa9f8d9ec40cb96baa9f8da247059b6baadc8da257059b6baa9fa0e3666d036baa9fa3236705706cce958d9c166cb96baa9f8d9c12e4406baa9f8d9e6704b96
  | 5, 5, 4 => 0xbaa9f8d9c166c4c6baa9f8d9c1564dc6baa9f8d9c97059b6baa9f8d9c13d8ac6baacea7e36705036baa9f8d9ed40cb96baa9f8d9c13c0b96baa9f8da2e7059b6baa9f8da187059b6baa9f8d9c040cb96baa9f8d9c1524b96c16eaa7e36704b96002eaa7e36705595c62eaa7e36704b96cc2eaa7e2d704b96cbad6a7dc140cb96
  | 5, 5, 5 => 0xcd2eaa7e367059b6baa9f8d9c15c08c6baa9f8d9c166c776baadaab29f705036baa9f8d9dc40cb96baa9fa163640cb96baa9f8da0f66d036baa9f8d9c140c3c6c2aeab36366c0b96baa9f8da1c705706c86eaa7e3670449600319baa9f8d9c15baa9f8da2b705666baa9f8d9c1400b96baa9f8d9c166c106002eaa7e367054f5
  | 5, 5, 6 => 0xc96eaa7e367059b6baa9f8d9c15c1036baadb8d9c1398b96baad8a7e36704b96bfaeaaea36704e66baa9f8d9c166caf6c1a9f8d9c13e4b96baa9f9e63688dc16baa9f8d9d7705036baa9f8e2367059b6baa9fa0e36398b96baaba8d9c166ce66baa9f8d9c166c916baa9f925c140c9c6baa9f8d9c140c5c6baadca7e257059b6
  | 5, 5, 7 => 0xbaa9f9f2367059b6baa9f92a367059b6baa9fa31ea704b96baa9f8d9c166d326baa9f94dfb704b96baa9fa31ad40cb96baa9f8d9bc40cb96c2aeaa7e36749c16baa9f8d9c12e4886baab0a7e36705666baa9f8d9c166d226cceeaa7e36705936baa9f8d9fb358b96baa9f8da1f704b96baae6a7e3640cb96baa9f8d9c1598f96
  | 5, 5, 8 => 0xbaa9f94dfb358b96baa9f8d9c16ad9b6baa9fa66367059b6baa9f8d9c16d9596baa9f8d9c15c0496baad6a7e367059b6baa9f90de340cb96baae9a7e367059b6cceeaa7e317059b6cce958d9c140c9c6baa9f9d636704b96c969f8d9b640cb96baa9f8ea367059b6baab28d9c1398b96baa9f8d9c16f19b6baa9f8d9c1444b96
  | 5, 5, 9 => 0xbaa9f8d9c166cd96c2aeaa7e367049c6baa9f8f6367059b6baacba7e367059b6baaa68d9c140c9c6baa9f8d9c87059b6baa9f8d9fb6e0b96baacba7e3640cb96baa9f90e367059b6baeeaa7e367059b6bfa9f8d9c1619036baa9f9e636705366002ea8d99b124245c9b0aa7e366d8b96baa9f8d9f07059b6ccec78d9c140cb96
  | 5, 5, 10 => 0xbaa9f8d9c13fcb96baadc895c166cb96c86eaa7e36895c16baa9f8d9c1440b96c3eeaa7e36704b96baa9f8da237059b6002eaaea36705595bfaeaa7e36705306baa9fa21c140cb96baa9f8d9c153ce36baa9f8d9c166d306baa9f8d9c166c846cb2eaa7e367059b6baa9f8d9e37059b6baadba0e3640cb96002eaa7e36705555
  | 5, 5, 11 => 0xbfaeaae29f8d9c16baa9f8d9f77059b6c6aeaa7e36705036baa9f8d9ee4f1036cb69f8adc140cb96baa9f8d9c166d1e6c2aeaa7e36704996baa9f8d9c15c0546baa9f8d9c13acb96baadc895c13d8b96c9a9f9fe3640cb96002eab6a9f7059b5baa9f8d9c16a19b6baa9f8da0a705ab6baa9f8d9d0705036002eaa7d9b124355
  | 5, 5, 12 => 0xbaac2ab29f8d9c16baa9fa56367059b6baa9f8d9c16e99b6002eaa7e988d9c15baacc8d9f7704b96baa9f8d9fa704b96baa9f8d9c166d566baa9f8d9c1380b96cbb0aa7e2b704b9600321baa36704245baa9f905c140cb96baab7a7e36704b96baa9f8d9c166cdf6bfaeaa7e367ddc16baa9f942367059b6baa9fa29c140cb96
  | 5, 5, 13 => 0xbaa9f93a36705036baa9f8d9c1495036baa9f8d9c1564246baa9f8d9c166cf06baa9fa21b040cb96baa9f8ee367059b6002eaa7e657059b5baa9f8d9c166d496baa9f8d9c166d8c6baa9fa5e367049c6bfaeaa7e367046e6c62eaa7e367059b6baa9f94e367059b6baa9f8d9c13c4b96baa9f8d9c166c6e6baa9f8d9c1564356
  | 5, 5, 14 => 0xbaa9f8d9c140c096bfaeaa7e36705006baa9f8d9c166d366baa9f8d9c15649c6beaeaa7e36704e66baa9f8d9c135cb9600321baa9f704355c86eaa7e36705b76c86eaa7e36704e66bfaeaa7e36704f06baa9f8da20705036baa9f8d9c1378b96c1aeaa7e36705666baa9f8d9c140cb56c46eaa7e367059b6baa9f8d9fb7059b6
  | 5, 5, 15 => 0xbaa9f8ae257059b6002eaa7e36564495baa9f941c166d366baadc895c140c9c6baa9f8d9fb66cd66baa3670503270776baa9f8d9c140ca56c86eaa7e968d9c16baa9f8d9c166d216baa9f96e367059b6cceeaa7e36705666baa9f8d9ec398b96baa9f8d9f97059b6baa9fa32366ad9b6baa9f8d9c1564866baa9f8da25705706
  | 5, 6, 0 => 0xbfaeaa7e366f1036baacd8d9b03ccb96baa9f8d9c166c036002ea8d9c15c0245baa9f8d9bc66d036c2aeaa7e367b8b96baa9f9e2367059b6baad5a7e367059b6baa9f97236704b96baa9fa31ea40cb96baa9fa323678d9b6baa9f8d9c1598da6bfaeaa7e367ecd66baa9f94dfb40cb96baa9f8d9c1491036baabca7e367059b6
  | 5, 6, 1 => 0xbaa9f9f5c140cb96baa9f8da1a705666baa9f8d9c166c7d6baa9f8d9c1270716002eaa7e36705805c2aeaa7e36704a66baa9f90dc166cb96baa9f8d9c166cfc6002eaa7e36704565cdeeaa7e367059b6baacc8d9bc40cb96baa9f9e5c14d8b96baa9f8d9c140cbe6baaa4a7e367059b6baa9fa323688d9b6baa9f8d9c166cdb6
  | 5, 6, 2 => 0xbaa9f981c13709c6baacd8d9c16c19b6baac2a7e36705036baa9f8d9e366c8c6baa9f982367053c6baab38d9c140cb96baa9f8da277059b6baacd8d9b040cb96baa9f8d9c166cb96baa9f8d9c140cc36baa9f8d9c166c526002eaa7dc15c0355bd6eaa7e367059b6baa9f8d9c15c0e66baa9f8d9c168d036baa9f8d9c13e0b96
  | 5, 6, 3 => 0xbaa9f98236705666baa9f8d9c12e40f6baabaa7e367059b6c86eaa7e368b9c16bfaeab2e9f8d9036c06eaa7e367059b6baa9fa32607059b6bfa9f8d9c1620af6baa9f8d9c240cb96baa9f91236705036002eaa7e36705935baacba7e3666d036baa9f8d9c13d8b96baa9f8d9bc398b96baa9f8d9032e4206002eaa7e36704545
  | 5, 6, 4 => 0xbaa9f8da2a7059b6baacca21c140cb96c970aa7e36704b96cd321baa9f8d9c16bfaeaa7e36705106baa9f8da0a704b96baa9f8d9c166cff6baadca7e367059b6baa9f8d9d2705036bfaeaa7e88705036baa9f8d9c166d106baae4a7e367059b6baa9f8d9c166c746baa9fa21c166d036caaeaa7e366e0b96baa9fa32367ed9b6
  | 5, 6, 5 => 0xbaa9f8d9c166c006c86eaa7e36705226baa9f8d9c13cc9c6baacba7e36398b96baa9f8da1e705036baa9f8d9c1390b960029f8d9c1598135baa9f8d9c1419036baa9f8d9c1374b96c9aeaa7e367059b6002eaa7e36704505baa9f94dc166cb96c86eaa7e36704af6002eaa7e317059b5baa9f8d9c140cba6bfaeaa7e36704ff6
  | 5, 6, 6 => 0xc9a9f8d9b640cb96baa9f8d9cb7059b6baa9f9e6367059b6baa9f8d9c12e46d6baa9fa21c1398b96baa9f8d9da7059b6baa9f8d9c166c346baa9f90dc140c9c6baa9f8d9c1649036baa9f8d9c166c256baa9f8d9c1408b96baa9f8d9c140c876bfaeaade9f8d9c16baa9f8d9c1554996cbeeaa7e367059b6baab7a7e367059b6
  | 5, 6, 7 => 0xbaacca7e367059b6baa9f8d9ee358b96baa9fa31ab66cb96baa9f92e367059b6
  | 6, 0, 0 => 0xbaa9f8d9c1398d42e5eeaa7e838d9c140cb97bcaeaa7e36705032e5efebaa9fa3236705037baa9fa32367059b40deeaa7e36705b0398b97baa9f8d9c140cdc271c00baa9f8d9c12e40b6baa9f8d9c140cb9129eeaa7e367d5c1398b97002eaa7e3670503271800a7dc140cb90d4136c2aeaa7e36704b92bdeeaa7e36705ac40cb97baa9f8d9c16d99b2e5efebaa9f8d9c140c7a7
  | 6, 0, 1 => 0xc0eeaa7e36705032e5c00002eaa7e36705665c2aeaa7e3678dc12e5eeaa7e367059b2e4357baa9f8d9c161d032e5efebaa9f8d9c140c8c7baa9fa3236704e62e5f0abaa9f8d9c16acb97baa9f8d9c166d03231eeaa7e36895c140cb97baa9f8d9c140cb9121c00cba9f8adc140cb96c9aeaa7e366d9032e5eeaa7e36705032e45b7baa9f8d9c1398b91e9c00baa9f8d9c140c996
  | 6, 0, 2 => 0x2eaa7e367b9032e5b0abaa9f94236704b97002eaa7e367047a19daeaa7e367059b2e4867baa9f8d9c1398b9231f21c2aeaa7e36705037cbaeaa7e2b705032e5eeaa7e36705b340cb97baa9f8d9c166cb9271c00bc2eaa7e36704b96002ea8d9c140cb9091aeaa7e36705b640c9c7cce9fa5636705032e5eeaa7e36705032e4467baa9f8d9c166cb9091c00bfaeaa7e367059b6
  | 6, 0, 3 => 0xbaa9f8d9c140cb9099c00baa9f8d9c140ca66baa9f8d9c140cb923dc00c1aeaa7e36704b96bfaeaa7e3670503125ef7baa9f8d9c140cb97baa9f8d9ee40cdc2e5f0abaa9fa5636704b97baaa6a7e36705032e5c00baa9f8d99b2e4496baa9f8d9c166d03125eeaa7e478d9c140cb97002eaa7dc140cb90d5aeaa7e368a1c140cb97baa9f8d9c16dd032e5eeaa7e3670503398b97
  | 6, 0, 4 => 0x2eaa7e367a9c12e5800c86eaa7e36704b96baa9f8d9c140c9c091eeaa7e36704e62e4497002eaac29f8d9c166d800baa9f8d9c1508b96baa9f8d9c1599032e5eeaa7e3670503394b97baa9f8d9c140c9c0d5c00baa9f8d9c166cf96baa9fa5a36705032e5f0abaa9f8d9fb704b97baa9f8d9c14f1032e5eeaa7e3670503318b97baa9f8d9c140cb9225c00baa9f8da2b7059b6
  | 6, 0, 5 => 0xbfaeaa7e36895c140deeaa7e36705032e4777002eab129f8d9c166daeaa7e36895c166d037baa9f8d9c140cb9041c00c2aeaa7e367047a6baa9f8d9c140cb9131eeaa7e36725c140cb97002eaa7e36704e6271800baa9f8d903270496baa9f9423678dc140deeaa7e36705032e4ac7baa9f8d9c140c9c219eeaa7e367052940cb97baa9f8da24705032e5eeab7236895c140cb97
  | 6, 0, 6 => 0xc2aeab729f8d9c12e5eeaa7e367edc1358b97002ea8d9c166d03091aeaa7e367052240cb97002eaa7e36705702e5b0abaabaa7e36704b97c96eaa7e36705032e5eeaa7e608d9c1370b97baa9f8d9c140cb92bdeeab729f8d9c140cac7baa9f8e236705032e5eeaaea3670503398b97baa9f8d9c140cb9245c00baa9f941c140c926baadca7e25705032e5f34baa9f8d9c140cb97
  | 6, 0, 7 => 0xbfaeaa7e3670503399eeaba69f8d9c140cb97baa9f8d9c12e47a1b9c00baa9f8d9df705036002eaa7dc166d030d5aeaa7e367059b40ce67cceeaa7e31705032e5eeaa7e367059b2e4677c9b0abaa9f8d9c12e5eeaa7e36895c1398b97baa9f8ea36705032e5eeaa7e36775c140c9c7baa9f8d9c16f1032e5eeaa7e7c8d9c140cb97baa9f92a36705032e5c00bfaea8d9c140c246
  | 6, 0, 8 => 0xbaa9f8f636705032e5eeab2e9f8d9c140cb97baa9f8d9c8705032e5eeaa7e36705302e48c7baa9f90e36705032e5eebbaa9f8d9c140cb97baa9f8d9c140c9c241c00baa36704e62e4246002ea8d9032e449091aeaa7e367c1c140cb97baa9f8d9c16ad032e5eeaa7e367059b2e4927baa9fa6636705032e5eeab5a9f8d9c140cb97002febaa9f705030d5afebaa9f8d9c16dd037
  | 6, 0, 9 => 0xbaa9f8d9f7705032e5c00c86eaa7e367059b6002eab6a9f705032e5800a7e36705031e8136002eaa7dc1398b90d5800baa9f40cb9124356baa9f8da23705032e5c00baa9f8d9c119c5b6cab0abaa9f8d9c12e5c00cceeaa7e367059b6bfaeaa7e968d9c140deeaa7e367058740cf97baa9f8d9c14c1032e5eeaa7e36705032e4847baa9f8d9e3705032e5eeaa7e3670503364b97
  | 6, 0, 10 => 0xbaa9f8d9c1398e52e5c00002eaa7e36704525002eaa7e367055940daeaa7e3677dc16d9037baa9f94e36705032e5eeaa7e36705032e46e7baa9f8d9c140c9c19dc00baa9f8d9c140c7c6baa9fa5636705032e5eeaa7e36705ba40cb97baa9f8d9c166d862e5c00bfa9f8d9c140caf6002eaac23670503271aeaa7e367050337cb97baa9f94236705032e5c00c86febaa9f8d9c16
  | 6, 0, 11 => 0x30aa7e36704f92e5aeaa7e5b8d9c140cb97bfaeaa7e36705032bdeeaa7e367059b40caf7baa9f8d9f9705032e5eeaa7e8c8d9ab40cb97cd2febaa9f8d9c140dc00baa9f982367059b6c2afebaa9f8d9c12e5eeaa7e367053640cb97c2aeaa7e367059b2e5eeaa7e3670503270927baa9f8d9fb705032e5eeaa7e36705033c0b97baa9f8ee36705032e5eeaa7e3670566398b97
  | 6, 0, 12 => 0xbd6eaa7e36705032e5eeab369f8d9c140ca97baa9f8d9c1398b92bdf0abaa9f8da2b704b97baa9f8d9c140cb91f5eeaa7e36705033f0b97cdeeaa7e36705032e5eeaa929f8d9c140cb97002eaab29f8d9c140daeaa7e367050336cb97baa9f8d9c15c0b9271c000029f8d9c166c135baa9fa323678d032e5eeaa7e2b895c140cb97baa9f8d9c166d2240deeaa7e367ed03358b97
  | 6, 0, 13 => 0x2eaa7e367059b04db0abaa9f8d9c140c9c7002eaa7e36704e32e5b0abaab0a7e36704b97c06eaa7e36705032e5eeaa7e8c981c140cb97bfaeaa7e36705ab40df0abaa9f8d9c13e4b97baacd8d9c16c1032e5eeaa7e3678d032e48c7baa9f8d9c16ad9b40deeaa7e3689dc140cb97baa9f8d9c166d592e5f2ebaa9f8d9c166cb97baa9f8d9c140cb9149c00baa9f8d9c140c7a6
  | 6, 0, 14 => 0x2eaa7e36705032a5b26baa9f8d9c140cb97baa9f8d9c16ace62e5c00baa9f8c5c140cb96baa9f8d9c166cd62e5eeaa7e368a9c140cb97baa9f8d9c140cff2e5eeab729f8d9c140cb97baa9f8d9c1441032e5eeaa7e3688dc166d037baa9f8d9c140cb91d1efebaa9f8d9e3705037baa9fa32367ed032e5eeaa7e3678dc166d037002eab369f8d9c166daeaaea9f8d9c140cb97
  | 6, 0, 15 => 0xbaa9f92e36705032e5eeaa7e3672dc140cb97baa9f9e636705032e5efebaa9fa5636705037baa9f8d9da705032e5eeaa7e36705032e4347baa9fa56367059b40deeaa7e36704e62e4847baa9f8d9e3704e62e5eeaa7e36705032e4257cbeeaa7e36705032e5efebaa9f94236705037baa9f8d9c16c19b2e5eeaade9f8d9c140cb97baa9f8d9c140cb9001eeaa7e508d9c166d037
  | 6, 1, 0 => 0xbaa9f94236704e62e5eeaa7e578d9c140cb97caaeaa7e36705032e5eeaa7e367059b4d9037cbaeaa7e3670503271c00baa9f8d9c166cdc6bfaeaa7e367edc140deeaa7e36705422e4927baa9f8d9fb7059b40deeaa7e36705032e4827baa9f8d9c166cb91e9eeaa7e36705032707c7baa9f8d9c140cb9065f26a7e36705b640cb9700000baa9f8d9c166d6eab329f8d9c140cb97
  | 6, 1, 1 => 0xbaa9f8d9c166d032e5c00a7e36704b919c136baa9f8d9c166d03149eeaa7e36705032e48b7c9aeaa7e8c8d9032e5eeaa7e367059b2e48c7baa9f8d9c16c103271eeaabe9f8d9c140cb97baa9f93236705032e5eeaa7e36705b240cb97baa9f8d9c140cd6271eeaa7e36705032e4017baa9f8d9fb704e62e5eeaa7e5c8d9c140cb97baa9fa5636704e62e5eeaa7e8c8d9c166cb97
  | 6, 1, 2 => 0xbaa9f8d9c140cb91e1eeab729f8d9c166d037baa9fa323670503271c00baa9f8d9c1620b96002f2baa9f8d9c140daeab6e9f8d9c140cb97c870abaa9f8d9c12e5eeaa7e367050332cb97bfaeaaea9f8d9c140deeaaea9f8d9c166d037baa9f8d9c140cf62e5eeaa7e36705032e41f7baa9f8d9c140c9c1e9f33c2aeaa7e36704b97bfaeaa7e36705032e5c00baa9f8d9c16d99b6
  | 6, 1, 3 => 0xbaa9fa323670503265eeaaea9f8d9c1398b97baa9f8d9c140cfd2e5f38baa9f8d9c140cb97baa9f8da2b705032e5f26bfaeaa7e36705037baa9f8d9c1471032e5eeaaca9f8d9c140cb97002ea8d9c1440b9091b26baa9f8d9c166d037baa9f8d9c166cb9125c00baa9f8d9c140c5b6baa9f8d9ee705032e5c00baa9f8d9c13987a6bfaeab729f8d9c140dc00baa9f8d9031e8496
  | 6, 1, 4 => 0xbaa9f8d9d8705032e5c00baa9f8d9c166c246baab0a7e36705032e5c00baa9f8d9c1348b96baaaba7e36705032e5eedbaa9f8d9c140cb97baaaaa7e36705032e5f0abaa9f98236704b97baadca7e36704e62e5eeaa7e36705033e4b97baa9f8d9c140c9c231c00baa9f8d9c166c356baa9f9e6367059b40dc00baa9f8d9c161d036baa9f8d9c140cb90b1f2fbfaeaa7e36705037
  | 6, 1, 5 => 0xbaa9f8da257059b2e5eeab129f8d9c140cb97002eaa7e367053c40d800baa9f8d9c140cc66baa9f8d9c140c9c125eeaa7e36705032e43b700000baa9f8d99b1256eaaa29f8d9c140cb97baadfa7e36705032e5c00baa9f8d9c12e4676baa9f8d9c16b5032e5c00baa9f8d9c166c8660030aa7e36704b904d800baa9f8d9c166c9c6c9aeaa7e36704e62e5eeaa7e36705032e40b7
  | 6, 1, 6 => 0x2eaa7e36705032b1800baa9f8d9c14a5036baa9f932368adc140dc00cce958d9c140cb96002ea8d9c166cb909180000321baa9f8d9c15002eaa7e36704b91a5af0baa9f8d9c140cb97bfaeaa7e367059b40dc00baa9f8d9c1599036baa9f8d9c140cb91a9f0abaacda7e36704b97c2aeaa7e36704b904deeaa7e36705032e46c7baa9f8d9c14f103371c00baa9fa5a36705036
  | 6, 1, 7 => 0xbfaeaa7e36705033e5eeaa7e367059b40cf97baa9f8da2570503271f33baa9f8d9c140cb97cceeaa5636705032e5c00baa9f8d9c140c776c2aeaa7e36704dc2e5efebaa9f8da2b7050370030abaa9f8d9c12e5aeaa7e368adc166d037bfaeaa7e36704e62e5f06baa9f8d9c140cb97bb2eaa7e36705032e5c00baa9f7059b2e4356baa9f8d9c166ce62e5eeaa7e36705032e4857
  | 6, 1, 8 => 0x2eaa7e367059b19daeaa7e36705032488c7baa9fa2236705032e5eeaa7e367a9c140cb97002ea8d9c140c9c091b0abaa9f8da2d704b97beaeaa7e36705032e5eeaa7e368adc1398b97baa9f8d9c140cb90e9f21baa9f8d9c140cb97bfaeaac29f8d9c140deeaa7e3670503368b97baab0a7e367059b40dc00002eaa7e36705705baa9f8d9c1509032e5eeaa7e367050334cb97
  | 6, 1, 9 => 0xbaacba7e958d9032e5eeaa7e36705033989c7002eaa7e36705592e5aeaac29f8d9c1398b97002eaa7e367059b249aeaa7e36705032e4217002eaa7e367047a1b9aeaa7e36785c140cb97baa9f8d9c140cb920deeaa7e36704f9398b97002eaa7e36704b9015aeaa7e36705032e49b7002eaa7e978d9c12e5800bfaeaa7e36704676baa9f8d9c140cb91a1eeaa7e36705032e4957
  | 6, 1, 10 => 0xbaa9f8d9c1370d62e5eeab6e368adc140cb970029f8d9c140cb904daeaa7e367059b488b97baa9fa0e368ad032e5eeaa7e367057040cb97baa9f8d9c166cb92bdc00baadc895c140cb96002eaa7e362e467125aeaa7e608d9c140cb97baa9f8d9c140cb9229eeaa7e3670503318247baac4a7e367059b40df0abaa9f8d9c16d8b97baa9f8d9c141d032e5c00baa9f70503270356
  | 6, 1, 11 => 0x2ea705032e435091aeaa7e36705032e4077baa9f96a36705032e5f0abaa9f8d9c12e4357002eaa7e60704dc2e5800baa9f8d9c1598e66cceeab7236705032e5eeab369f8d9c13ccb97baa9f8d9c140cb9195eeaa7e36705032e4817002eaa7e367059b619aeab4e9f8d9c140cb97baa9f8d9c140cb912deeaa8a9f8d9c140cb97baa9f9fe36705032e5eeaade9fa5636704b97
  | 6, 1, 12 => 0xc2aeaa7e36704b9219eeaa7e3688dc166cb97ccefebaa9f8d9c140deeaa7e367050319c5b7baa9f8d9e37059b2e5eeaa7e36705aa40cb97baa9f8d9c140cb90a9f33baa9f8d9c166d037c2aeaa7e36704b9271eeab369f8d9c140cb97baa9f8d9c140cb90d9eeaa7e36705032e4137c2aeaa7e36704b9091c00c2afebaa9f8d9c160030abaa9f8d9c166daeaa7e36705ab66cb97
  | 6, 1, 13 => 0xbaacda7e366c1032e5eeaa7e958d9c166cb97002eaa7e36704b9191b33baa9f8d9c1398b97baa9f92a3670503271eeaa7e508d9c166cb97002eaa7e43705032e5b21bfaeaa7e367050370030abaa9f8d8b9125aeaa7e36705af40cb97002eaa7e3670570271b21baa9f8d9c166d037002eaa7e36704f32e5aeaa7e36749c16ad037c1aeaa7e36704e62e5eeaa7e36705032bc9c7
  | 6, 1, 14 => 0xbaa9f8d9c166d362e5eeaa7e36705ab40c9c7baa9fa7236705032e5eeaa829f8d9c140cb97baa9f8d9c140cb92d5eeaa7e36705032e4377baa9f8d9fb7059b2e5eeaad29f8d9c140cb97baa9f8d9c140cdc2e5eeaa7e36704e6368b97002eaa7e3678d03231800baa9f8d9c166d5960032ebaa9f8d9c166daeaa7e36705032e4637002eaa7e36705032e5800baa9f8d9c140c526
  | 6, 1, 15 => 0xbaa9f8da2f705032e5c00a7e367059b40c136baa9fa3236704e32e5c00baa9f94dc140cb96baa9f8da2d705032e5c00baa9f8d9c166cd66baa9f9fa36705032e5eeaa7e3670503354b97baa9f8d9c140c9c211f0aa7e36705033e4b97baa9f8d9e370503271eeaa7e36705032e41b7bfaeaa7e608d9c140deeaa7e36705032e4097baa9f982367059b40deeaa7e928d9c140cb97
  | 6, 2, 0 => 0x29f8d9c1398b904d800a7e3640cb9124136cba9f8da2b705032e5eeaa7e367059b2e4527baa9f97e36705032e5eeaa7e36705b640cb97002eaa7e367059b1e9aeaa7e958d9c140c9c7002eaa7e8c6ad032e5b2ebaa9fa31c140cb97baae2a7e36705032e5eeaa7e508d9c140c9c7baa9f98236704e62e5eeab429f8d9c140cb97002eaa7e36705b066d800bfa9f8d9c140c136
  | 6, 2, 1 => 0xbaadca7e367059b2e5eeaa7e36749c140cb97baa9f8d9e4705032e5c00baa9fa32367059b6baabaa7e367059b2e5efebaacda7e36705037baa9f8d9c140cb90a1eeab1e9f8d9c140cb97baa9f95636705032e5efebaa9f8d9c140c137baacda7e367059b40deeaa7e367059b40c137baa9f8d9c140ce32e5eeaa7e367edc140c9c7baab0a7e36704f02e5efebaa9f8d9c140c077
  | 6, 2, 2 => 0xbaa9f9e6367059b2e5c00baa9f8d9c166d036baa9f8d9c1469032e5eeaa7e36705032e4357002eaa7e367059b231aeab369f8d9c1398b97baa9f8d9c1398b904df0abaa9f8d9c12e4927baa9f8d9b66c1032e5f26baa9f8d9c166cb97baadca7e36704f62e5eeaa7e5a8d9c1398b97002eaa7e4c8d9c140db30c2aeaa7e36704b97baa9f8d9c140cfb2e5f0abaa9f8d9c12e4677
  | 6, 2, 3 => 0xbaa9f8d9c140cb9265c00baa9f8d9032e4496baa9f91636705032e5eeaa7e367a9c16acb97baabaa7e3670503271c00baa9f8d9d640cb9600321c2aeaa7e36705aeaa7e36705032e4867bfaeaa7e3670503371eeaa7e36705032e49c7baa9fa3e36705032e5c00baacc8d9c140cb96baa9f8d9c166d03371eeaa7e36705032e4187baa9f8d9c140cb9091c00bfaeaa7e36705036
  | 6, 2, 4 => 0xc2aeaa7e36704b92c5eeaa7e36705a940cb97baacc8d9c16d9032e5eeaa7e36775c140cb97002ea8d9c140c7a091afebaa9f8d9c166cb97002eaa7e36705662e5afebaa9f8d9c16d9037baa9f8d9c16d99b40df24baa9f8d9c140cb97c9aeaa7e3670503271c00baa9f8d9c1471036baa9f8d9c1398dc2e5c00baa9f8d9c166c496baadca7e3670503271c00baa9f8d9c1398b96
  | 6, 2, 5 => 0xbaa9f8d9c140cb9299efebaa9f8d9c140cfb7c2aeaa7e36704b9015f0abaa9fa5e36704b97baa9f8d9c140cb9241f2dbaa9f8d9c140cb97cceeaa7e366f1032e5eeaa7e36705b6398b97baa9f8d9f2705032e5c00baa9f705031e8356002eab6e36705032e5800baa9fa0e3640cb96baa9f8d9c1621032e5eeaa7e3e8d9c140cb97baa9f972368adc12e5eeaa7e508d9c140c927
  | 6, 2, 6 => 0xbaa9f8d9c166d03091eeaa7e3670503348b97baa9f8d9c166cf92e5eeaa7e36705032e4307bfaeaa7e36705030d5eeaa7e608d9fb704b97baabaa7e3670503299c00baaba8d9c1398b96baa9f8d9c166d030d5eeaa7e367052940cd67002eaa7e36895c166daeaa7e368adc166cb97baab5a7e36705032e5f2ec2aeaa7e36704b97baa9f8d9c140cb9051eeaa7e36705032e4027
  | 6, 2, 7 => 0x2eaa7e3666d03125aeaa7e36704e62e4357c2aeaa7e36705b02e5f33baa9f8d9c13fcb97cc2eaa7e36705032e5efebaa9f8d9c140c867baa9f8d9c140cb919deeaa7e367059b40c867c2aeaa7e36704d62e5efebaa9f8d9c140c9c700000baa367059b0916eaa7e367059b40c9c7baab0a7e367059b2e5eeaae69f8d9c140cb97baa9f8d9c140cb908defebaa9f8d9c140c247
  | 6, 2, 8 => 0xbaa9f8d9c1398b9219eeab129f8d9c166cb97baa9f8da2b70503271eeaa7e36731c140cb97baa9f8da2c705032e5f0abaa9f8d9c12e47a7baa9fa3225705032e5eeaa7e36704e62e49c7baa9f8d9c1398b9091c00bfaeaa7e36704e66bceeaa7e36705032e5c00bfaeaa7e3640c496baa9f8d9c140cb9249eeab6a9f8d9c140cb9700000baa9f7059b0d5400baa9f8d9c166ce66
  | 6, 2, 9 => 0xcceeab3636705032e5c00baa9f8d9f7704b96baaa5a7e36705032e5eeaac29f8d9c140c9c7002fabaa9f8d9c140d800c86eaa7e36705036baa9f8d9c140cb91a5eeaa7e36705033e49c7002eaa7e36398b9125b0abaa9fa3236704b97baadaa7e95705032e5f33baa9f8d9c140cb57002eaa7e36705302e5aeaa7e50705032e4927c2aeaa7e36705b82e5eeaa7e36705032e4767
  | 6, 2, 10 => 0xcd70abaa9f8d9c12e5c00baa9f8d9c166caf6cceeaa7e367059b2e5eeaa7e36705032e4447baa9f8d9c140cb905deeaa7e36705032f4b97ca2eaa7e36705032e5f0abaa9f8d9c140cb97002eaa7e36704f02e5800002eaa7e36705595c2aeaa7e36704b9231eeaa7e3677dc140cb97002eaa7e36704b91b9800baa9f8d9c1270676baa9f8d9c140cb9045eeaa7e367058640cb97
  | 6, 2, 11 => 0xbfaeaa7e367050319defea7e36705032e4af7baa9f8d9c166d0319deeaac236705032e49c7baa9f8d9f7705b62e5eeaa7e36705032e4127c86febaa9f8d9c12e5f0abaa9f8d9c12e4497c86eaa7e367059b2e5c00baa9f8d9bc40cb96baa9f8d9c140cb90c9eeaab29fa5636705037002eaa7e367059b489aeaa7e36705032e4b17002eaa7e367ecd62e5800baa9f8d9c15c1036
  | 6, 2, 12 => 0x2eab2e9f8d9032e5800baa9f8d9c16ad9b6baa9f8d9e370503231c00baa9f8d9c140c076bfaeaa7e3670503249eeaa7e36705032e47b7002eaa7e36704b9149aeaa7e367055940cb97cbaeaa7e36705032e5c00baa36704b919c246baa9f8d9c166d03249eeaa7e368c5c140cb97baa9f8d9c140cb91f1eeaa7e36705032e40570029f8d9c140c13025aeaa7e978d9c140cb97
  | 6, 2, 13 => 0x2eaa7e36704ff2e5aeaa7e3670503358b97cceeaa7e3670503271c00baa9f8d9c1440b96002eaa7e3688dc166daeaa7e36705032e4397002eaa7e88705032e5aeaa7e36759032e4927002ea8d9c140cc6091800baa9f704b919c356002eaa7e3678dc166daeaa7e608d9c166cb97baa9f8d9c1398b919deeaa7e36705032e42970030abaa9f8d9c1271afebaa9f8da2c705037
  | 6, 2, 14 => 0xbaa9f8d9c140cd42e5c00baa9fa56367059b6baa9f8d9c1620b92bdefabaa9f8d9c140c9c7002eaade9f8d9c12e5aeaa7e367d9c140cb97002eaa7e508d9c166daeaa7e367059b619037baaa1a7e36705032e5eeaab29f8d9c140cb97baa9f8d9c16c1032e5c00a7e367059b2e4136baa9f8d9c16d5032e5eeaa7e367d5c140cb97baa9f8d9c1398b9249eeaa7e367050304c097
  | 6, 2, 15 => 0x2eaa7e3670503025b28bfaeaa7e36705037002eaa7e367059b4d9b0abfaeaa7e36705037baa9f8d9c16e1032e5f0abaa9f8d9c166d037baa9f8d9c1398b91a5c00baa9f8d9c140cb56002eaa7e367edc166daeaa7e5370503358b97baa9f8d9c140c9c26deeaa7e8c705ab40cb97baa9f8d9c140cb91e9eeaa7e6070503370b97baa9f8d9c159903399f0abaa9f8da25704b97
  | 6, 3, 0 => 0xbaa9fa3250705032e5eeaa7e36705032e47f7002eaa7e5c8d9c12e5aeaa7e367057040c9c7baa9f90dc140cb9231eeaa7e36705033ccb97baa9f8d9c6705032e5eeaa7e3670503340b97baa9fa21c16d9032e5eeaa7e608d9c140c9c7baac6a7e36705032e5eeaa7e36705032708a70030abaa36704b9091aeaa7e8c8d9c140cb97baacda7e367059b2e5eeaa7e367059b2e4137
  | 6, 3, 1 => 0x2eaa7e367059b149aeaa7e367059b565037cbaeaa7e367059b40deeaa7e8c8d9b040cb97baa9f8d9c140cb9185eeaa7e36705032e4647c9aeab369f8d9032e5eeaa7e36705032e48c7ccaeaa7e36705032e5c00a7e36704b904c0b60029f8d9c140c9c04daeaa7e3670dc140cb97baa9f8d9c5705032e5eeaa7e36705032e4a970030abaa9f704b90d5b0abaa9f8d9c1398b97
  | 6, 3, 2 => 0xbaa9f8d9c140cb92c9eeab369f8d9c140c9c7baa9f8d9c140c9c04deeaa7e36705032e43e7002eaaea9f8d9c166db35baa9f8d9c140cb97baa9f90236705032e5eeaa7e36779c140cb97002eaa7e36704f62e5aeaa7e367051540cb97baa9f8d9c166cdc2e5f2ebaadca7dc140cb97002eab36366c1032e5b2ebfaeaa7e36705037002eaa7e367059b2e5aeaa7e36705032e4b37
  | 6, 3, 3 => 0x236705032e42404dafebaa9f8d9c16c1037baa9f8d9c16c19b40deeaa7e36705032e415700326baa9f8d9c166daeaa7e4f8d9c140cb97baa9f8d9c140cb9125efebaa9f8d9c140cd67cbaeaa7e36704e62e5eeaa7e36705102e4247baa9f9ea36705032e5c00baadca7e367059b6002eaa7e36749c140daeaa7e367059b40cd67baa9f8d9d6705032e5eeaa7e36704b904c0b7
  | 6, 3, 4 => 0xbaa9f8d9c1398d62e5eeaa7e367059b40c7a700326a7e366d9032e5800baa9f9e6367059b6
  | 7, 0, 0 => 0xbaa9f8d9c166d726baa9f8d9c140cb97baadca7e36705032e5eeaaea9f8d9c140cb97002eaa7e36705031e9aeaa7e367edc140cb97baa9fa5636705032e5eeaa7e508d9c140cb97baa9f8d9e3705032e5eeaa7e36705ab40cb97baa9f8d9c140cb92bdc00baa9f705032e4356baa9f8d9c140ce62e5c00baa36705032e4246baa9f8da25705032e5c00baa9f8d9c140c9c6
  | 7, 0, 1 => 0xbaa9f8d9c140cb90d5eeaa7e36705b640cb97baa9f8d9c140cdc2e5c00baa9f8d9c140cb96baacda7e36705032e5eeaa7e36705032e41370029f8d9c140cb904daeaa7e608d9c140cb97cceeaa7e36705032e5c00c2aeaa7e36704b96002eaa7e36704b919daeaac29f8d9c140cb97baa9f8d9c140cf92e5eeaa7e368adc140cb97bfaeaa7e36705032e5eeaa7e367059b40cb97
  | 7, 0, 2 => 0xbaa9f8d9c140cb9231eeaa7e8c8d9c140cb97baa9f8d9c140cb91e9eeaa7e36705b040cb97baa9f8d9c140cd62e5f2ebaa9f8d9c140cb97c2aeaa7e36705032e5eeaa7e36705032e4927baa9f8d9c140cb919dc00baa9f8d9c1398b96002eaa7e3640cb9125aeaa7e36705032e4867baa9f8d9c140cb9271eeaa7e36705032e4247002febaa9f8d9c140d800baa9f8d9c166d036
  | 7, 0, 3 => 0xbaa9f8d9c140cb9125c00baa9f8d9c166cb96
  | 8, 0, 0 => 0xbaa9f8d9c140cb96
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
  | 0, 0 => 0xff1c4ccc99000001c0c0c18000ff03c3c3870000003830306000ff0040c081000f0ffc03f800000fffc0007f00000003fffff
  | 0, 1 => 0xffbf3f7e00000ffbc3c7800000ffb3336600000ff80000000000fc3c3c7800000fc00000000000e3b3336600000e3800000
  | 0, 2 => 0x3f000003c387007000000c081fff0000003f80fff000000007f000ffffffffff000ffffc00000000f0003fff800000f003fc07f
  | 0, 3 => 0x3fc07fff800ffbf3f7eff800003f3f7efc000fc3c3c78fc000003c3c78e3800e3b33366e3800003333661c700000ccc99
  | 0, 4 => 0x70f00400001fff00ffc00000ffffffffffffffff00003ffffffff0000000000000f0003fff8000000003fff800000f003fc07f
  | 0, 5 => 0xff800ffbf3f7eff800ff80007efc000fc3c3c78fc000fc000078e3800e3b33366e3800e38000661c70f1c40001903f0f03c00007
  | 0, 6 => 0xfff0fffffffffffffffffffffffff0fffc0007ffff0000000000000ffffc000000000fffc000000000f003fc07f0000f0000007f
  | 0, 7 => 0xfc000fc3c3c78fc000fc003c00e3800e3803366e3800e3b33366e3800e38033001c7f01c400c8003ff003c00380007f000400080
  | 0, 8 => 0xffffc00000000f0ffc00000000f0003fff80000f000003f80ff800ff803f7eff800ffbf3f7eff800ff803f00fc000fc003c78
  | 0, 9 => 0xf00000c0800000f0000c07f0000f0000c001fffffffc03fffffff0fffffffffffffffffffffffff0ffc03f80fff0000000000
  | 0, 10 => 0xfffffffc0c0fffffff007fffff1c7ff004ccc9903fff0043c387007ffffffffff007ff0040c0810070000000000000ff00400000
  | 0, 11 => 0xe3800e3830366e380003b3336603800ffbf3f7e03800e3b3336603800038303060000003800000fffffffc0ff81000f00000ff80
  | 0, 12 => 0x3fff03c3c38703f000383030603f0000000000000ff03c00000000f00003c3800000f0003c07f0000f0003c007e3800e3833306
  | 0, 13 => 0x1c000fc3c3c781c0001c0c0c18000001c000000fffffffc3ff87000f00003ff80fffffffc3c3fffffff03ffffff03fffffffffff
  | 0, 14 => 0xff1c400000000f0000ccc800000f000cc07f0000f000cc019fc000fc0c3c18fc000fc0c0c78fc0001c3c3c781c000ffbf3f7e
  | 0, 15 => 0xfffffffccff99000f0000cff80fffffffccccfffffff1c7fffff1c7ffffffffff1c7ff1c4ccc991c7001c0c0c181c70000000000
  | 1, 0 => 0xe0000e3b33366e0000e0303060e00000000000000000e0000000000000030300000000003000601ffff1fcfcf9f1f8001f8f0f1e
  | 1, 1 => 0xe0000e03330660380003b3036600000e3b333660000000330066000000000000000000000000000000000330000e0000fc3c3c78
  | 1, 2 => 0x3300660000000000000e0000e03333600380003b3330600000e3b33366000000033330000000000000000000000000000
  | 1, 3 => 0xffbc3c7800000ff80000000000e3b3336600000e38000000000000000000e0000e033336600000003333660000000333300
  | 1, 4 => 0xe3b30000e0000e3b03060e0000e380000000000e3b0300000000e3b0006003800e3830306e3800e3803300e3800e3800066
  | 1, 5 => 0xe38000000000000000e3b33366e0000e3b3336000000e3b3330000000e3800000e0000e3b3306600000e3b3006600000e3800000
  | 1, 6 => 0xe3800e3b30066e3800e3b03060e3800e3800000e380000333366e380000333300e380000330066e3800e0303060e380003830306
  | 1, 7 => 0xfff00e3b33fe6fff00e3b3337fe38ffffffffffe3800ffbf3f7ee3800ffb33366e3800e3bfffffe3800e3b33366e3800e3b33300
  | 1, 8 => 0xfff00fff33366fff00e3bffffffff00e3b33366e3800e3bfffe6e3800e3bff37fff800ffbf3f7eff800e3bf3f7ee3f00e3b3f3e7
  | 1, 9 => 0xfff00e3b33366ff800ffb33f7eff800ffbf3f7eff800ffb33f66fff0ffff3337ffff00e3b33366ff800ffbf3f7eff800ffb3337e
  | 1, 10 => 0xfc3c3c7800000003c00780000000000000000000000000000000003c0000e3fffe3f3f3e7e3f00e3b33366ffff0fff33fe6
  | 1, 11 => 0xe0000e03c3c601c0001c3c3c1800000fc3c3c7800000003c3c0000000000000000000000000000e0000e03c30781c0001c3c0c78
  | 1, 12 => 0xfc3c3c7800000fc0000000000000000000e0000e03c3c7800000003c3c7800000003c3c0000000003c00780000000000000
  | 1, 13 => 0xe0000fc00000000000fc30300000000fc3000601c000fc0c0c18fc000fc003c00fc000fc00007800000ffb3336600000ff800000
  | 1, 14 => 0xe0000fc3c3c6000000fc3c3c0000000fc000000e0000fc3c307800000fc3c007800000fc00000000000fc3c0000e0000fc303060
  | 1, 15 => 0xfc000fc000000fc000003c3c78fc000003c3c00fc000003c0078fc000e0303060fc0001c0c0c18fc0000000000000000fc3c3c78
  | 2, 0 => 0xfc0fffffffffffc000ffbf3f7efc000ffbc3c78fc000fc3ffffffc000fc3c3c78fc000fc3c3c00fc000fc3c0078fc000fc303060
  | 2, 1 => 0xfff00fc3c3c78fc000fc3ffff8fc000fc3ffc7fff800ffbf3f7eff800fc3f3f7efc700fc3cfcf9fff00fc3c3ff8fff00fc3c3c7f
  | 2, 2 => 0xff800ffbf3f7eff800ffbc3f78fff0ffffc3c7ffff00fc3c3c78ff800ffbf3f7eff800ffbc3c7efff00fffc3c78fff00fc3fffff
  | 2, 3 => 0x330066000000000000000000003f0000fc7fffc7cfcf9fc700fc3c3c78ffff0fffc3ff8fff00fc3c3c78ff800ffbc3f7e
  | 2, 4 => 0xe3bc0078e3800e3b3336600000e3800000e3800e3bf336600000ffbf3f7e00000003f007e000000000000000000003c0078
  | 2, 5 => 0xfc000fc3c3c78fc000fc3c3c7800000fc33006600000fc000000fc000fc3f3c78e3800ffbf3f7ee3800e3bf337ee3800e3b33366
  | 2, 6 => 0xffbf3f7e00000003f3f00000000000000000000003c3c0000000003333000000000000000fc000ffbf3f7efc000fc3f3c7e
  | 2, 7 => 0xfc33330000000fc000000e3800ffbf3f7ee3800e3bf3f66e3800e3b3336600000e3bc3c00e3800e3b3336600000e3800000
  | 2, 8 => 0x3f007e00000003c3c7800000003333660000000000000fc000ffbf3f7efc000fc3f3f78fc000fc3c3c78fc000fc3c3c78
  | 2, 9 => 0xe3800e3bf3f7ee3800e3bf3f66e3800e3bf337e00000e3bc3c78e3800e3b3336600000e380000000000003f3f7e00000003f3f00
  | 2, 10 => 0xe38000000000000000000fc000fc3f3f7efc000fc3f3f78fc000fc3f3c7efc000fc3c3c7800000fc33336600000fc000000
  | 2, 11 => 0xe0000ffb030601c000ff8c0c1803800ff830306ff800ff803f00ff800ff80007e00000ffbf3f7e00000ff80000000000fc000000
  | 2, 12 => 0xe3800ffbf3f7ee3800ffb33366e3800ff800000e3800fc000000e3800e3b33366e38000000000000000ffb3330000000ffb30066
  | 2, 13 => 0xfc000ff800000fc000fc3c3c78fc000e3800000fc0000000000000000ffbc3c0000000ffbc0078ff800ffb33f66ff800ffb3337e
  | 2, 14 => 0xe3800ffbf336600000ffbf007e00000ff80000000000ffbf0000ff800ffbc3f78ff800ffbc3c7efc000ffbf3f7efc000ffbc3c78
  | 2, 15 => 0xe3800ffb3336600000ffbf3f0000000ff800000fc000ffbf3c7efc000ffbc3c78fc000ffbf3c78e3800ffbf337ee3800ffb33366
  | 3, 0 => 0xff800e3b33366ff80000000000fc000ffbf3f7ee3800ffbf3f7e00000ffbf3f7efc000ffbf3f78fc000ffbc3c78e3800ffbf3f66
  | 3, 1 => 0xff800003f3f7eff800fc3f3f78ff800e3bf3f66ff800003f3f00ff800fc3f3c7eff800e3bf337eff800003f007eff800fc3c3c78
  | 3, 2 => 0xff800ffbf3c7eff800ffbf337eff800ffbf007eff800ffbc3c78ff800ffb33366ff800ff800000ff800fc3f3f7eff800e3bf3f7e
  | 3, 3 => 0xfff00ffbf3ffefff00ffbf3f7fff8ffffffffffff800ffbfffffff800ffbf3f7eff800ffbf3f78ff800ffbf3f66ff800ffbf3f00
  | 3, 4 => 0xfff00ffbf3f7efff0fffff3f7ffff00ffbf3f7efff00ffff3f7efff00ffbffffffff00ffbf3f7eff800ffbffffeff800ffbfff7f
  | 3, 5 => 0x3fc07e00000003fc07800000003fc06600000003fc00000000000000000000000000000ffff0ffff3ffe
  | 3, 6 => 0x33006600000000000000000f003fc0000000f003f007e0000f003c00780000f003300660000f0000007f0000f00000000
  | 3, 7 => 0xf003f007e0000f003c00780000f003300660000f0000000000000003fc07e00000003fc00000000003f007e00000003c0078
  | 3, 8 => 0x7ff007fc0fffff0fffffc07ffff0f003fffff0000f003fffff000ffffffffff0000f003fffff0000f003fc07f0000f003fc000
  | 3, 9 => 0xe3800e3b3336600000e380000000000003ff36600000003ff300e000fe03ff07f0000f003ff07f1c7ff1c7fccff03fff03ffc3ff
  | 3, 10 => 0xe38000000000f003ff37f0000f003fc07f0000f003fc07fe3800e3bff37ee3800e3bff366e3800e3b3336600000e3bfc000
  | 3, 11 => 0xe3800e3b33366e3800000000000000fe3bfc07f0000f003fc07f00000e3800000e380fe3b33366e3800e3b333660000fe3800000
  | 3, 12 => 0xfc000fc3c3c7800000fc00000000000003ffc7800000003ffc00e380fe3bff37fe3800e3bff366e380f003fc07fe3800e3bf337e
  | 3, 13 => 0xfc0000000000f003ffc7f0000f003fc07f0000f003fc07ffc000fc3ffc7efc000fc3ffc78fc000fc3c3c7800000fc3fc000
  | 3, 14 => 0xfc000fc3c3c78fc000000000000000ffc3fc07f0000f003fc07f00000fc000000fc00ffc3c3c78fc000fc3c3c780000ffc000000
  | 3, 15 => 0x3fff7efc000fc3fff78e3800e3bfff6600000003fff00fc00ffc3ffc7ffc000fc3ffc78fc00f003fc07ffc000fc3f3c7e
  | 4, 0 => 0xe3800ffbff36600000ffbfc000ff800ffbf3f7efc000ffbc3c78e3800ffb3336600000ff800000fc000fc3fff7ee3800e3bfff7e
  | 4, 1 => 0xf003fff7f0000f003fc07f0000f003ffc7f0000f003ff37f0000f003fc07fff800ffbfff7eff800ffbf3f7efc000ffbffc78
  | 4, 2 => 0xf003fc07f00000ff800000ff80fffbf3f7eff800ffbf3f7efc000ffbc3c78e3800ffb333660000fff80000000000ff800000
  | 4, 3 => 0xff800fc3c3c78ff800e3b33366ff80000000000fc00fffbffc7ffc000ffbc3c78e380fffbff37fe3800ffb333660000fffbfc07f
  | 4, 4 => 0xf000333300000f000003f80000f0000000000000000000000ff80fffbfff7fff800ffbfff7eff80f003fc07fff800ffbf3f7e
  | 4, 5 => 0x3fc00000000003f3f0000000003c3c0000000003333000000000000000000f0003fc000000f0003f3f00000f0003c3c00
  | 4, 6 => 0xf0003fffff000f0003fff80000f0003fc000000f0003f3f00000f0003c3c00000f000333300000f00000000000000003fff00
  | 4, 7 => 0xf0003fffe01c7ff1c7fff9903fff03ffff87007ff007fff81ffff0ffffff80ffff0003fffff000f0003fffff000ffffffffff
  | 4, 8 => 0xe38f0e3b33366e3800e3b33366000f0e380000000000e3800000000f0003fffe6000f0003fff80000f0003fff80e00f0e03fffe0
  | 4, 9 => 0xe38f0003fff80e3800e3bff366e3800e3bf3f66e3800e3b33366e380000000000000f0e3bfff80000f0003fff8000000e3800000
  | 4, 10 => 0xfc0f0fc3c3c78fc000fc3c3c78000f0fc00000000000fc000000000f0003ffff8000f0003fff80000f0003fff80e38f0e3bfffe6
  | 4, 11 => 0xfc0f0003fff80fc000fc3ffc78fc000fc3f3f78fc000fc3c3c78fc00000000000000f0fc3fff80000f0003fff8000000fc000000
  | 4, 12 => 0xf0ff80000000000ff800000000f0003ffffe000f0003fff80000f0003ffff8000f0003fffe6000f0003fff80fc0f0fc3ffff8
  | 4, 13 => 0xe3800ffb33366000f0ffbfff80000f0003fff8000000ff800000ff8f0ffbf3f7eff800ffbf3f7efc000ffbc3c78e3800ffb33366
  | 4, 14 => 0xff800ffbfff7eff800ffbf3f7eff800fc3c3c78ff800e3b33366ff80000000000fc0f0ffbffff8fc000ffbc3c78e38f0ffbfffe6
  | 4, 15 => 0xff003fff80000f0003fff80000ff003fc07f0000f003fc07f000ff00000000ff8f0ffbffffeff8f0003fff80
  | 5, 0 => 0xf003fff7f00000003fff7e0000f003ffc7f0000f003ff37f0000f003fc07f00000003f3f7e00000003c3c780000000333366
  | 5, 1 => 0xe38ffe3bfffffe3800e3bf3f7ee3800e3b33366000ff003fffff000f0003ffffe000f0003ffff8000f0003fffe6000f0003fff80
  | 5, 2 => 0xfc00000000000e38000000000000000000ff8ffffbfffffff800ffbf3f7efc0fffc3ffffffc000fc3f3f7efc000fc3c3c78
  | 5, 3 => 0xffffc00000000ff00000000000f0ff800000000f0000000000000fff80000000000ff8000000000f0000000000000ff800000
  | 5, 4 => 0xffffc00000e00fffff030601c7ffffcccc9903fffffc3c387007ffffc0c081fffffffc03f80fffffffc0007f000ffffffffff
  | 5, 5 => 0xe38ffffc00000e3800ffb33366e3800fc303060e3800e3b33366e380000000000000fffff33300000ffffc00000000fffff30066
  | 5, 6 => 0xfc000fc3c3c78fc000e3b03060fc00000000000000fffffc3c00000ffffc00000000fffffc0078000ffffc00000e38fffff33366
  | 5, 7 => 0xff80000000000000ffffff3f00000ffffc00000000ffffff007e000ffffc00000fc0fffffc3c78fc0ffffc00000fc000ffbc3c78
  | 5, 8 => 0xffffffc000000ffffc00000ff8ffffff3f7eff8ffffc00000ff800ffbf3f7eff800fc3c3c78ff800e3b33366
  | 5, 9 => 0xe3800ffbf337ee3800e3b33366000ffffffc07f000ffffc000000000f003fc07f00000ffbf007e00000fc3c007800000e3b30066
  | 5, 10 => 0xe3b333000000000000000ff8ffffffff7fff800ffbf3f7efc0fffffffc7ffc000ffbf3c7efc000fc3c3c78e38fffffff37f
  | 5, 11 => 0xe38ffffffffe6e3800ffbf3f66e3800e3b33366000ffffffff80000ffffc00000000f0003fff8000000ffbf3f0000000fc3c3c00
  | 5, 12 => 0xf0003fff800000f003fc07f0000000000000ff8fffffffffeff800ffbf3f7efc0fffffffff8fc000ffbf3f78fc000fc3c3c78
  | 5, 13 => 0xfff0003830306fffff0040c081ffff0ffc03f80fff0fffc0007ffff00003ffffffff0000000000000ffffffffff000ffffc00000
  | 5, 14 => 0xfff0000333300fff0000000000fff0000330066fff0000000000fff00e0303060fffff1c4ccc99fff001c0c0c18fffff03c3c387
  | 5, 15 => 0xfff00e3bffffffff00e3b33366fff00e3b33300fff00e3b30066fff00e3b03060fff00e3800000fff0000333366fff0000000000
  | 6, 0 => 0xfff00fc303060fff00fc000000fff00003c3c78fff0000000000fff00003c3c00fff0000000000fff00003c0078fff0000000000
  | 6, 1 => 0xfff00fc3f3c7efff00e3bf337efff00003f007efff0000000000fff00fc3ffffffff00fc3c3c78fff00fc3c3c00fff00fc3c0078
  | 6, 2 => 0xfff00fc3f3f7efff00e3bf3f7efff00003f3f7efff0000000000fff00fc3f3f78fff00e3bf3f66fff00003f3f00fff0000000000
  | 6, 3 => 0xfff00ffbf3f66fff00ffbf3f00fff00ffbf3c7efff00ffbf337efff00ffbf007efff00ffbc3c78fff00ffb33366fff00ff800000
  | 6, 4 => 0xfff00e3bff366fff0f003fc07ffff0f00000000fff00003fc000fff0000000000fff00ffbffffffff00ffbf3f7efff00ffbf3f78
  | 6, 5 => 0xffff0e3bfffe6ffff0003fff80ffff000000000fff0fffbfff7ffff00ffbfff7efff0ffc3ffc7ffff00fc3ffc78fff0fe3bff37f
  | 6, 6 => 0xfffffffffc07ffffffffff3f7effffffffc3c78ffffffff33366fffffffc00000fffff003fffffffff0ffbffffeffff0fc3ffff8
  | 6, 7 => 0xfffffffffff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x660c044408000220c0404080005501814102000110181010200044000040000003049001500000032480002a0000000000000
  | 0, 1 => 0x336d95152a000336d95152a000336d95152a000336d95152a000226c141428000226c14142800011619111220001161911122
  | 0, 2 => 0x1b000002828500300000080814920000002a802490000000055000776d95552a000776d95552a0007449155500000472495402a
  | 0, 3 => 0x24900002a80556d8336dbf3f7e6d800002a2a546c0226c3c3c786c000002828506181161b3336661800002222440c30000088891
  | 0, 4 => 0x5080040000192400924000006db776dbfffff6db00002aaad56db00002aaad549274493fff8049200002aaa802494724bfc07f
  | 0, 5 => 0xb6833ff95157eb6803b680007eb4022fc141478b4002b4000078a2811e3911166a2801a28000661450a1440001902d0902c00007
  | 0, 6 => 0xfff0bb6eaaaffb6d7fffd5557fb6d0bb6c0007fb6d08924000559247fffd5552a9240bb6c0002a2494f2495407f2490b2480007f
  | 0, 7 => 0xd8022fc143c28d8020d8003c00e3811e3803366c3011e3913322c3010c3003300186a018400c8003690034003800068000400080
  | 0, 8 => 0x924f7ffd5552a924b0db401500492f449157f80492b049003f80ff833ff803f7edb033ff953f2adb030db003f00fc022fc003c78
  | 0, 9 => 0x2c40000c0802494f2480c07f0014c0000c001fffbbffc03ffffffb0db6abfd5db6f7ffd57faadb6b0db403f80db68092402a80
  | 0, 10 => 0xb6fcfb6c0c0ff6dfcc006aead50c7cc0048c89101fcc0042c285007ff6dd5d5ab007cc0040c0810078800408081004cc00404000
  | 0, 11 => 0xa3811a38303666381103a32346038336f97172e038116393132603811038303060201103810102db7fcdb40ff81492f44900ff80
  | 0, 12 => 0x3fdd03c3c38703f9903c3838703f8802428285024dd03c14102012d40103c3802494f2483c07f0094d0083c007c3811c3833306
  | 0, 13 => 0x1c0227c1c1c381c0221c0c0c18100221c040408dbffddbc3ff87492f44903ff80b7fdfb7c3c3ff6ffdd03ebebd703fff6fd7d7af
  | 0, 14 => 0x104ee1c444408082e4080ccc802494f248cc07f0414e040cc019dc022dc0c3c18bc022bc0c0c787c0221c2c2c581c0337d9d1d3a
  | 0, 15 => 0xdf7fedf4cff99492f4490cff80befefbeccccff7dfee1c6eeedd1c7ff7dddddbb1c7ee1c4ccc991c7aa1c4c8c991c78810488891
  | 1, 0 => 0xe0011e1b13162e0000e0303060e00008020204080000e0101020400004030300020000203000601ffff1fcfcf9f1f8331f8f0f1e
  | 1, 1 => 0xe0801e0b330662381123b303662081161b311662080120b30066208000022004400001209100220000000330000e0022ec343468
  | 1, 2 => 0x2081161b311660001161911122e1010e13333604381143b333064101161b33322410104133330041000002222000001041111100
  | 1, 3 => 0x82033ef95152a82033ef95152a82011e391112282011e39111228200082000000e1811e1b333666181161b333664101161b33322
  | 1, 4 => 0x82011e3b31122e2011e3b13162e2011e3b13162c2011e3b13122a2011e3b1116283811e3931326c3011e3913322a2811e3911166
  | 1, 5 => 0xe380082222244e3811e3b33366e3011e3b33362c3011e3b33322c3011e3b33322e2811e3b33166a2811e3b31166a2811e3b31166
  | 1, 6 => 0xe3811e3b33366e3811e3b33366e3811e3b33366e3811e3b33366e3810c3333344e3801a2b32266e3800e2323264e381183a32346
  | 1, 7 => 0xeba11e3b33be6e7911e3b33377e3877efb7776ee3833efb7376ee3833efb7376ee3811e3b33366e3811e3b33366e3811e3b33366
  | 1, 8 => 0xf3c11f3f33366efb11e3bbbbf7efb11e3bbbbf7eba11e3bbbbe6e7911e3bbb377ef833efbf3f7eef811e3bb3b76e3b11e3b3b3e7
  | 1, 9 => 0xfbe91f3f33be6ff833ffb33f7efb833ffb73f6efb831fbb33f66f7d1bf7f3337ff7d19f3f33377f7833ffb7377ef7813f7b3337e
  | 1, 10 => 0x240226c3c147824002243c00782400000280050000022414002800000003c0000e3fdde3f3f3e7e3f99e3f3b3e7fbeb1fbf33fe6
  | 1, 11 => 0xe8020e83c3c605c0225c3c3c18480226c3c3c2848020483c3c0048000002828000002048141400e4002e43c30783c0223c3c0c78
  | 1, 12 => 0x90022fc14142890022fc1414289000090000000ec022ec3c3c786c0226c3c3c78480226c3c3c28240226c3c1478000226c141428
  | 1, 13 => 0xf0022fc343468d0022fc343428b0022fc3414689c022fc1c1c38d8022fc143c28b4022fc14147890033fd95152a90033fd95152a
  | 1, 14 => 0xf8022fc3c3c68d8022fc3c3c28d8022fc3c3c28f4022fc3c3478b4022fc3c1478b4022fc3c147890022fc3c1428f0022fc343468
  | 1, 15 => 0xfc022fc3c3c78fc022fc3c3c78fc020d83c3c50fc002b43c2878fc000f0383870fc0229c2c2c58fc00090282850fc022fc3c3c78
  | 2, 0 => 0xfc077fdbd7d7afc033fdbd3d7afc033fdbd3d7afc022fc3c3c78fc022fc3c3c78fc022fc3c3c78fc022fc3c3c78fc022fc3c3c78
  | 2, 1 => 0xfdb22fc3ebefdfd222fc3ebef8fc922fc3ebc7dfd833fdbf3f7efd822fc3e3e7cfc322fc3cbcf9fd222fc3c3ef8fc922fc3c3c7d
  | 2, 2 => 0xff033ffbd3f7aff032ff3c3f78fed2bfefc3c7ffed2afe7c3c7dfe833ffbd3d7efe823febc3c7efe422fe7c3c78fdb22fc3ebefd
  | 2, 3 => 0x2080324b7006e000032495002a00000003f0000fc7eefc7cfcf9fc7aafc7cbcf9ff6b2ff7c3ff8ff6a2fe7c3ef8ff833ffbc3f7e
  | 2, 4 => 0xa6013e7bd117ae3813e7b7336e82013e795112ae3811e3bf3366248336dbf157e2480324bf007e24800002a00542400324bd007a
  | 2, 5 => 0xfc822fc3e3c7cfc023fcbd3c7ab0823fcb7146e90023fc95142afc022fc3f3c78e7833efbf377ee7813e7bf337ee7811e3bb3376
  | 2, 6 => 0x490336dbf3f2a49030493f3f0049000002a2a0048030493d3d0041030493737000003049151500fc833fdbf3d7efc823fcbf3c7e
  | 2, 7 => 0xd1032fd37372890032fd151528eb833efbf3f6eeb831ebbf3f66eb811e3bb3b66ca031ebbd3d22e3831ebb7376682031eb951522
  | 2, 8 => 0x248336dbf157e6c0336dbd3d7a618336db7376e000336d95152afd033fdbf3f7afd032fd3f3f78fd022fc3e3e78fc032fd3d3d78
  | 2, 9 => 0xef833efbf3f7eeb833efbf3f6ee7833efbf377eee033efbd3d7ae3833efb7376e82033ef95152a6d8336dbf3f7e490336dbf3f2a
  | 2, 10 => 0x92011f39111229200092000000fd833fdbf3f7efd033fdbf3f7afc833fdbf3d7efc033fdbd3d7af1833fdb7376e90033fd95152a
  | 2, 11 => 0xf2033ffb5356a9e033ff9d1d3a93833ff97172edb033ff953f2ab6833ff95157e92033ff95152a92033ff95152a92022fe141428
  | 2, 12 => 0xf3833ffb7376ef3833ffb7376ef3833ffb7376ef3822fe36366cf3811f3b33366f380092222244d3033ffb7372ab2833ffb7156e
  | 2, 13 => 0xfe033ffbd3d7afe022fe3c3c78fe011f3b93972fe00092282850da033ffbd3d2ab6033ffbd157afb833ffb73f6ef7833ffb7377e
  | 2, 14 => 0xf3833ffbf376eb6833ffbf157eb6833ffbf157e92033ffbf152aff033ffbd3f7afe833ffbd3d7efe033ffbd3d7afe033ffbd3d7a
  | 2, 15 => 0xfb833ffbf3f6edb033ffbf3f2adb033ffbf3f2afe833ffbf3d7efe833ffbf3d7efe033ffbf3d7af7833ffbf377ef7833ffbf377e
  | 3, 0 => 0xff811f3bb3b76ff800922a2a54ff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff033ffbf3f7aff033ffbf3f7afb833ffbf3f6e
  | 3, 1 => 0xff833ffbf3f7eff832ff3f3f7cff831fbbf3f76ff830db3f3f54ff823febf3e7eff813f7bf3b7eff803b6bf2a7eff822fe3e3e7c
  | 3, 2 => 0xff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7e
  | 3, 3 => 0xffa33ffbf3ffeff933ffbf3f7fff877ffbf7f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7eff833ffbf3f7e
  | 3, 4 => 0xffeb3ffff3ffeffd3bffff3f7fffd3bffff3f7fffc33ffff3f7effb33ffbfbfffffb33ffbfbfffffa33ffbfbffeff933ffbfbf7f
  | 3, 5 => 0x8000000002484724bfc07e24046243fc0782084520bfc06600044003fc00000000002a80000004400154000ffeb3ffff3ffe
  | 3, 6 => 0x2490920bb807724908002a80550004f24bfc02a2484f24bf407e2404f24bd407a2084f24b7406e2494f2495407f0004f2495402a
  | 3, 7 => 0x2494f24bfc07f2494f24bfc07f2494f24bfc07f2494f24bfc07f2494f24bfc07f2494c003fc0552490b24bf807f2490a243e807d
  | 3, 8 => 0x24fcf24ffc0ffb6d4fb6ffc07f6db4f24bfeaff6db4f24bfeaff2497f6dbfd57f2494f24bfc07f2494f24bfc07f2494f24bfc07f
  | 3, 9 => 0xe3855e3b7736682055e39551226185561bff36641054413ff300e494fe4bff07f6494f64bff07f3cfef3cffccff27fdf27ffc3ff
  | 3, 10 => 0x82019e39111226595f65bff37f6594f24bfe27f2495f65bfd17fe7857e7bff37ee3855e3bff366e3811e3bbb36682055e3bfd122
  | 3, 11 => 0xe7919e3bbb377e7908822aa255a695fe7bfd17fa694fa6bfc07fa6919e3bb9177e385fe7b7736ee3819e3b333668205fe795512a
  | 3, 12 => 0xfc066fc3d7c7890066fc1554286c0666c3ffc7848064483ffc00e795fe7bff37fe795de3bff377e794fa6bfe27fe791be7bfb37f
  | 3, 13 => 0x9002afc1414286c96f6cbffc7f6c94f24bfe87f2496f6cbfd47ffc867fcbffc7efc066fc3ffc78fc022fc3ebc7890066fc3fd428
  | 3, 14 => 0xfc92afc3ebc7dfc908902aa855b496ffcbfd47fb494fb4bfc07fb492afc3e947dfc06ffcbd7c7afc02afc3c3c789006ffc95542a
  | 3, 15 => 0x6d8776dbfff7efd076fd3fff78eb875ebbfff6649074493fff00fc96ffcbffc7ffc96efc3ffc7dfc94fb4bfe87ffc92bfcbfbc7f
  | 4, 0 => 0xf3877ffbff76e92077ffbfd52aff877ffbf7f7efe077ffbd7d7af3877ffb7776e92077ff95552afd877fdbfff7eef877efbfff7e
  | 4, 1 => 0x6d97f6dbfff7f6d94f24bfea7f6c97f6dbffd7f6597f6dbff77f2497f6dbfd57fff877ffbfff7eff833ffbfbf7efe077ffbffd7a
  | 4, 2 => 0xb694fb6bfc07fb693bffbf957fff87fffbf7f7eff83bffbf3f7efe03bffbd3d7af383bffb7376e9207fff95552a9203bff95152a
  | 4, 3 => 0xff92afe3ebe7dff919f3bbbb77ff908922aaa55fe97fffbffd7ffe93bffbfbd7ff797fffbff77ff793bffbfb77fb697fffbfd57f
  | 4, 4 => 0x410f449377700492f449157f80000f4491555000008000000000ff97fffbfff7fff97fffbfff7fff94fb6bfea7fff93bffbfbf7f
  | 4, 5 => 0x492c4003fea80492b0493fbf80492a0483ebe8049290413bbb8049280002aaa80000f4493fd500490f4493f7f00480f4493d7d00
  | 4, 6 => 0x492f4493fff80492f4493fff80492f4493fff80492f4493fff80492f4493fff80492f4493fff80492f4493fff80492f4493fff80
  | 4, 7 => 0x692f4693fffe05d7fe5d7fff994bffd4bffff87497fc497fff81db6f4db7fff806dbf4493fffd56dbf4493fffd5492f76dbfffaa
  | 4, 8 => 0xe38f5ebb77766e3891e3b33366820f5eb95552282091e391112269af569bfffe669af4493fffc4492f569bfffa2e92f4e93fffe0
  | 4, 9 => 0xebaf4cb3fffc4ebad5e3bffbe6ebab1ebbfbfe6eba91e3bbbbe6eba80822aaac4cb2f5ebbfffa2cb2f4cb3fff80cb291e3bbbba2
  | 4, 10 => 0xfc0f6fd3d7d78fc0a2fc3c3c78900f6fd155528900a2fc1414286d2f66d3ffff86d2f4493fffd0492f66d3fffa8ebaf5ebbfffe6
  | 4, 11 => 0xfd2f4d93fffd0fd2e6fc3ffef8fd2b2fd3fbff8fd2a2fc3ebef8fd280902aaad0d92f6fd3fffa8d92f4d93fff80d92a2fc3ebea8
  | 4, 12 => 0x920f7ff95552a920b3ff95152a6daf76dbffffe6daf4493fffd46d2f76dbffffa69af76dbfffee492f76dbfffaafd2f6fd3ffff8
  | 4, 13 => 0xfbab3ffbfbfeedb2f7ffbfffaadb2f4db3fff80db2b3ffbfbfaaff8f7ffbf7f7eff8b3ffbf3f7efe0b3ffbd3d7af38b3ffb7376e
  | 4, 14 => 0xffaf7ffbffffeffab3ffbfbffeffaa2fe3ebefcffa91f3bbbbf6ffa80922aaad4ff2f7ffbffffaff2b3ffbfbffafbaf7ffbfffee
  | 4, 15 => 0x6db88002aaad5492ff6dbfffaa492fc493fff80249ff6dbfd57f249cf24bfc07f000ff6d95552affaf7ffbffffeffaf4db3fffd4
  | 5, 0 => 0x6dbff6dbfffff6dbff6dbfffff6dbef6cbffeff6dbdf65bffbff6dbcf24bfeaff6dbbb6dbfbfff6dbaa6c3ebefd6db9961bbbbf7
  | 5, 1 => 0xefbffefbfffffefbbbefbfbfffefb99e3bbbbf76dbff6dbfffff6dbff6dbfffff6dbfe6d3ffffd6dbfd69bffff76dbfc493fffd5
  | 5, 2 => 0x924aafe54142892499f3d111229248892400000ffbffffbfffffffbbbffbfbffffdbfffdbffffffdbbbfdbfbffffdbaafc3ebefd
  | 5, 3 => 0x924ffffd5552a924ffffd5552a924ffffd5552a924fcdb555500924ffffd5552a924ffffd5552a924cfb6d5402a924bbffd5152a
  | 5, 4 => 0xb2cfffff7556ef24fffff5756a9e7ffffddddbb93fffffd7d7af927ffffd5d5abdb6ffffd57faab6dffffd5557f924ffffd5552a
  | 5, 5 => 0xf3cfffff7776ef3cbbfff7376ef3caafe76366cf3c99f3f33366f3c8892622244d34fffff7772ad34fffff7772ab2cfffff7556e
  | 5, 6 => 0xfe4aafe7c3c78fe499f3f93972fe48892682850da4fffffd7d2ada4fffffd7d2ab64fffffd557ab64fffffd557af3cfffff7776e
  | 5, 7 => 0xffc88926a2a54db4ffffff7f2adb4ffffff7f2ab6cffffff557eb6cffffff557efe4fffffd7d7afe4fffffd7d7afe4bbfffd3d7a
  | 5, 8 => 0xb6d88926a8055924ffffffd52a924ffffffd52affcffffff7f7effcffffff7f7effcbbffff3f7effcaafe7e3e7cffc99f3fb3b76
  | 5, 9 => 0xf7dbbffffb77ff7d99f3fbb377b6dffffffd57fb6dffffffd57fb6dcfb6ffc07fb6dbbffff957fb6daafe7e947db6d99f3fb9177
  | 5, 10 => 0xdb699f3fbbba2db688926aaa80ffdffffffff7fffdbbffffbf7ffedfffffffd7ffedbbffffbd7ffedaafe7ebc7df7dfffffff77f
  | 5, 11 => 0xfbeffffffffeefbebbffffbfeefbe99f3fbbbe6db6ffffffffaadb6ffffffffaadb6fcdb7fff80db6bbffffbfaadb6aafe7ebea8
  | 5, 12 => 0xffffcdb7fffd5fffcfb6ffeafffff88926aaad5ffefffffffffeffebbffffbffeff6fffffffffaff6bbffffbffaff6aafe7ebef8
  | 5, 13 => 0xfff9993ebabd7fffcc926aead5fffb8db6abfd5fff8bb6eaaafffff88926aaad5fff88926aaad5ffffffffffffffffffffffffff
  | 5, 14 => 0xfff98d37bbbd5fff98d37bbbd5fff89b2fbaaf7fff89b2fbaaf7fff88f27abaf5fffee9e6eeeddfffaa9e6eaeddfffdd93ebebd7
  | 5, 15 => 0xfff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7fff99f3fbbbf7
  | 6, 0 => 0xfffaafe7ebefdfffaafe7ebefdfffaafe7ebefdfffaafe7ebefdfffa8da7ebed5fffa8da7ebed5fff8ab67eaafdfff8ab67eaafd
  | 6, 1 => 0xfffabfeffbefffff9bf7ffbbfffff8bb6ffaafffff8bb6ffaafffffaafe7ebefdfffaafe7ebefdfffaafe7ebefdfffaafe7ebefd
  | 6, 2 => 0xfffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbffffffbaff7fbffdfffb9fbffbff7fffb8db7fbfd5fffb8db7fbfd5
  | 6, 3 => 0xfffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbffffffbbffffbfff
  | 6, 4 => 0xfffddf3fffbf7fffcfb6ffeafffffcfb6ffeafffffcc927fead5fffcc927fead5fffbbffffbffffffbbffffbffffffbbffffbfff
  | 6, 5 => 0xffffdfbfffff7ffffcdb7fffd5ffffcdb7fffd5fffffffffffffffffffffffffffffeffefffefffffeefe7ffefdfffdff7fffbff
  | 6, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff7ffffd
  | 6, 7 => 0xfffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 825 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 825 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 825 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 825 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 6 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := z2_b0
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
private theorem z3_c2 : span (Z 3) 11 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 75 → Z 3 i = true := span_ok z3_c2
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 75 → Z 3 i = true := range_split z3_m0_0 z3_b2
private theorem z3 : ∀ i, 0 ≤ i → i < 75 → Z 3 i = true := z3_m1_0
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
private theorem z4_c21 : span (Z 4) 12 672 = true := by decide +kernel
private theorem z4_b21 : ∀ i, 672 ≤ i → i < 684 → Z 4 i = true := span_ok z4_c21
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
private theorem z4_m0_10 : ∀ i, 640 ≤ i → i < 684 → Z 4 i = true := range_split z4_b20 z4_b21
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 684 → Z 4 i = true := range_split z4_m1_4 z4_m0_10
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 684 → Z 4 i = true := range_split z4_m3_0 z4_m2_2
private theorem z4 : ∀ i, 0 ≤ i → i < 684 → Z 4 i = true := z4_m4_0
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
private theorem z5_c51 : span (Z 5) 20 1632 = true := by decide +kernel
private theorem z5_b51 : ∀ i, 1632 ≤ i → i < 1652 → Z 5 i = true := span_ok z5_c51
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
private theorem z5_m0_25 : ∀ i, 1600 ≤ i → i < 1652 → Z 5 i = true := range_split z5_b50 z5_b51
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
private theorem z5_m1_12 : ∀ i, 1536 ≤ i → i < 1652 → Z 5 i = true := range_split z5_m0_24 z5_m0_25
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 1652 → Z 5 i = true := range_split z5_m3_2 z5_m1_12
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1652 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5 : ∀ i, 0 ≤ i → i < 1652 → Z 5 i = true := z5_m5_0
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
private theorem z6_c26 : span (Z 6) 4 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 836 → Z 6 i = true := span_ok z6_c26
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 836 → Z 6 i = true := range_split z6_m0_12 z6_b26
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 836 → Z 6 i = true := range_split z6_m2_2 z6_m1_6
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 836 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 836 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 18 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 50 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744009266167808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009266167808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744009266167808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (21 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (21 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108319__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744009266167808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744009266167808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108319__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108319__k10

theorem PEqualNP.Outside.V_meta_108319__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732167855113360530326293577728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108319__k10.Seven.upper, PEqualNP.Outside.V_meta_108319__k10.Seven.lower⟩
