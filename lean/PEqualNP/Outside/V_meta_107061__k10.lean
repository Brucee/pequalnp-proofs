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

namespace PEqualNP.Outside.V_meta_107061__k10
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
def goal_63 : Nat := 0xfc88a000c0000000fc88a000c0000000fc88a000c0000000fc88a000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (15, 31), (15, 47), (19, 51), (22, 30), (23, 31), (23, 55), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (35, 51), (37, 45), (39, 47), (39, 55), (41, 45), (42, 58), (43, 47), (43, 59), (44, 45), (44, 60), (46, 47), (46, 62), (49, 51), (50, 51), (50, 58), (52, 60), (53, 55), (53, 61), (54, 55), (54, 62), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [13, 14, 15, 15, 19, 22, 23, 23, 26, 26, 27, 27, 28, 28, 29, 29, 35, 37, 39, 39, 41, 42, 43, 43, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57]
def r2sG : List Nat := [45, 30, 31, 47, 51, 30, 31, 55, 30, 58, 31, 59, 30, 60, 31, 61, 51, 45, 47, 55, 45, 58, 47, 59, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 6
  | 3 => 42
  | 4 => 385
  | 5 => 923
  | 6 => 643
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb89f4edeb28467376a50e8fd4553dfe73af4e94e0e68fa26
  | 3, 0 => 0xe5d5bf7cde93cd83dbfd14c5d9209d20d8fa9f7ad638b284d3a10fa7c6bbb9d4bc5cc33bba14022cb87b5351b00c2a06ad50a5c7aa9d0a1b9ce135d49bd690f99b33702396b8dc9896604f499516f9168901b9b188539cb185840c727b7f86176b74678f6a2ced7061d24a075c75ca8954adb79a53c6a7c94d882b18421c7fb53af4e94e3a7860723a0728cb334c07dd3220a15b288b220226784e9514634228057841e80091379a
  | 4, 0 => 0x24f4f06e24679057244582e723f12f362345b60723405e48229d52e62249b8ef215aa34421394d8b1fe64ee51fc611111e5d289f1d3e6ae61caa710f1c6103031b8c0f311b862eae1ab051e01a8608851a026e1519cf066a1820b68517c9b03c178c6b57170a0ac61689c86e168349f8167ed30316124009156d619e1557e3761466649213a7b7b6122080bc11e6601111d0c51f10d76d95109006b1104f0ba20f7ee0e70bf6c5410bd01d500ad06f920aac0aa70a69939e09bb769e096b8ba80874a7d60820d28f075095a10730031c06ebe65f068823b406624d3105eb430405085c3b04bcc705041930c104149d9e0394f2be035c1d4601bf4c60007c54ae
  | 4, 1 => 0x4c5ea2564b443fc94a9b4ee7494173f04902756d48a4a787483f70e0480b48c1479de19f47541b0c470625e4457fa444456701af44f920b34447ae56438b89534199b2c6418de9ad4109f2893f94dbb43e2851e83e09d4743dd729ca3d6a6bde3d2cd9cb3cb47fc93c753dcd3b9dfcb83b821b443a749ef03a22e92939e32d3e397d5ece393069fe392a897b37e4f9b536f2b2c235c6986c35a1f655358d0fc734be92c433ec01c033e28fdf33b69ad63298c17d3222600d31fca5ce31d7d84f31b5bc2b3187a834317403f3305b2ffa3017702f2f6502f12ca09de62b004cba2a8dbb5e2a09e528291d4eae27076fdd26f82f2226ba2bb526a35389261902a3
  | 4, 2 => 0x7c79595f7bd020b97b6eade4799791647957b42877f0379277665f0577548e0476c6b15f767ce234764bc4a776100e1875f7be5475c018ee74851ef87477ff1072764bc6720dc7a971b5ca4571aedac070b8589970a189656f9446646f69e3be6f0007fd6e8685166e83bc736e286dbc6bd8a38169feb88268adf371688b61db673d996967191050670058f9665e121c65d6d85565afa38e643fcd6b63a402236300ab96629d7b8061a960bc60e58a9560d888486055d6fa5f5711f95f32447a5eb419c95a88770d5a08481d578b2d965719759056c0c56856945569564761e15508e99454c2fae25403ad265089ddff4ffbd40a4e8535de4dbdb3e24da79722
  | 4, 3 => 0xa9d19a70a9cb7ddda7e02882a7d19724a7aff88fa6da82a0a5f2651aa470d0c9a46978a9a337b56ca3155bfc9f5419ef9f275c559ebb52c59e7145bc9d53e8cb9bb0915a9b6677679ae5f5dc9917359e98fed1379846ed1897ad74649792426596b8dc98963c53bc95cb1c1595b0f96c9594925f94b6c2be949f4063944b0e8a93fb258a92d481c7928fa64b9287d9529264db46925df52d903d0ac7902950188f4092e28d61a56a8d278fcb8c4b3e8e8bb39c738b4465568a88da658a1793d88901b9b1888530d58809c1d485935a9f853cc14a84bd6b1d84026ce983cfbff483ac1cfc83a99cab830f210c82f7025281e428387fc23f3f7f7cdd5f7cba0ce1
  | 4, 4 => 0xda69d4acd9600c13d7fdfcf0d75bc975d64dcfa5d5e3bb4cd52e81b6d4bf2192d28c9502d156546ed010fbeace57afcfcd47fa46cc2d0efbcbce2cd8c9b671b8c98c567ac8a257a3c81d9af4c77cdcc6c62aa338c4ef6c93c4379ff6c3fa5114c396bfe7c38459a2c361bfe4c222749dc06af28dc05f6ee4bf3e23b6bf23eb71be8d7509be63ad04bd982c02bd8b47a9bc5cc33bba59a223b98137f2b839bdd3b721c3dfb70acafeb6b9c005b5d4e474b5a4e6efb4e83a35b4b3e1cab3b1f9a1b3a8acfeb368a400b2fcf603b2cc4cb8b04ef984b0365422afdf1a6aafa7c44faf8a9b13af305099ae658852ade16594ac7643fdabb760fdab4ec065a9f2fbef
  | 4, 5 => 0xfffb6142ff7979cffeaef001fe18fa69fd6ea8f9fce76004fce1adb8fb0992f0f9cfa68ff8c1d782f79a8443f709db77f6f7636df656b6f3f64d4a77f5da8c4ef54883d2f52fc760f4138939f3f22a72f263cc81f2266fdcf1d13977ef2a7141ed90dbd9ed3eabf4ecdc417ceccdaf69ec7bb9daebc7c92beaee0637ead2d438e9d6226ae9c470f2e9404086e85d6ae5e764016ee7186c38e7134e78e6c0bae8e6236878e5854bd2e4c5acfbe491f84be4478808e434a0eae33a23f4e323c979e2b4f8a8e2920522e1fdca60e147ffbce0349c26dfb874c1df5a1e35ddefa0fcdd2efc41dce5073edcc8463edc58d92cdc3c5ce0dc3b7e8ddc20cae2dadf0508
  | 4, 6 => 0xffffc56f
  | 5, 0 => 0x120cf06f11a3904a119f051411912a05116e9047103bdc180facc87a0f4cb4460f25242b0ef028b80ec97f570eb3078d0ea4799e0e9062260e6c3f470e25e30b0de3c6b80dc9ed240dbc8ad60d2852330d024bcf0ceed2df0cc0f8d90cac3f430c2ff2a20be45d6c0b98180c0b7c4e350aa33f170a8f191a0a69939e091f2c0208e0dd5708df58de088fc13e084b23b006ff469606fc084b06f4c75206b688fe06b19df9067c6af70625450a0578b83005085c3b04cda60004bcc705048465f50476faf9042306f2036480d7034c60a40328857a02bb92300268e32c020c917501fb5a1501bf4c6001beca0401b57d61012a192c00f5e29e00b555fb00094a57
  | 5, 1 => 0x2399e48a239759de233e726922ff1e5d22cbf1f522c3214922a98a432233ec2222334dcc215bed4a21394d8b20f75b5a20f4f61620cce04720c0e33120a0ef1c2083005a2079e93120232cb22012dee11ffca32d1f87832b1f6324d11f1d5d6b1f06bf6b1eaa6db41e5357f01e0c170a1d9b67cf1d9998ed1d93bedd1d1bb8261d186b471c3e218e1c038e0e1c01cdd81aee9d5f1ae4c6e51ade1e521a904e911a2642291995accb195d11de1939724f190f85b218fa1c52185b61351820b685178f363d172fbdb5172c9edc15b2e87715231f5a14ba439b1495a714143c5bb414390a6913c5cf1a13bea2711388ab8e1334f6891333d47013252d4a12572066
  | 5, 2 => 0x34b802b534539416344bd441343038db3387ccc53350661231cb3db93146f45730f2750030d9515630cbe07c3098a7a1305a5ddd3058c0652fc309892fbb95322f7745ae2f5edb232ebc4c382e416c892e30d4252de46cf62dd3b0c72d799ff52d40990a2d06d4eb2cd4fb9f2cb2a2cb2bfc715f2be61b3c2bdc6d1a2bce28e12b2e3e652a3e78f42a2ceddb2a25a1182a24ac5929ec92f629c29a5429bb99602986c81e29541ea3294a1b8229188db9289af4c62860e3f22817653e27f4bb4c27717422272cf55927032040262c23dc262ad941261902a325f6ac1825d5c2eb2587dac025826ef3250324b124f4f06e2499221f247d35e9245aa008244a5dd9
  | 5, 3 => 0x46b2da784659759f460a130b45ecefed455c568f4553f7c045492157450433d044a77b0d44a5e0ed44a080a444920245447fdc73445a1ada4447ae5643f18ef84378e6af432d97ad42bb22d8429720cb42692cb741fefad541ac7d9641676f024117792c40ea5b4840af2504405800653e814d963e34a48a3e275b273e13f52c3ddade863d6abc863d6a6bde3d03a79b3cb0bb203c585c8b3c0eb80e3bc17c103b810c3b3ae911df3a9a58ff3a7849183a2ad37f3a184ac939d5d0ac393069fe392a897b3882791f3867de06383c83c53812bc1737d14155369cb65336885a103633890a36253b843619d0cd35a90238355a3f8f34ff4d9c34d6882934cd8b4b
  | 5, 4 => 0x562a6a65557ba261552e6f10548d40e65485cacc546fa0ed546f1d945346aa805346a0b3532f1734522ae9dc5205b3f851b63498519b5e41515e6cf951042cd050c3a064502fe964501631724fbf89bc4fb632954f977f5f4f6cd6a04f4bea294ee3b6014ec25ce84ebb874b4ea54b154e4335134e24dc4f4e13afde4e0c95d24def34be4d94e8e84d7f81104d772d954d69bcbb4d4e38404d36a5d34d3606c54d0522bd4cf69ca44cc978274cabe76b4c90df3d4b9538944b6f44bd4b3cfb964b367c5a4af430674aee035f4a718d064a56fd984a1021ad49aa6efd47dc76f247c02e224776d5e3476781d1475281cd46e501f346c37d5746c276fb46bce886
  | 5, 5 => 0x6ad09ef86ab234d76ab18c1d6a8d10fd6a5b304c6992ff1168142456679aee0e6710b3c0667ef5c86659dae166484b3c662d86e865afa38e6546e31064a73ecc648ba366647eae246460cce864573545644cb143643bdc2a64039550635ac4c562afd9a9628acc2c6282b286619c761361878c31614757af61466fcf6145574c60c1f8226005ef9f5fdd95825f4090245f32447a5f23304a5e9cd7145e7cf4bb5e4ce12b5dda99f75dc0b3195da12ae25c8091a95c7be4695c42e6405bd1ae995b24c7405ac537665ab1d16b5a4a35135a3ab9d05a1126c759dcedb35965d6dd59261f8158c3bd3f58b8db0a58980891574b95395722f9d856c8afbe565d0121
  | 5, 6 => 0x800976317f80d4567f7adffa7f10c20b7e68005d7dc42c327d7629697ca1b2317c882c217b78a74c7b6b36727b1353157af8165b7a627fbd7a3223ef7928344579025e3078ef740f789a8bc1787306bd7866b66c77c33c61776f804176e3448f76a6f2ed7697a14d76857132763d172c7603b31c75f1962675e3984675c018ee757b63267546442574c4f70e74c31040738e49c972ff14a271fdff9971a325ef715731eb7152866a70e8ab1970caec6670924b2e70778bd6704b9525703d8e666fdbf20d6fbd4e816ea685e16e67fb316e3f9ba66de88ffb6da0a5ac6d4fd9416cd739f56c9a44756c3aae256bfb29a36b6c363d6b6be00d6b00f3086ae11152
  | 5, 7 => 0x90615a2a8ffae1398fa683298fa674398f4780bc8f46d1038f16c2ec8ed6d17a8eaf431b8dd142508dc931968d89bb9b8d68c8a58d37f73d8c9e50cb8c6e553a8c38497f8b94bd6a8b4465568b2a03508b05d7708af4340e8ae92c2b8a3e9f428a30c0aa8950959a8921a23c88f8e66888c6b11d88b86f8e88a54dd58884cad2881e10da87effda1876e7b37873759de870e083b86578978864adbad8619971e85d23bc385337743851c617a84bd6b1d8478f1b38458b95784026ce983bd106a83b9ac9f83aec6b883ae8fff8399e02a8321cf1582cb632782aa407e82954d888270974b822b4c4881f8d22381e4283881e036f78127b00680e153bc80d625bd
  | 5, 8 => 0xa1746535a130f8aca0c89a53a07a0ca7a074ef02a066e0d2a04e9b4b9fc5028c9fb2a57e9ebdaad29e96ae629e7e13369e7a808a9e45069c9e2e7c189cee089b9ce920829cbc28c69c79a0d59c64f7779b41a0529b3834b99b1a84369a6b72b99a6137be9a2c86ee996ef0d3996910509951102c994aa4de9926930498f44544988e8ab4988bdc3d98465a7d97eb23e5977a19f69758a7fa972b49bc970ee74596da11df961a90139601fc7395f2c4f695a820859594925f9568706194a5472094649efa945f04c89456a94c944b4dba9449c4f3943472249432c4619387f3139352764a92817485926bfbbd91c45f66919b89ad919859b6908c45e39067e28e
  | 5, 9 => 0xb24c9dceb23e9c82b1fb0419b1b009b6b1911e6fb17f4a1cb179608bb0fce107b0ccdcdeb075012cb043c4f8b025cf52b010568aaff18c23afe12b49afc950deaf305099aef68b3baea2eb46ae761a3eae62a75dae1a46bfad63e25cad4acf06aca0228eac37cd3babf5954babe9802fab954ab2ab759d1daa973696aa08b27ea96039b7a860090fa7af5e17a792104da76625afa74832bda7402b2ea7352ac6a71fe79fa71550b8a6dc7b81a6cf7934a65cca5ba5f068aaa5a348c3a5894032a5860be7a56b7bafa55a74b0a5590923a52645f3a4543244a4052cd3a3bdf1eba3711472a3604855a2f6125ca2c27d31a2822732a25f8e54a258083ca210f606
  | 5, 10 => 0xc4573584c445f79bc3de076dc396bfe7c33d36f0c3018cb3c2faa69ac271cc76c1e93d18c17ee991c0fcb5a1c0dda536c082ee3cc05bce2ac01a980cc003e921bf8cf89ebf3f03b7bec528fcbe869d58be47da2dbe251f1ebde87088bde7287ebda116c7bd1e8435bd17e8e6bcf785dabcec778abca2df68bc73d320bc254964bb6a425cbb185cc9bb0ab1c1ba926368ba7ceaa0b9e573e4b9cb3344b9075127b7b86075b7a072fbb6e70b0eb6ca632db69a7f99b68a4ec4b630370ab5c86647b5a724e5b54a69ccb51e74c3b4fab0d9b4de47eeb4a9ac4fb4a888c2b47a33c7b3487eb5b31d9618b3082e40b2feb76db2f9fbd7b2ac050bb29e3fddb287d80d
  | 5, 11 => 0xd5938a04d4ddf538d48eede0d459d9bfd42d2643d3bb1c89d3a02b02d388a9ebd36cc114d344a3cbd3011eefd2ce36d3d2ce1349d2a19f05d28c9502d25504acd2422f7ad2026a49d1dc9057d1d6afd4d15bca1bd11bf16fd04f4769d02c32dad01b4d89cff0f89bcfe7f674cf4c8e41ce91900dce89e6a3cd89adc2cd34a37eccefe047ccac19b6cc7f8cedcc7f0788cc734b5ccc0328d4cbf2dbcecac6dd44cac468c7ca6a4f5ac92249cbc8e55ee7c8dd7ec0c8bbf4f9c899c825c838169cc813795cc7f3b449c7d2aaf1c7af3e81c6e8c536c6cedb9cc660faa0c5ee2a63c5a78a4bc5a0bc33c59c8622c57a8edcc56ca22bc5615e67c535ef32c4f8b4dd
  | 5, 12 => 0xe4e2f30fe4ddd9b8e4d0671ae4c5acfbe49990a6e47faa4ae4708730e46836a8e449241fe440f3bee405556de3bdc9cfe3918820e35187d1e3451700e32f9e38e321e133e2da49ffe24d6482e222af0de1ea5268e1bf96cce071aba9e023b583dfd3ca74df8d97e5df332520df259357df23445edef06cb2de274909de17d9c7ddfb9ed0dd780f48dd5061ecdd20ca7bdc9f7f24dc3adfa3dc078996db9a336ddb8b834bdb70220adb6c606cdae18d5dda537008da499a3bd9e6d6b2d9c9a431d9b42b69d8d3c869d8af0c8ed87318dbd824643bd7fdfcf0d7b0afd5d7a3211ed75cce08d7303fa7d6d1b8f6d6c76f17d68f8559d61a96fad6169237d6107df0
  | 5, 13 => 0xf7de6ad3f7b39e94f777e805f6cbef38f6782336f6678070f636a42ff61a9dc8f614f313f5ecf8e5f5d31934f5bcc8f2f50128d5f3ff357df3f22a72f3521ca4f2993c92f27da12cf276490cf26d34e9f2626f2df19d343af16ecf2af14485cff1385405f131701ff0fc2051f0ec0759f0c0b67ef054d6b3efee5f03efdf44baedff9e4beddcaf22edc88810ecf0a546eced23a8eceabe4decbd88a8eb955f74eb82ec2beb735b7feb60b92eea616a57ea18acbfe9c470f2e957ad7ee8ee5800e8b1101ce880ea3de832a85be7c954e8e788c630e735b330e6ea679ae6c6a498e67eac25e641985ce5b9da2ce59f57d4e597b23ee55cd9d3e50916fee4fbf1f2
  | 5, 14 => 0xffc422c2ff7150baff63f199fed8ea74febe1ccbfe882ea7fe5bc9e7fe46eaa6fe0fd99afe08e54afd37faa6fd1cb711fcd77fedfc93b9f8fc7258b5fbf151fefbc1209dfbbd84f6fb19c0d9fad88e56fac52548fac1ce00faafac80f94061b4f8c33da4f88d4e8ff7f7cad5
  | 6, 0 => 0x173d374316be2ba416a993be162b893614ba503713d3d5aa13b45aae137a88fd1318f6721252c7fe12518a1a11f189ee11d001a611bc967a11a3904a1162bb26110e5d16108d6dfb107e9cd91073d4a310645627104edd5f0f6b97040f1d4f220ee46b7e0ec4739d0e9062260e239eb20d8bff020cfc97570cb26ec30cac3f430c6db15d0c1f0e000bbdcae60b1211600a8f191a0a4423ee09252d2c089f33cb0889bb0307ca88f70758a4b006fc084b068b8800065beee50625450a05fd5b9805963a6905314f570521868c04971f27042306f2040f9ee50298d1d7028f89f3025ceb71020c91750143c501010f494e00f5e29e00d2cec200bf5a2e00ab1040
  | 6, 1 => 0x2e5ce8c32dd41b8d2dd3b0c72d2b4a3a2d15b2c82c7a8afd2c79758c2b60b1d12b5a38e42b3c24fe2b3059cf2ada44522aac4f872a9081922a7002102a25a11829a703d02999973429504b02293ab39028f9ea3a28b66c2d2859db8b2844556e27f476ae27b687b82783a86726d3559c26c4925a25d677f7253d100a24de89592458c7552427675d241d4e5323c76841233e2fb22284770821957a4e21929846216351582151742e20cce04720c46e7420c36cd320bdcc172061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891e680e251e268b4a1dc4750a1d9f93701d96888e1babc2941abf489a1ab8ea191a8c5d501a6b01df1995accb
  | 6, 2 => 0x437ad2c4435117054318d0d442d74538422a5d574203767241fefad5416bc30e4136a7ba40cf7f423fcc1eba3faa0f863f904bf93f3fdaf63f08f0b43ef8d7bc3e3740d13e275b273e1787fc3e0563833dc3e2e03d624ab33cc5ed543c87552c3c118eb43bca0a203bb48dc83b4b41b53aca590b39084ce838ed93633882791f38200cff3800e7bd37f376e337d141553747a33c3728610b3726a6e33686c9cc3635668a361062af354283933499b06f33efb1fa33cfe40333ab47e93397b420337bd49d335c07e333476ffd33201ef3328c7aad3237c454317830773155c7bc30f9371a30d9515630cbe07c305e65283058c065302f7f702ff722cb2f7ab134
  | 6, 3 => 0x5c49674a5c04c5af5b2cc3f15b03ac1d5acdc93c5ab5643b5a9fccc95a2630c35965d6dd591f854a58f343c758c48c985800af935751c4b956b6aa0b56a42bcf5597d1b054ebfe0954d31b0053d9c15753a382e3533e89c1529f66c25283cb5c51940cc750c8629350b4682e507949fc506dc0425040efe94f161cee4ec2265e4e160cb64def34be4c94ff0a4c2c42b44c06b8254a3abaf44a1f669f49f6935349f314bd49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47f8152347ce360e47cd49bb4769b008470a126f46e95f6c46e268c946bce886468a39f045ecefed455ae2854554486c453eb0fa44a77b0d4421c37643839dd5
  | 6, 4 => 0x7a3e34e0793b9221793b0ec878ed8fab78e5caf777c869c37733446677255e1c77161f9975e3984675cfafc575a50a60758f919873ca491a7235adef720dae27720297077189da487147ddb070caec666e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716c6028536bd916aa6b63c46a6a7a24be69312ed56863cb00672bcafc6710b3c06645b3a5662d86e86628f90d65440bea648dba3964573545644003776424cfef6403955062a9da6061f8bec461ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f6018af035fa7d13f5f8f9c1d5ecc520e5ea5d7675e6e6bde5e099f4d5db84c685d1606c25cf912485c9d32895c5e339a
  | 6, 5 => 0x93d864889387f3139306df0192f177299281748592808503926bdd139242e69f914c0baa901a8c90900c538b8ffa387b8f4780bc8eab8a668e2d73338e1a28ba8d5e72bd8d13ca228c2ce74c8c2983ba8c0b19048b9bbe198b9539878b5ee6068b5e8acf8af4ea418af4340e8a3e9f4289b7e9ab899b077d896d46be88b6ddf288a54dd5873759de871e73af868fea9e8654e0008533794e851cbea084b43a9184a986b683cd53da82e3588c8285997581e036f781a360e58115ff06804e352d800c08e37f6b354e7ed86a567e6f39f97e6820437d934e117d483bb77c70acdb7c4e6ee57c45ad7e7c17866d7c12c6ab7b3afd9f7b301d977ae1cc027a9678c1
  | 6, 6 => 0xadbee75dabd1ce00abadfb45ab94c7c8ab759d1daad70a0aaaca9169aab824efaa472735a98c50e3a9578f43a9399454a7fcc245a792c680a73c887fa727e641a6efb4ada66b02e7a65cca5ba60b22fda547fd17a49b422ba4656b12a3bdf1eba39bc60fa34c9010a33b3f73a264a4c8a2421a9da228bd1ea1537116a0da3fd3a06b3019a05598a7a04e9b4ba03727a69fa82ea49f8b53ff9f58456f9f47bbb29e7a808a9dcdfd5f9cec116c9cc9eb919c296cd39b1a84369ab8b7ce9a2c86ee99a208f79949cbf999330d2b98c0fff4978f8c2396d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f
  | 6, 7 => 0xcaf3b50fcaed8b23caae8294ca5cc39cc927175ac9202378c86faa3fc81ab465c756012ec74e1866c730abb0c71353fdc5d77093c5906acac5622e4dc5475b0fc532d206c4dd8ad6c4cc410ec495bc1ac4421c25c216fef1c200fca8c1b5758fc11f18b5c0913df2c082ee3cc05c9a54c0446056c0162ac8c003e921bdc03678bdb3e450bd27e8bbbd1e4c92bd158983bc2d8309bc1b571dbbe6bb7ebbe597f1bb8024b6bb1d02e4ba926368b9cdc7a0b96f932cb9586fefb8bf053ab7f033fdb78d1571b74b3e38b74203acb630370ab6245d62b4368c92b3df80e7b1679528b025cf52b01eb719b010568ab01037e0afa94676af455a95af2d102fae12c002
  | 6, 8 => 0xe3ce87efe3b4f0e8e3451700e334c597e2da49ffe2b21783e27d7739e1ea5268e1933521e16a1d4de1077c27e08f6067df8d97e5df690edfdf23445edeee27ecde6e2a8dde274909de00f521dde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb44c7a0db399693dab80af6d9c9a431d8e0665fd8b486f5d8af0c8ed6cc3d42d62ae13dd5fe3bfcd5944037d541c232d5067746d4a036c4d4823c91d3c8b82fd392c3c9d36cc114d33551e6d1fce127d14559c6d0bfbff8d04f4769d04b8feecff0f89bcfab6502cf14380ccee2f620ce6ca9d0ce5e7691cd974070ccae141fcc35c40ccb54035d
  | 6, 9 => 0xfed5e288fcf7cf8afcd77fedfbdf5e92fb579f69fac52548fa9f5b04fa5861d4fa0a7bdbfa0265aef9ce9059f91bc0fbf8d00aecf85e3d53f7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af6782336f67123f6f62e76c6f5577ae5f50128d5f48b452bf3d8ea4af365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f226975ef2184e9af101ad9ef0e9490cf0e60ae7f0cdc61bf066946ef002dfd9ef860791ef3a9821ef0e13f6ee4d150fee2bd2d8ed80b709ec8750edeafad8feeaddbe6fea351cafea18acbfe9e711a8e909a3aee8f85e2ae8e3d4aae8937318e775e0b3e6c6a498e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae4bbaa12e4716d0f
  | 6, 10 => 0xffd2a1d6ffc22430ff63f199
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597de274909ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0x33003300330033000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc
  | 0, 3 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055
  | 0, 4 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff
  | 0, 5 => 0x3030303030303030000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00000000
  | 0, 6 => 0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300330033003300
  | 0, 7 => 0x5555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004444444444444444
  | 0, 8 => 0x8888888888888888000000000000000000000000000000000000000000000000888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff
  | 0, 9 => 0xa8a8a0a0a8a8a0a0000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008888aaaa8888aaaa
  | 0, 10 => 0xaa88aa00aa88aa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000a8a8a8a800000000
  | 0, 11 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa8888888888000000000000000000000000000000000000000000000000aa88aa8800000000
  | 0, 12 => 0xaaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 0, 13 => 0xaaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00
  | 0, 14 => 0xaaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a
  | 0, 15 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 1, 0 => 0xaaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 1 => 0xaabbaabbaabbaabb000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa
  | 1, 2 => 0xc0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 1, 3 => 0xcc888888cc888888000000000000000000000000000000000000000000000000cc880000cc880000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000
  | 1, 4 => 0xcccc0000cc000000000000000000000000000000000000000000000000000000cccc0000c0c00000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000cc88cc00cc88cc00
  | 1, 5 => 0xcccc8888cccc0000000000000000000000000000000000000000000000000000cccc8800cccc8800000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 1, 6 => 0xcccccc00cccc0000000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000ccccc000ccccc000000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 1, 7 => 0xccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 1, 8 => 0xccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 1, 9 => 0xcccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00
  | 1, 10 => 0xccffccffccffccff000000000000000000000000000000000000000000000000ccddccddccddccdd000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffffcccccccc000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccddddccccdddd
  | 1, 11 => 0xeeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000dddd0000dddd0000000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 12 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 1, 13 => 0xf000f000f0f0f0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000f0000000000000000000000000000000000000000000000000000000f000f000c000c000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f000a000f000a000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 1, 14 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000f0a0f000f0a0f000000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000f080f080f080f080000000000000000000000000000000000000000000000000f050f050f050f050000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000f000f0f0f000f0f0
  | 1, 15 => 0xf0f0a000f0f0a000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0c0f0c0f000f000000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000f0c0f000f0c0f000
  | 2, 0 => 0xf0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a0f0f00000
  | 2, 1 => 0xf0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0
  | 2, 2 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 2, 3 => 0xf0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f5000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff
  | 2, 4 => 0xf500f500f500f500000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fff0fff0f0f0f0000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5
  | 2, 5 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 2, 6 => 0xfc00fc00cc00cc00000000000000000000000000000000000000000000000000fc00f000fc00f000000000000000000000000000000000000000000000000000fc00f000f000f000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 2, 7 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000fccc0000fccc0000000000000000000000000000000000000000000000000000fccc0000cccc0000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc00f000f000
  | 2, 8 => 0xfcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcf0f000000000000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000fcfc0000cccc0000
  | 2, 9 => 0xff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 2, 10 => 0xff00f000ff000000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00ff000000000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000ff000000ff000000
  | 2, 11 => 0xff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00cc000000000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ff00f000ff00f000
  | 2, 12 => 0xff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 2, 13 => 0xff00ff55ff00ff55000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff33ff33000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000
  | 2, 14 => 0xff88ff8800000000000000000000000000000000000000000000000000000000ff880000ff880000000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 2, 15 => 0xffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000000000000000000000000000000000000000000000000000ffaaaa00ffaaaa00000000000000000000000000000000000000000000000000ffaaaa0000000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 3, 0 => 0xffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff0000000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000
  | 3, 1 => 0xffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff0000000000000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffcc0000ff000000000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0
  | 3, 2 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 3, 3 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 3, 4 => 0xffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000ffff0000c0c00000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000fffc0000fffc0000
  | 3, 5 => 0xffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000eeee0000
  | 3, 6 => 0xffff0055ffff0055000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff3333000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000
  | 3, 7 => 0xffffa0a000000000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff2222ffff2222000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 3, 8 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa0000000000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 3, 9 => 0xfffff00000000000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 3, 10 => 0xfffffcfc00000000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000
  | 3, 11 => 0xffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc
  | 3, 12 => 0xffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00005555000000000000000000000000000000000000000000000000ffffffff00000f0f000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffccffffffcc
  | 3, 13 => 0xffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000ffffffff00330033
  | 3, 14 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 3, 15 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 4, 0 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x5f8ea2a0dc33b89e378cea278d843a8a835f8ee2a0d7e3b89e3
  | 3, 0, 0 => 0x78d803b8a845f96945c9e478db13a8a245f9693d0a8478d5345c9e478d7e3b8a840017e3b8a835f97b3b8c946c57e3a8c9478d873a8a8478db13a89f46115345ca8453cee2a06d478d813a8a8478d693d09e470d6945c9e4
  | 3, 0, 1 => 0x6057e3b8a845f9503b8a8478d694049e45f15045cc9470db13b8a245f95345ca845f8ee324a8478d813b8a8478d7b3a8c94719843b8a845f96945ca8461169404a845f9173b8a8470d873b8a8478d7f3b8a8478d813b89e4
  | 3, 0, 2 => 0x5f8ee2a082470d7b3b8c9468d803b8c946015b45ca846c57e3b8a846c57e3b89f45f9693b8a846c5843a8c946c57e3b8c9478dc63b89e4
  | 4, 0, 0 => 0x6c55b45cc21b55e37196945c9e578d5345ca81b55b163d172745856c57e45cee3255815f96945ca856c55b3b8a81b55a35a4ed3248256c569434bb2095d15a4fe3248256c562424bf2095b1635172748256b55b45cc91b55e35a54226453578d7b45cc91595d15a4fe2d0825
  | 4, 0, 1 => 0x78d7d541173255a3579172a082578d5045cb81a95e354d172a04556c5993b8c91b55e3560fe2d08256c5843b8a82095a757d172ec82578d7a45cc91595a35851732482578d81540ee2a15bf5a5172a082578db13b8a21595b15f96945cc956c5845a5013255e36c5352a0825
  | 4, 0, 2 => 0x6c58f45c9d1b55e3540ee2a06d56c55b3b8bd2095b156d172848256c55e45ca52095cf5a4e932482578db1604ee3255a35a5172a07457256945ca81b55a956d173248256095045cc92095e361d5345ca85719b1610ee3255e35a5002a06d578d69404b017d5e36c55345c9f5
  | 4, 0, 3 => 0x78d5345ca82095e35ecf73245656c57e5a51727d5a356cee2a082578db13b89d16d5b14dd172ec82570d693b8a82095a35a513314825745693f8a82095ad56d1732482578db13b89d1395a3595173246d578d7b45ca81595b15f95345cc95745583f8c92095cf54117324825
  | 4, 0, 4 => 0x78d583f8a82095e35ed693d0c956c57e540ee3255b1610ee28882578d694bca81315e3605693b8a8570d7b5a51732557a56d173246d578d963b8a82095a36016945cc9568d6944cc91f95b15f96945ca8578d694acee2a15e35a4fe2a04f56a969424c91b55b156d17308825
  | 4, 0, 5 => 0x6c55b3b8c91d95b163d1727482578d503b8a82095e36c55345ca2578d5045cc919d5a35a50532482578db13b8a21315e36c4ee27882578db1604ee2a15e36c4ee37cc955f96945ca82095e35a5002a082568d6945cc51f958a56d1732482578db1604ee27d5d96055045cc95
  | 4, 0, 6 => 0x78d813b8a82095d9541173246d578d543b8a82095c45a5172a06d578d7b45ca21595e354cea3245f56b55b45ca82095a35951732482569d6945cbb1d55a35a50f3248257655045cc91a95c354d173245f578d50418b82095b1575173246d56355045cc92095b16057e3b8c95
  | 4, 0, 7 => 0x78d7b3b8c91595e353cee2a082570d69404a82095e362d172745b578d694b8a813157a56d173248256c5694f0992095b157d172ec6d573d693f8c92095c35a5172a047568d69430c92095a656d1732482570d6945ca817d5e3549172a06d56a969424c92095e3674ee324825
  | 4, 0, 8 => 0x78db13ec9d16d5b16015b45cc9568d6545ca82095b15a54726453578d8b3b89d20958d541172a082578db13b8a21255b1570ee3246d56c57e5a4ee3255b1610f73245655a5443f8c92095e36c4ee37ca856c569424bf1e15d15a4fe3246256c5693acbd2095e35ed17324495
  | 4, 0, 9 => 0x6c57e3b8c92095e35a5012a06d573d503b8c92095b15a5472646d576550418c92095b157d172ec82578db13b8a21b55a35a50c2a08256c55e45cbb2095e3549172a08256a55b3b8c92095aa5a5092a08256c569424bd2095b15dcee32482578db13b89f2095d954117324825
  | 4, 0, 10 => 0x6c55f434bb2095845ecee32482578d503b8b12095e35a5012a04556c55b3b8c2209569510fe2a082578d533b8a82095a35a5172bc6d568d5745cc92095a45a5172a06d56c58445ca21595e3540f82a08256b55b3b8c92095b15a50c29482570d6945cb017d5e35e917324555
  | 4, 0, 11 => 0x78d5045cc915d5d9541172a08255a547508992095e35ed5345cc956c55b440c22095b15a5092fc6d56c55b45cc12095e35ecee3244c56c5693b0bb2095b15890932478578d875a5012a15cd5a5172a08256c58f45c9d16d5e354d173245f55a54f45ca81b55ad56d10324825
  | 4, 0, 12 => 0x17e5a5172a117e5ed6945cc9568d653b8c92095e36c4ee2846d569d6945cbb1b55e35a5012a08256c56951c992095b163cee27482568d6544cc92095e3549173245e578dc661cee2a15e36c53926453578db13b8a22095e3605172a056578d503b8b82095b1610ee324565
  | 4, 0, 13 => 0x68d6545cc91f955b541172a06d578d694e9172095e362cfb27482578d813b8c917d5e354d172a05f568d69400c91b55e35f96945ca856c569510992095e3555172a082568d6545cc52095aa5a5092fc82578d5045cc91a55a35a5172a06d56b55b45cc22095b1608ee324825
  | 4, 0, 14 => 0x78d5145ca82095c35a5013245f578d5045cc91855e3541172a05756c55b45ca72095e35ecee32449578db15a5012895e354d012a0825001e3604ee2a11e36057b3b8c9578db1604ea3255a3540ee3246d56c569424bf2095a95a4eb3248256c569510972095e354d172a0475
  | 4, 0, 15 => 0x765503b8c920958f62d172748256c54f3b8c91b55a95a5093248256c5843b8c91315e35093926482578d7b3b8c91b55e3719b13b8a2578d763b8c92095e36c4ee28482578d6945ca82515b15a50d2ec7557055045cc92095e35a5032a08256c562424c91b55e36c4ee324925
  | 4, 1, 0 => 0x78d7b3b89e2095e3549173245f56c569430bb2095aa589093248256c55f3b8bb2095845ed1732456578d805a5172a15a75a50d2ec82578d815a4f42a15e3541173246a578db13b8a42095a35a5003248256c569424be2095b14f11727482578d693f8b41955b16115345cc95
  | 4, 1, 1 => 0x69569424c92095a35a5173146d56c55b3d8c91b55b156cee3247b5001b15f8ee3251c35a5172a06d578d7f5a5172a15e36056945c9e5745693f8c91955a3594ed3248256c57745c9d2095e3541063246a578d5345cb017d5a35a5133246d578db161cea3255e35e8ee3246d5
  | 4, 1, 2 => 0x70d875a5172a15b1610ee3244956c56951c991415e3560fe3246556c55b440c91ed5c35a5172a04557655045cc919d5b1575172ec82578d7b3b8c92095e36c57e3b8c956c59e3b8c92095d9541172e082578d363f8a82095e354cee3245f56c58f3ec9d2095a3549173246d5
  | 4, 1, 3 => 0x78d693a8a82095e35ed69404c9570d6945ca82095ad56d173247b56c5843b8c91b55a35a4ee2a06d56c57e5a4f43255e36c4ee38047568d6944cc92095e35e8ee3248256c55b45cbd2095e35a4ff2a082578db15a4f427d5e35a4fe2a065578d5045ca81a95b156d172d8825
  | 4, 1, 4 => 0x78db13dca21595e35d9173245656c569424b22095e3605173b8a8578d7b3b8a82095a55a5173246d57056945ca82095b1614ee3246d578d694e8ee2095e35a4f42a082568d5245cc92095e35a52b45ca855a541424c92095b156d173087b56c5694f0962095e354117324685
  | 4, 1, 5 => 0x6c5693e4bb2095b156cee3246d55f96945cc92a15e354d013245f56c569434bb1b55d15a4fe3246d56c58d45c9b2095e36c4ee28082578dc65ecee3255e3540ee32461578d815a5172a15e34ecee2748256a969424a62095b157cec2ec82578db1600ee3255c66116945ca85
  | 4, 1, 6 => 0x78d5345cc91155e3541062a082578d69404a811d5b1610ee3248256c55b440c91b55e35a5012a05f578d7b45c9e1595a35a5132a08256c569424a62095e354cea2a082578db15fcee3255e36c53532482578d5145cc917d5b15a50b2ec82570db15a5172895c354d172a0825
  | 4, 1, 7 => 0x6c55f45cbb1d55a35a5172a07e56a969424c91e157e5a55045ca856b55b45ca72095c36c5873b8c956c55b45ca11b55b151d3926482578d503b8c91a95dc5f95045cc9578d8154d172a15a35791732482578d813b8c92a15b14f0ee27482578db13b8de11d5bf5a4fe324825
  | 4, 1, 8 => 0x1e35ecee288825
  | 5, 0, 0 => 0x78dc66c5873b8c9678d8b5a51732482678db15a5102a082678dba5a5172a0826765b15a5173246d678db1614ee32482678db15a51732474678db15891732482678d424e517324826001e35ed1732456578d7a5a5173246d678d7b5a51727882678db16051732456678db157d1732482678db13b89d20847678db15a517324776
  | 5, 0, 1 => 0x78d8a5a51732482678db15a5173246f678db15a53d45c82678db15a5173508266c569511172a08267fdb156d173248266c58656d173246d678db15a5172a07e678db15a4fc32482678db15a5172b882678db15a50132482678dda54117324826001b15a50d2ec82579db15a5173246d6001d15a4fe32482578da55a517324826
  | 5, 0, 2 => 0x78db15a50e32482678db15a52c3244c678db157d0d32482678db15a4ed32482678db15a4ef32482678dd4560fe32482678db14fcee3248266c5a35a5173246d678db15a50d2ec82678dd15a4fe3248266c56956d173247b678db15a5172b482678dcc5a4ee2a082678db14e517324826001b15f96945cc956c569424bb264826
  | 5, 0, 3 => 0x78db15a4ec32482678d7b5a51732482678dd45a4fe2a082678db15f96945cc966c59e5a51732482678db15a4ee32476678db14e4c926482678db15a5173248f6771d95411732482678db65a51732482678db15551732482678db1648fb27482678d6945cfd2a082678db156cee32482678d6954d173245f678d7b45cee324826
  | 5, 0, 4 => 0x78db15a4ee3244e678db156d1032482678db15a51732448678db154d1732447678db15991732482678db15b91732482678dad5a5172a08266c55b541173246d678db160d1732456678db154d173245f678db55a5172a082678dc85a5172a08266c58f5a5173246d678db15851732482678db15a4f832482678db15a51732c826
  | 5, 0, 5 => 0x78db15451732482678da65a5173248267d1b15a5173246d67edb15a5092a082678db15a4ee3245b678db1579172a08267ddb15a5172ec6d678db15a4ee2888267e9a35a51732482678db15a4fb32482678db15a5173246667c1b15a5173246d678db15a5172dc82678db154d013248266c58d5a5172a0826001e36c5813b8c95
  | 5, 0, 6 => 0x78da75a5173246d678db15a5303244c678db15a50332482678db161d1732456678db15a11732482680da35951732482678d7a5a51732482678db15a53e26482678db15a5172a074678db1589172a082678db161cee28882678db15a4ee2c082678db15a5173248d678db15a5172a482678db157d172a082668d6945d13324826
  | 5, 0, 7 => 0x7fdb156d172a082678db15a5173245966c56951d1732450678db15a51732472678db15a51738047678db15a5012a082678db15a4f232482678d5045ca820856678d695051732482678db15a515324826001ad56d1732482578dc55a5173245f678dab5a517324826765b15a51732482678d8b5a5172a082678d5345cc92085f6
  | 5, 0, 8 => 0x765b15a50632482678db14e5172a082678db1595173246d678db15a5173247d678db15a4ee2fc826001b156d173088256c59263d1727482678db15a51738c47678d69424fe2a082678db15a5173246e678db15a517324856001e354d172a08256c58656d1732482678db15a5173249466c5845a5173246d66c56952947264826
  | 5, 0, 9 => 0x78db156cee2a082678daa5a51729882678dc65a4ee2a082678db15a5173248b678db15ad173248266c55b45cbb2748266c56951cee32482678db13b8c926c82678db15a51331482678dd05a4e93248266c5a35a5172a06d678db13b8c92746d673db15a4ee32482678dad56d173248267e5b156cee32482678db15a5172c8826
  | 5, 0, 10 => 0x78db15b11732482678db15c91732482678db15a52c32449678d7b5a5172a082678db15651732482678db15a4ee31482678db15a51732475678db15a4ee35482678db156d1730882678db15a52232482678db166cee324826715a35a5173246d66c5855a5173246d678dd05411732482678db15a51132482678db15a517324896
  | 5, 0, 11 => 0x78db15a4ee3247e66c55b45cee3246d678d7b5a4f732482678dc65ed6945cc9678db15a51729882678db15a4ee2c482668d5b5411732482678db16016945cc9678db1605693d0c966c58f5a5173248267cdb15a5173246d678db15a50432482678db15a5133247e678dc65a5173245f678db15a4f82a082678dc25a5173245f6
  | 5, 0, 12 => 0x1e3540ee2a08257ddb15a5172ec82678da95a4ee32482670d6945cc92a08266c5a15a5173248266c56956d173246d678db1664ee32482678d6945ce92a082678db15a4fb2a082668d6945ca82086d67a1b15a51732482678dc05a5173245f66c56945cc91b43c67d5b156d1732482678d503b8c92085f678db15a517280826
  | 5, 0, 13 => 0x78db15a51734c826765b15a5172a0826001a35951732482578db15a50532482678db161d172a056678dc95a5172a082678db15a51734482670db15a5173246d678db15c51732482678db15fd6945cc9678db15a50d32475678db15a51737447678db14d91732482678d6950d172a082678db15a5173147e6001b163d17274825
  | 5, 0, 14 => 0x78d6945cfe2d082678dc654d173245f678db161cf732456678dad5a4ee32482674da35a5173248266c5845a51732482678db15a5172d0656775b15a51732482678db15a4ee2e082678d8b5a5173245b678dcb5a5172a082678db163d172748266c58445cee324826791b15a51732482678da75a51732482678db15a517324576
  | 5, 0, 15 => 0x78d6945cfe2a06d678db13b8a826c82678db15a5012c082678db15a51732465678db15a51734082678db75a5173248267ddb15a50d2ec82678d815a517324a8678db15951732482678daa5a51732478678db15a52032482678da35951732482678db16191732455678db15a517378476001aa5a50932482578db15a50f324826
  | 5, 1, 0 => 0x78dad5a51032482670db161d6945cc9678da75a50d32482678db15a5172a0756715a35a51732482678db1589172fc82678db15a5173247b678d69541173246a678db15591732482678db15a4ee3088267edb15a5092fc82678db15a5333244b678db15a5172cc82678db15a5172a08b678db05a51732482678db13b8c9274826
  | 5, 1, 1 => 0x78db15a51732478678db15a4fe324656745b15a5173246566c58f5a5172a08267cdb15a5172a06d678db15a5173246967a9b15a5173246d678db1541173246a678db15a51932482678dc65a5172a05f677db15a51732482678db1588ee32482678db15a51732882678db157cee32482678daa5a50932482678db1660ee324826
  | 5, 1, 2 => 0x80da35a5173246d678db15a51733082678db15a51030882678db15a4ff32482678db1529392648266c56945d0d2ec82678db15a5173247c67456945cfe32482678dc65a5172a047678d8b5a4ee32482678db15a51d32482678db152d1732482678db15a50c32482678db15a51730482678d69518fe32482678d7b5a517288826
  | 5, 1, 3 => 0x6c5474e51732482678db15a5173241a678db14e4ee32482678da85a51732482678ddc6055045cc967c9b15a5173246d66c56956d172a06d678db15a50832482678db13b8c928c82678db15a53d3b882678dc65a5012a082678db15a51732473676da35a5173248267fdb156cee32482678db15a51732452678daf5a517324826
  | 5, 1, 4 => 0x7e5b15a4eb32482678da75a5172a082678db15a5172a057678db15a5172e48267fdb156d1032482678d5045cc92086a678d815a55045ca8670db15a51732482678db15a5172a882678db15911732482678db15a51728856678db1641172748266c5a35a4ee3246d678dd05a4fe32482678db14d9172a082678db15a4fb3245b6
  | 5, 1, 5 => 0x705b15a51732482678d875ecee3248266c5995a5173246d678db157517324826001d95411732482578ddc541173246a66c5845a5172a082678d695091732453678db15a4f432482678db15611732465678db15a52b45cc9678db167cee32482678db15a51732461678db161d1728856678d7b5a4ee32482678db15a4ea324826
  | 5, 1, 6 => 0x719b16116945cc9678db85a5172a082678dc45a5172a082678d6945cfe2a082678db15a51732464678ddc541173246d678db15a5173a047678db13b8a827482678db1605173b8c9678db15a5172a065678d835411732482678db15ecee32482678db15a51732458678dad5a51730882678db15bd1732482678db1595172a0826
  | 5, 1, 7 => 0x7d9a35a51732482678db161cee32456678d69518fe2a082678db15a5172a078678db15a51232482678d69541172a06d678db15a51730082678db15a51731c82678db15a51732453678db15a51735448678dd95411732482678db15a5172a07b678db16056945cc96001b157d172ec8256c569434c92ec8266c5845a4f7324826
  | 5, 1, 8 => 0x799b15a51732482678db15a51729c82678db154cea32482680da35a5173248267e5b15a5093248267edb1589093248266c58f5a5173245b678d69509173246d678db157d172ec82678daa5a5173246d670db154d1732482678db161d17324496765b15a4ee3248267fdad56d1732482678db1649172746d678db15a50c2a0826
  | 5, 1, 9 => 0x78db15a50132447678db15a4f032482678db15a4ee3248b678db16391726c82678db15a5013245f678d5045cc917c56668d6956d172a082678db15a5172d06d678d6945ca820831678db15a5172745b678db15a5173245d678db15a5173246a66c5a35a5133248267d5b15a5172ec8267fdb156d1730882678dc65a5172c05f6
  | 5, 1, 10 => 0x78db16055345cc9678db15a51734882678d965a5172a082678db15a4ee32475678d693f8a82084c678db15a5173247a678db15a5063246a678dae5a51732482678db15a5172bc6d678db15410632482678dd0540ee32482678db155d1732482670db15a5172a082678db159d1732482678db15a5173246d6001e354d173245f5
  | 5, 1, 11 => 0x78db16056945c9f66c57e5a55045cc9678db157cec3248267a5b15a5173248266c5845a51728882678db15a51733c826745b15a5173246d678db13b8c92083a678db15a5063246d66c58f5a4ee3248267cdb15a4ee3246d678db1570ee32482678dc65a4ee3245f678d695091726482678db15a51732488678db15a5172b0826
  | 5, 1, 12 => 0x78d5045cee2a082678db15a5172884c678db15a5172a053678db15a5172788267ddb15a4ee2ec82678db16056945ca8678db15a50d3246d678db14f9172748266c56956cee3246d678db13ecc927482678db15a51737cc96001e36c4ee28882578ddc5411732482678d693b8e92a08266c5a35a5173247e678db1670ee3246d6
  | 5, 1, 13 => 0x78db13b8c92082666c5815f96945cc967d9a35a5172a082678d69541172a082678db15a50b3248266c55b45cc930882678db15a51738447678db15a5253246d6765b15a51732467678d5345cc92a082678db15a4f9324826001e35a5012a082578db15811732482678d6950117324826001b15a547264825765b15a5172e0826
  | 5, 1, 14 => 0x6fdb15a51732482678d6945d022a0826001a35a5172a06d578db15a54726482680da35a5172a082678d695091732482678db15951332482678daa5a51732482678d8b5a4fb32482678db15a54626482678db15a51732484678db15a51735882678da75a4ee32482678db154d173246d678db16491727482678ddc54106324826
  | 5, 1, 15 => 0x6c587610ee32482678dbe5a5172a082678d815a5172a082678db1618ee3246d678db15a5172d082678db1594ee32482678d69551172a08266a96945d0932482678db15a54625c82678db1561173246d67d9b15a51729482678d895a51732482678db15a5172a06a678db1605503b8c966c5845a4ee32482678db15a51739c466
  | 5, 2, 0 => 0x78db15951731482678db15a5343244c678db15a4f63246d678db15a5172bc82678db15a4ee3247b66c569521172ec82678dd25a4fe32482678db15a51732482678da45a5172a082678db15a5172a06d678da35a5172a06d678db16391727482678d694ed1732482678d9d5a51732482678db15a4ee32465678db15a51f324826
  | 5, 2, 1 => 0x78db15a4ee32478678db15a4f73246d675db15a51732482678db161d5345cc9678db15a5003246d678ddb5411732482678db25a51732482678db15a517324716745b15a5172d082678db35a51732482678db15a51733882678db15a5172fc78678db161cee3244c6001b15a5092fc82578db15a5173248a66c55b3b8c92086d6
  | 5, 2, 2 => 0x78db15a5103247b678db15a5092fc82678db15a51732468678db15a5173247f678db157d1732475678db1595173247e6745b15a51732482678d7b5a51732456678db15a5173244d678db15a5063248266c58f45cc927482678d503b8c92a082678d6953d172a082670db15a5172c082678dbb5a517324826725b15a5173246d6
  | 5, 2, 3 => 0x63d8b5a51732482678d6945cd932482678db15a51732470678db15a5173244f678db15a5172d88266c55b45cc92746d678db15a50d32482678db15ed1732456668d69424fe32482678dc25411732482678db15a51737ca8678ddc541172a082678db1670ee32482678d6945ca82083b678d875ed1732456678db1540ee3246d6
  | 5, 2, 4 => 0x78db158d17324826719c35a5172a082678db15a4f13248266c5a356cee32482678d8b5a5172748266c569571173246d670db15a4ee32482678db15a52532482678db15a51738c4566c5694f11732482678dc65a5013245f6745b15a4fe3248267bdb15a5173246d678dcc5a5172a06d678db15a51432482678db15a917324826
  | 5, 2, 5 => 0x78db15e0ee32482678db15a52b3b8c9678db16451727482678d69509172a082678dd45a4fe32465678dac5a51732482678db15a54532482678db1561172d082678db15a4ee32461678db15691732482678daa5a5172a082678db15a5172f482678db154d173248267ddb157d172ec82678db15a5243248267d1b15a5172ec826
  | 5, 2, 6 => 0x1e3541173246a578d693f8ee2a082678db15a4ee3a047678db15a5172d48266c5775a51732482678dad5a5173247b678db15a51727c82678db1618ee32482678d7b45cc920856678db15a54a26453678db1658ee3248267adb15a51732482678da757d1732482678db15611732482678db15a5253244d678da75a5172ec826
  | 5, 2, 7 => 0x78db15a5172886d678db15a5293244c678db15a4f632482678db15a4ee32453678db15a4f332482678db15a52f3244c6795b15a51732482678db15a5342a04c678db1605693b8c9678db15a50732482678db15a51731082678db15a5172a082678da35a5172a082678db15a51732491678dc65a51732445678d935a517324826
  | 5, 2, 8 => 0x785b15a5173248266c57e5a51732482678db15a5003248266c5905a5172ec8267f9a35a51732482680da35a51332482668d6945d092a082678db15a51c32482678dd35a4fe32482678db1560fe324826745b15611732482678db15a53e25882678db15a5173087b66c56951d1732453678db13b8bb27482678dc55a5172a06d6
  | 5, 2, 9 => 0x78db15a4ee3246a678db1670ee2a082678db15a54a2646d678db1540ee32482678da3540ee3248266b56956d173248267edb15a50932478680da35a4ee324826745b15a5172a082678d5b541172a08266c58f5a4fb32482678db15a5062a082678db161cee32449678db1668ee32482678db15a4f732482678db15a5172c06d6
  | 5, 2, 10 => 0x78db45a5173248266c5ad56d173248266c56956d1730882678db14dd1732482678db1594ed32482680da35a51731482678db15a5173245a678db15a5172fc6d678d6954d172a08267fdb156d173247b678db15a5172a04f678db15a51732451678db15a50d2a082678db15a5173246c678db15891732478678db15a5133246d6
  | 5, 2, 11 => 0x78db15a51732481678db161cee3246d678db15a5452a0826001e35ecee32482578db15890932482678db1604ee32482678db154d172a082678db1550ee32482678dc65a5172a06d66c56951d173246d6711b15a5173246d668d6945cfe3246d678db15a4ee3246d678db15a5252a08266117b5a51732482678dcc5a5172a0826
  | 5, 2, 12 => 0x78db1561172a082678db15a51732487678d8e5411732482678db15a51732480678d694bd172a082670db15a5173245f678db1549173246d66c55f45cc92ec82678db13b8e032482678db15a5173146d678db15a51732476678dca5a5172a082678db1649172745b678d7b5a5173244c678db15a5173546d680da35a5173247e6
  | 5, 2, 13 => 0x78db15a5173244e678db153cee32482678ddc540ee32482678dc65a5172a045678db145cee28882670db15a50132482678db149d173248266c5845a51732456678d8c5a5172a082678db15a52e3244c678db15a5103246d678db15a51739c47678db14e11732482670db15a5173244766c59156d1732482678d6953117324826
  | 5, 2, 14 => 0x78daa5a5172fc8266c569535173248266c58f5a51727482678d69540ee2a082678db15a5173246b678dc661d6945ca8678db15a5173245b678dc55a5172a082678d695294226482678db15a51728882678dc05a4fe32482678d6945d012a08266c56951d172648266c5876111732456678d69541172e082678db14f8ee274826
  | 5, 2, 15 => 0x78d69508ee32482678daa5a4ee32482678db15a51731882678db15a54826482678dad5a51729c82678db15a5172e06a678db15a5172846d66c55b3b8c92ec82678db15a5172c082678db1648ee27482678db15a5163248267ddb15a5172ec75678db15a4f72a082678db15a517324796001a35a51332482578db15b4ee324826
  | 5, 3, 0 => 0x78da35a51332482678db15a5172e06d678db15a54a26482678da75a5173247566c5825a517324826001c35a5172a082578db15a51732486678db15a51732450678dd45a4fe3246d678db1540ee2a082678db15c0ee3248267d9b15a5172ec8265a5475091732482678db165cee32482668d695951732482678db160cee324826
  | 5, 3, 1 => 0x73db15a5173248267e5b156d1732482678db15a51732462678db15a4ee2a06d678db15d0ee32482678d694ecee32482678db15a54926482678db15e4ee32482678db15a5172fc8266c5a3595173248267e9b15a50932482678dc75a5172a082678dad5a5173246d678db15a51732463678db15a4ee2d082678db15a513324826
  | 5, 3, 2 => 0x7dda75a5172ec82678db15a5173548266c5aa5a50932482678db13b8c928882678db161cee3248267edb15a5093246d678d815a5173245f66c56945d092fc82678d694b9172a082678dc65a5172a082678db15a5173086d678dc35a5172a08266c56951d1732482678dc25a5172a082678db15a4ee32482678db14e517324536
  | 5, 3, 3 => 0x745b15a51732462678dc05a5172a082678ddc541172e0826001e36056945ca85749b15a50932482678db1620ee32482678d8e541172a082678db1589173246d678d815ed6945cc966c56951cc926482678db15491732482668d69541173246d678db15a52132482678db157d173246d678db15a51731482678da35a517314826
  | 5, 3, 4 => 0x78db15a5172c482678db15a5013246d678db15a52332482678dce5a5172a082678db15e11732456678db13b8de32482678db15a4fa32482678db15a51032482678d8b5a5173246d678db154d172c0826745b15a4ee32482678db15a5333244c678db15a51a3248267f9b156d1732482678db15a5172ac82678d69404c92a0826
  | 5, 3, 5 => 0x6c5694f0ee32482678db15a4f532482678da95a5173248267c5b15a5173246d678db15a5172a05b678db14e5173246d678db13b8c9270826755b15a51732482668d6945cc92a06d678db16191732456678db15a5173249266c5695111732482678db15a5173247e6001b156cee3246d57fdb156d173246d678db15a51730c826
  | 5, 3, 6 => 0x78db15a4f728882678dc66c56945ca2678d765a51732482678db15a5172f882678dc654d172a082678db15a5173248c678db15a4ee2f482678db15a51728482678dc55a5173245e66c5695250932482678db154cee32482678db156cee3246d678dd45a4fe2d0826769b156d173248266c5a45a5173246d678db95a517324826
  | 5, 3, 7 => 0x765695411732482678db161d69404c96735b15a51732482678db15a51832482678db15a5172e082678db15a5132a0826719c35a5173245f67edaa5a50932482678db1560ee3248266c56953d173246d66c569424c92fc8266c5845a5173244c678dd45a4fe32482678d7b5a5173246d6001b1610ee32482578db15a5172e8826
  | 5, 3, 8 => 0x78db15a5062e082678db15a517308826751d15a4fe32482678db15a51729082678db15a4fb3246d66c56951d172a08266c58d5a51732482678db1610ee3248267d1b15a50932482678db15a4ee2a082678db15a51732483678da35a4ee2a082678d9262d1727482678daa5891732482678db15a51732467678dad5a517324826
  | 5, 3, 9 => 0x78db15e11727482678da05a5173248267edb15a5093248266c58f5a5173245866c5945a51732482678db161cee2a08266c56957d172ec82678db157917324826765b15a5173246a678db15a517320826765b154117324826
  | 6, 0, 0 => 0x78db15a5172a0820f5de36c56945ca825c82778db1541173b8c9209de36c59a5a517324827001e362d6945cc92099ee78db15a51732482778db15a5173246d155de36c5693b8e932482778db15a5173f8a8209c0078db15891732482678db15a517324820a9de36c569519172a0827001e36c55f45cc92098006c5173248207c0a678db15a5173dcc9209de36c56945cbb274827
  | 6, 0, 1 => 0x80db168d6945cc9209de36c56945cc92082777d5e36c56945cc9209de36c56945cee3246d7001e36c53945cc92099e36c56945ce632482778db16716945ca8209de36c5695411732482778da35a55045cc9209de36c56945cc920828778db15a54a45cc914dc007fdb156d173248267ede36c569424c9209de36c5925a4fb324827001e36c569404c92099e36c56945cc92082e7
  | 6, 0, 2 => 0x78db16056945cc9209c0078db145cc92081f678db15a55445cc9209de36c56945d0a32482778db15a517324a8209de368d6945cc92a082778db15a4ee324820cdc0078db15a5170f433678db15a5173a08211dde36c56945ca82084c7001e36c55b3b8c92099ff78db156d1732482778db15a53445cc91b5de36c56945d02324827001e35a517324820518006c5a35a5173246d6
  | 6, 0, 3 => 0x78db15a5172a0820a5de36c56945ce332482778db15a517324a5209de36c569529173246d778db16916945cc9209de36c5a35a5173246d778db15a517380c9209de36c56945cc923882778db15a51732482125de36c5875a5173246d778db15a51732482059de36c56945cc920853778db15a4ee32482159df178db15a517324827001e35ed6945cc92099e36f9b15a517324827
  | 6, 0, 4 => 0x78db15a51732482155c0078db161d1732456678ddc6c55045cc9209e0478db15a51732482778db15a517324820eddf778db15a4ee32482778db15a5173248201dde36c56945cc92082c76c59263d6945cc9209de36c5694a11732482778db15a517324821a9de36c56945cdc32482778db15a54f45cc9209de37716954117324827001b15a5173248b02980078db15a4fb324826
  | 6, 0, 5 => 0x78db15a51744cc9209de36c5975a51732482778db160d6945cc9209de3731b15a5173246d778db15a54a45c99209de36c56945cdb3248276c56956d17324bb209de36c56945cc922c0a77e9e36c56945cc9209de36c5925a517274827001d96c56945cc92099e36c56945cc92086d7001e36c5253248207d9e3771b15a5173246a778db15b56945cc9209de37316945cc92a0827
  | 6, 0, 6 => 0x78db15e56945cc9209de778db15a517324827001e35a5172a08205180078d69324820a414678db15a54245cc9209de36c56945cee3248277fde36c5693b8c9209de36c5aa5a51732482778dd96c56945cc9209dfb78db15a5173246d778de26c56945cc9209dc670db15a51732482780de36c56545cc9209de3771b15a5173246d778db15a55045ca8209de36c5705a517324827
  | 6, 0, 7 => 0x1b15a5173243d0299e36c5693b8c9264827001e36c56945cc91d580078db145ca82081f6001e36c4c92082907d9e36c5695391732482778db161d173b8c9209de36c56945cdd32482778db15a51732482115de35a54a5091732482778db15a53445cc9209de36c56945cc926882778db15d16945cc9209de3749b15a51732482778db15a52645cc9209c0078db15a5173248b6
  | 6, 0, 8 => 0x78db15cd6945cc9209de36c56945ce32a082778db15a5172a0a5209c0078db15a5173243e678db16216945cc9209de36c56945cc920838778db168d6945cc9209de36c56945d103248277fde36c569440c9209c006c58f5a517324826001f36c56945cc91b59e36c5693f8ee324827001e37196945cc917d9e36c56945cc928882778db161d6945cc9209de36c56952117324827
  | 6, 0, 9 => 0x78dd06c5693b8c9209de36c58f5a5173248277cde36c56945cc91b5c006c56956d173246d678db15a5173a0c91b5de36c5695251732482778db1671693b8c9209de36c56945cc915847778db15a5173246d12ddb168d6945d0932482778db15a517378c9209de36c56945cc917c56778dc56c56945cc91b5de36c5695291732482778db15a517324b0209de36c5693b8c92083d7
  | 6, 0, 10 => 0x78db15a517324820b5c0078da75a517324826001e36c56945cc90f59f078db15a51732482778dd46c56945cc9195de36c56945ca82086d778db15a4ee32482131de36c56945cc92084077ede36a96945cc9209de36c56945cc92fc827819e36c56945cc9209de36f1b15a51732482778db15a5173249c209de36c55b5411732482778db15a54a32499209c007ddb15a5172ec826
  | 6, 0, 11 => 0x78ddc6c56945cc9209de3719b15a5173246d778db15a517354c9209de36c56945cc92083977fde36b56945cc9209de36c56945cc92ec6d7001b16116945cc92099e3731b15a5173248277dde36c55f45cc9209df478db15a51732482778dc65a517324a8209df778db15a5172ec82778dd45a5173f8c9209de36c5694d0c92084c778db15a55345cc9209de36c56956d173246d7
  | 6, 0, 12 => 0x78db15a5172a082115de36c5694d1172a082778db15a51732482055e0078db15a5173248277fde36c56945cc2209c0078db15a5171b433678dca6c56945cc9209c0078db13b8c927482678db15a51732482001c0078db15a5173246567ede36c56945cc9209de36c56945cee2a082778db15a4ee324820a5c0078db15951732482678db15a55845cc9209de36c56945cc9314827
  | 6, 0, 13 => 0x78db168d6945ca8209c0078db15a51732478678db161d6945ca8209de36c58c5a5173248277f5e36c56945cc9209de36c56945cc920843778ddc6c569418c9209de36c56945cc92080f77edb15a517424c9209c0078db15a5173247b678dd36c56945cc9209de36c5845a51732482778db15a52945cc9209de36c5955a51732482778db15a52f45cc9209de36c56945cc92081e7
  | 6, 0, 14 => 0x7cde36c56945cc9209de36c56945ce8324827001b15a517208330299e36c56945cc92084b778db15a5173246d119de36c569540ee32482778db161d693dcc9209de3719b161d6945cc9778dc56c56945cc9209de36c5855a51732482778db15a517404c9209de36c56945cc920801778db15a54a45ca8209de36c5905a51732482778db15a5172ec99209de36c56945c9d208477
  | 6, 0, 15 => 0x78dc76c56945cc9209c0078d6945cd5208146001e36c4ee3248207d9e36c5693b8c92a082778db15a53f45cc9209c0078db15a5172a03d6001e36c5693243d0a59e36c56945cc92083c7001c36c56945cc92099e36c55b45cee32482778ddb6c56945cc9209de36c56945cc924082780de36c56945cc91b5c0078d693b8c920814678db15a517324b8209de36c56945cc9208117
  | 6, 1, 0 => 0x78dc66c56945cc9209de370db15a5173248277b1e36c56945cc9209de3709b15a51732482778ddc6c56945ca8209de36c56945cc92ec82778db15a5173245f131de36c5694cd173246d778db15a5173248206dde36c56945cc91b45e778dcc6c56945ca8209de36c5693b8c920849778db15a517324c2209e0778db15a51732482778db15a55b45cc9209de36c56945cda324827
  | 6, 1, 1 => 0x78db15a51732482091c0078db15a51732453678dc06c56945cc9209c0078db16056945cc96001b15a5173246d0299e3779b15a517324827001e36c56945c820cd80078d6945cfe2a08266c56945d09324bb209de36c56945cfb324827001e36c56945ce811d9e36c5925a5173246d77ede36c56945ca8209de36c56945cc920806778db15a5173244c11dde36c5694b917324827
  | 6, 1, 2 => 0x7a9e36c56945cc9209de36c56945ce82a082778db15a51732482119c0078db15a5173246a60020368d6945cc92099f778db15a51732475778dd46c56945cc91b5c0078db15a51720835678db15a5173246d029ded78db15a51732482778db161d6945ca2209de36c56945cc920836778db15a4ee324821b5de36c56945cc920837778dce6c56945cc9209de36c5693b8c92082c7
  | 6, 1, 3 => 0x78db15a53e45cc9209df278db15a51732482778db15a55b45ca8209de36c56945cc92082377e1e36c56945cc9209de36c56945cc926c82778db15a517384c9209de36c56945cc92746d778db15a51732496209c0078db15a5173246d678db15a5343b8c9209e0378db15a51732482780de368d6945cc9209de3719b154d173248277cde36c56945ca8209df678db15a517324827
  | 6, 1, 4 => 0x78db15a51732482129db15a54a51d1732482778db15a517334c9209de36c569528ee3248277dde369d6945cc9209de3719b15a5172a082778db15a51732482049de36c5694cd1732482778db15a51732482111de36c56945cbb2a082778db168d693b8c9209de36c56945cc92085e778db15a517324820d1de36c56945cc92085b778db166d6945cc9209de36c5875a4ee324827
  | 6, 1, 5 => 0x1e36c59245c9d20980078d69541172a082678dd46c56945cb4209de36c56945cc920832778db15a51732482109de3761b15a51732482778db15a517324820adde36e9b15a51732482778db16656945cc9209c006c56945cc92080a678d69541173248217dde36c56945ce4324827001e37715045cc92099e36c56945d093246d7001e36c569208330a59e36c5925a517324827
  | 6, 1, 6 => 0x7ede36c56945cbf209de36c56945cc91b414778db15a5173acc9209de36c56945cc920819778dcc6c5693b8c9209c0078db15a4c920826678db15a5173246d07dde3751b15a51732482778db15a51732482081de36c56945cc92080a7001e35a54245cc920980078daa5a517324826001e345cc92081f0519e36c56945cc920804778db16396945cc9209c0078db15a4ee3243d6
  | 6, 1, 7 => 0x78db15a517324820c1c0078db15a51732482678dd46c5693f8c9209dd4745b15a517324827001e36c56945ca81b580078db15a517208316001e36c5693246d0a5a0378db15a5172a082778db145cee3249d209de36c56945cc91b447778db15a5173f4c9209dfb78db15a4ee324827001e36c56945cb42099f678db15a5172a082778db15a5173246d17dde3771b15a4ee324827
  | 6, 1, 8 => 0x78db15a55f45cc9209de36c5985a51732482778db15a51732498209df76c56945cc92ec82778db15a51732482041de36c56945cc920805778db16896945cc9209de36c5ad5a51732482778db56c56945cc9209de36c56945cc92087e778db15a51732482085de3721b15a51732482778db15a5173249d209de36c56945ca826c827001e36c5694d0c91319ff78db15a5173247b7
  | 6, 1, 9 => 0x1b15a5172a0820298006c569324820a40a6001e36c569434c92099f378db15a4ee3248277fdb15a55b45cc9209de36c5693b8e832482778db16456945cc9209de36c56945d09324827001e36c59c3b8c92099e3781b15a51732482778db16496945ca8209de3759b15a51732482778db15a51739cc91b5c00745b15a51732482678db15a56245cc9209c0078db15a506324826
  | 6, 1, 10 => 0x78db15a5093f8c9209de3771b15a5172e0827001e36c55345cc92099e36c58e5a5172a082778db15a517324bc209de36c5694b11732482778db15a50932499209c0078db15a52532482678db15411732482159de3751b15611732482778db15a53945cc9209de36c56945cc920817778dd16c56945cc9209de36c58b5a51732482778db15a517324a3209de3719b15a5172c0827
  | 6, 1, 11 => 0x78db15a5173248211dde36c56945cc92085f778db167d6945cc9209de3719b15a4ee324827001e36c55845cc92099e36c54a4e51732482778db15a51732482039de36c56945cc920814778db15a4ee324bb209de36c56945cc91b456778db15a517360c9209de36c56945cc92081f778dd46c56945ca8209de36c56945ca82080a778db15a55b3b8c9209de36c56945cc91b4337
  | 6, 1, 12 => 0x6c5a35a517324821b5de36c5694c117324827001e35a5173243d05180078db15a4f73248267dde36c56945cc91b5df978db15a5173248277ede36c56245cc9209de36c56945ca8274827001e36c56945ca82099e36c56945cc92085c7001e368d6945ca820980078db15a4c920829678db15ed6945cc9209c0078db15a5173243c6001e36c5693b8820cd9e361d7b5a517324827
  | 6, 1, 13 => 0x78db15a5173248202dde36c56945cc920802778db15a51732482181de36c5925a5173245b778db15a51732482151dfe78db15a51732482780de36c56944cc9209de36c56945d092a082778db15a54345cc9209c0078db145cc90f41f6001e36c5503b8c92099e36c56945ce732482778db15a5253248207dde36c5755a51732482778db161d6945cc9159de36c56945ce9324827
  | 6, 1, 14 => 0x78db156d173249d209de36c5694f8ee32482778db15a517324820cdde35a5173f8c92a082778db15a5173a0c911dde372db15a51732482778db15a5173248204dde36c5693b8c925882778db15a51732495209de36c56945cc92081c7001e36c5693b8c91b59e36c56945cc91b43e780de36c5693b8c9209dff78db15a5173246d7001e37316945ca82099e3725b15a517324827
  | 6, 1, 15 => 0x78db161d1732482159de36c5925a4ee32482778db15a517324820e9de36c56945ca820847778db15a52a45cc9209de36c5695711732482778db15a5172a08217dde36c56945cfe3246d778db15a5172a082051def78db15a51732482778db15a51732482159de3769b15a51732482778db15a5172a08207dde36c56945cc92646d780de36c56945cc5209e0178db15a517324827
  | 6, 2, 0 => 0x1e36c569324820b19e36c5694c91732482778db15a51732482021ddc765b15a517324827001e36c56945cc916d9e3719b15a517324477001e36c56945ca22099e36c56945ce532482778dbd6c56945cc9209de36c59c5a5173246d7001b15a4ee324820299e3719b15a5173245f778db15a517324820d5c0078db15a4a820829680de36c56945cc91f9de36c56945cc91b43d7
  | 6, 2, 1 => 0x78db15a51732482025c0078db15a51332482678db15a51732482075de36c56945cc9208757001e36c569528992099e36c5693b8eb32482778db15a51732482099de3751b15a4ee32482778db15a4ee32482029de36c56945cc92080d778db15a5173248b209dfc78db15a51732482778db15a5173246d131df778db15a51732482778dc66c569404c9209c0078db15a5172c0826
  | 6, 2, 2 => 0x6c5876116945cc9209c0078db15a4ee32482678db15a517324820f9de36c56945ce23248277fde36c56945cc9209c0078d6945c820cc14678db16196945cc91b5de36c5695951732482778db15a5173246d0a5de36c56945cc92083f778db15a5173248200dde36c5a75a5173248277cdb15a517324821b5c0078db15a5172fc82678db16056954117325de37196945cc92085f7
  | 6, 2, 3 => 0x78db15a5172a082159de36c5875a5173244c7001e36c56945cc52099e36c56945cc9264827001e36c56945cd52099b15a55b45cc92086d778db15a51732482089c0078db161cee324826001e36c5172083307d9e36c56945ca820833778db15a51732482061df778db15a50d324827001e37196945ca82099e36c5693b8c9274827001b15a54745cc92099e36c5694d1173244c7
  | 6, 2, 4 => 0x78db15a5172a0820d5c0078db15a5173247e678db15a5093b8c9209de36c59c45cee32482778db15a517324820f5de36c59245cc927482778db15a51732497209de35a55045cc92a0827001e36c569440c92099e36c56951d1732482778db86c56945cc9209de3711b15a51732482778db15a5173f8c9209de368d6945cfe32482778db15a517418c9209de36c56951917324827
  | 6, 2, 5 => 0x809e36c56945cc9209de36c56946d1732482778d9262d6945cc9209de36c5694791732482778db15a51732482195df778db15a5172a082778db15a51732482105de36c56945cc92d082778db15a52c3b8c9209c0078d6945cc91b414678db15a52545cc9209de36c56945cc924c82778dd06c56945cc9209de36c59c5a51732482778db15a55045cc91b5de36c56945d0d324827
  | 6, 2, 6 => 0x815e36c56945cc9209de36c5785a51732482778db15a53145cc9209c0078db15a5172e082678db15a4ee3248217dde36c56945cd732482778db15a4ee32482051c0078dd45a4fe32482678db15a517324821edde36c5693b8c92081f76c5a35a55b45cc9209de36c56945cc92082f7001e36c5173246d07d9e36c56945cc92a06d778db15a517324820c5de36c56945cc92084c7
  | 6, 2, 7 => 0x7e5e36c5693b8c9209c005a517324820500a6001e36c56945cc22099e36c56945cc92080c778db16196945cc9209c0078db15a4ee2a082678db15a517324820a5dff78db15a5172a082778db15a51735482051de36c5965a51732482778db15a4fe32482131de36c5694b51732482778db15a517324821e1de36c5693b8c9208477001e36b56945cc92099e36c56945cc9208257
  | 6, 2, 8 => 0x1e36c56945ca82648277ede36c56945cc91e1c007edb15a509324826
  | 7, 0, 0 => 0x7cde36c56945cc9209de36c56945ce83248277ede36c56945cc9209de3771b15a51732482778dcc6c56945cc9209c0078db15a5173243d678db15a54a45cc9209de36c5a35a51732482778db161d6945cc9209de36c5694d11732482778db15a5173b8c9209de36c56945cc92086d7001e36c5173248207d9e36c56945cc92a0827001e35a517324820519e36c56954117324827
  | 7, 0, 1 => 0x78db15a5173248217dde36c56945cc920814778db15a5173248207dde36c56945d0932482778db15a5173249d209c0078db15a51732482678dd46c56945cc9209de36c56945cc92080a7001b15a517324820299e36c5925a517324827001e36c56945cc91b5a0378db15a517324827001e36c56945c820cd9e3719b15a51732482778db15a517324bb209de36c56956d17324827
  | 7, 0, 2 => 0x78db15a517324820a5de36c56945cc92084c778db16716945cc9209de36c56945cc92083d778db15a5173f8c9209de36c56945cc9264827001e36c5693b8c92099ff78db15a5173248277dde36c56945cc9209de36c56945cc920856778db15a517324820cdc0078db15a5172a0826001e36c569324820a59e36c56945cc9208477
  | 8, 0, 0 => 0x78db15a517324826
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
  | 0, 0 => 0xf0ef0000000ffe000000ccdd0000003322000000f0010000000f1000000000f0000000000f
  | 0, 1 => 0xdf000d000f20000200031200010000f1000000000f0000000000ffff000000fff0000000ff0f
  | 0, 2 => 0x3900200000070010010000fffffff000fff000f000fff0000000ff0000f000f0e000f000ced000e
  | 0, 3 => 0xff00f00f00ff00f00000ff00000f00f800e00e00c600d00f00310df00dd03100f00d00ce0000020
  | 0, 4 => 0xf070000f10f000f00f000060e10f10c010d10c103060200300f0101000000fffff00ff0ff00fffff
  | 0, 5 => 0x38302f001c31012c0013083003000fff0ff0ff0f07fff0f1ff070f1fffff070f10f10f070f10000
  | 0, 6 => 0xf3f3f3ff11fff31ff0f1f39ffff00ff39312fffff39312f001f393120000f39000f000f00310f001
  | 0, 7 => 0x3cefff332f3cef20ffff3cef2033223cef2000003ce0003320300f2033020c8f0030220c6c200322
  | 0, 8 => 0xcd0cdc0000cd00000000000cd00000c00c0c00000c00ccffff32f323fcfff13f323fff2f33f2
  | 0, 9 => 0x3000eccdd0000cdccdd03100fc0dd03000ec0cd03000e0000030000c0c0000000c00d0000df0cdd
  | 0, 10 => 0xc000d0ccddc000d0cc0dc000d00000c00000cc000300cfccdd0300cfc0cd0300cf0cdc0300cf0000
  | 0, 11 => 0xc31000ccd0c310000000c300dfccddc300decccdc000ddccddc000ddcc0dc000dd0cdcc000dd0000
  | 0, 12 => 0xc310d00000c310cfccddc3100eccddc3100eccd0c3100ec0cdc3100e0000c31000ccddc310cdccdc
  | 0, 13 => 0xc310df00d0c310df000dc310df0000c310deccddc310ddccddc310d0ccddc310d0ccd0c310d0cc0d
  | 0, 14 => 0xc310dfc0c0c310dfc00dc310df0cdcc310df0cd0c310df0c0cc310df00ccc310dfc001c310df0c10
  | 0, 15 => 0xc310dfccdcc310dfccd0c310dfcccdc310dfccddc310dfcc0dc310dfcc00c310dfccddc310dfc0cd
  | 1, 0 => 0xc310dfcfffc310dffcddc310dfcfddc310dfccfdc310dfccdfc310dfccddc310dfccddc310dfccdd
  | 1, 1 => 0xc390dfccddc31fffccdfc310ffccddc310dfccddc310dfffffc310dffffdc310dfffdfc310dffcff
  | 1, 2 => 0xc000000e0000c00000ef393dffcddf390dffcddf370ffcfddf310ffcfddf310dfccddcff0dfccfd
  | 1, 3 => 0xcd0fdc0000000fd0000ce00f0e000ce000000000000f000c0ccd0cfe0c0c0c00ee0c0c0c0000
  | 1, 4 => 0xc60000f000c600000e00c600000000c0ced0ffe0c0cec0fee000ced0fde000ced0f0e000ce00fde
  | 1, 5 => 0xc60cd0ff00c60c00ffc0c600c0ffc0c6c200ff20c60e10ff00c600d0ff00c60000ffe0c60000ff0
  | 1, 6 => 0xc6ce00ff00c6ce00f0e0c6ccd0ffe0c6c0c0ffe0c6c0c0ff00c6c0c00ee0c6c000ffe0c60cd0ffc
  | 1, 7 => 0xc6ced00ee0c6ced00e00c6ced000e0c6ced0cdc0c6ced00000c6cec0ffe0c6ced0ffe0c6ce00ffe
  | 1, 8 => 0xc6ced0ffe0c6ced0ffc0c6ced0ff00c6ced0fee0c6ced0fde0c6ced0f0e0c6ced0f000c6ced0cfe
  | 1, 9 => 0xc6cfd0ffe0c6cef0ffe0c6cedffff0c6ced0ffe0c6ced0ffe0c6ced0fff0c6ced0ffe0c6ced0ffe
  | 1, 10 => 0xffcef0ffe0ceced0ffe0c6fff0fff0c6fff0ffe0c6ffd0fff0c6fef0fff0c6cff0fff0c6fed0ffe
  | 1, 11 => 0xc310dfcfddc00cf0cf0f0f6cefcfffcf1cdfccff0f0c0ec0ef3cefed3ffe3ce0003ff0fc7cfd0ffe
  | 1, 12 => 0xcf7cff0ffecf7cffccddcf7cff0000cf7cedcffecf70dfcffdcf7000cff0cc6cfdcfffc31cffcfdf
  | 1, 13 => 0xf00f0ef000f00f00f000f00f000000f00000e000f000000000000f00d000000f000cf7cffcfff
  | 1, 14 => 0x30f0ef0cf030f0ef00f030f00f0cf03000ef0cd000f0cf0cf0c8f00f02f038f02f00f000f0ef00f
  | 1, 15 => 0xf8000f0ed0f8000f0e00f800000000f0f0ef0ef0c0f0cf0ef0c0f0cf00f0c0f0c00ee0c0f00f0ef
  | 2, 0 => 0xf8f0ef0ef0f8f00f0ef0f8f00f0e00f8f00f00f0f8c0ef0ef0f8c0cf0ee0f800ef0ed0f800ef0e0
  | 2, 1 => 0xf8f0ef0000f8f0ec0ef0f8f0e00ee0f8f0e00e00f8f0e000e0f8f0ec0cd0f8f0e00000f8f0cf0ef
  | 2, 2 => 0xf8f0ef0ef0f8f0ef0ef0f8f0ef0ee0f8f0ef0ed0f8f0ef0e00f8f0ef0ef0f8f0ef0cf0f8f0ef00f
  | 2, 3 => 0xf9f0ef0ef0f8ffff0ef0f8f2ef0ef0f8f0ff0ef0f8f0effff0f8f0ef0ef0f8f0ef0ff0f8f0ef0ef
  | 2, 4 => 0x300f20f30fff9f1ef0ef0fff0ff0ff0fff0ff0ef0fff0ef0ff0fef0ff0ff0f9f0ff0ff0fef0ef0ef
  | 2, 5 => 0xcf90dffcfdcf9000fcf0cf8fdefcefc31fdffcdfc310dffcddc00fd0fc0f0f8fcffcff3fef2ef3ef
  | 2, 6 => 0xfe00f0e000f00ff0f000f00f00fcf9fdffcffcf9fdff0efcf9fdfccddcf9fdf0000cf9f0efcff
  | 2, 7 => 0xf8feeffef0c6fedffff0c6fed0ffe0c6fed00000c6000fff00c60000ff0000fe0ff0f000fe0f00f
  | 2, 8 => 0xfefef00000fef0effff0fef0ef0ef0fef0e00000fecedfffe0fe000fff00fe000f0e00fe0000ff0
  | 2, 9 => 0xf000000000cfffffffffcfffff0000cff000fff0c00ff0ff0f0fefefffff0fefeff0ef0fefef0ffe
  | 2, 10 => 0xf00f00ff00f00f00f00ff00cf0ff0ff00ce0ff0ef000d0ff0df000d0ff00f00000ff0df00000ff00
  | 2, 11 => 0xf00ff00f0ef00ff00f00f00ff0000ef00ff0cc0df00ff00000f00fe0ff0ff00fd0ff0ff00f00ff0f
  | 2, 12 => 0xf00ff0ff0ef00ff0ff0df00ff0ff00f00ff0ff0ff00ff0fc0ff00ff0f00ff00ff0f000f00ff0cf0f
  | 2, 13 => 0xf00ff0ff0ff00ff1ff0ff00ff0fffff00ff0ff0ff00ff0ff1ff00ff0ff0ff00ff0ff0ff00ff0ff0f
  | 2, 14 => 0xf00ffd0000f00000ffd0fceff0ff2ff39ff2ff0ff07ff1ff1ff01ff1ff1ff01ff0ff0ff00fffff0f
  | 2, 15 => 0xf310dfccddf310df0000f310d0ffddf310d00000f31000ffd0f31000ff00f30ffeffcff00ffdffdf
  | 3, 0 => 0xf31fffffdff31fffff0ff31fffccddf31fff0000f31ff0ffdff31ff00000f310dfffddf310dfff00
  | 3, 1 => 0xfc6ffd0000fc6ff0fffffc6ff00000fc6cedfffefc6000fff0fc6000ff00fc60000ff0fc0ffcffef
  | 3, 2 => 0xff8f0effefff8000ffe0ff7fffffffff7fff0000ff7000fff0fc6ffdfffffc6ffdff0ffc6ffd0ffe
  | 3, 3 => 0xff9fffffffff9fff0000ff9000fff0ff8ffeffefff8ffeff0fff8ffef0efff8ffe0000ff8ff0ffef
  | 3, 4 => 0xfff0000ff0fff0000f00fff00000e0fff000ccd0fff0000000ffefffffffffefff0000ffe000fff0
  | 3, 5 => 0xfff000fff0fff000ffd0fff000ff00fff000fff0fff000fcf0fff000f0e0fff000f000fff000cff0
  | 3, 6 => 0xfff000fff0fff002fff0fff000fffffff000fff1fff000fff0fff000fff0fff000fff0fff000ffe0
  | 3, 7 => 0xfff00e0000fff0cdfffcffff20fff2fff312fff1fff012fff1fff0f1fff0fff010fff0fff00ffff0
  | 3, 8 => 0xfffc0cfffefff0dffffdfff0dffff0fff0dfccddfff0df0000fff0d0fffdfff0d00000fff00efffd
  | 3, 9 => 0xffff000000fffcfffffffffcff0000fffcedfffefffcedfff0fffced0ffefffced0000fffce0fffe
  | 3, 10 => 0xffffef0000ffffdfffffffffdf0000ffff0effffffff0efff0ffff0ef0efffff0e0000ffff00ffff
  | 3, 11 => 0xfffffd0000ffffffffffffffff0000fffff0fffffffff0fff0fffff0ff0ffffff00000ffffefffff
  | 3, 12 => 0xffffff000fffffff0002ffffff0000ffffff0000ffffff0000fffffefffffffffe0000fffffdffff
  | 3, 13 => 0xffffff0cdcffffff3322fffffff001ffffff0f10ffffff0000ffffff00f0ffffff0020ffffff0000
  | 3, 14 => 0xffffff0ffeffffff0ff0ffffff0f0effffff00eeffffffccddffffffccd0ffffffcc0dffffffc0cd
  | 3, 15 => 0xffffffff0fffffffff00fffffffffffffffffcfffffffff0effffffff0e0fffffff00fffffffcfff
  | 4, 0 => 0xfffffffffffffffffffffffffffffefffffffffdfffffffff0ffffffffefffffffffffffffffffdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55660000005566000000444400000011220000000000000000000000000000000000000000
  | 0, 1 => 0x55600090000000000000112000100000000000000000000000000556600000055660000005566
  | 0, 2 => 0x30010010000556556f00055600090005560009000556000900055600090004440008
  | 0, 3 => 0x530090090053009009005300900900500080080053009009005355f009905300900900000000000
  | 0, 4 => 0x5070a10a105040a00a005070a10a1040308108101040200200000000000005355f009905300955f6
  | 0, 5 => 0xa28312a001820112800120820020005570a90a905075f70a195070a15f765070a10a105070a10a10
  | 0, 6 => 0xf2f3b3aa11a7b31ba091a28756a009a28312f567a28312a001a28312a001a28200a000a28312a001
  | 0, 7 => 0x38cf76332b38ca20776638ca20332238ca20220038ca20332238ca203322288a0031221848201322
  | 0, 8 => 0x4534cd4cdc4534cd08984530894cd44004c44c4c05044c44ccbacb32b32378faa13b323dfa2933b2
  | 0, 9 => 0xc735dfccddc735dfccdd87355fc4dd87055ec4cd87055e8089870008c4c4820556c44d4535df4cdd
  | 0, 10 => 0xc735dfccddc205d6cc4dc205d68809c20080cc44c735dfccddc735dfccddc735dfccddc735df8899
  | 0, 11 => 0xc73089ccd4c730898890c735dfccddc705decccdc735dfccddc735dfccddc735dfccddc735df8899
  | 0, 12 => 0xc735df8899c735dfccddc735dfccddc735dfccddc735dfccddc735df8899c735dfccddc734cdccdc
  | 0, 13 => 0xc735df8899c735df8899c735df8899c735dfccddc735dfccddc735dfccddc735dfccddc735dfccdd
  | 0, 14 => 0xc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735df8899c735df8899
  | 0, 15 => 0xc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccdd
  | 1, 0 => 0xc735dfddffc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccddc735dfccdd
  | 1, 1 => 0xc735dfccddc735dfccddc735dfccddc735dfccddc735dfddffc735dfddffc735dfddffc735dfddff
  | 1, 2 => 0xd080855e6080c44556ee7b7dfecdde7b7dfecddd775ffceddd775ffceddc735dfccddc735dfccdd
  | 1, 3 => 0x5d7ced5ffe5d78a95ff6584ce45f6e584ce40a085848a05f664d3ccd5dfe0d0c4c55ee0d0c4c0088
  | 1, 4 => 0x5d78a95ff65d78a95ff65d78a90a905d7ced5ffe5d4cec5fee5d7ced5ffe5d7ced5ffe5d7ced5ffe
  | 1, 5 => 0x5d7ced5ffe5d7ced5ffe5d7ced5ffe5d78a95ff65d78a95ff65d78a95ff65d78a95ff65d78a95ff6
  | 1, 6 => 0x5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe
  | 1, 7 => 0x5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced4edc5d7ced0a985d7ced5ffe5d7ced5ffe5d7ced5ffe
  | 1, 8 => 0x5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe
  | 1, 9 => 0x5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe5d7ced5ffe
  | 1, 10 => 0x5d7ced5ffe5d7ced5ffe5d7dff5fff5d7dff5fff5d7dff5fff5d7dff5fff5d7dff5fff5d7ced5ffe
  | 1, 11 => 0xdf7dffdfffda4df6df6fdf7dffdfffcf3ddfddff8f0d5ed5ef7dfeed7ffe7dfaa97ff65d7ced5ffe
  | 1, 12 => 0xdf7dffdfffdf7dffcedddf7dff8a99df7ceddffedf7dffdfffdf78a9dff6df7dffdfffdf7dffdfff
  | 1, 13 => 0xaa8f56f56faa8f56f56faa8f56f56faa8f56f56faa8f56a009aa8f56f56faa8a00f566df7dffdfff
  | 1, 14 => 0xaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaa8f56f56faa8f56f56faa8f56f56f
  | 1, 15 => 0xaf8f5ef5efaf8a08f5e6af8a08a080af8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5ef
  | 2, 0 => 0xaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8e4cf5eeaf8f5ef5efaf8f5ef5ef
  | 2, 1 => 0xaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ee4cdaf8f5ea089af8f5ef5ef
  | 2, 2 => 0xaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5ef
  | 2, 3 => 0xaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5efaf8f5ef5ef
  | 2, 4 => 0xbacf76f76faf8f5ef5efafbf5ff5ffafbf5ff5ffafbf5ff5ffafbf5ff5ffafbf5ff5ffaf8f5ef5ef
  | 2, 5 => 0xefbfdffdffefba89fdf6ef8fdefdefefbfdffdffefbfdffdffea8fd6fd6fefbfdffdffbfcf7ef7ef
  | 2, 6 => 0xfacff6ff6ffacff6ff6ffacff6ff6fefbfdffdffefbfdffdffefbfdfecddefbfdfa899efbfdffdff
  | 2, 7 => 0xffcffeffefffffffffffffffffffffffffffaa99fffaa9fff6fffaa9fff6facff6ff6ffacff6ff6f
  | 2, 8 => 0xffffffaa99ffffffffffffffffffffffffffaa99fffeedfffefffaa9fff6fffaa9fff6fffaa9fff6
  | 2, 9 => 0xfacaa0aa00ffffffffffffffffaa99fffaa9fff6facff6ff6fffffffffffffffffffffffffffffff
  | 2, 10 => 0xfacff6ff6ffacff6ff6ffacff6ff6ffacee4ff6efacff6ff6ffacff6ff6ffacff6ff6ffacaa0ff66
  | 2, 11 => 0xfacff6ff6ffacff6ff6ffacff6ff6ffacff6ee4dfacff6aa09facff6ff6ffacff6ff6ffacff6ff6f
  | 2, 12 => 0xfacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6f
  | 2, 13 => 0xfacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6ffacff6ff6f
  | 2, 14 => 0xffffffaa99fffaa9fff6facff6ff6ffacff6ff6ffafff7ff7ffafff7ff7ffacff6ff6ffacff6ff6f
  | 2, 15 => 0xffffffeeddffffffaa99ffffffffffffffffaa99fffaa9fff6fffaa9fff6ffcffeffefffffffffff
  | 3, 0 => 0xffffffffffffffffffffffffffeeddffffffaa99ffffffffffffffffaa99ffffffffffffffffffff
  | 3, 1 => 0xffffffaa99ffffffffffffffffaa99fffeedfffefffaa9fff6fffaa9fff6fffaa9fff6ffcffeffef
  | 3, 2 => 0xffcffeffefffcaa8ffe6ffffffffffffffffaa99fffaa9fff6ffffffffffffffffffffffffffffff
  | 3, 3 => 0xffffffffffffffffaa99fffaa9fff6ffcffeffefffcffeffefffcffeffefffcffeaa89ffcffeffef
  | 3, 4 => 0xfffaa9fff6fffaa9fff6fffaa9fff6fffaa9eed4fffaa9aa90ffffffffffffffffaa99fffaa9fff6
  | 3, 5 => 0xfffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6
  | 3, 6 => 0xfffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6fffaa9fff6
  | 3, 7 => 0xffffffaa99fffeedfffefffaa9fff6fffbbbfff7fffbbbfff7fffaa9fff6fffaa9fff6fffaa9fff6
  | 3, 8 => 0xfffeedfffeffffffffffffffffffffffffffeeddffffffaa99ffffffffffffffffaa99ffffffffff
  | 3, 9 => 0xffffffaa99ffffffffffffffffaa99fffeedfffefffeedfffefffeedfffefffeedaa98fffeedfffe
  | 3, 10 => 0xffffffaa99ffffffffffffffffaa99ffffffffffffffffffffffffffffffffffffaa99ffffffffff
  | 3, 11 => 0xffffffaa99ffffffffffffffffaa99ffffffffffffffffffffffffffffffffffffaa99ffffffffff
  | 3, 12 => 0xffffffaa99ffffffaa99ffffffaa99ffffffaa99ffffffaa99ffffffffffffffffaa99ffffffffff
  | 3, 13 => 0xffffffeeddffffffbbbbffffffaa99ffffffaa99ffffffaa99ffffffaa99ffffffaa99ffffffaa99
  | 3, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffeeddffffffeeddffffffeeddffffffeedd
  | 3, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 520 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 520 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 520 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 520 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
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
private theorem z3_c1 : span (Z 3) 10 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 42 → Z 3 i = true := span_ok z3_c1
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 42 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3 : ∀ i, 0 ≤ i → i < 42 → Z 3 i = true := z3_m0_0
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
private theorem z4_c12 : span (Z 4) 1 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 385 → Z 4 i = true := span_ok z4_c12
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 385 → Z 4 i = true := range_split z4_m1_2 z4_b12
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 385 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4 : ∀ i, 0 ≤ i → i < 385 → Z 4 i = true := z4_m3_0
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
private theorem z5_c28 : span (Z 5) 27 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 923 → Z 5 i = true := span_ok z5_c28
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 923 → Z 5 i = true := range_split z5_m1_6 z5_b28
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 923 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 923 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5 : ∀ i, 0 ≤ i → i < 923 → Z 5 i = true := z5_m4_0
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
private theorem z6_c20 : span (Z 6) 3 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 643 → Z 6 i = true := span_ok z6_c20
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 643 → Z 6 i = true := range_split z6_m1_4 z6_b20
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 643 → Z 6 i = true := range_split z6_m3_0 z6_m2_2
private theorem z6 : ∀ i, 0 ≤ i → i < 643 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 14 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 46 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18196970219472158720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18196970219472158720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18196970219472158720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (30 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107061__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18196970219472158720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18196970219472158720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107061__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107061__k10

theorem PEqualNP.Outside.V_meta_107061__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (335674852555517242682205611446784491520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107061__k10.Seven.upper, PEqualNP.Outside.V_meta_107061__k10.Seven.lower⟩
