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

namespace PEqualNP.Outside.V_meta_108436__k10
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
def goal_63 : Nat := 0xfffffff8ffccf000fffffff8ffccf000fffffff8ffccf000fffffff8ffccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 24), (16, 48), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [18, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 24, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 11
  | 3 => 115
  | 4 => 527
  | 5 => 1366
  | 6 => 858
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf68378e2f41c85d1ea8dd6ccc823d04dc5152fd4b71feb689b0189e47ff71703725fae914dfed8f21cd90759
  | 3, 0 => 0x918b696291716faa8fbd717d8c6b18758c362e448bbf70418ae2a3628ab27ad1893fc8aa7f163995734d73e07329dba172bea51870b4fd6070108b056da20eb46d421c766cd11b486a4afee469d9126d63c3be93631d94ee5dbf75d9590da39858c8f40c56b0fee45449d17f51c78d1c4cc8befd4a162fb445f6237c45e2601244f02f6841ae43de41628893414966f2409b11db3f9bcca43eac8fe03b61d1563907401038f4613433adb03d2985df9b283e0545261257592599d1fe24a850612490d2d6211e6fea21067ca01e7a36841be4a5da14f389fc1166c59a0f2c29360f1ad14f0d96edb60cdfcc550bb060bd0b89b76c065b259f04f1423a005af031
  | 3, 1 => 0xfce33ecbfc036b60fb4010b9fa505b30f96ac998f8ac912fed726b3bece39c73ea358260e9ba2457e9ab118be899ad1de678f5fce590ad08e57e3439e0e716d1dd28c52adc8c0789db4bbd29d8f9e799d755d363d6d004d1d63a1d72d31dd3e9d2edeb67d2a3c7a2d00ab5dccbd12c21c7246f97c338bbb5c25745c0b8d1873bb7f27be3b7d7025bb5051dedb247d080aa99fb64aa6bdb7baa605d3aa917e989a7ddd1c5a0c156629fbec9599f42392c9cd4f9f69b0189e49957929399542db4989f2ddf950731db920f360f
  | 4, 0 => 0x1e675c6d1dd738f91c015a301bbe17101b6edf471b2619661afc54701ae9af2e1a894daf1a86073119eb1bd619e6ed0718fbeba2189ec82d183952b916e42eca16d03db61694497c154eb9331513d93414616412144518e3137abb8d12b6d5f21294332c12768eda12700d301265f9e311efb7c811dc56471105c03a10906915101791a00f9a9b160f9306010f5750d40f381ce10f1ad14f0d4afeed0ca28c370bb96cbc0b9530c90a2ec8fd0a0e971b09ef9ae807f69bbd071ebf1806afeca8066f640a06330e84061c2bbe052eafbb051c7e700472bdd9045035e103954410036bf30402d6f5a702532a7e0224abf701c012e700da57b700bd0afb00033a08
  | 4, 1 => 0x3f9bcca43ed5d0fa3e6dd8973e51e2723e3ad75b3e1d6c463de580153d86a55a3d3804d73d12534b3b71d5ea3b376d603b0adc883b08217e3826dadd37dc0a3636a0466f362986e935ae15c534e4ef5334209ed833e0351a3399f1e5337e785d336011e1332003f33213ba3631d047a03158f838313c33b53117db2530be33ed2fd6e65d2f196c1e2ee641be2ebf08e22ebe07112e34c3e22d8cfa512ce757942ba05f582a8157912999884128f42686288beae62886f3a12834735427fb7f8227457ed626dcde7226a1ee7d26153e2724ad80c3249477fc246b969a2392afd922ff0b2322d30a882294da8b228fe299210bef4220e001921fc31d6c1f789936
  | 4, 2 => 0x5927943b58eb1804581e88ec5817fdfa57c60ee756dabce756b1845f55f52b4f555c75455526ebc8552097f05510068b54e79d9754ac274c5481a4f05399904f53753b2c52fde877527d93c65213f3eb51c6d07f512e625350e852f350c16c735017df764ff1856e4f5f85e04f0bf3d64e7d5c364de771824db29d914da8832e4bb6d0324a879aa74a4f9fd049f7b88949cb89f54986da694917ea4f48f64fe347d7fd4347a808904770f2ed476ee54146c3630b46c276f846c025d1469881534620553f455fb319453d07c04507b7dc44525e2743bf1fad43abda9b433bb453427d0b814253385d4251db904212edfe40a47d8d405aa1b3402eebcc400ca423
  | 4, 3 => 0x77399d7c76ff9c3676de720276c66b1776a7a6de76798e25760a77db7598177e751e136e75105af5750cc4d0750556417445150873a653fd7365c1b9731506e772adaaab700d18097005d9606fd31b5d6f5958246f244f266eafd4906e9e58396e9c3c0c6d73c3fc6d4cf3226d26fb4f6c3d310d6be4915f6bb68aed6b56f85e6a8ad3a069c778f9699d610c69991599692529e46754ea5666efc1f1654c635d650e79d264de84216466d1c56412445a640b5a3d63e7c1fe637c8b7561dd4ebf601bc4175f425e615e645c585e4fc5a25d8f01a55ce551e85cb12eb45c83d6965c7e9d965bc96f4e5a98e9285a6ad5325a6a6e3759d4589a59d2c0ee59a9f473
  | 4, 4 => 0x9467e96c92f0a9a29278e4a19261dada922928a49203a6e19170396e9102fb9490d7f12690675f11903116d290183c8c8fb3c0c78f50eb028df3a4428de3a0ef8da2a4028c8af54d8c68cb478c2860108bf734638bcc6c4d8bbf70418a16d22f8a0520a8895d143c893fc8aa8905837288dcb2f887d90bee86fcfbea86f37a56869a8cae86217a1785e90c9085c518388373edf9835fd5a98292c9a5828f168e8259d86382494fbf807b57da805805df7f98b4387f03b50a7e0612dc7cf414a17c53ff687bca9c6b7ba089bf7b70612e7b2b43467aa31ae47a9865ae7a28316379fdaf07786c29ce77f9fc1377d0e37d77c44b1977bed80c77abfcaf777198e9
  | 4, 5 => 0xb5ee9f6fb5c6ceb6b5083d58b4aa679db47640beb3152c1db1a7f9acb12e9f24b12d859db107f5d3b0e76160b0e2c637b0dd13dfaf695ee5af5ac5cdaf47845fad20877bacf121c9ac7bf50aac1a0a43abd96406abcce891ab906304ab5fa8e5ab3f1031aa87f783aa33c074aa2c0761a94ac580a8caab3da8891575a7c6f7a8a6bb0a37a59a9b9ca5493e76a4f9a3a3a43d8e85a38d675da38cbafea14c7d9aa119007e9fe4319f9fda53799f1946309dc1a2c99d8ae1fe9d0f41079cb4d9f49c725f589c677a889c2fcf219c00001e9bb286d09b29c1d89b1e43979ab8d91e9a7dcb6299d5cfe6980e340a97b146df96b2475b96774fde95901ba5947e5702
  | 4, 6 => 0xd5d3bab5d5ae661fd52c4c15d4e2d5d6d4a28179d3ceebced3bcefe1d317920cd170deead0db7c7dd08c94d6cfedc896ced996d5ce112de3cdfde975cde2c592cd6710abcd49ede6cd17e9ffcc30930ecbaf2c3ccaf38a42caed23c1ca29c91aca0f113dc9e55550c7ce1594c7cd7a89c648fdb7c3dc194bc3dbba46c3abd1c4c36b2577c361adffc2ca3d64c2b4ead5c1e7b20ac1c6d95ec15176eac121bb45c0e147c6c0c89c39c0826e08c02b3ad3bff37411bef5613ebe72e73fbcebf885bcc6d318bc782fb8bc4f8156bb8392bdbb141c4bbabc7f27ba72b1cbba319b7eb9fba77db963eeb1b9154098b88b14e2b7d063b9b6b8aae3b684c84eb5f5503c
  | 4, 7 => 0xf5de8f6bf4f47500f44b30a1f2db9c81f2db0d1df28730a3f246fd64f220aa00f1d41ea2f19a2df6f1919392f117c66ff0f3aa6af0ee8d0af099ff9fef09e8a1ee6ab701eda27182eccaca96ecc151bdebfdf716eb7461e3eb2a84f8ea7ca2d2ea0bab09e9a344c9e97e4f7fe97947f2e96a778ce909217ce7f8da04e7c0e43ae6c7a559e6b87bebe6abdb14e60988bae51a0b0be47ef8b0e4225c86e4158a2de3f742f5e3a03a45e25edf3be228194be1e1a86ee0e9d55adf6102aadf4ec131df303d6adec61852de4aabd2de305198ddfb9bfedda182d0dc06d8b1db7c93b1daad167ada68f7e8d91f1a67d88953b3d8589c6bd7615eb5d736dc59d5e5f376
  | 4, 8 => 0xffea0f93ffd8b7acfd4a53f9fcb91d3bfc6e471afc3c9d96fc2f3d4bfa86c23df99f8d4ff948915bf8ac912ff7f28dcbf7deb3a3f7190bfcf6c85806
  | 5, 0 => 0xc1508ab0be3ffc30bbfb28e0b8e07950b38ebe60aa967960aa902330a9ed4870a52c0180a1ed27d098ce866095cae8a09534d29094735c209447f510938680709308a8508df58de08d010fd088fc13e0883171b087e210f084de90c07f69bbd073d06f206fc084b06c73e9906aa428206a973f705f8968a05d1bf910572e7a904d91b3504c24e3a04acf974049fc547045a31c5045035e10443589004031eb703f7a40b03cb9f6103bc4e1f0395441003521989033d4fa70334753702de112f028e06ff026b538b0268e32c02620266025e5084025da04a025a327d020214fd01bb348101b052b5016217b800cd251700847360004da7b000094a5700033a08
  | 5, 1 => 0x178dd166177c84401768039c172c9edc16f4bd9116c82cb916827204163e4287161b544f15c7d8c51584d33a15522d0014e2bddd14d9ca70147ca2171458838f13f3a23013c9b4c7137556b7134dc8f613416f15133622cf12e4520812e25bb912b83a2a12a296b9128f11a5128d22c3125b452f123d7664123aa32011e323be11d66487119e07e211912a05118661c7116edf48114b651f1134c954111b9ab410db8f9d10ca00bc10c2d2d710b4450410aba658107ccc2b1045747f0fa7e5ba0f4cb4460f3e842d0e7a64700e67f23c0e62efad0e205aa30dfd394e0dd09ea60d5989820d2695480ce0e7820ce076eb0cd73ee60cd73c8e0c8129690c6e0058
  | 5, 2 => 0x227d7602225293a72251ff68222d90072219ec7622094a8b220256a921f09a2a219710852117784220f75b5a20f3f92320ee334f20e6c00d208757682062ddd9202873352012dee1200fae582001fb171ffca32d1ff8e2141ff5872e1fc37ff61faaa9621fa66fca1f7bed6e1f0469a91f01a0ae1e87e4731e675c6d1e647e261e61c7a21de9dcf51dc13c901da53df11d6f3fd21d6ac6a41d3d16731d2a2b4e1d26423b1c6514471c5e45b51c37c9811bafcb001b69c04a1b2ebe321af6a3d61ae32a391ade1e5219ffae0b19b20ce3195d11de195ba19d1939724f19252545191cdc0d1903006a18d14bad18b965df182de78f17f8e33f17b577ad17a2d2bd
  | 5, 3 => 0x2ea1b13c2e672da42e61a2d32e34c3e22df5eb342dd3b0c72d9753702d7c113b2d6fecbc2d413df32cfde35d2cd4fb9f2c8e72332bdc6d1a2bce28e12bc607db2bb8a0772b9d786a2b0586a02b023bcf2ae09e972acd76532ab6d6a02a5e4fbe2a43abb72a25a1182a10d2a929faa0ef29f7843a29cdb0bc2988b0dc295e1a1f291e187f28e4c13a288beae628787444284c669d27b20afd2748a479271c0af9266a0530262c23dc262c001025d6444625d5c2eb25826ef3257bfd9a254a09ad250324b124f23b8224de8535247d35e92449ded2241df83e2418bf8f23b3cb3f239759de239104242375690e232b6815231729f022ff1e5d22d30a88228e2dfd
  | 5, 4 => 0x3ad0183e3aa243643a8e6cb13a7849183a3ec4f93a0d2d5f39d5d0ac3996b17039816622397c2e233882791f387ed2f3383c03dd382840ff37866f11375667b036dce18836a75b373663e3d33612418a35ed1da435bdf3553574572e355c5a49355a3f8f352d5a783518919a3460a2d1344bb385344a0420343038db33bb8756339ae0f83386b123336a6476333af1de33292e07331d4d4f32967911326fcfc0326f47aa325e1c6c31fe0d0531f109a731d6a61031cde36431b120433174cb8a3146f45730cf848730cbe07c30ca8a8030a56afb309c702a30843acc3058c0652f7c77152f5a073d2f2806c62f2376372f085c782edb52a32ebf08e22ebe0711
  | 5, 5 => 0x48d2b01348366752481eb31148052aaa47faf9c947dc1fad479bd697477548e0475281cd472d29ea4712f20746eaf101469df15646988153468fb7484684233f45aa01d4456a0da9455c568f455891e0455665ca454a8f0c45178d9045142fb344f15a01447fdc7344525e27444b45f1433b7a234331cb9d42c2df30429c56e94251db904234525b4233185b417e354b417b7bfb4158260c414f5b9b41095a6740d5c5d340cfc2e240af25044022c6b93fce893c3fbc1cc23f847cf53f446f073f349da03eb96c723e92487b3e66698b3e3d8c273df292063ddade863d1653c73cdc011d3cad9c433c8c569c3c42916b3b1828e53b0d862d3ae911df3ae7d0a7
  | 5, 6 => 0x52c5b77852bcec67529fba64529b351c5295d8ff52916cdf5290449e5285bee1525db64c5230681b5205b3f851d53b5d51c85018518c9852518bc3c5515e6cf951042cd050f3d63550cf540350cb2b7950c3a06450800a0a5076c93b4ffc954d4fd014534f7b00dd4f6cd6a04f5a5bb44f577c8a4f4d4ca74f4337e44f17c0474edf59054eb288484e82c8634e6117d64e11a42f4def34be4dd467a74d9404604d793c804d4d36414d41bcf34d0522bd4c90df3d4c8c33ec4c5d8cf44c280b0b4bd88e9d4bc1fa4c4b8d8add4b76eb2a4b31b3d74b2aa5824affe19c4ab798c44a925d2c4a923ef74a8d5b5849aa6efd49a8fe61497971f7490e86ad48ee6255
  | 5, 7 => 0x60d6266a604e749d60173e815ffbac6b5ff654bb5fafd9e55f98a71c5f5c3e965f5887305e4a749e5e31aa595e1791f25df0df425deb3b935de385605dc0b3195d454e925cd702ae5ca277bc5c74714a5c6c3a955c52ff2c5c34a3835bbdea0d5b43d9fb5b2f8bbf5b0f21b05a82c9205a6d8e545a56c5fa5a4a35135a3ab9d059e3104159d783b559d038e1599f16e65983aba25948ee2a5948d5da592e034459261f81591381dd58e85589580ac76057d7751757ada84e5766447b5694a492561cc2b455fa0010557ba2615545d1d354d6aa0e54d02ab75485cacc546fa0ed53fb066853bc11e7539b2a7153679b3f53624b25532f5c3452eec2c752d83cd9
  | 5, 8 => 0x6d622dac6d4bb8f06d13f0646cbc1b146c8919b36c73f9c46c3b2beb6bdd55766b8e682c6b618d8e6b56f85e6b3c3e996b3869156b00f3086ae617c06aaa96716a5b304c6992c49d696691be692a102b690203f568d60ea468d3848068ccb00268aad0e268355d6a682f7f466806c50167e8ff2067bd829367ab058b679aee0e6742c9366710b3c066d0fe6c6681e4f8662d86e8661fff7e65f8c3ae65ce415265a6801c6550e789654c635d64e4416864dfbe956486675a646784596466d1c5645746f1643bdc2a6403955063d3cae563d2ed4463767e4c6361f676635c6b7362f466e562d0424562c1930362972e0a6269df11623b908561cb900d61878c31
  | 5, 9 => 0x7ac307057a8f0a027a33a75f7a3223ef7a28316379fdaf07799a995579982f1079715e36794d2a3578ef740f78c8c1117838bd6a7810c32377c33c6177b2a73e771adf5076a6f2ed76a0680476757d8d766b6d2c7652266775e3984675c9bd8f756cde63754994f875464425750ac3d8750a9f4874f70e50747d759a74373a7b741dbc0673aed75173abece1736e9081734e5fdd72be7d68727e8ec57237ac4e7207a96e71aeb49171406e987123d0a370e8ab1970c6309b7094df4c707dbe047071a95d703d8e66703d8d156fde726c6f9a60426f5558a86ebd60ee6eba0fb56ea7c7856ea524106e67fb316e3f9ba66dee67e16dd068d16dbd6eae6db55080
  | 5, 10 => 0x875f9e6c872a8f3186a9da79864adbad8642274285b2a79685a6dfa285972e5d8587a68e854ea94285164c9d84e7240384c8785b8441b93e8431f08b83f54e9183db0d0e83c2ec5183ae8fff838f44b6833fd516831ffd5a831fc137828f168e81f8d22381e036f781a6c248818b48c08188e41a81831c85814fc7ca812577bc8125456e80fadcfb80dfe25880d625bd80b490e38088678d804f83a1803226f58011cfdf800ed15f7ff96e247fb6138e7ed7a67c7eb18a9f7ea5e3427e70d0a87e3159a27e2239197e07921a7dfc55fd7d9717387d48dbaa7cdf9d1c7cd6dda47cb51ac07c83fa2e7c3def1e7bbda2687b77141a7b6dc8d17b6b26c77ae098ff
  | 5, 11 => 0x944b4dba93f6543493ebb1c39387f3139383c3909306338592f8097f92c07c2892b72fbd921916fa91d02bb9919d30bc9171fda39127a47790f4a3c290bf2ac190a217fc908ce6cf9075958f90281f459008da148ffae1398fd048e28fa352d78f7d75788f6a9b5e8f65cc748f48c3a58f1b5b5b8efd8fb78efc8de68ee7445a8e944cba8e907d5b8e2fcaea8e24b6c48e03bf888dfc2aed8dba9c428d7d9de38d72c0518d54e05c8d2560e58ce0feb48cd3e4698c79b5268c6e553a8bebacde8bcca44d8b87c7218b70a3758b42111889e2b3178955cc278921a23c88cc1a6788ca71bb88a54dd5885aacca87fd623e87bb583487b277288799548b87613c02
  | 5, 12 => 0xa1ec8581a1d02890a1bb5144a1b66696a16185b5a0c89a539fbdde149f5d440c9f30e5329f15bd259ec531a99e9d4fb59e7a808a9e45bb0e9e2f1b5b9e08f0349de4668c9dc023059dbd4bc09dae2f3b9da32b9e9d6fc8f59d4a38e39d4932ce9d2edf449ce920829ca689659c974a639c64f7779c63a1369bd46f8b9b3daacc9af1a6d19a6137be99ee509c99e249eb99d686b99970388c9941429c99358bae992f0a04992b6b7b98af6061989cc3f09884de059868164898594b8497eb23e597c74738979dde0e97620dce97607c8e974f65e99716d45f970ee745969ade5896774fde9649a74695f5585f956870619533171e952d84f8949861fc945f04c8
  | 5, 13 => 0xac9a9a26ac7be725ac3dd80eac37cd3bac2e2b0fabe56ea7abc22377abaf2061aba085baab96558dab326613ab31f666ab1d3716ab19a095aaef81dbaad9f96aaac1c22eaab98ddaaa994619a8bb79a0a88be59ca88a08e4a83fa4ada7f17b8fa7e9b3b7a7d8973ba7b51e29a7769140a773cc94a742aeaba7402b2ea719dc19a7023bcca6d91a4fa6d70828a6cf8c91a6ba2feda6b33699a6ac85cca6a23676a69dbdd1a688a08aa6821a40a66945c9a666b2f9a640d54ca5e78c65a59165cea5684dfaa534271ba490e4fca46cdf88a4329f1ea37fa95fa34ccabba34c049aa3413974a2f7c798a2c5fdcca2845312a2822732a25f8e54a255ec0da21e0a8a
  | 5, 14 => 0xba1f0eb5ba1f0c5dba07fc03b9e5d7d3b9cd3d68b9cb3344b8d98466b8b723fbb8ad7f39b8a0601eb88b60e6b8509e1fb837cc71b80183a2b7bdb280b755253db6ad5c5db6915068b6149ba4b5f5503cb5d1bd8fb5c86647b5ad79c7b5ac9716b521d369b5058be7b4f3c0b6b4d70275b484d6c1b46aa33fb443d81ab3a3c63eb2d771ebb2ac420db23e9c82b1d0095cb197cf92b19242abb184f7d2b17ffef1b16ad6c1b1405465b11e0eb7b1143695b1136f30b0dd13dfb0cefa4ab0ae4428b05185b0b025e0feb0101bebaff18c23afb3235aaf695ee5aef5f4e9aebf4213ae8f3372ae761a3eae2a8a69ae14f4e6adb1b80dad84b975ad0ef62baccb79af
  | 5, 15 => 0xc5a0bc33c59c8622c5938cacc5769d1cc56ca22bc4fb1a9ec4f8b4ddc4bce472c4b75487c4914adcc4573584c43c8d60c4300942c3d57869c3880913c3861256c324740bc25d03a1c2130a83c19962dac183ea12c155cd02c107291bc0ca83e9c03daae7c03451a2c003e921c002d83fbfcef5f8bf854633bf2582a5bee5d7b1bed11ef9bebda37ebe934fb4be8ab143be251f1ebe0052b8bde87088bdd5d05cbdba6400bda445c1bd9f0e1dbd62c6a2bd539bc1bd1e8435bcf785dabce07baabcdb4307bc71a72fbc6ef27cbc4af4cebc03baedbbf3e96cbbaeac0dbb7f30e1bb0ab1c1baeee8e9baed8d9bbae1668cbaccf79abaa33badba6335bcba5b6c0c
  | 5, 16 => 0xd28e64c0d27ce222d25e0e47d2534c70d18fd6add18fb7f8d18ed988d15bca1bd1591894d1348cf6d102c2cfd0fec72ed0dd1eb3d04f4769d00ca78ecfd61482cf9b9ebccf7e45bacf3c2a5fcefd3637ce496112ce2d2e4bcde81a04cd5aaeb0cd577e27cd4d26edcd4472fccd380d04ccefe047ccc8eefcccc3bd3dcc679555cc3a7a0ecb386321cb269dc3caadef0eca6ad76fca3d6618ca29c91ac97f9950c948329bc92249cbc91682c8c8ff8727c8e55ee7c8d6c0e0c8d3dbd6c83b68bac81f4512c7f3b449c7f2201ec7f0881dc7af3e81c76f8becc7477ddac71c2625c709aed7c6e0ea3bc6c5dee2c6a4e1adc67c284ac6670782c65fd4c7c65e3ff9
  | 5, 17 => 0xdafe01e9da85435ada7b5f73da76f003da5eda58da54d56cda45ffc3da3c35dcd9fc28ebd9c707d9d99fdf10d99edd3fd9984439d960ce75d92de8d4d913ef31d8b54c6dd8af0c8ed87eca97d854fe22d849b591d833f3e3d8323b7ed7b0afd5d7a3211ed794942dd7806947d7766248d76d70e7d75cce08d6c76f17d68801e5d66fbae1d64774e7d6322a42d6306b5ad60d5102d5f2bbd5d5d3bab5d5c70b38d59a6537d581b7a4d5620d4dd5218509d4d3708ad4a66e56d4a447f0d48eede0d463dac8d45ef256d41679e9d40ce887d3c3ff33d3b30d2cd3988779d38e3526d36cc114d36b7282d31cc598d3011eefd2ed4bbbd2d36c29d2ce36d3d2a19f05
  | 5, 18 => 0xe5ca48eee5c42ea4e5c296c6e5c18b48e5b86001e5b6865ae5a50fd1e59f57d4e52e107de51a0b0be50916fee5006501e5004e88e4c5bc9de4aedbe5e49e377fe460bd64e3489015e3484653e3451700e304e3c1e2e04f76e2cd9d63e29091b2e24f79efe235a5a9e1c8b963e1bf96cce190c29ee16d968be157e5fce150b729e148ad8ce12b4448e11ef245e0c609b9e0c2f5c5e0580566e04e7595e0015e6ee0001163dfb79f8fdf44a7acdf31e557df23893adf192824de13b04bddee4a8cddecb329ddbe194ddda09034dd8be815dd88b0f3dd7c1569dd7a362cdcfe8480dcc9f9a2dc94a494dc123930dc02bc22dbf491e5dbaefd73db77ddafdb1b8096
  | 5, 19 => 0xf2ef1263f2ecd598f2b5422df28730a3f23fb4abf2138996f1e91563f1c8d2f0f1a12a5cf17c89a7f1385405f1365513f0f24b23f0cc9062f0c12065f0bf849cf0026914eff5aa1cefe426b8ef924ed6ef333455ef102adceed98017ee8e859cee70addeee484ac1ee0f4776edd55083edb37799ed25064fecfa83f3ecf0a546eced23a8ec2b8227ebedbbdfebd4db2ceb856dbeeb735b7feb6f2af6eb60b92eeb44a89aeb2ee120ea9bc983ea18acbfea04092de9fd8954e9fa2499e9eff5dce96a778ce957ad7ee952b5fae8ce7151e8657f3ae83b3bdfe832a85be82fa076e8228002e788c630e754bd06e74fbb2ce6c6a498e6a3e1f4e68f825fe6742d63
  | 5, 20 => 0xfc662db1fc5b533efc24eccafc0b271dfb7326b3fb6c3703fb3bb51ffb37048dfb2cdf55fb0411dcfaefb676fac1ce00fa4e3850fa4803bdf9d403bbf9d33f3ef9ba6bfdf95062c4f943d659f923d1ecf909ca1bf8dc9939f8b7fbc7f8abbd26f88a61d5f8727551f86510bbf83a78a0f7fbd22df7fb6bf1f7d58cbbf7a79a63f76dd305f71b9671f71b773df7049477f6f23eccf6e2eb91f6da121bf66d5357f6561caff63fdbb0f630161df609a54af60545d0f5f969a5f5916517f55b3fc5f55a79e4f523ef7cf51b0d51f503743ff50128d5f4e22f4df4abc912f486daccf43d421ff428106bf3fdc3b5f3c398d9f3986f05f38dfe05f309a03df305966e
  | 5, 21 => 0xffd8b7acffa9ec47ff982a3aff63f199ff50ff55fee8feb7fe9d9ed8fe675092fe3526a8fe29f2fdfe12a015fe08e54afdf889b6fdd331f3fdcf0599fdbe990afda36235fd70665efd17e422fd12f81efccb5bb4fcc2d0ac
  | 6, 0 => 0x13d3d5aa13d2224a13b45aae137a88fd1318f6721252c7fe12518a1a123d766411f189ee11d58a0811bc967a119e07e21162bb26110e5d16108d6dfb107e9cd91073d4a31064562710550f1f0f1d4f220f13f97e0ee46b7e0e9dd9ce0e7799c10e3d41a10e239eb20d8bff020cfc97570cefa10e0cd73ee60cb26ec30c6db15d0c1f0e000c1508ab0bbdcae60b8506bb0b1211600a4423ee09e50258089f33cb084bb7c307ca88f707b7d8dc0758a4b006fc084b068b880005fd5b9805c16e2804971f27041fd705040f9ee502dfa17f02de112f0298d1d7026b538b0233cdd8022cc5a5021bc78501f2afb10143c50100d2cec200cd251700bf5a2e00472e26
  | 6, 1 => 0x255e3d8d24de89592458c755243361de2427675d241d4e5323c7684123625cbf23453a87233e2fb2232b6815232a2f9123068a0122ecda2f2284770821bdd8fa21929846216e0155216351582151742e20c46e74209774912061d50f20426ff6203d2ca42012dee1200fae581fe5ed231fd30aa21face0891fa66fca1f7bed6e1f6655fc1e3fc1051e268b4a1dc4750a1d96888e1d2c03951cbeb3591babc2941b27ec1c1abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a0e430b19ffae0b19421b8b188fb270184038d517e6a14b17a1d4e0177ca58616f4bd9116beacff16be2ba416a993be163e4287162b8936157dfcbb14ba503714b33fef1418f1d3
  | 6, 2 => 0x3626a5f935c14f993542839335092c4e34225f2a33efb1fa33cfe40333ab47e9337bd49d33201ef3331a168c32fa1c9832f0feb832dbd398328c7aad327b491d325e1c6c3237c45432227313317830773155c7bc311523a930f9371a30cbe07c3058c06530426352302f7f702ff722cb2f7ab1342f3f17542eec600d2eb078632e672da42e5ce8c32e33539c2dd3b0c72d9753702d9604fc2d15b2c82c7a8afd2bcf76f72b60b1d12b5a38e42b3059cf2b2bdc5c2ada44522aac4f872a9081922a7002102a55b8a42a25a1182a0b016e29a703d029999734293ab39028f9ea3a28b66c2d288beae62844556e27f476ae27b687b82783a867271c0af925d677f7
  | 6, 3 => 0x48509f2348476cbe47cd49bb478290824769b00847262b3a46e95f6c46e268c9468a39f0467a5793455ae2854421c37643839dd5437ad2c443511705431ed64b4318d0d442d74538429c56e9425fb333425f623e423d6f4542261df3421188b84203767241b38e97416bc30e40cfc2e240cf7f423faa0f863f904bf93f3fdaf63f08f0b43ef8d7bc3e3740d13e1787fc3e0563833c97f3253c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3ab4eac63a8189a33a46a2a23a25176d38f8099238ed93633882791f38598945383cba103800e7bd37f376e3375667b03747a33c373fe0343728610b3726a6e336e93c0f36a436823686c9cc3635668a
  | 6, 4 => 0x5a2630c359cc82f159199dcf58f343c758c48c98584e7c465800af9357fff4be56d2657456b6aa0b56a42bcf56816423565c8c945637f07a561c13c35597d1b055152d4e54ebfe0954d31b005404d90853d9c15753cb1d3b53b866f553a382e352bcec67528ae3b35283cb5c51cf165451940cc751554ac75153fc5351362ac950c8629350b4682e507949fc5076c93b506dc0425040efe94f89ea6c4f7b00dd4eaf84f14e2b8c134e0334ef4def34be4dbd02604d10a3b14c8f8b814c8c33ec4c6f61cd4c2c42b44c06b8254bc1fa4c4b4314be4a9d762e4a3abaf44a11bb6049f6935349f314bd49aa6efd49a63be64964c3174926913c490ff18948f33019
  | 6, 5 => 0x6e67fb316e1475e36dba8b396d9d83796d508f746d2c97716d15c5bb6cbc1b146bdd55766bd916aa6ae617c06a7a24be6a56156d6a4240da6a3592ee6a154a5669f5792069312ed568d3848067e78b16673363ea672bcafc6710b3c066c328366681e4f86645b3a5662d86e86628f90d66077b5565b5203965440bea648dba396424cfef6403955063f86b9f635c6b7362a9da60626c9aee61ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f605073745fa7d13f5ecc520e5ea5d7675e6e6bde5e4e28745e099f4d5d1606c25cf912485cd702ae5c9d32895c5e339a5c49674a5bdd6f095b06b72c5acdc93c5a9fccc9
  | 6, 6 => 0x831d3b79831a15d582859975823479d081e036f781a360e5819149778115ff06811087fe80b8d942804f83a1804e352d800c08e37ff96e247fe38c177fba74437f29db1a7ed86a567eae52a37df19bd27d483bb77ced3f907c8343cb7c70acdb7c4e6ee57c45ad7e7c12c6ab7c088cdf7b6ccb7a7b3afd9f7b301d977ae1cc027a3e34e0793b9221790f0c3278ed8fab78e5caf77826769478247a4177f551e777c869c377bc7acf7778a69a7733446677255e1c77161f9975e3984675a50a60758f91987580196f755bad6474787b7f734110bf72b5b2607246ca77721410dd720dae277202970771dc8eb77147ddb07094e4686fde726c6fbc80dc6efccbdb
  | 6, 7 => 0x977fb57d96d76d9f96a2744c96402df9960124e295fd81019526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df019286e5ae926bdd1390d6153c907c9566901a8c90900c538b8f65cc748ee8e5178e2d73338dc125a48d13ca228c2ce74c8c2983ba8c0f4c408bbdd7668b9539878b5ee6068b5e8acf8b0255648af4ea4189b7e9ab899b077d89917c1f896d46be88ca71bb88a54dd58865dea087d0b47b879233e58756ee2687271649871a62ca868fea9e865812738654e000854ea942853f845b8533794e851cbea085164c9d8505f60184e7240384b43a9184a986b684941f588402cd1183cd53da
  | 6, 8 => 0xa98c50e3a9578f43a9399454a9272e61a7e72ad3a727e641a6b33699a659fc6ba5e78c65a547fd17a49b422ba33b3f73a326021fa2daddbea264a4c8a2421a9da228bd1ea19e916aa1537116a137a000a0da3fd3a0ce4e93a05598a79fa82ea49f6e672d9f58456f9f4d40e79f47bbb29f30e5329f15bd259e7a808a9e45bb0e9e2f1b5b9e1595ea9e0dbd169dcdfd5f9d6fc8f59d60278a9d4c0f8b9d3c54cf9d1529409cec116c9cd7c86e9ccdd7609cc9eb919c467e799c296cd39ac7edde9ab8b7ce9ab057009a8677eb99e249eb99cf20bc99a208f79949cbf9993a2a0899330d2b98c0fff498995e8e98758bd39831b2f1980c8a499794ee85978f8c23
  | 6, 9 => 0xbdffebbcbdd53dcabdc03678bdb3e450bdac25f6bd27e8bbbd1e4c92bd158983bc7ede10bc4af4cebc2d8309bc1b571dbb8024b6bb1d02e4baed8d9bba6335bcba07fc03b9fa3e92b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b0067bb8660fa5b7f033fdb7b81514b7604e59b756617ab74b3e38b74203acb65a9a98b645ef01b6245d62b6149ba4b5eea7e8b5e7039ab5ac9716b53e2772b4f3c0b6b4b100a1b4368c92b3f83c3eb2d0f0e0b193d19cb1503b6eb0c1e12ab025e0feb01eb719b01037e0afa94676af455a95af2e2725aebe3915adeb8e97adbee75dad8192d2ad4c29b9ad0ef62babd1ce00abadfb45aba085baaaca9169aab824ef
  | 6, 10 => 0xd2869fc0d1fce127d1e29dcad18fd6add14559c6d04f4769d04b8feed0028e09cffc5625cfab6502cf764727cf48df1fcf3c2a5fcf14380ccefdef5bcee2f620ce5e7691ce0cb97dce0c3e43cdf37e53cd974070cd577e27cd5739facd44cd80cc576b08cc35c40ccbf350a5cbc63ce5cb54035dcaf3b50fcaae8294ca9f4341ca821623ca6dc8b2ca5cc39cc927175ac9202378c81ab465c74e1866c730abb0c71353fdc6670782c5906acac5622e4dc55711b9c5475b0fc4edefccc4cc410ec488a302c4421c25c216fef1c200fca8c1d46443c167c752c11f18b5c0913df2c09048bdc05c9a54c0579f48c021465fc0162ac8c003e921bf8b44f0bf569422
  | 6, 11 => 0xe4fb287ce4bbaa12e4a979f7e4716d0fe3b4f0e8e36a6108e3451700e334c597e2e04f76e27d7739e235a5a9e21f8cf5e1933521e173b94ee148ad8ce117b3d2e1077c27e09dfbcce0015e6edeee27ecdec00046de15aa77de00f521dde2ecacddba8595ddb835e9ddb3449cdd53a166dd3ef29adcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4d9984439d94ee17bd8e0665fd8d80e0bd8d3399bd8b486f5d8af0c8ed878299ed74d68bcd62ae13dd5fe3bfcd5bfeeb8d57aeb5ed541c232d5067746d4cb7836d4c31f21d4a036c4d4823c91d3e3d855d3c8b82fd36cc114d29ce071d295d5b1
  | 6, 12 => 0xf5f969a5f5aafe1cf566c459f5013eedf50128d5f48b452bf32371f6f2efe03bf2e9132ef2bffb5af2bf0bd8f2a2b254f24db3b8f226975ef2184e9af1e91563f1699345f101ad9ef0e60ae7f0cdc61bf0c2a293f0c12065f0ac8b34f002dfd9f0026914efa6e514efa45349ef860791ef0e13f6eeb392ddee4d150fee2bd2d8edf56e48ed80b709ed7d2d17ec8750edec2f8c84ec2db48eebedbbdfeba48d01eb5f57cbeafad8feeaddbe6fea18acbfe9e711a8e9c00856e9bd5441e924edcee909a3aee8fc5d97e8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e766eb92e758e99fe74409ade6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32
  | 6, 13 => 0xffe9bb3bffc22430ff63f199fe675092fe40c84dfd54fe89fd2be6b5fcf7cf8afbdf5e92fb579f69fab50422fa9f5b04fa4b085dfa2d8d55fa0265aef9ba6bfdf979ff51f91bc0fbf8d00aecf7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af65560c0f62e76c6
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e40cfc2e23e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb02de112f
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x33330000333300000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aa000000aa00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000000000000000000000000000000000008888000088880000000000000000000000000000000000000000000000000000555500005555
  | 0, 3 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0
  | 0, 4 => 0xaa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00000000000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000a000a000a000a
  | 0, 5 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc008800cc008800000000000000000000000000000000000000000000000000aaaaaa00aaaaaa
  | 0, 6 => 0xffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 0, 7 => 0xa0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff
  | 0, 8 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa
  | 0, 9 => 0xfff0fff000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0000ffff0000
  | 0, 10 => 0x3030f0f03030f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff
  | 0, 11 => 0x3333ffff00000000000000000000000000000000000000000000000000000000333377773333777700000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300ff003300ff000000000000000000000000000000000000000000000000003300330033003300
  | 0, 12 => 0x55005500550055000000000000000000000000000000000000000000000000005050f0f05050f0f0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044cc44cc44cc44cc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff
  | 0, 13 => 0x77777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000005555000055550000
  | 0, 14 => 0x88888888888888880000000000000000000000000000000000000000000000008888888888880000000000000000000000000000000000000000000000000000888888888800880000000000000000000000000000000000000000000000000088888888808080800000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080
  | 0, 15 => 0x88cc888888cc888800000000000000000000000000000000000000000000000088aa88aa88aa88aa0000000000000000000000000000000000000000000000008888aaaa8888aaaa00000000000000000000000000000000000000000000000088888888ffffffff00000000000000000000000000000000000000000000000088888888cccccccc00000000000000000000000000000000000000000000000088888888cccc888800000000000000000000000000000000000000000000000088888888aaaaaaaa0000000000000000000000000000000000000000000000008888888888cc88cc
  | 1, 0 => 0xa0a0f0f0a0a0f0f0000000000000000000000000000000000000000000000000a0a0aaaaa0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088cc88cc88cc88cc
  | 1, 1 => 0xaa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000a8a88888a8a88888000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa
  | 1, 2 => 0xaa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa8888888888000000000000000000000000000000000000000000000000aa88aa8800000000000000000000000000000000000000000000000000000000aa888888aa888888000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000
  | 1, 3 => 0xaaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88ffccffcc000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 1, 4 => 0xaaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000aaaa888800000000
  | 1, 5 => 0xaaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 1, 6 => 0xaaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 1, 7 => 0xaaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0
  | 1, 8 => 0xaaaabbbbaaaabbbb000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf
  | 1, 9 => 0xabababababababab000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa
  | 1, 10 => 0xbbbbbbbb33333333000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000afaaafaaafaaafaa
  | 1, 11 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c08080c0c08080000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbffffffff000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbbbbbaaaaaaaa
  | 1, 12 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c8c8c8c888888888000000000000000000000000000000000000000000000000c8c8c8c800000000000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0f0f0c0c0f0f0
  | 1, 13 => 0xcc88cc8888888888000000000000000000000000000000000000000000000000cc88cc8800000000000000000000000000000000000000000000000000000000cc888888cc888888000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc008800cc008800000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8cccccccc
  | 1, 14 => 0xcccc0088cccc0088000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cccccccc000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc00cc00
  | 1, 15 => 0xcccc8888cccc8800000000000000000000000000000000000000000000000000cccc8888cccc8080000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000cccc888888888888000000000000000000000000000000000000000000000000cccc888800000000000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc0808cccc0808000000000000000000000000000000000000000000000000cccc00cccccc00cc
  | 2, 0 => 0xccccc8c8ccccc888000000000000000000000000000000000000000000000000ccccc8c8ccccc0c0000000000000000000000000000000000000000000000000ccccc8c8cccc8888000000000000000000000000000000000000000000000000ccccc8c8cccc0000000000000000000000000000000000000000000000000000ccccc888ccccc888000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccccccc000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 2, 1 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ccccccc8ccccccc8000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc88cccccc00000000000000000000000000000000000000000000000000cccccc88cccc8888000000000000000000000000000000000000000000000000cccccc88cccc0000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 2, 2 => 0xcccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00cc00cc
  | 2, 3 => 0xccccffffccccffff000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc
  | 2, 4 => 0xe0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcf0000cfcf0000000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000ccffccffccffccff
  | 2, 5 => 0xececececcccccccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa
  | 2, 6 => 0xeeccaa88eeccaa88000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec
  | 2, 7 => 0xeeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc
  | 2, 8 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 2, 9 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f0f0f000f0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 2, 10 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f00000f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 2, 11 => 0xf0f0f0f0fffff0f0000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 2, 12 => 0xf3f3f0f0f3f3f0f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f8f0f8f0f8f0f8000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fafaf0f0fafa000000000000000000000000000000000000000000000000f0f0f0f0ffffffff
  | 2, 13 => 0xf8f8f8f888888888000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000f8f88888f8f88888000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f5f0f0f5f5f0f0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 2, 14 => 0xfaaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f8f8f0f0000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0
  | 2, 15 => 0xfaf8faf8faf8faf8000000000000000000000000000000000000000000000000faf8faf8f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000fac8fac8fac8fac8000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 3, 0 => 0xfafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 3, 1 => 0xfafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf8f8fafaf0f0000000000000000000000000000000000000000000000000fafaf8f8f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 3, 2 => 0xfafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea
  | 3, 3 => 0xfcccccccfccccccc000000000000000000000000000000000000000000000000fccca888fccca888000000000000000000000000000000000000000000000000fca8fca8fca8fca8000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fbfbfbfbfbfbfbfb000000000000000000000000000000000000000000000000fafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0
  | 3, 4 => 0xfcf8fcf8fcf8fcf8000000000000000000000000000000000000000000000000fcf8fcf8f0f0f0f0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccf888fcccf888
  | 3, 5 => 0xfcfcf8f8cccc8888000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfca8a8cccc8888000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 3, 6 => 0xfcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf8f8fcfcf8f8000000000000000000000000000000000000000000000000fcfcf8f8fcfcf0f0000000000000000000000000000000000000000000000000fcfcf8f8f0f0f0f0
  | 3, 7 => 0xff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa
  | 3, 8 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000
  | 3, 9 => 0xff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff08ff08ff08ff08000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ffaaff00ffaa000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff000000
  | 3, 10 => 0xff88ff88ff00ff00000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000ff88ff8800000000000000000000000000000000000000000000000000000000ff88ff00ff88ff00000000000000000000000000000000000000000000000000ff888888ff888888000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 3, 11 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000ffa8ffa8ff00ff00000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ff88ff88ffccffcc000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff88ff00
  | 3, 12 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaacc88ffaacc88000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000
  | 3, 13 => 0xffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff88ffaaff88000000000000000000000000000000000000000000000000ffaaff88ff00ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | 3, 14 => 0xffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa
  | 3, 15 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc8ffc8ffc8ffc8000000000000000000000000000000000000000000000000ffc8ffc8ff00ff00000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffbbffbbffbbffbb000000000000000000000000000000000000000000000000ffaaffaaffffffff
  | 4, 0 => 0xffccfac8ffccfac8000000000000000000000000000000000000000000000000ffcceeccffcceecc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffccaa88ffcc0000000000000000000000000000000000000000000000000000ffccaa88cccc8888000000000000000000000000000000000000000000000000ffcc8888ffcc8888
  | 4, 1 => 0xffccff88ffccff88000000000000000000000000000000000000000000000000ffccff88ffccff00000000000000000000000000000000000000000000000000ffccff88ff00ff00000000000000000000000000000000000000000000000000ffccff88cccc8888000000000000000000000000000000000000000000000000ffccff08ffccff08000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccfcccffccfccc
  | 4, 2 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccffc8ffccffc8000000000000000000000000000000000000000000000000ffccffc8ffccff88000000000000000000000000000000000000000000000000ffccffc8ffccff00
  | 4, 3 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccffcc0000
  | 4, 4 => 0xfff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0f000f000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000
  | 4, 5 => 0xfffaf0f0fffaf0f0000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000fff8fff8fff8fff8000000000000000000000000000000000000000000000000fff8fff8ff00ff00000000000000000000000000000000000000000000000000fff8fff8f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 4, 6 => 0xfffafffaffaaffaa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffafafafffafafa
  | 4, 7 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcffccffcc000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcf0f0fffcf0f0000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafff0fff0
  | 4, 8 => 0xffff00ffffff00ff000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000
  | 4, 9 => 0xffff8888cccc8888000000000000000000000000000000000000000000000000ffff888888888888000000000000000000000000000000000000000000000000ffff888800000000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0a0affff0a0a
  | 4, 10 => 0xffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8000000000000000000000000000000000000000000000000ffffa8a8ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000
  | 4, 11 => 0xffffaaaaf0f0a0a0000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000ffffaa88ffff0000000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 4, 12 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaa00000000000000000000000000000000000000000000000000ffffaaaaffffa0a0000000000000000000000000000000000000000000000000ffffaaaaffff8888000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffaaaafafaaaaa
  | 4, 13 => 0xffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8000000000000000000000000000000000000000000000000ffffc8c8ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffbbbbffffbbbb000000000000000000000000000000000000000000000000ffffaaaaffffffff
  | 4, 14 => 0xffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccffcccccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000ffffcc88ffff0000000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 4, 15 => 0xfffff0f0fafaf0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeaaffffeeaa000000000000000000000000000000000000000000000000ffffeaeaffffeaea
  | 5, 0 => 0xfffff8f8ffff0000000000000000000000000000000000000000000000000000fffff8f8f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0fffff000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0
  | 5, 1 => 0xfffffafaffff0000000000000000000000000000000000000000000000000000fffffafafafafafa000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffffaaafffffaaa000000000000000000000000000000000000000000000000fffff8f8fffff8f8000000000000000000000000000000000000000000000000fffff8f8fffff0f0
  | 5, 2 => 0xffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafafffffaaa000000000000000000000000000000000000000000000000fffffafafffff0f0000000000000000000000000000000000000000000000000fffffafaffffaaaa
  | 5, 3 => 0xffffffaa00000000000000000000000000000000000000000000000000000000ffffff88ffffff88000000000000000000000000000000000000000000000000ffffff88ffff0000000000000000000000000000000000000000000000000000ffffff88ff00ff00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00fffff000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ffccff00
  | 5, 4 => 0xffffffcccccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffffff00000000000000000000000000000000000000000000000000ffffffaaffffaaaa000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000ffffffaaffaaffaa000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa
  | 5, 5 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0fffff0f0000000000000000000000000000000000000000000000000fffffff0fffff000000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffccffcc
  | 5, 6 => 0xffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffffafffffffa000000000000000000000000000000000000000000000000fffffffa00000000
  | 5, 7 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000
  | 5, 8 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000
  | 5, 9 => 0xffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 5, 10 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffcc0000000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff00f000
  | 5, 11 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2b2a120f3aca88838eb2a16103b1688728eb2a12113b1685760eb2a160e3aca8582cec5a160e3aca88828ec5a15d73
  | 3, 0, 0 => 0xb1685729724aca85728ff4b46448ad184aca85828a34aca858290d4aca9ba16074aca857290c4b1685729004aca85828774b164475d5d4aca44839b14b1685728f14b16897295d4b1685728e74aca44829704b5a97575004
  | 3, 0, 1 => 0xaca9ba160f4aca7c83d5d4b5a4f7295d4b16507295d4b4e85728984b16517295d4aca89a160a4b46995750b4aca859120e4aca84729074aca85839ca4b4e517295d4aca85838a84aca85765094aca85828a54aca84765184
  | 3, 0, 2 => 0xaca508395d4aca85809ca4b32448b1184b16727295d4aca98a14774b16448395d4aca85728f94aca8598e0e4aca85829d94b1685728984b1685728764aca88728fd4b1685728734b3e9b5750d4b1651729ae4aca85838bd4
  | 3, 0, 3 => 0xaca85828f14b5a98574774aca85761144b46ad460bd4aca85828e74aca448395d4aca8583e0a4aca85869f74b1685728774b1644729704aca858288e4b4e85728774aca859460a4aca4482d5d4aca85829084aca88728f64
  | 3, 0, 4 => 0xb16567295d4b4e9b574984aca85829724acaa5a161b4aca9ba16034b16447615d4aca88729144b1685728a54b2a4483d5d4b16518295d4002b2a160e3b166e7295d4aca84729004b1685728a34aca85829004b1a507295d4
  | 3, 0, 5 => 0xaca4483d584b32448a1004aca9b8095d4b4e5a7295d4aca857290a4b1685765ca4aca85828734b1685728fd4aca51829ae4aca508295d4b3e9b575004aca8575cf64b1689a15ca4b2a448b5184b2a448a9004b1644729714
  | 3, 0, 6 => 0xb4699575004b464489d004aca85728fd4b16857288e4b1685945ca4b1685729084aca8486df74aca85729044b469d575184b1685828774aca858395d4aca9ba16124b1644729b14b4e9b574774aca85828984aca448415d4
  | 3, 0, 7 => 0xb5a9c575184aca85838fd4aca85839184
  | 4, 0, 0 => 0xb5aaba15182f56b29120a6b8775b1685728f61dd6ca9122a460a85aca44729894616b293e447295d5aca84729182f56b2911ca575085b5a3e7295d4016b2911ca574f25aca6d7295d4616b2911ca5750c5aca44729884016cfa6de3575185aca85911ca4196b2a160a460bd5
  | 4, 0, 1 => 0xaca44729b237d6ca9122a665185aca7c729724616b29c9ca574f65aca448295d28d400aca85828774aca85729172f56b29120a5750d5aca448a9774616c5a5685728bd5aca448b15d4616b2941ca575005aca44729ae4216b2911ca5c1185aca44765584616c5a161b728bd5
  | 4, 0, 2 => 0xaca447655d4256b2911ca5750e5b1644729725756b2a1667729145b2a448a9f74616b2912147c55d5aca53729914616d6a5e5c575185b4699a15182f56b2a6e85814bd5b3e9b575182d56b2a1a44729185aca447295d40d6b2911ca574ff5aca4486dcf5756cfa6d5d460a85
  | 4, 0, 3 => 0xaca4483dca5756caa11ca460bd5aca597295d4616b2911ca6a55d5b4699575182d96b2a15ca4fd185b3e9b6655d4616b29120f5754b5b464489d182d96b29120d575185b5ab2a15ca4016b2941ca575145aca448395d2a16d6a5e85460bd5aca517295d4516b2a6dc0575005
  | 4, 0, 4 => 0xb1685911ca1dd6b2a1267729185aca4476d914616b2911ca6b8e75b32448a1182a16b2911ca5c0f65aca44839ca5756b2969ff7295d5aca4486dd75756ca9122a460bd5b5a4e7295d4616b2a1667829185aca768295d2f56c59ddca6b8bd5b3e9b7dd5d4616c79da677295d5
  | 4, 0, 5 => 0xaca85912037296cc91228665185aca44729ae4016b2911ca5747b5aca85728f61dd6cfa6d5d460bd5aca437295d2616b2a15ca450765b1e85729142f56b2a6dff574775aca4486df65756b2a6e8586ca85aca447295d4016b2911ca574785b5a407295d1dd6b2a3e85729185
  | 4, 0, 6 => 0xaca448395d2f56cc912378a1185aca9b9120f5756b29f21b7dd5d5b1685728bd1dd6cc912287dd185aca448b54b4616b29122a52d005aca9ba161b6656b2a6a1b574bd5b5a8ba15ca4616b2a161a728bd5b4e447295d2616b29120f7055d5b5aa2a5d5d4616b2911d8575185
  | 4, 0, 7 => 0x2c5945ca5752b29b9ca574f65aca447f55d4616d6a05ca460bd5aca9d7295d4616b2a15ca3d8a35aca44729714616c5911ca574735b0685729182f56c59de677295d5b1e4475d5d43d6b2911f15753a5aca577c55d4616b2a15fa460bd5aca9ba161b7dd6b2911ca574fe5
  | 4, 0, 8 => 0xb5a7499dca5756ca99e448a9185aca85728f62956c5911ca574765aca4486df15756b2a164475d185b429b575182f56b2a15ca574fd5aca8598e1b7296b29460a574f65b32448a1182f56ca911ca575005aca837295d4016b0911ca575185b42448a9182f56b2a160a6dcbd5
  | 4, 0, 9 => 0xaca7c8a9a22f56b298dca61d185acaa3a15ca4616cf911ca575005aca639120e5756b29120a7655d5aca85729142e56b2912007295d5aca44729b73996d1a655d460a85b3283729b42f56c5911ca574985b16b2945ca5756d191227460a85aca447c57c4616b2a6e8586cbd5
  | 4, 0, 10 => 0xaca447295d4196b2a1228460bd5b1685729404616d1a6599575185aca7c8aa1b2f56d191227665185aca93a15ca4516cfa6e67575185aca85729002756b2a65ca575005aca44729724096b291227729005aca447295d3e56b2a6e3a86cbd5b5a97575182a16b2a1677828bd5
  | 4, 0, 11 => 0xb5aab575182f56b2a15ca460fd5b5a976655d4616b2a11ca6d8bd5aca567295d3d96d1a65f7575185aca5086dca5756d1912277dd185aca447395d4616b29fa63729185b46448d6274616cfa9a9b575185b2a448a9182c56b2a6285460bd5aca989115d1dd6b29f228460bd5
  | 4, 0, 12 => 0xaca437295d1dd6d6a5285728bd5aca93a160a4616b2a2685728f65aca44809ca5756d6a5df7575185aca85911ca4356c5a15ca460a85aca4475d5d51d6b29d2637295d5b4e9b86d5d2f56b29120d575005b32838a1182f56b2a161b424bd5b16517295d1dd6b2a160a574775
  | 4, 0, 13 => 0xaca44729b13f56b2911ca6c5185aca447295d42d6b2911f1575395aca9ba166786d6b2911ca5747f5b1685729994616d1a655d460bd5aca85729504216cc99e448a1185b464489d182f56d3a15ca460bd5aca448295d2396d3911ca574775aca519120a5756b2a15ca450775
  | 4, 0, 14 => 0xb66ab911182f56d69fa74728bd5aca447295d4dd6b29f1d9575185aca85829181dd6c7941ca5750f5aca4486dca5f96b2a6e857290d5aca44889ca4016b2a9a9ba161b5aca4486d5d4d56ca911ca5c9185aca85912127296b2a160a43cbd5b16857ddca4616d6a5d5d460bd5
  | 4, 0, 15 => 0xaca448a15d4016b2a6e857c5185aca517fdca5756d1912277b1185aca448adca4616c7aca4475d5d5aca44729634616b2911e9575185aca44729af5756b2a15ca424775b46ae911182f56b29fa44729005b3e9b889182f56b2a11ca460775aca44805ca5756b2a6e85765185
  | 4, 1, 0 => 0xb32ab911182f56b2911ca561005aca4483e0a5756b29121a7dd5d5b42af911182f56b2a6e81460bd5b2a83729182f56c5a15ca460bd5b16447295d1dd6b2a15d9728f65aca5075d5d4616b2a864486d5d5b4684711182f56c59de0a574bd5b46997b15d4616b2a1650729185
  | 4, 1, 1 => 0xb3e9b8155d2f56b2a6e85820bd5aca85728fd2a16b29120a575005b5ac7945ca5756b2a6e8586c985b46aa911182f56b2912037295d5b5a98575182f56b29120a574f15aca447615d4516c5911ca6b8775aca447295d4156b29120c7295d5b32448a1b42f56b29120a574e75
  | 4, 1, 2 => 0xaca44729714516b2a161b828bd5aca447295d0a56b2955ca575185aca85828f61dd6d1a6627460bd5002b29120e5752b2a4a84729185aca85729504016c5911ca574a35002c5a15ca1dd2ca9122a5e1185aca85861ca2f56d1a6667575185aca4483d5d3b16d199e4489d185
  | 4, 1, 3 => 0xb3244729544016b2a15ca3d88e5b2a4486df75756b2a1651728f65b2a448a9181dd6b2911ca5747a5aca95a160a2f56b2a65ca5750b5aca8486dca2f56c5aca85728775aca507295d51d6ca912398a9185aca85729083d96b2a1648729185aca857fdca2616d6a5e67575185
  | 4, 1, 4 => 0xb46aea65182f56b2a162486cbd5aca717295d4616d1911c4575005aca85912077296b29120a5c95d5acaa59121b5756c6911ca574fb5aca4486d5d3c16b2a6e4480d5d5aca859c21b2f56b2a0dca575055aca85911ca3f56b2911d7575185b4644899182f56b29121b729705
  | 4, 1, 5 => 0xaca77829ae2f56d6935ca575185aca447295d4056b2a6e93a161b5aca44729b04616b2a15ca3f4bd5aca9798d5d4616b2a11ca651185aca447290005d6d6a165b729185b16517295d4616b2a0dca645185aca9b7015d4356cfa6d5d460775aca447295d3dd6c5a1667729185
  | 4, 1, 6 => 0xaca859120a1dd6c7911ca5c10f5aca9b98e1b5756d1ab15d460bd5aca85728f639d6b298dca575415aca4483d5d3a96b8945ca575185aca9b88a052f56b2a6de2575185b1e859d9ca2f56c7aca507295d5b2a448a9a22f56b2911ca6815d5aca5986dca5756b2a160a728775
  | 4, 1, 7 => 0xaca9ba161b1dd6b2911d75c1185b46447555d4616b2a15ca400f65aca8587a0a4616b2911d7574f65b32448a1181dd6b2a15ca3d8f15b2a448a1182f56b2a25ca574f65b32447296e4616b2946407295d5aca85911ca4216b2911ca5750d5b2a448aa1b2f56b2911ca6dd2c5
  | 4, 1, 8 => 0xaca85729834616c5945ca574f65aca44729914bd6b29ddca5753f5b5a97575142f56cfa6e1b574bd5aca84729182d96c5a15ca6dcbd5aca85828bd1dd6b29120f574915aca767295d4016d1a6558460bd5b5a979f9182f56b2a1663728fd5acaa5a15ca4616b2a1663729185
  | 4, 1, 9 => 0xaca979115d4016b29120a574735aca9ba15ca4216b2911ca6d1915b5a97575182e56d1a6614574bd5aca447299e5756d6aa297574bd5b464489e142f56c5911ca574fd5aca857fdca1dd6b2911ca6c8dd5aca9c9115d4616b2912127295d5b5a979d15d2f56d191229460bd5
  | 4, 1, 10 => 0xb2a447655d4616b29120a574985b5ac7a15ca1dd6b29121b7dd585aca859120f7296d69d25c7295d5aca507295d3f56b2941ca575185aca85729723d96c5a15ca450bd5b46a4a655d4616c5a1677728bd5aca44769ca5756b2a16447290e5aca447295d4296c5911d97295d5
  | 4, 1, 11 => 0xaca85911ca4016b291228645185b464486deb5756b2a15ca450a85b4699575181dd6c5a15ca574775b464489d181dd6b2a1666729185aca447295d3a16d6a1674728bd5aca88941ca4616d1aca4483d5d5b32448a21b2f56d3a6d5d460bd5aca447297051d6b29f1ca575035
  | 4, 1, 12 => 0xaca997c55d4616ca9f22a460bd5aca4489df14616c5911ca5748e5aca6379d5d4616c5946447295d5aca85911ca1ed6cfa6e85460bd5b5a97575181dd6b2911ca575045aca447755d4616c5a4e85729185aca85829404616c5a160a460bd5b16448295d1dd6cc91228639185
  | 4, 1, 13 => 0xaca507295d3d96b2a15ca659185aca84729182a16c5a15ca43cbd5aca517295d3d96b29f1ca575005aca44729b04016b2a15f7729145b32448f2282f56b2a2644729025aca85829182a16b2911ca5f9185aca63729884616b2911ca58c2a5aca9b88a1b2f56b2a15ca665145
  | 4, 1, 14 => 0xaca4481dca5756b0a1644729185aca85829994616b29120e574fd5aca448395d4616b2945ca6b8f65aca447298a4616c5945ca574bd5aca448da1b5756d1a695d460bd5b1685729181dd6b2941ca5c1185aca447295d3f56c5a15ca460af5b1eb2911ca5c16b2a6e85729005
  | 4, 1, 15 => 0xaca847ddca4616d6aca85729085aca85728fa2f56b2a6e18574bd5b16777295d5016b2a15ca450bd5aca85728f61cd6b2911ca699185b469986d5d2f56b2a164486df15aca85829f74616b2a11ca665185b429ba15182f56d19122786cbd5b4e8586dca2f56b2a2244729185
  | 4, 2, 0 => 0x2c5911ca575005aca448295d1dd6b2911ca574995b32448a1182cd6c5911ca574f15aca857293c1dd6b2a15ca3d8985aca85901ca1dd6b2a1dca575185aca777295d3f5400aca85728fd4aca9b7fd5d2616d6a5e1b574bd5b16447295d39d6b9941ca575185
  | 5, 0, 0 => 0xaca7e99e44729186aca4486dca574a86aca447295d460af6aca44851ec7295d6b327d911ca460bd6aca537295d460a86b524484dca574bd6aca85729183d8a86acaac7295d460bd6aca4472981575186aca81911ca460bd6aca448e5ca575186aca8598dca575186b2a4472958460bd6aca447295d460b26002b2a160a460bd5
  | 5, 0, 1 => 0xaca447297c460a86aca6791228575186aca448a97852d186aca93911ca460a46aca4486dc2574bd6002b2a11ca460bd5b46b2a6e85460bd6b5a977295d460bd6aca447295d460d36aca957295d3d8bd6aca44729995753a6002b2911ca575085b46999115d460bd6aca44865ca574bd6aca9b91205574bd6aca447295d460776
  | 5, 0, 2 => 0xaca7499e447295d6aca447295d460aa6aca447295d460cd6aca44729a1574bd6aca447ddca5753a6aca54911ca665186acaa7911ca574bd6002b2911ca5c1185aca447295d50d186b46447115d460bd6aca44729a26655d6afe447298d575186aca447295d2f4426aca93911ca460856aca67911ca575146b32b2911ca5c9186
  | 5, 0, 3 => 0xaca44729182f4176aca447295d4fd186aca448e62a52d186aca447ddca6895d6aca447296d460bd6aca44755ca575186b5ab2911ca575006aca4472992575186aca4472972460706aca859121b728986aca67729884609d6b5a979115d460bd6aca67911ca561186b5a978f95d460bd6aca85881ca460bd6aca44729ae460776
  | 5, 0, 4 => 0xaca447295d460cb6aca9b9095d460bd6aca67912057295d6aca9b86dc0574bd6aca44885ca460bd6aca4486df75754b6aca447295d460e26aca448a94b460776b3e44815ca574bd6aca9e911ca575186aca447295d4f9186aca8591208728bd6aca4486dca6655d6aca93911ca575086aca4486dca574e76aca8572999460f66
  | 5, 0, 5 => 0xaca4486dca574f16aca4486df77295d6aca44781ca575186aca4474dca575186b5ab2a161b728bd6aca85911ca520776aca857ddca460f66aca85911ca461086b1e4484dca574bd6aca448a9f1575186aca979115d460a86aca447295d4a5186aca7c72954460bd6aca448a9c7460bd6aca64911ca575186aca447295d4610d6
  | 5, 0, 6 => 0xaca447299b575186aca8594644729186aca85911e3729186aca679120a575186b2a4472978575186aca5a911ca575186b32b2a0dca460bd6aca44729b9574bd6aca447295d400fb6aca447295d460d66aca67912147295d6aca448a5ca460bd6aca447295d460c76aca447295d460a36aca447ddd2575186aca447295d460c96
  | 5, 0, 7 => 0xaca8599dca541186b328372954460bd6aca99851ca574bd6aca447295d4607d6aca447295d4e8bd6aca577295d460bd6aca4489e14728bd6aca447295d460d96aca85911ca4d9186b5a5c8f9ca575186aca4476d5d460a86aca4486dca575006aca85911ca458bd6aca447297a575186aca447295d4603f6aca85911ca4608e6
  | 5, 0, 8 => 0xaca44729a7575186b1e447295d43ca86aca44729a2574bd6aca9b9121b574a86aca447295d460a56b46447b1c4575186aee447295d460a86aca85911ca501186b5a407295d460bd6aca447295d504a86002447295d4000a5aca8f911ca575186b1685911ca460bd6aca4486de8574bd6aca447295d460866aca447291805c136
  | 5, 0, 9 => 0xaca8a911ca575186aca448a1b4574bd6aca4472967460bd6aca447295d450766acaa4a65ca575186aca447ddca565186aca778295d3d8bd6aca4473dca575186aca85911ca4b5186b2a447295d460776b1e447295d450bd6acaab9115d460bd6b5a858f9ca460bd6aca9b7fd5d460bd6aca9791199575186aca837295d460776
  | 5, 0, 10 => 0xaca447cdca575186aca447dd5d460916aca4486dca574bd6aca537295d460bd6aca447255d460bd6aca447295d4000a6aca97911f7575186aca447295d460466aca80911ca460bd6aca85729183d8bd6aca447295d3d8776002447295d1ec0a5aca6b7295d460bd6aca4486dd1574bd6002b29120f7295d5aca447515d460bd6
  | 5, 0, 11 => 0xaca447297c460bd6aca94a1644728bd6aca44729182f42e6aca4472970460776aca447296f575186aca447dd73575186aca447ddc5575186b3267911ca551186aca9372980575186aca447295d460e36aca637295d4609d6aca67911ca5742a6aca447295d4e0bd6aca4486dca664856aca44575182f4456aca85911ca575006
  | 5, 0, 12 => 0xaca447295d460c06aca448a9a252cbd6b16447295d2f4776aca447295d460d56b3e447295d460776aca9b9121b6655d6b5ab29f9ca460bd6aca4475d5d460a86aca447295d460966aca447295d460d46aca448e5ca535186aca85911ca460a86aca447295d0a8246aca447295d460ad6002ca9122a460bd5aca44869ca574bd6
  | 5, 0, 13 => 0xaca4486d5d4c4bd6aca9b9121b7dd5d6002b2911ca575005aca44729182f4666aca447295d400dd6aca447295d4e4a86aca44729b7645186aca447298e575186aca4486dca6b8bd6aca447295d460b86aca447295d1ec0a6aca44729ae3d8776aca447295d500776aca447295d460a96aca4487dca574986b1e44729995750f6
  | 5, 0, 14 => 0xaca93a164486dca6aca4486dca574136aca44729bb575186aca448aa1b52cbd6aca447295d460d16aca4486deb7295d6aca4486dca5c95d6aca5e911ca575186aca997295d460776aca447295d460c66b1e447ddca5750f6b2ab29122a460bd6aca4486dca6115d6aca447295d400ec6b4667911c4575186aca4489dca460776
  | 5, 0, 15 => 0xaca67911ca460176aca979115d460bd6b46997115d460bd6002cfa6d5d460bd5b06447295d460bd6aca447295d460b06aca85911ca665186b464489dc4460bd6aca4480dca574bd6aca85911ca460e76aca85911e6729186aca448a14b460bd6b1eb2911d97295d6aca4472959460bd6aca447295d460c46aca447e95d460bd6
  | 5, 1, 0 => 0xaca44789ca575186aca447297b460bd6afe447295d460a86aca44829b7574bd6b2eb2a15ca460bd6aca447295d4609e6aca4472994575186aca677295d4609d6aca68911ca575186aca777295d3d8776aca9ba15c0460bd6aca4475dca575186b46448955d460bd6aca447295d3d8a36002b2911ca5747b5002b2a15ca3d8775
  | 5, 1, 1 => 0xaca857295b460bd6b2a44729a2574bd6aca74911ca574a16aca639121b7295d6aca4476d5d460bd6aca7e9d244728bd6aca85911ca460f16aca89911ca575186aca4486dec7295d6aca85911f7729186aca4488a05728bd6b5ad1a6d5d460bd6aca7c7295d460a86aca93911ca575006aca448bdf7729186aca447295d520986
  | 5, 1, 2 => 0xaca448c222729186aca447295d504bd6aca95911ca408bd6aca85911ca461006aca859121b3b0bd6aca447d9ca575186aca448a158460bd6b3eb2a6d5d460bd6911ca575182a0696aca448f1ca574bd6aca9ba15ca460a86aca447295d4ed186aca447295d551006aca61911ca575186aca6777dca575186aca448cdca575186
  | 5, 1, 3 => 0xb5e5b911ca575186aca4472998575186aca44729b6560bd6aca447295d4c0776aca447295d460536aca44729b8575186aca447295d450b96b2a4486dca574bd6aca67911ca5753a6aca447295d4608a6b1e447295d43cbd6acaa677dca575186aca85729a8460bd6aca8386dca574bd6aca85905ca460bd6aca9b9121b574bd6
  | 5, 1, 4 => 0xaca837298e575186aca777295d3d8a36aca44729b4574776aca779120a574bd6aca447295d400356aca8586dff728bd6aca447295d478bd6aca857295d450bd6aca447295d460116aca859121b728776aca67911ca6895d6aca7c72999575186b3244729b4550bd6acaa3911ca575186aca44785ca575186aca5c911ca575186
  | 5, 1, 5 => 0x2cc91228460bd5aca5b9121b7295d6aca8599dca460f66ac9ca575182f4486b3e4486dca574bd6aca4475d5d460bd6aca447295d1dc636aca7c7ddca575186aca447295d4009d6aca85911ca460bd6aca767295d3d8bd6aca448bdca460bd6aca447295d400106aca447295d4001e6aca9ba15ca665186aca9a7295d460bd6
  | 5, 1, 6 => 0xaca447295d2f4646aca989115d460bd6aca447295d470bd6aca517295d460f66aca447295d4e4bd6aea447295d460bd6b464471d5d460bd6002b2911ca4004b5aca447295d460756aca447c55d460906002b29121b7c55d5aca9ba15f7729186b16447295d501186aca8598dca460a86aca447295d400776aca679121b7295d6
  | 5, 1, 7 => 0xaca4486dca5743d6aca4486dca5fd5d6aca448e9ca460bd6aca44729b737c776aca44879ca575186aca8b911ca575186aca79911ca575186aca9986dca574bd6aca4472991460846aca447296c575186b1eb2911ca5748e6acaa69121b7295d6aca7699dca575186002b2a6e8586cbd5aca4489e1b728bd6b1eb2946447295d6
  | 5, 1, 8 => 0xaca447ddca5750d6aca447298d575186aca85911eb729186aca85911ca5c9186aca4479d5d460a86aca91911ca575186b4a447adca575186aca85911ca611186aca858295d460bd6aca4486d5d424bd6aca8592dca460bd6aca447295d460b66aca447295d460fd6b32b291228460bd6aca447655d52d186aca44889ca460776
  | 5, 1, 9 => 0xaca847295d460bd6aca447295d4005e6b46b2a11ca460bd6aca447295d400ea6b32448a154460bd6aca447295d460b36aca447295d468bd6aca447295d460406aca4472918380bd6aca447295d460fc6b16447295d460a86aca447295e460bd6aca447295d464bd6aca44765ca575186aca85911ca460136aca447295d0a8266
  | 5, 1, 10 => 0xaca437295d460bd6aca9799e44575186aca447295d4607c6aca447296e575186b5a3e7295d460a86911ca575182f45f6aca447c5ca575186aca67912037295d6acab1911ca575186aca7c7295d460bd6aca447295d460b76aca447295d484bd6aca7e911ca460776aca82911ca460bd6aca44795ca575186aca4472988460a86
  | 5, 1, 11 => 0xaca8572918450bd6aca9ba15ca460bd6aca447295d511186aca447295d450776aca447295d2f42c6aca4472979575186aca447295d4b8bd6aca4472970575186aca447295d460e66aca447295d47c776aca447295d460ae6ac9ca575182f44e6aca777fdca574bd6aca447295d460556aca448a15d460776aca447295d4608d6
  | 5, 1, 12 => 0xaca4472958460776aca74911ca574776aca447295d460286aca4472986575186aca447d5ca575186b4e447295d460bd6aca9b78dc0575186afa447295d460a86aca8598e44729186aca447295d4e8986aca67931ca575186aca44729a2574896aca93a15ca541186aca85911ec729186aca4486dca574736b26447295d460bd6
  | 5, 1, 13 => 0xaca9b99e4486d5d6aca447295d460d86aca447295d4005c6aca44729b7538bd6aca4472999621186af2447295d460bd6acaa2911ca575186afe447adca575186aca447295d3e0bd6b0e447295d460bd6aca85a0dca460bd6aca4487dca574776b1ab2911ca575006b164472999575186aca507295d460a86aca9b7215d460bd6
  | 5, 1, 14 => 0xaca8572999601186aca4486dca574986aca448295d43cbd6b16447ddca575186aca447295d460a06aca4472985575186aca447295d400916aca85911ca420bd6aca44815ca574776b5a3e72999575186b1e67911ca5750f6aca447295d460cc6aca7c8a94b460bd6b2a85911ca460bd6aca447295d434bd6b464471158460bd6
  | 5, 1, 15 => 0xaca8598dca460bd6aca517295d460726aca448295d460776b1eb2911ca574e76b5a3e7ddca575186aca85729b73d8bd6aca44821ca574bd6aca9b911ca5750d6aca44851ca574776aca447ddca621186acaa6a6e4486d5d6aca4486dca6455d6aca4486d5d4d8ec6aca7c8a9ca460bd6aca4486dca574a76aca4472974575186
  | 5, 2, 0 => 0xaca8572950460776aca9b7015d460a86aca447295d520776aca447295d461086aca9b911d9575186b4644851c4574bd6acaa0911ca575186aca8599e44729186aca8596e44729186aca44729b46395d6aca447295d460ed6aca4475d5d4610f6aca677295d4f1186b3e85911ca460bd6aca447295d490bd6aca447295d460956
  | 5, 2, 1 => 0xb5ab2a15ca460a86aca447295d4608e6aca447295d4f5186aca51911ca575186aca4478dca575186aca4488a1b728bd6aca8572918424bd6aca447295d424776b02447295d460bd6b1eb2911ca574f16002d1a655d460bd5b5a967295d460bd6aca447295d460126aca93911ca545186aca62911ca575186002d191227460bd5
  | 5, 2, 2 => 0xaca447295a460bd6aca85911ca4603d6aca447298b575186aca44765ca574f66b2a7c7295d460bd6aca4479d5d460bd6aca447295d4d9186b1eb2911ca575006aca4d911ca575186aca99a15ca460bd6aca50911ca575186aca447298c575186aca67911ca5751c6aca9b911f1575186acaa6a1644729186aca447295d458bd6
  | 5, 2, 3 => 0xb2a448a95d460bd6aca859ddca3d8bd6aca4472918320176aca4472988460bd6aca7e9121b728bd6b46b2a655d460bd6b6ab2a15ca460bd6aca447295d501186b46b291227460bd6b1e447295d43c736002d6a5d5d460bd5aca447c9ca575186aca44729b2575186aca4486d5d3b0a86b16447295d460bd6aca9ba15c3460bd6
  | 5, 2, 4 => 0xaca44859ca574bd6aca677295d4009d6aca447295d3187b6aca447295d4b5186aca85961ca460bd6aca4486e037295d6aca448a21b574bd6b324472954460776aca9b70199575186aca44875ca575186b5a3e7295d460bd6b2a4472954460bd6aca447295d4601c6aca4486dca574266aca447295d1dc2a6aca448c9ca575186
  | 5, 2, 5 => 0xaca9b9121b574986aca85911ca460736aca44759ca575186aca9b7ddc0575186aca4486dca560bd6b46b2911ca575006b5ab2a5d5d460bd6aca44729ae501186aca7c99dca575186b5ab2a15ca665186b1644729ae460bd6aca4486d5d2f41a6aca447295d4609b6aca447295d1dc066afe5b911ca575186aca8572980460bd6
  | 5, 2, 6 => 0xaca447295d4609f6aca447295d3f4a86aca4486dca574b96b5ab2a15f7729186ae2447295d460bd6b46447115d460776aca447295d460a86aca448a18e575186aca4486d99574ec6aca9ba1667729186aca447294c460bd6aca94911ca574bd6aca507295d460bd6aca85911ca460bb6aca448e1ca575186aca4475d5d460736
  | 5, 2, 7 => 0xaca447295d541006aca447296d460776aca4486df7574ec6aca447295d460c36002c5a15ca460bd5002c5911ca574775aca44861ca574bd6acaa6a6e85729186aca447295d4d5186aca857295d3d8776aca447295d474bd6aca448b9ca575186aca447295d400df6aca4472993575186aca447295d460b56b4285911ca460bd6
  | 5, 2, 8 => 0xb1eb2911ca5c95d6aca447295d460946aca93a15ca460f66aca447295d4006a6aca85911ca460986aca4486e0a574bd6aca85829183d8bd6aca67911ca5750d6aca448295d3d8776aca85911ca6d0bd6aca44729ae460a86aca447295d460496aca4472975575186b5ab2a6e1b574bd6aca44729181dc176aca979fa44460bd6
  | 5, 2, 9 => 0xb16b2911ca574776aca8ca1644729186aca447c5c4575186aca448a94b460a86aca85911ca400bd6aca447b5ca575186aca4472999575186aca44729a25e15d6aca44851ca574966aca48911ca575186aca447295d460e76aca44799ca575186aca85911ca645186aca447fdca574986aca4483dca575186aca939121b7295d6
  | 5, 2, 10 => 0xaca448f228574bd6aca4472994561186aca447295d3d88e6aca85911ca4600d6aca4472964575186aca44729ba575186aca51911ca574f66002b2912037295d5aca447295d4c9186aca9b7015d460bd6aca448b5ca575186aca448a9ca575006aca8586dca540bd6aca979d244574bd6b16b2a15ca460bd6acaa6911ca5750d6
  | 5, 2, 11 => 0xaca448ddca575186aca447295d400856aca44729ae665186aca447295d4e8776aca4486dca5e15d6b36447298d575186aca4472982575186aca447295d4d1186aca44729ab574bd6aca447295d460f16aca447ddca575186b5ab2a15ca460bd6aca4a7295d460bd6aca448d5ca575186acaa8a5e44574bd6acaa1911ca575186
  | 5, 2, 12 => 0xaca77901ca574bd6aca857290f3d8bd6aca447ddca6b9186aca448a99952d186aca447ed5d460bd6aca44729a2574776aca447295d460bf6aca709121b574bd6aca447295d461006aca4486d5d3b0bd6aca8d911ca575186b22b2911ca574776aca447295d460546b46447215d460bd6b3e4478dca575186aca7e97244729186
  | 5, 2, 13 => 0xaca4486dc7574bd6aca85911ca460266aca447295d4603b6aca447dd5d4c5186aca74972447295d6aca837295d460a86aca447515d460776aca4486dc6574bd6b1667911ca575186aca448e61b7295d6aca448921b574bd6b32448a15d460bd6aca447296b575186b5a859f5ca460bd6aca447295d51c736b324486dca550bd6
  | 5, 2, 14 => 0xb5a5b911ca575186aca85911ca450bd6aca447a9ca575186b1eb2a1644728776aca448a9f752d186aca517295d3d8bd6aca4472995575186aca447295d4004b6aca8591228460bd6b2a447295d460a86aca4486dca574776aca67911ca621186911ca575182f44f6aca447295d4607b6aca85729183d8776aca7b7295d460bd6
  | 5, 2, 15 => 0xaca447295d3f4bd6aca85925ca460bd6aca859d244728bd6aca447295d460bd6b464486dc4574bd6aca4472999460a46b32447298e551186aca4472991551186aca44855ca574bd6aca44729aa575186aca44575182f41b6aca447295d508776b324472958460bd6aca9ba161b574bd6b5a678f9ca575186aca72911ca575186
  | 5, 3, 0 => 0xaca447f9ca575186aca447b9ca575186b16777295d3d8bd6aca85911ca460b96b3e447295d460a86aca4486d9c574bd6aca447295d460ac6b1e73911ca574bd6002b2911d7575185aca507295d4610f6aca4472977575186aca447295d460c56aca4472970460a86aca4472976575186aca44811ca574bd6aca4472999460856
  | 5, 3, 1 => 0xb1e76911ca574bd6aca447295d460886aca44731ca575186aca44729ae460bd6b2a4472999575186aca447295d460276aca678fdca575186aca8591205728bd6b3e447295d460b56aca448d1ca575186aca85829ca460bd6aca4486dca2f4176aca44829ca574776aca8372999575186aca777295d500f66aca447ddc1575186
  | 5, 3, 2 => 0xaca78911ca575186aca448e573575186aca979115d460776aca9f911ca575186aca44729c0575006aca4472984575186aca8591214728bd6aca997295d460a86aca837ddca575186aca4472958460b66aca447655d460716aca447295d3d8e76aca447295d460ba6aca4489dca460a86aca4486dca574cb6aca4472999575086
  | 5, 3, 3 => 0xaca447295d3d8f16b52b2911ca574986b3e4472999575186002b27295d4001e5aca4486dca5e95d6aca447295d460ab6aca5a9121b7295d6aca448255d460bd6aca93a1644729186aca447295d460136aca4486dca574a36b2a447ddca575186aca448a94b460bd6aca447adca575186aca4472972575186aca859120a460bd6
  | 5, 3, 4 => 0xaca447295d400f66aca4487a0a575186aca4486df1575186aca9b99dc0575186aca859c1ca460bd6aca447dd5d4e8916aca4472972460df6b3e9b7015d460bd6aca8599e44729006aca4472999535186aca4486dca574d96aca447295d2f42b6ae6447295d460a86aca777295d3d8a86aca84911ca460bd6aca8472958460bd6
  | 5, 3, 5 => 0xaca85911ca5e1186aca447295d4ad186aca9ba161b460bd6aca4489dca665186aca4472969460bd6aca63911ca575186aca9b9121b574776aca447295d460f06aca638f9ca575186aca4472990575186b3e447ddca575186b1eb2911ca574736aca51911ca575006aca447298f575186aca447b1ca575186002b29115d400355
  | 5, 3, 6 => 0xaca448d627729186aca448295d2f4776b5ab2945ca575186acaa6a6dc0575186aca85891ca460bd6aca8e911ca575186aca447295d4603c6aca9b86dff574bd6aca507295d460736b1e447295d43c776aca9972999575186aca63911ca574fd6b5ab2a1667729186acaa5911ca575186aca44729ad460bd6aca448a958460bd6
  | 5, 3, 7 => 0xaca4486df7574916aca997ddca575186aca44889e3729186aca44729b737c8e6aca8586dca3d8bd6aca85911ca408776aca447295d501006aca85911ca2f42a6aca837295d460bd6aca4489df7729186aca447295d4bca86aca679121b574ec6aca44729b2575006aca447295d460196b1644729b7574bd6aca447295d460336
  | 5, 3, 8 => 0xb1eb2911ca574986aca85911ca460776aca447295d460206aca447295d460cf6aca859121b728a86002b2911ca5750d5b464489d5d460bd6aca4472997575186002b2911ca5745e5aca447295d420bd6acaa97fdca574bd6aca8591239729186aca44765ca575486aca4472983575186b2a447295d460bd6aca7772999574f66
  | 5, 3, 9 => 0xaca4472970460bd6aca4472999559186aca4472972460856aca447295d460f46aca44729b4574a86aca777ddca574f66aca60911ca575186aca44575182f4596aca857fdca460bd6aca447fdca574776aca9ba4e85729186aca46911ca575186aca95a15ca3d8bd6002b2a1644729085aca4472955460bd6aca4475d5d460776
  | 5, 3, 10 => 0xaca4486dca574c66aca7798dca575186aca67911ca575186002b2a1663729185ac9ca57522460bd6aca447295d400a86aca7c72978575186aca5b911ca575186aca447655d460ec6aca44729b74b4df6b3e447295d460bd6b5eb2911ca575006aca85911ca50d186aca447295d494bd6b4685911c4460bd6aca4486dca6395d6
  | 5, 3, 11 => 0xaca859121b729996aca93a1644729086aca4489dca460bd6aca448a9c3460bd6aca447295d4b1186b324472954460b36aca447295d2f4166ac9ca575182f4326aca44729be574e76aca9b98dca575186b1677911ca574bd6aca447295d440bd6aca447295d460246b2a448a94b460bd6aca4472987460a86aca447295d460816
  | 5, 3, 12 => 0xaca447295d460ef6aca448f5ca538bd6aca67911ca6b9186aca447295d4603d6aca44729b46655d6aca44889ca460a86aca447297f575186b2a448a9ca460bd6aca44729b737ca86aca979121b574bd6aca997295d460bd6b5a7e8f9ca460bd6aca4472972574f66b16447295d450bd6acaa6911ca575186aca4486dca574b06
  | 5, 3, 13 => 0xaca7c7295d460776aca447295d460306aca44815e37295d6aca4483dca575006b5a3e7295d450bd6b5ac7a15ca460bd6aca447295d460976b5ac7911ca574776aca447295d52d006aca447295d460d76aca44729182f4876aca9b70d5d460bd6afe4486dca574a86b46447115d460b66aca447295d4608c6aca6786dca5749d6
  | 5, 3, 14 => 0xb46b29121b7dd5d6aca7e911ca460a86aca9ba15ca460776b5a74911ca574bd6b5a748f9ca574bd6aca44791ca575186aca679122a52d186aca447ddca6d15d6aca6e911ca575186aca4472999575006aca777295d3d8bd6aca44729b7574e76aca44729995a9186aca85911ca460a36b1e44729b3574bd6aca859121b7ddca6
  | 5, 3, 15 => 0xaca447295d450a86aca447295d460b16aca447295d460146aca44729b7664df6aca4486d5d3b0986aca447ddca575006b5a3e7295d460b96aca447299949d186b16857295d460bd6aca448a15d460a86aca447295d460bc6aca85911ca4e8bd6aca448edca574bd6aca66911ca575186aca447295f460bd6aca85911ca460d96
  | 5, 4, 0 => 0xb16448295d460bd6aca447295d460c26b5ad1a15ca460bd6aca9b889c0460bd6aca447295d460bb6aca5c9121b7295d6aca85911ca688bd6aca447299f574bd6aca6a7295d460bd6b3e9b7295d460bd6aca447295d460746aca85911ca460a56aca448f9ca575006aca447295d460736aca44889ca665186aca77729ae3d8bd6
  | 5, 4, 1 => 0xb3e9b9115d460bd6aca5d911ca575186aca44889f7729186acaae911ca460bd6b42447295d460bd6aca447ddca6dcdf6002b2941ca575185acaaba1644460bd6aca4483dca574bd6aca4472958460a86aca448295d501186aca74911ca574a86aca447295d51c776aca447295d4bcbd6aca44729b7575006aca447295d4a9186
  | 5, 4, 2 => 0xb2a67911ca575186aca447295d2f4436aca44729b4574bd6aca448a199575186aca44815ca574a86aca8399dca575186aca447295d460766aca85911f7460916aca859121b728bd6aca997b1ca575186aca85911c9460bd6acaa6911c1575186aca447295d460896aca7e911ca665186aca85911ca3d8776aca4489dec729186
  | 5, 4, 3 => 0xaca44819ca574bd6aca44729bc460bd6aca44851ca574a86b46969115d460bd6aca4472991575186aca7e911f7729186aca4486df1574a86aca447295d460a76aca859d9ca460bd6aca75911ca574bd6aca67911ca575086aca44729a3460bd6aca4472961575186aca447295d460986aca4472999575146aca44729bd575186
  | 5, 4, 4 => 0xaca85911ca639186b52b2911ca574776aca44729704610f6aca44729c1575006aca448a1f7575186aca8c911ca575186aca44729a4460bd6aca4472999561186aca447295d400bd6aca74911ca6655d6aca448295d460a86aca447295c460bd6b5a427295d460bd6aca447295d460fb6b1e447295d43cb06aca447295d460b46
  | 5, 4, 5 => 0xaca77911ca575006aca447295d4600d6aca4486dca574b66aca44729bd6b9186aca448de28575186aca7c729a2574bd6002b2a1644729005aca9797244575186aca447bdca575186aca448c5ca575186aca4472987460bd6aca447295d4603e6aca447ddca575146aca448ea1b728bd6b5ab2a15ca450bd6aca447295d454bd6
  | 5, 4, 6 => 0xaca44815ca6655d6aca44729b737cbd6aca9b911ca575006aca447ddca561186aca4486dca6355d6acaaa911ca460bd6aca74911f77295d6aca447295d460c16aca447295d4608b6aca447295d384bd6b3e67911ca575186aca4472996575186aca85911ca460c66aca8572950460a86b16447295d43cbd6aca44815ca574946
  | 5, 4, 7 => 0xb32448a1ca460bd6aca447295d4607e6aca4487dca574f16aca4486dca574b36b32b2911ca575006aca8a9f1ca575186aca9b815c0574bd6b16447295d460776aca447295d460936b16447295d460af6aca447295d2f47b6aca85728f62f4776aca44889ca460bd6aca44729b5665186aca56911ca575186aca4486dd97295d6
  | 5, 4, 8 => 0xaca90911ca575186b5a3e7295d460776aca8599dca4609d6aca4386dca574bd6aca4482999575186aca44815f77295d6aca9999dca575186aca4486df17295d6aca44851ca6655d6aca6791227729186aca4472988460776aca7c86dca574bd6aca4486dca574b76aca97a1644460bd6b5ab2a15ca460b96aca85911ca460b06
  | 5, 4, 9 => 0xaca447295d460266aca5f911ca575186aca447295d520e76aca517295d4609d6aca447295d2a02a6aca44729b755cbd6aca447295d460a16aca7e911ca460bd6aca448a9ca645186aca89a1644729186aca9ba161b728bd6b5a7d7295d460bd6b2a447295d460b16aca4486dca5e55d6afe85911ca460a86aca527295d460bd6
  | 5, 4, 10 => 0xaca507295d460776aca447299a575186b5ab2a4e85729186aca447295d450bd6aca447295d3d8736b1eb2911ca574776aca4480dca575186aca7799dca574f66aca44829f7575186aca448a15d460bd6aca8572999541186b324472954460a86aca44851f77295d6aca9989dca460bd6b4e4486dca574bd6b46447adca575186
  | 5, 4, 11 => 0xb1e85911ca43cbd6aca447d1ca575186aca6772980575186ae2447295d460776aca447295d545006aca4472970460736aca4e911ca575186aca4472991460856aca447295d460e56002b2945ca574f65aca447295d3e8bd6aca447295d2f4806aca44729b7408bd6b3244895ca460bd6aca44779ca575186aca9ba164486cbd6
  | 5, 4, 12 => 0x2b2911ca574fd5b46447115d460a86acaa8911ca574bd6aca447297252d186aca447295d460e46aca447295d4cd186aca4472965460bd6aca8597244729186aca85729182f4316aca447655d460916aca83729b4574bd6aca44729b6574bd6aca4472958460bd6aca74911ca574bd6aca857ddca541186aca447295d520f16
  | 5, 4, 13 => 0xaca447295d3d8986b324472999551186aca44815ca574bd6aca679120f7295d6aca9b889ca460bd6aca447c55d460916aca85901ca460bd6aca447295d460d06aca44901ca574776aca44729995742a6afeb2911ca575006aca447295d460b96aca447c1ca575186aca69911ca575186aca85729182f4096aca447295d521006
  | 5, 4, 14 => 0xaca44851ca574bd6aca447ddca5742a6aca8599e4486dca6aca447295d4a1186aca4486df1574bd6aca447295d460a26aca447295d460ee6aca447299d575186aca44729182a0176aca65911ca575186aca4486dca574956aca7f911ca460bd6aca447e1ca575186aca857293c460bd6aca447295d4f0776af6447295d460a86
  | 5, 4, 15 => 0xaca4488d5d460bd6aca4472999545186aca4486de37295d6002b2a15ca450bd5b1eb2911ca574a36acaaea65ca460bd6aca93911ca575186aca67911ca6d15d6aca44729c4575006aca447291d2f4176aca637295d4609c6aca9b7015d460776b32447ddca551186aca448c1ca575186aca448295d460bd6aca447295d460256
  | 5, 5, 0 => 0xaca6f7295d460bd6aca8ba1644729186aca67912067295d6aca8e9fa44729186aca8572950460bd6acaaf911c3460bd6aca447295d43d006aca447295d460c86b5ab2a15ca460776acaa2a5e44575186aca8572953460bd6b464471199575186aca4486dca5748e6911ca575182f4376aca519121b7295d6ae6447295d460736
  | 5, 5, 1 => 0xb164486dca574bd6aca67911ca575156aca44829ae460bd6b1685729183d8bd6aca85911ca460b66aca4486dca568bd6b16447295d3d8776b32447298d575186aca44729182f4186aca837294b460bd6aca448d9ca575186acaa4911ca575186aca90a0dca575186aca67911ca575006aca5b911ca575006aca4486dca575366
  | 5, 5, 2 => 0xaca4472978575186aca447295d4e8a86aca4486dca620bd6aca577295d460a86aca85911ca635186aca4472999460176b667d911ca460bd6aca44729b45748c6b46447ddc4575186aca91a1644729186aca4486dca575406aca4485df7575186aca8572940460f66aca4486d5d3b0776aca8572918370bd6aca447295d4600b6
  | 5, 5, 3 => 0xaca4486dca5752d6aca44729a2574a86aca6791222729186aca44871ca575186aca447295d460926aca85911ca575086aca67911ca6dcdf6aca85911ca460b36aca448761b7295d6b3e44889ca460bd6b5a3e86dca574bd6aca447295d460be6aca838a15d460bd6acaa6911ca575006aca85911d9729186aca447295d460da6
  | 5, 5, 4 => 0xaca447295d408776aca447295d2f42a6aca7a911ca575006b46cc9122a460bd6b46b2911d9575186aca447295d45cbd6b46997295d460bd6aca447295d460796aca447e5ca575186aca85911f1729186aca447ddca460176aca4486dca5749b6acab1a1644729186b464489dca460bd6aca44729182f42f6aca859f1ca460bd6
  | 5, 5, 5 => 0x2b29120a574775aca44729b96655d6aca44729182f4576b324472954460bd6aca517295d3d8776aca8572984541186
  | 6, 0, 0 => 0xaca4489dca575182f5eb2911ca575183b0777adeb2911ca575182f5ebfaca85911ca460bd7002b2911ca575181ddab2911ca575182a0907002b29121b7295d2a1ab2a164472948460bd7b5ab29121b7295d2f5c00aca447dd5d460356aca447ddca575183d9eb2911ca575182f44c700244575182f435029800aca448e5ca575186aca447295d535182f5ed1aca67911ca575187
  | 6, 0, 1 => 0xaca447295d460bd11dc00aca44729182f4176b12b2911ca575182f5eb299e447295d4606a7aca447295d52d182a1eb2911ca57546460bd7aca85911ca711182f5eb2911ca7015d460bd7aca67911ca57550461eb2911ca575182f44a7aca4486dca574bd261eb2911ca6dd5d4608e7002d1911c4575182f5accaca4472954460bd7aca447295d460bd149eb299e447295d460df7
  | 6, 0, 2 => 0xaca447295d559182f5eb2911ca575183d8bd70024486dca574bd029800aca447295d1a85c6aca679122a7295d461eb2911ca575482f4777aca447295d551181ddc00aca44749ca575186aca8599e44729182f5ed1aca447115d460bd7aca4472999575182a1eb2911ca57552460bd7aca85911ca4610f2f5c00aca4486dca6655d6002b27295d460bd079ad69123e7295d460bd7
  | 6, 0, 3 => 0xaca448f9ca575182a1ec7aca44729b7574bd7aca447295d4d9182f5eb2911ca57518328bd7aca447295d460bd209eb2911f77295d460a87aca447295d460bd085c00aca447295d460a36aca447295d460bd239c00aca85911ca2f45c6af6b2911ca575182f5c00aca4486df77295d6aca51911ca575182f5eb2911e37295d460bd7002b29115d460bd0d5ab2911ca7095d460bd7
  | 6, 0, 4 => 0xaca44729be6655d461eb2911ca575181dc357002b27295d4601e04dab2a164486dca574bd7aca44729995751839deb29121b7295d2f40a7002b2911ca5753a2f5ab2911ca6b9183d8bd7aca447295d501182f5eb2911ca575183d4bd7002b2911ca57518365ab2911ca6dd5d460a87aca44729995754b461eb29123f7295d460bd7aca67911ca57518215eb2911ca574bd0d42a7
  | 6, 0, 5 => 0x2b2911ca4607712dab29123e72999575187aca447295d460bd01deb2911ca575182f4507aca447296a575182f5eb299e447295d4604b7aca447ddca6655d461eb2911ca575182f4a67aca447295d4609d1ddeb2911ca5752d460bd7aca44729bf575182f5eb2a6dca7015d460bd7002447295d460c6029ab2911f77295d52d187aca447295d46077079c00aca44729a2574bd6
  | 6, 0, 6 => 0xaca447295d460c6029ec7aca77911ca574bd7b2eb2911ca575182f5eb29121b7295d3b0bd7aca447295d460bd2a1eb2911ca6dd99575187aca4472dca575182f5eb29ddca575183d8bd7aca447295d460bd241c00aca447dd5d460916002b29121b7295d2f5ab2a6e447015d460bd7b5eb2911ca575182f5eb2911ca575182f4687002b2a15ca460f62f5800aca447295d3d8776
  | 6, 0, 7 => 0xaca447ddca6dd5d461eb2911cd7295d460bd7aca447295d56d182f5c00aca4c911ca575186aca44889ca575182f5eb2911e87295d460bd7aca77911ca575182a1eb2911ca5751812c3d7aca44729182f41e05deb2911ca6dd5d37cbd7002b2a1644729182a1ab29123d86dca574bd7aca448f9f77295d461ed6aca85911ca460bd7aca447295d49d182f5eb2911f77295d460f17
  | 6, 0, 8 => 0xaca4472968575182f5eb2aa64486dca574bd7002b2911ca57518319acf911ca7015d460bd7aca44771ca575182f5eb3aca447295d460bd7002b2729182f44b079ab2911ca6a15d460bd7aca447295d52d182f5c00002b2911ca575005aca44905ca575182f5eb2a5a447295d460bd7b32b2911ca575182a1eb2abe447295d460bd7002b2911ca6395d461ab2a6e447295d460a87
  | 6, 0, 9 => 0x2b2a5e44575182f5800911ca575181a80a6aca77911ca6655d461c00aca447295d460b06002b2a164472999461ab2a164486dca460bd7002b2911182f44b0d5ab2911ca6f95d460bd7aca4486dca575542f5eb2911ca57530460bd7aca447295d460bd1c9eb2911ca6655d460bd7aca67911ca7015d461eb2911ca5751839cbd7aca44745ca575182f5eb29fa447295d460bd7
  | 6, 0, 10 => 0x2b2a16447ddca461ab2911ca575182f4637b32b2911ca6655d461eb29123e7295d460bd7aca447295d561182f5c00a1644729182f40a6b46b2911ca561182f5c00afe447295d460a86002b299dca57518275ab2a6e4472999575187aca447295d460f12f5eb2911f77295d460bd7aca44729b4575182f5c00aca677295d4601e6aca4486dca574bd089eb29121b7fdca574bd7
  | 6, 0, 11 => 0x2b2911ca5751808dab29121b7295d2f4357aca447295d4c5182f5eb2a6e447ddca575187aca447295d46077171eb298e447295d460a87aca44729b7575182f5eb2911ca57518400bd7aca44741ca575182f5c00aca447295d4606b6002b299e44575180d5ab29de447ddca575187aca67911ca575183d9eb2911ca6395d551187aca447f1ca575182f5eb2a5685911ca460bd7
  | 6, 0, 12 => 0xb4ab2911f77295d461eb2911ca6dd1837cbd7002c7911ca5750f2f5ab29121b7295d2f49d7aca85911ca460bd029eb2912137295d460bd7afeb2911ca575182a1c00aca9b9121b574bd6aca447295d521182a1eb29121b7295d2f41e7aca44729b5575182f5eb29122a7294b460bd7b32b2911f77295d461eb9aca447295d460777aca447295d460911ddeb2911ca575182a0847
  | 6, 0, 13 => 0xaca44729c1575182f5eb2911ca7115d460a87aca447295d460bd145c00aca447295d4606a6aeeb2911ca575182f5c00aca4486dca2f44b6aca447295d460bd1b5eb2911ca57518448bd7b66b2911ca575182f5eb292e447295d460bd7002b2972447295d461ab2911ca575183acbd7aca447ddeb7295d461eb29121f7ddca575187aca4486dca574bd1ddc00aca49911ca460bd6
  | 6, 0, 14 => 0xaca447295d47d182f5eb2911ca575182f4657002b299e4486dca575ad7aca67911ca575187afeb2911ca6655d461eca911ca5754b460bd7002b2911ca574bd089ab2a1644729183b0bd7aca447295d4610f2a1eb2911ca6655d521187aca77911ca575182f5c00aca85911ca460bd6b0ab2911ca575182f5ec7aca447295d43cbd7aca857295d541182f5eb2911ca665182f4857
  | 6, 0, 15 => 0xaca4472984575182f5eb2911ca575182f4347aca447295d460bd07deb2911ca575183645c7b4ab2911ca575182f5ebfaca447ddca575187002b2911ca574a8171ab29d2447295d460bd7aca447295d460bd001eb2911f77295d521187b32b2911ca575182f5eb2911ca70d5d460bd7aca447295d461142f5eb2a6e447295d460bd7aca67911ca575182a1ec7aca447295d460777
  | 6, 1, 0 => 0xaca44729995751843deb2912057295d460bd7b3ab2911ca575182f5c00aca447298d575186aca67911ca5754b461eb2911ca5753a2f4917aca447295d460bd1c1eb2a4e85911ca460bd7aca447295d460bd04decc911ca57554460bd7002b2911ca575182d9ab2a0e447295d460bd7aca44729c46655d461eb2911eb7295d460bd7aca4472972575182f5eb29121f7295d460bd7
  | 6, 1, 1 => 0xaca447b1ca575182f5eb2911ca57551460bd7aca447295d460bd005c00aca447c5ca575186aca44729b7574f62f5eb2912147295d460bd7aca859f644729182f5c00aca7c7295d460bd6aca44889ca701182f5eb2911f7729c4575187aca44729996015d461c00aca447295d460b36aca67911ca6655d461ed1aca447295d460777aca85911ca551182f5c00aca44765ca575186
  | 6, 1, 2 => 0xaca447295d541181ddeb2911ca57548460bd7002447295d2f45c029ab299e448f9ca575187aca447295d460bd211eccaca448a9ca460bd7aca4486dca574bd245eb2911ca575182a0737002b2a6e85729182f5ab2911ca5751837c777aca67911f77295d461ed4aca4486dca574bd7aca63911ca575182f5c00aca44729995745c6aca4486dca574bd171eb2911f77295d4610f7
  | 6, 1, 3 => 0xaca447295d460bd1a5eb2912398a9ca575187aca85911ca460bd275eb2a66447295d460bd7aca447295d460ce2f5eb2911ca575181dc6a7b5ab2911ca575182a1eb2a1644729182f41e7acaa6911f77295d461eb2911ca57518424bd7aca447295d460bd05deb2a1644729182f4357aca67911ca6dd5d461eb299e447295d461007002b2911f77295d171abfaca447295d460bd7
  | 6, 1, 4 => 0xaca447295d4610f2f5eb2911ca6455d460a87aca447295d460bd0a9eb2911ca575182a09c7002b29115d46035099ab29de447295d3d8bd7aca447295d461132f5edaaca447295d460bd7002b29121b7295d261ab2911ca7115d460bd7aca447295d499182f5eb29b2447295d460bd7aca448a9ca575181ddeb2a1644729182f4777aca44729a5575182f5c00aca44729181a84b6
  | 6, 1, 5 => 0xaca447295d539182f5c00aca447295d520776aca7799e447295d461c00aca8599e44729186aca4486dca575182a1ed6aca4472999575187aca447295d460bd019eb299e44729c1575187aca447295d460851ddeb2911ca6015d460bd7aca44815ca7015d2f5eb299e447295d460bd7aca5b911ca575182f5eb5aca447295d460bd7aca58911ca575182f5ec7aca4486dca574bd7
  | 6, 1, 6 => 0xaca447295d4607712deb29ea447295d460bd7002b2911ca57536461accaca67911ca575187b5ab2911f77295d461eb2911ca575182f43d7002b2911ca57518239ab2911d97295d460777002b2946447295d461ab2952447295d460bd7002b2911e37295d461800911ca575182a00a6aca9b99e447295d461eb2911ca6655d4603a7acaa6911ca575182f5c00aca447295d2f45c6
  | 6, 1, 7 => 0x2d68f9ca575182f5ac7aca447295d460b07aca85911ca575182a1eb29120a575183d8bd7aca447295d460a8029eb6aca447295d460bd7aca4486dca6655d461c00aca4472988460bd6002b2911ca57540461ab2911ca575182f4617002c5911ca575182f5ab2911ca575182f4627acaa6a6e447295d461ed1aca4486dca574bd7aca857295d460f62f5eb2911ca57536460ec7
  | 6, 1, 8 => 0xb5ab28f9ca575182f5eb29121b7295d2f46a7002447ddca57518029ab2a1644729182f4917aca67911ca57551461c00aca447296a575186aca4486dca575502f5eb2a1644729182f45c7b16b2911ca575182f5eb4aca447295d460bd7aca4486df77295d461eb2911ca575182f4737002447299957518029800aca447295d4b5186aca4486dca574df2f5eb2911ec729c4575187
  | 6, 1, 9 => 0xaca44729a2575182f5ebeaca447295d460bd7aca448aa1b7295d2f5eb2911ca575182f43a7b22b2911ca575182f5eb2a164472999575187afeb299e447295d461eb2911ca7015d460777aca447295d460e92f5eb2911ca6655d4600a7aca67911ca57548461eb2911ca5753a460bd7aca447295d460ec2a1eb2911ca5751836cbd7002b2911ca575182a1ad6aca447295d460bd7
  | 6, 1, 10 => 0xaca67911ca7115d461eb2911ca5751b460bd7aca4486dca574bd215eb29fa448f9ca460bd7aca447295d460bd069eb2a16447ddca575187aca447ddca57518029eb2911ca6455d460bd7aca447295d460bd1c5eb2911ca5750f3d8bd7aca447295d460bd271c00ac9ca575181dc1e6002b29115d2f4350a9ab2911ca575182f45d7aca447295d460bd261eb2912287295d460bd7
  | 6, 1, 11 => 0xaca4489dca711182f5eb299e5b911ca575187aca447295d509182f5eb299e447295d4610f7002b2a6dc0575182f5ab2911ca57554460a87aca4472999575183b1c00aca44728bd1704b6b1eb2a1644729182f5eb2946447295d460777002b2911ca6655d461ab29121b7295d460bd7aca447295d460bd20dc00aca447295d460e76002b29115d460770d5ab2911ca575183d8777
  | 6, 1, 12 => 0x2b299e447295d171ab2911ca575182f45b7aca447ddca575183b1eb2911ca575182f46f7002b2911ca575183c5800ac9ca460bd078176aca95911ca575182f5eb2911ca575182f44d7002b2911f77295d461ab2911ca621182f49d7002d6aca85729182f5ab2926447295d460bd7aca44895ca575182f5eb29d2448f9ca574bd7aca99729c4575182f5c00911ca575182f40a6
  | 6, 1, 13 => 0xaca447295d460a80d5eb2a16447295d460bd7aca447295d460bd0d9ed1aca85911ca460bd7aca447295d460bd029c00ac95d460bd0d41e6aca447295d460bd011eb2a4e4472999575187aca44829ca575182f5c00aca447295d461006002b29121b574ec2f5ad1b32447295d460bd7acaa699e447295d461ed6aca9b7295d460bd7002b2911ca5751818dab29121b7295d2f44b7
  | 6, 1, 14 => 0xaca85911ca541182f5eb2911ca5751843c737002b2911ca460a812dab2911f77295d551187aca85911ca460df2f5eb2911ca575182a0777aca447295d53d182f5c00aca4486dca574776aca44729785754b461eb2911ca575182a09d7b1eb2911ca574bd1ddeb2911ca575182a01e7aca447295d529182f5eb2911ca575182f4267aca447299957554461eb29ea67911ca575187
  | 6, 1, 15 => 0xaca447299957518079eb2911ca575182f4057aca448f5ca575182f5eb2a1644729182f46a7aca4472999575180d5eb2912427295d460bd7aca4486dca7015d2f5eb2916447295d460bd7aca447295d460bd2e5eb2911ca575182f4387aca70911ca575182f5eb2911ca575183b0bd7002b2911ca66518215ad1aca447295d460b67aca447295d460bd161c00aca447295d460bd6
  | 6, 2, 0 => 0xaca44729c7575182f5eb2911ca575181dc727aca4472999575181ddc00aca44729ae460bd6aca859122a729182f5eb2911ca7195d460bd7aca44891ca575182f5c00aca1b7295d2f41e6aca447295d460de2f5ec7911ca5751843cbd7aca447299957518275eb29123972999575187b5ab299e447295d461eb2911ca5754b460777aca9b9121b575182f5eb2911ca575182f4157
  | 6, 2, 1 => 0x2b2911ca5c95d461ab2a1644729182f4a47b46b29122a575182f5eb2aa6447295d460bd7002b2911ca6115d461ab2911f77295d4609d7aca9ba15ca575182f5eb2912397ddca575187002b29121b574bd0d5ab29121b7295d3d8bd7002b2911ca6651812dab2a164472918408bd7aca93911ca575182f5eb2911f77295d4601e7aca447295d51d182a1eb2911f77295d460357
  | 6, 2, 2 => 0xaca447fdca575182f5c00aca447ddca4604b6aca447295d460f32f5eb2911f777dca575187aca67911ca575002f5eb29123e7295d46077700244729182f44b029ad1911ca7115d460bd7aca85911ca460bd215eb2912177295d460bd7aca447ddca575181ddeb2911ca57554460bd7002b2a4e85911ca461800aca447295d460136002b29122a52d182f5800aca447adca575186
  | 6, 2, 3 => 0xaca447295d460a8245eb2911ca57523460bd7aca447295d460bd0d5eb2a1644729182f40e7aca85911ca460bd12deb2911ca575182a05c7002b298e447295d46180099e447295d4600a6002b2911ec7295d461ab2911ca57518444bd7aca4472978575182f5eb2911ca6715d460bd7aca44729b7575181ddeb299e4486dca575187aca447295d460bd089eb29f6447295d460bd7
  | 6, 2, 4 => 0xaca447295d460bd269c00aca44729182f44b6aca4477dca575182f5c00aca447295d460696aca44729a25754b2f5ed6b1e447295d460bd7aca8599e447295d461eb2911ca575182f4777aca67911ca57518029eb29121b7295d2f4a87002ca911ca575182f5ab2911ca575182f49d7aca448e5ca575182f5c00aca837295d460bd6aca447295d460bd041eb2911ca575182f41e7
  | 6, 2, 5 => 0xaca447295d4601e04dec7aca447295d460a87002b299e447295d461ab2911ca66573575187aca85911ca701182f5c00aca5b911ca575186aca4486dca5754b2f5c00b3e447295d460bd6b32b2911ca575181ddecaaca447295d460bd7aca447299957518245eb2a6e447295d460777aca447299957518171c00aca44729182f40e6aca77911ca575181ddc00aca85911ca460776
  | 6, 2, 6 => 0x2b291227729182f5800aca85729182f41e6aca447295d51d182f5eb2911ca575181dc707aca44749ca575182f5eb291214729c4574bd7aca447ddca57518245ed6b46447295d460bd7aca4472972575181ddeb2911ca57549460bd7aca4486dca6655d2f5eb2a0dca57554460bd7aca67911ca575183b1eb2911ca6215d460bd7002b27295d4606a079ab2911f77295d4605c7
  | 6, 2, 7 => 0xaca448fa1b7295d2f5c00aca85911182f4356aca73911ca575182f5eb2911ca575182f40c7aca85911ca460f62f5eb2911ca575182f4027aca447295d460bd28deb29121b7295d460987aca4486df77295d2f5c00aca447295d4603d6aca447295d460bd23decfaca447295d460bd7aca44729ac575182f5c00aca44575181a8356002b2a65ca575182f5800acaa6911ca575186
  | 6, 2, 8 => 0xaca4486e137295d2f5eb2911ca57548460777aca76911ca575182f5eb2911ca575182f41d7aca67911ca57554461ecdaca4472999575187aca447295d460d92f5eb2911ca575182f42d7b1eb2911ca6655d461eb2911ca575182a06b7aca4486dca6dd5d2f5eb29de447295d460a37b46b2911ca575182a1c00aca777295d3d8bd6aca447295d4b51837deb2a4e67911ca575187
  | 6, 2, 9 => 0xb46b2911ca6655d461c00aca44745ca574bd6aca447295d3d8bd1ddeb2911ca5cd5d460bd7aca44729c5575182f5eb2911ca57550460a87ae6b2911ca575182f5eb2911ca575182f4917aca97911ca575182f5c00aca447295d460736aca447295d460df2a1ed6aca447295d450bd7b1eb2911f77295d461ed4aca447295d460bd7afeb2911ca575181ddeb2911ca575182f45c7
  | 6, 2, 10 => 0xaca67911ca57518275c00aca447295d4603a6aca85911ca460bd2a1eb29de4486dca574bd7aca447295d460bd181c00aca859121b728bd6aca67911ca57518041eb299e447295d4601e7aca979123e575182f5ed6aca447295d460b97aca44729c4575181ddeb299e447295d460357aca447295d460a81a9eb2911f7575182f4917aca447295d460bd19dc00aca4486dca5746a6
  | 6, 2, 11 => 0xaca447299957550461eb2911ca6395d460bd7b32b29121b7295d2f5c00aca4472991575186aca447295d460bd021c00aca447295d460986aca67911ca575181ddeb2a6e4486dca574bd7aca44729995751837deb2911ca57545460bd7b5ab2a15ca575182f5ed1aca447ddca575187002b2911ca6d15d2f5ab2932447295d460bd7aca447295d4610f1ddeb29122a7295d460a87
  | 6, 2, 12 => 0xaca447ddca57550461eb2911ca575182f4447aca85911ca52d182f5eb2911ca6655d4606a7aca4487e1b7295d2f5eb2911ca575182f40f7aca447295d460c62f5eb2abe85911ca460bd7aca447ddca5751837decdaca447295d460bd7aca447295d460a8215c00aca447295d1dc5c6b1eb2911ca575182f5c00aca447295d400bd6002b299e447291812dab2911f77295d460237
  | 6, 2, 13 => 0xaca44901ca575182f5ebf911ca575182f4a87002b2911ca575181bdab2911e3729c0575187aca677295d460bd275eb2911ca6d15d550bd7aca447295d460bd025eb2911f77295d4606a7002b291222729182f5ab29122a72999575187aca447295d460bd0c5eb2972448f9ca575187002b2911ca4604b0f5ab2911ca575182f4b07002b2911ca6dcdf2f5ab2a164472999460bd7
  | 6, 2, 14 => 0xaca447295d460bd08deb2911ca575181dc737002b29fa44729182f5ab2911ca6655d460857aca859123e729182f5eb29122a7ddca575187aca447295d460bd1adeb2911ca5753c460bd7b46b2911ca575182f5c00ac9ca574bd1701e6aca447c5ca575182a1eb2911ca7215d460bd7aca85911f7729182f5eb2911ca575182a04b7aca447295d460bd1b1eb2911ca575182f4037
  | 6, 2, 15 => 0xb5ab2911ca575181ddeb2911ca57553460bd7aca7c7295d52d182f5eb2911ca6b95d460bd7aca447ddca57518215eb2911ca6658d575187002b2911ca575142f5ab2911ca5751837cbd7002c7aca447295d1ddab2911ca575182f4397002b291228575182f5abfaca4486dca574bd7002b29115d2f45c0d5ab29121b7295d520bd7002b2911ca57518099ab2a1644729b7460bd7
  | 6, 3, 0 => 0xaca448a95d52d182f5ed9aca85911ca460bd7aca447295d460bd1a9eb29121b575183b0bd7aca447295d501183d9eb2911ca57518370bd7b16447295d460f62f5eb2911ca6655d4604b7aca67911ca57518171c00aca447295d3645c6002b2911ca561182f5800aca74911ca574bd6aca44729b3575182f5eb291e447295d460bd7aca5c911ca575182f5eb2911ca57550460bd7
  | 6, 3, 1 => 0xaca448a15d551182f5eb29f2447295d460bd7aca679121b7295d2f5eb29122a7295d460bd7aca4486dca5750f2f5eb2911f77295d4604b7002b2912057295d2f5ab2911ca575181dc717002b2a1644729181a9ab2911ca7015d460a87aca447295d55d182f5c00aca447295d460b96aca447295452d182f5eb2a4e85911ca575187aca67911ca57518245eb29121b729c4574bd7
  | 6, 3, 2 => 0xaca85911ca70d182f5eb2911ca5815d460bd7aca4472962575182f5eb2911ca575182f4a47aca9ba1644729182f5c00aca448295d460bd6aca4486dca5754e2f5eb2911ca575182f46e7002b2912147295d2f5ab2911ca6115d541187aca4486dca575181ddeb2911ca57518408bd7002b27295d460a8079ab2a1677911ca460bd7aca4472966575182f5eb2911ca57518348bd7
  | 6, 3, 3 => 0x2b299e447295d401ab2911ca575181dc6f7aca44729c06655d461ed1aca9b9115d460bd7002b2a15ca541182f5ab2911ca575182f4b67002447295d46077029ab2911ca575182f4567002b29115d460a80d5ab2911ca575183d8a87aca447295d460bd169eccaca85911ca460bd7aca447ddca5754d461eb2911ca575182f4857b56b2911ca575182f5c00aca93911ca575186
  | 6, 3, 4 => 0xaca85911ca575181ddeb2911ca575182f44b7aca447295d46077029eb2911f7729c0575187aca44881ca575182f5c00aca4472978575186002b27299957518079ab2911ca5f55d460bd7aca447295d460bd2cdeb2911ca575182f4417b62b2911ca575182f5eb2911d97295d460bd7aca447295d46035099eb2911ca6355d460bd7b1eb299e447295d461eb2911ca57520460bd7
  | 6, 3, 5 => 0x2b2911ca57518041accaca447295d460b37002cc911ca551182f5800aca447295d2f42a6002b27ddca57518079800aca446655d460356aca4472999575183d9c007295d460bd0780a6aca447295d460bd039eb2911f17295d460bd7
  | 7, 0, 0 => 0xaca9b911ca575182f5eb29de447295d460bd7002b2a1644729182f5800aca447295d4606a6aca44729b7575182f5eb29123e7295d460bd7aca447ddca575182f5eb2911ca6655d460bd7aca447295d52d182f5eb2911ca575182f4a87002b29121b7295d2f5800aca44575182f4356aca447295d460f62f5c00ac9ca575182f41e6aca44729c0575182f5c00aca447295d460776
  | 7, 0, 1 => 0x2b2911ca575182f5ab2a16447295d460bd7aca447295d460bd029c00aca447ddca575186002447295d460bd029800aca4472999575186aca4486dca575182f5c00aca447295d460a86b5ab2911ca575182f5c00aca447295d2f45c6aca67911ca575182f5eb2911ca5751843cbd7aca44729c4575182f5ebfaca447295d460bd7aca447295d521182f5eccaca447295d460bd7
  | 7, 0, 2 => 0xaca448a9ca575182f5eb2911ca575182f46a7aca447295d541182f5eb2911ca5751837cbd7b46b2911ca575182f5ec7aca447295d460bd7aca447295d460bd245eb2911ca575182f45c7002b299e447295d461800aca44729182f44b6aca447295d460bd1ddeb2911ca575182f49d7aca447295d460bd079eb2911ca575182f4357aca447295d551182f5eb2911ca575183b0bd7
  | 7, 0, 3 => 0xaca447295d460bd12deb2911ca575182f4857
  | 8, 0, 0 => 0xaca447295d460bd6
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
  | 0, 0 => 0x1f80001ff8000001f81f87001c71c71c6600038e38e399001ffe07e07800007fffe007001ffe001fff000001ffffff
  | 0, 1 => 0xfe00007e078ffe001ffe0070f0001c70006ffe000001fff0f0000001c66001fffffffff001ffe000000000001ffe000
  | 0, 2 => 0x1ff8f00001f81f87f00001f81f870f1c71c71c660f0001c71c660f0000000000000001c01c06f0e00038e399
  | 0, 3 => 0xffffffffffffffe001ffffffffe0000000000f0001fffc66000001ffe000000001ffe0000f0001c71ffe001f80001ff8
  | 0, 4 => 0xf1c71c71c660f1c70001c660f0000000000000000001c06f0e38e0003990ffffe000078ffe07e0000070f0070000006
  | 0, 5 => 0x1f80001ff8001f80001ff8001f80001ff8f00001f81f87f00001f81f87f00000001f87000000001c060f1c71c71c66
  | 0, 6 => 0xffe000000000fffffffffffffffffe001fffffe0000000000f1ffe001c66001ffe000000001ffe0000000f1ff0001ffe
  | 0, 7 => 0xf0071c71c660f1c71c71c660f0071c700060f0000000000000001c00006f0e00e38e0010fe07e07e000ffffffffffff
  | 0, 8 => 0x7e0000000f0071ffe006000001ffe000000001ffe000f00001f81f87f00001f81f87f00001f800070f1c71c71c66
  | 0, 9 => 0xffe000000000001ffe000000ffe07fffffffffffffffffffffe07fffe007ffe0000000000f007fc70006001ffe000000
  | 0, 10 => 0x1f80001ff8001f800000780f1c71c700660f1c70071c660f1c71c71c660f1c7007006000e38e00e018ffffffffffff
  | 0, 11 => 0xffe000000000fffffe3fe3f90fffffffffff0ffffe07e0780fe000000000001ffe000000000001ffe00000000007e000
  | 0, 12 => 0x38e000000380001ff8000380000398f00000381f87f00000380381ffffffffe07ffffffe07ffffffffffffffff
  | 0, 13 => 0xfffffe3fe3f9ffe3ffffe39ffffffe38ffffffe38ffffffff0fffffffffff0e38e38e399f0e00000000000038e000000
  | 0, 14 => 0x1c01c06000000000000000001c00000000000001c00000000000000000000000000000001c00000000000001c00
  | 0, 15 => 0x1c01c060f1c71c01c660f0001c71c66001fffffffff000001f81f87000001c01c06001c71c71c66000001c01f87
  | 1, 0 => 0x1c00001ff80f1c01c71c66001c00001c60000000000000001c000000000000000000000f0071c71c06f00001c01f87
  | 1, 1 => 0x1c01c01c66001c00001c60000001c01c06000000000000001c01c01c06000001c01c060f1c70001c66
  | 1, 2 => 0x1c70000000001c01c06000000000000000001c01c060f0071c700060f0001c71c66000001c70000000000000000
  | 1, 3 => 0xf1c71c700060f1c70001c66001c70000000000000000000001c01c71c66001c01c71c60000001ffff87000001c71c06
  | 1, 4 => 0x1c71c71c06001c71c70000001c71c01c66001c70001c60001c71c01c06001c70000000000001c01c06000000000000
  | 1, 5 => 0xf00000000000f0001c000000f0000001c000f1c700700600f0071c700060f1c70001c660f0001c71c660f0000000000
  | 1, 6 => 0xf0001c71c060f0001c700000f00000000000f1c01c01c660f1c00001c600f1c000000000f00000000000f0001c01c06
  | 1, 7 => 0xf1fffc71fff0f1c71ffffff0f1c71c71c660f1c71c700000f1c70001c600f1c71c01c060f1c700000000f1c01c71c60
  | 1, 8 => 0xffc71c7fc7e0f1fffffffff0f1fffc71c660f1c71fffc660f1ff1c71ffe0f1c71ff1fe70f1fffc7fc7e0f1c7ffffc67
  | 1, 9 => 0xffc7fc7fc66ffffffc71fff0f1fffc71c660f1ff1c71ffe0fffffc71c7efffc71ffffff0f1c71fffc660f1c71c71ffe
  | 1, 10 => 0xffffe07e0780fe0000000000f1fffc71c660f1c71c7fc660f1ff1c71c7efffc7ffffc670f1c7fc71c660f1c71fffc66
  | 1, 11 => 0x1f80000000000000000000001c000000000000000000000000000fffffffffff0fffffc7fc7e0ffc71c71c66
  | 1, 12 => 0x1c01f86000000001f80000001c01c06000000000000000001c01c06000001c01c06f00000001f87000000001ff8
  | 1, 13 => 0x1c01c06000000000000000001c01c06000001f80000000000000000000001c00000000000000000000001f81f87
  | 1, 14 => 0x1c06000000000000000000000000000001f81f86000001f81f80000001f81f87000001f81c06000001f80000
  | 1, 15 => 0x1c00000000000001c00000000000000000001c01c06000000000000f00001f80007000001c00006f00000001f87
  | 2, 0 => 0x1c01c06000000001f80000001c01c06000000000000000001c01c06000000001f80000001f81f87000001c01c06
  | 2, 1 => 0xf00000000000000001f81f86000001f81c06000001f80000000001c01c06000000000000000001f80000000001c01f86
  | 2, 2 => 0xf00001f80000f00000001f80f00001c01c06f00000000000f00001f80000f00000001f80f00001c01c06f00000001f87
  | 2, 3 => 0xffe001fffffff00001ffff87f00001f81ffff0e001f8ff9ff01ffffffffff00001ffff87f00001fffffff00001f81f87
  | 2, 4 => 0x1c00001fe0f0e38ff8ff9ff0e001f81f87f00001f8ff87ffe07fffff8700007e000000f00001ffff87fffffff81fff
  | 2, 5 => 0xf00001f81f87f00001f81f870f1c71c71fe60f0000001f800f1c71c71c660f00000000000f1c71c71c660f1c71c71c66
  | 2, 6 => 0x1c71c060f1c71ff1c660f0001f800000f1c71c71c660f00000000000f1c71c71c66000001ff0000f01c01f81fe7
  | 2, 7 => 0xf00000000000f1c71c71c660f0000000000001c700000000f1c71ff1fe6f00001ff1f87f00001f81f87f00001f81f87
  | 2, 8 => 0xff0001f81f87ff1c71c71c66ff00000000000f1c71ff1c660f1c71c71fe6f01c71f81f87f00001f81f870f1c71c71c66
  | 2, 9 => 0x1f80001c00001c60000000001ff8000000000000000000000000000000000000ff1c71ff1fe7
  | 2, 10 => 0x1f80001c00001c60000000001ff8000000000000001f80000000001f80001f80001f80001c60001f80000000
  | 2, 11 => 0x1ffe001ff8001ffe001fff001f80001ff8001f80000000001f80000000000000001f80001c00001c60000000000000
  | 2, 12 => 0x1ffe001ff8fffffe001fff001ffe001ff80f1ff0001ffe001f80001ffeffff81ffffff0f1f81c71ffe001fffffffff
  | 2, 13 => 0x1c01c06000000000000001f80001ff8001f81c01c06000001c01c06f0ff8e38fff9001f8e001ff80ffffe07fff8
  | 2, 14 => 0xf00000000000f1c71c71c660f00000000000f1c71c71c66000001c70000001f81c01ffe001f80001ff8001f80001ff8
  | 2, 15 => 0x1f81c71ffe001f80001ff8001f81c71ff8001f80001ff8001f80001ff80f1c71c71fe6000001c71f860f1c71c71c66
  | 3, 0 => 0x1f80001ff80f1ff1c71fe6001ff1c01f860f1ff1c71c660f1f800000000f1c71c71c660f0000000000001ff0000000
  | 3, 1 => 0xf0001c01f860f1c71c71c660f00000000000f1ff1c71c66001ff1c01ffe001ff0001ff8001f80001ff8001ff0001ff8
  | 3, 2 => 0xf1ff1c71c660f1ff00000000f1f81c71ff80f1c71c71c660f0001c700000f1f81c01ffe0f1f80001ff80f1c71c71fe6
  | 3, 3 => 0xf00001f81f87000001c01c06001c01f81c66000001f800000fffffc7fffe0f1fffffffff0f1ff1c71ffe0f1ff0001ff8
  | 3, 4 => 0x1f81f81ffe001f80001ff8001f81f81ff8001f80001ff8001f80001ff8f00001f81f87f00001f81f87000001c01c06
  | 3, 5 => 0x1c01c06001f80001ff8001f80001ff8f01f81f81f87f00001f81f87001f81c01c66000001c01c06001f80000000
  | 3, 6 => 0xf01f81f81ffff00001f81f87f01f80001ff8f00001f81f87f00000000000001f81c01ffe001f80001ff8001f80001ff8
  | 3, 7 => 0xff1ff1ff1fff0f1ff1c71ffe001ff0001ff80f1ff1c71c660f1ff1ff1ffef00001ff1f870f1c71ff1c66
  | 3, 8 => 0x1f80000000001c70000000000000000000000000000000001f80000000001c70000000000000000
  | 3, 9 => 0xf0071ffe006000001ffe006ffe001ffffff0f0001fffc66001fffffffff000001ffe000000000000000000000000000
  | 3, 10 => 0x1ffe000000001c01c06000000000000000001ffe000000001c01c06f0e38fffe3990fffffffe078ffe07fffe007
  | 3, 11 => 0x1c70000000001c01fffc66000001ffe000001c01fffc60000001ffe000000001ffff87000001fffc06000001ffe000
  | 3, 12 => 0x1ffe0000f1c71c71c660f1c71ff1c66001c71f81c060f1c71c71c660f00000000000f1c71c71c660f0000000000
  | 3, 13 => 0xf1c00001c600f1c71ff1c660f0001f81c060f1c71c71c660f0000000000001c71fffc06000001ffe000001c71ffe000
  | 3, 14 => 0xf1c71fffc660f1c71ffe0000f1c71c71c660f1c700000000f1c01fffc600f0001fffc060f0001ffe0000f1c71c71c66
  | 3, 15 => 0x1ffff86000001ffe000000001ffff80000001ffe000000001ffe0000ffffffffc7e0f1fffffffff
  | 4, 0 => 0x1c71f86f00001ff1f87f00001f81f87f00001f81f87000001c71c06000000000000000001c01c06000001c01c06
  | 4, 1 => 0x1fffc06000001ffe000000001ffe000000001c01c06000001ffe006000001ffe000000001ffe000f00001f81f87
  | 4, 2 => 0xf00001ffe000f00001f81f87f00001ff1f87f00001f81f87f00000000000000001ffff86000001fffc06000001ffe000
  | 4, 3 => 0xff1c71ffffe70f1c71fffc660f1c71c71c660f1c71ffffe6f00001ffff87f00001ffe000f00001f81f87f00000000000
  | 4, 4 => 0x1f80001ff8000000000000000000000000001f81ffe000000001ffe000001f80001ff8001f80001ff8001f80000000
  | 4, 5 => 0x1ff0001ff80f1ff1c71c66001f81fffffe000001ffe000001f80001ff8001f81fffff8001f80001ff8000001ffe000
  | 4, 6 => 0xf1c71fffc660f0001ffe0000f1ff1c71ffe0f1f80001ff80f1c71c71c660f00000000000f1ff1fffc660f1ff1c71ffe
  | 4, 7 => 0x1c70000000000000000000f01f81fffffff00001ffff87f00001f81f87001f80001ff80f1ff1fffffe0f1f81fffff8
  | 4, 8 => 0xfffffe001fff0f1ffe001c66001fffffffff001ffe000000000000000000000000000000001f80000000000000000000
  | 4, 9 => 0x1c01c06000001c01c06000000000000f0fffe38e3990ffffe07e078001ffe000078ffffffffe0070f1fffc70006
  | 4, 10 => 0x1ffe000000001fffc01c66001ffe000000001ffe001c60001ffe000000001ffe000000001fffc01c06001ffe000000
  | 4, 11 => 0xf1f80001c600f1c71c71c660f0001c01c060f1c71c71c660f0000000000001fffc71c06001ffe000000001fffc70000
  | 4, 12 => 0xf1fffc71c660f1fffc700000f1ffe001c600f1fffc01c060f1ffe0000000f1c71c71c660f0001c700000f1ff1c71c66
  | 4, 13 => 0x1ffe000000001fffc01f86001ffe000000001ffe001f80001ffe000000001ffe0000000fffffc7fc7e0f1fffffffff
  | 4, 14 => 0xf01ffff81f87f01ffe000000f00001f81f87f00001f81f87f00000000000001ffff81c06001ffe000000001ffff80000
  | 4, 15 => 0x1ff0001ff8001f80001ff8000000000000001ffe000000001ffe000000ff1fffff1fe70f1fffff1c660f1fffc71fe6
  | 5, 0 => 0x1ffe000000001f80001ff8001ffe001ff8001ffe000000001ffe000000001f80001ff8000000000000001f80001ff8
  | 5, 1 => 0xf1ffe0000000f1ff1c71ffe0f1f80001ff80f1c71c71c660f00000000000f1fffc71c66001fffc01ffe001ffe001ff8
  | 5, 2 => 0x1ffe000000000000000f01ffff81ffff00001f81f870f1fffc71ffe0f1fffc71c660f1ffe001ff80f1fffc71c66
  | 5, 3 => 0xf0000000000001ffffffc06001ffe000000000001ffe000001fffffe000001ffe000000001ffe000000000001ffe000
  | 5, 4 => 0xf00001f81f870f1ffffffc660f1fffffe0000f1fffc71c660f1ffe0000000f1c71fffc660f0001ffe0000f1c71c71c66
  | 5, 5 => 0x1ffffffff8001ffe001ff8001ffe000000001ffe000000000001ffe000001f80001ff8f01fffffff87f00001ffff87
  | 5, 6 => 0xffe38e38e399fffffe07e078ffe07fffe007fffffe001fffffe001ffffffffe0000000000f1ffffffffe0f0000000000
  | 5, 7 => 0xfffc71c71c66fffc70000000ffe001c70000ffe000000000fffc00001c60ffe000000000ffe001c01c06ffe000000000
  | 5, 8 => 0xffe001f81f87ffe001c01c06ffe000000000ffe001f80000ffe000000000ffe000001f80ffe000000000ffe000000000
  | 5, 9 => 0xffe000000000ffff81f81ffffffff1c71ffeffff80001ff8ffff80000000ffe000000000ffe000000000fffc71ff1fe7
  | 5, 10 => 0xffffffc71c66fffffe000000ffff81fffff8ffe001ffff87ffe000000000fffc71fffc66ffe001ffe000ffe000000000
  | 5, 11 => 0xffffffffe000fffffe001ff8fffffff81f87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd80492da8000492d80d83000c30c30c220001861861890009240360280000369240030004920009030000004924a8
  | 0, 1 => 0x6600005a078554001248004150001040004332000001254130000001044000db6db6dab000db6924903000924db64a8
  | 0, 2 => 0x2220004936f8710493f81f87710001681684170c31c71c6617000145146417000104104411000140140460600028a298
  | 0, 3 => 0x776db7ffffff7760016db6fc7760012492545740016db4ec444925ffe4a84440016da4a83720014d36fc222d80493ff8
  | 0, 4 => 0x1b1c70c31c661b14500018461b1040001044110410001806a0a28a0003110ab24800005099805a000007190050000006
  | 0, 5 => 0x223680493ff8223f80493ff8223680001b50f10493681f87b10492d81f87b10492001b079104920019071f1451451c66
  | 0, 6 => 0xfff249249254bbbffedb7fffbbb6da001b57bbb2480012549b96da001947889ffe9249038896da0009033b36d0001b56
  | 0, 7 => 0x1f0071c714661d0c71c70c261d00718600061d0041040004110011800006c0c00e30c0010cc06c06c000fff6db6dbfff
  | 0, 8 => 0x88807e9240035d4075b6c006444925ffe4a8444025b6c000f10493b01b07d10493f80d87d10013b000071f1471861846
  | 0, 9 => 0xfff2492492548896fe924903ffe07ffff6ffddcdffffedafddc07fb6c007ddc0492480049d807f964007888dfe924903
  | 0, 10 => 0x223b004936f8023b000120781f18718700661f1c700718661f18614714640e186007006000e30c00e018fff6ffb6db57
  | 0, 11 => 0x7ff2492492546efb6c2fe2f80efffedfedfb0efb6c07e0780ef248048050089b6c0240004449256fe4a804492407e028
  | 0, 12 => 0x40410438e0882223804937f8202380082398f10492381b87e00082380381dffb7fb7e07fbffffe07fb7f7ffb6d6ff6fc
  | 0, 13 => 0xeefbee3fe3f9fde3ffbee39ffbf7de38fbdff7e38f7df7fde0efbefbefbbe0e38e38e399e0e20820821080838e104101
  | 0, 14 => 0x110411c01c06110411801806110001c01404110401401c04110001001004000410800802000001c00400000400401c00
  | 0, 15 => 0x910493c01d071b1451c01c46170411c51c66110db7db7daf110493d81d87110493d01d07110c31c31c26110493c01d07
  | 1, 0 => 0x223c00493ef8171c01451c64021c00411c60021000001040001c000008000008004104201d0471c61c06b10493c01f07
  | 1, 1 => 0x820820000131c11c11c66131c01411c64131411c01c46131001001044111c11c01c06110c11c11c261b1c50411c66
  | 1, 2 => 0x150821c71424150411c41c06150001041004110c31c21c061d0871c70426170821c71464040821c70420040001040000
  | 1, 3 => 0x1d1c718608061b1c70821846081c70820802081040000000171c31c71c66061c21c71c60150db7df7daf150c31c71c26
  | 1, 4 => 0x1d1c71c71c260c1c71c70c221b1c71c31c660a1c70c31c62191c71c21c06191c71821806191451c01c06191041001004
  | 1, 5 => 0x1f14518418461f1041c414441f1441441c441f18610710641f10718610461f14510418461f10414514641f1041041044
  | 1, 6 => 0x1f1c71c71c661f1861c714641f18618610441f1c51c51c661f1c41451c641f1c410418441f18414514641f1451c41c46
  | 1, 7 => 0x1f1cf3c71d671f1c71cf3cee1f1c71c71c661f1c71c71c661f1c71c71c661f1c71c61c461f1c718618461f1c61c71c64
  | 1, 8 => 0x1f7c71c7bc7e1f1df7df7def1f1df7d75d671f1d75df7cee1f1df1cf3dee1f1cf3df1de71f1d75c77c6e1f1c77d75c67
  | 1, 9 => 0x1fdc7dc7dc66bfbefbc71f779f9efbc71d673f3ef1c71f761fbe79c71c767f7c71efbefe5f5c71efbcee3f3c71cf3efe
  | 1, 10 => 0x1ffb6d07f07c1ff2490490541f9f7dc75c661f5d75c7fc6e1f3f71c73c7edfdc7ff7dc679f9c7fd75c675f5c75f7dc66
  | 1, 11 => 0x200480481f80200000001200000480401d000004800009000000004804801fffffdffdff1fff7dc7fc7e1ffe79c79c76
  | 1, 12 => 0x310491c81f86310481481f84310411c01e06310001001204110491c01d06110411c81c86b10492481f87222480493ff8
  | 1, 13 => 0x510411e01c06510001201004110411d01c06400001f80480400001200000000001d00400000000900000310493d81f87
  | 1, 14 => 0x910492901907800492900903800000000000710491f81f86600481f81f80510493f81d87510411f81c86510001f81484
  | 1, 15 => 0x910493d01d07910493d01d07910493901907910411c01c06910001001004d10493b00907910493900907b10492901b07
  | 2, 0 => 0xb10493d81f87b10493d81f87b10493d01f07b10493901b07910493d81d87a00492d81f83910493d81d87910493d01d07
  | 2, 1 => 0xf10001201204f10493f81f87d10493f81d87d10493f81d87d10493f01d07d10493b01907c00493f80d83b10493d81f87
  | 2, 2 => 0xf10493f81f87f10493f81f87f10493f01f07f10493b01b07f10001f81684f10481681f84f10411e01e06f10493201b07
  | 2, 3 => 0xf76493fdbffff54493fdbfaff32493f93ffff16493f8bf9ff10db7fb7faff10db7fb7faff10493f93faff10493f81f87
  | 2, 4 => 0x221c80491fe0f1e79ff8ff9ff1e69bf89f97f14597f8ff8ffdc4fffedf878884fe924903f544b7fedf87fbb6dbf81fd7
  | 2, 5 => 0xf31493f81fc7f10c93f91fa73f1cf1cf1fe63f14c14c1fc43f1c71c71e663f10410412441f1cf1c71d661f1c71cf1ce6
  | 2, 6 => 0x950cb3d71d275f1c71ff1ce65f1041fc14c45f1c71e71c665f10412410441f1c71d71c66440821ff04a0f31c93f91fe7
  | 2, 7 => 0x9f14d39419479f1c71c71c669f1041041044881cf29209037f1cf1ff1fe6f50cb3ff1fa7f50493fc1f87f10cb3fa1f87
  | 2, 8 => 0xff14d3fc1fc7ff1c71e71e66ff1041241244df1cf3ff1de7bf1cf3df1fe7f91cf3fa1f87f914d3f81f879f1cf3d71d67
  | 2, 9 => 0x1200000000200d80493fa8021d00493ce82229004936f80009004924a8000000000000000900000000ff1cf3ff1fe7
  | 2, 10 => 0x223680481fd0223e00411e702232004936f8223200001250001f80492da8201f80481f80021f80411d60001f80000900
  | 2, 11 => 0x223fb6db7ffb223f92493ffb223f80493ff8223f80493ff8223f80001b50223f80493ff8223f00493ef8223b004936f8
  | 2, 12 => 0x2abfec4b7ff8bbbfda493fffaabfda493ffb3b3fd0493ffe333f90493ffe777f816dbffc373f814d3ffc223fb6db7ffb
  | 2, 13 => 0x333611c01e56333201001254223f90c93ffa111f91c01d06110d11c93caee2ff8e79fff9a2bf8e597ff92effec4ffff8
  | 2, 14 => 0x1f19414d34ec1f1c71c71c661f10410410441f1d71c71c66040921cf24a8333f91c93ffe333f91c93ffe333f81493ffc
  | 2, 15 => 0x373fb1cf3ffe373f814d3ffc263fa1cf3ff8263f814d3ff8223fa0cb3ff83f1df1cf3fee350db1cf3fae1f1d71cf3cee
  | 3, 0 => 0x2a3fc0493ff83f1ff1cf1fe6391ff1ca1f861f1ff1c71d661f1fc10419441f1e71c71c661f1241041044081ff0820902
  | 3, 1 => 0x3f36d1cc1fd63f3e71c71e763f32410412541f1ff1cf3dee3b3ff1cb3ffe3b3ff1cb3ffe3b3fc1493ffc2a3ff0cb3ffa
  | 3, 2 => 0x3f3ff1c71f763f3ff1861b563f3fe1cf3ffc3f3f71cf3efe3f3b61cf36fc3f3fd1cd3ffe3f3fc14d3ffc3f3ef1cf1ff6
  | 3, 3 => 0xf10d93f81f87910d93d11d27531d11f93cee400901f924a83ffffdcffffe3f3ff7df7fff3f3ff1cf3ffe3f3ff1cf3ffe
  | 3, 4 => 0x733f91f93ffe733f81693ffc623f81f93ff8623f81693ff8223f80d93ff8f10d93f93faff10493f81f87910d93d93daf
  | 3, 5 => 0xb33693d01f57a23f92d93ffba23f80493ff8f11f93f81f87f11693f81f87931f93d11d67931693d01d47801f92900903
  | 3, 6 => 0xf33f93f93ffff33f93f93ffff33f81693ffcf33693f81fd7f33201201254b33f93d93fffb33f93d93fffb33f81493ffc
  | 3, 7 => 0xff3ff3ff3fffbf3ff3df3fffaa3ff2db3ffb9f1ff3d71d677f3ff1ff3ffef50db3ff3faf5f1d71ff3cee
  | 3, 8 => 0x4449016da4a8444001fc8480444821e78420444001248000000924db64a8400925fa4480040925d74420000924924000
  | 3, 9 => 0x5d4975ffe4ae554935ffe4ae776925fff6fc574925fff4ec444db7ffedab444925ffe4a8444925ffe4a8444925b6c000
  | 3, 10 => 0x554925fff4ac554411e49c06554001249004444d35ffecaa110d35d25c06e4ebafffe7b94efb6dffe4f8ddc97fffe4af
  | 3, 11 => 0x81d74924802575d35fffcee575925fff4ec465d25fffce8465925fff4e8554db7fffdaf554d35fffcae554d35fffcae
  | 3, 12 => 0x4c5965ffe4a81f1d75df7cee5f1d75ff5ce6591d75fa5c861f1d75d75c661f19659650441f1c71c71c661f1041041044
  | 3, 13 => 0x5f5d416dbcec5f5c71ff9ce65f5451fc9cc65f5c71e79c665f50412490445d5d75fffcae5d5965fff4ac4c5d75ffecaa
  | 3, 14 => 0x5f5d75fffcee5f5d75fffcee5f5d75f7dc665f5d75b6d8465f5d65fffcec5f5d75fffcee5f5965fff4ec5f5d71efbcee
  | 3, 15 => 0x800db6924903754db5ffffae754925fff6ac644da5ffffa8644925fff6a8444da5ffeda85fff7dfffcfe5f5df7fffdef
  | 4, 0 => 0xb50db7df7faff50db7ff5fa7f10db7fa5f87f10493f81f87950db7d75d27950db7965907950493d41d07910db7d25d07
  | 4, 1 => 0xd54db7fffdafd54db7fffdafd54925fff4acd54493f49d07d54db7ffedafc44db7ffedabc44925ffe4a8f10db7fb7faf
  | 4, 2 => 0xf54925fff6acf54d93fdbfaff54cb3ff9fa7f54493fc9f87f54001249204f54db7ffffaff54db7ffffaff54db7ffffaf
  | 4, 3 => 0xff5df7ffffefdf5df7fffdef9f1df7d75d677f5df5ffffeef54db7ffffaff54db7ffffaff54db7fedf87f54db7b6db07
  | 4, 4 => 0x667f816dbff8667b016db6f8667201249250445fa5ffeda8445b25ffe4a8223fa4db7ff8223f80493ff8001fa4924900
  | 4, 5 => 0x2a3ff4db7ffa1f1ff5d75d66777fb5fffffe777b25fff6fc777f816dbffc667fa5fffff8667fa5fffff8667b25fff6f8
  | 4, 6 => 0x7f7f75fffefe7f7b65fff6fc7f7ff1efbffe7f7fc16dbffc7f7e71e79e767f72412492545f5ff5fffdee3f3ff5df7ffe
  | 4, 7 => 0x889e78820802889248000000f77fb7fffffff77fb7fffffff77693fc9fd7a23fb6db7ffb7f7ff5fffffe7f7fe5fffffc
  | 4, 8 => 0xbbbffe925b579b9ffe925947889ffedb6dab889ffe924903889ffe924903889b6c924000889fc80009008896da900903
  | 4, 9 => 0x9996dbd01d07999659c01c06999249001004e8fffebaeb9b8efffe97e97b8abffe93697bdddfffb6c9079d9fff964907
  | 4, 10 => 0x8c9fff9649039b9fffd35d679b9fff9259478a9ffed35d638a9ffe925943889ffed34d23999fffd25d07999fff925907
  | 4, 11 => 0x9f9fc9451d649f9efbd71d679f96dbd41d479f9e79c71c669f92490410449d9fffd75d279d9fff9659078c9fffd74d23
  | 4, 12 => 0x9f9fffd75d679f9fffd75d679f9fffd75d679f9fffd65d479f9fff9659479f9f7dd75c669f9b6dd754649f9ff9c71d66
  | 4, 13 => 0xc89fffb24903b99fffda5f87b99fff925b07a89ffeda5f83a89ffe925b03889ffeda4d839fffffd7fd7f9f9fffdf7def
  | 4, 14 => 0xf99ffffa5f87f99fffb25b07f99ffffa5f87f996dbf81f87f99249201204d99ffffa5d87d99fffb25907c89ffffa4d83
  | 4, 15 => 0xaabff8cb3ffaaabfc8493ff8aab248001250889ffedb6dab889ffe924903ff9fffff5fe7df9fffff5de7bf9fffdf5fe7
  | 5, 0 => 0xbbbfff925b57bbbfc9493ffcaabffedb7ffbaabffedb7ffbaabffe925b53aabfecdb7ff8aabb6cdb76f8aabfdad93ffb
  | 5, 1 => 0xbfbfff965b57bfbff9cf3ffebfbfc94d3ffcbfbe79c71e76bfb2490412549f9fffdf7defbbbfffdb7fffbbbfffdb7fff
  | 5, 2 => 0xccdb6dffe4a8ccd249248000fbbffffb7ffffbb6dbf81fd7bfbfffdf7fffbfbfffdf7fffbfbfffdf7fffbfbfffd75f77
  | 5, 3 => 0xdfd249249044dddffffffdafdddfffb6d907dddb6dfff4acccdfffffedabccdfffffedabccdfffb6c903ccdfffffedab
  | 5, 4 => 0xfdd6dbfc9f87dfdffffffdefdfdffffffdefdfdffff7dd67dfdfffb6d947dfdf7dfffceedfdb6dfff4ecdfde79e79c66
  | 5, 5 => 0xeefffffffffbeefffffffffbeefffffffffbeeffffb6db53eefb6dfff6f8eeffc96dbff8fddfffffffaffddfffffffaf
  | 5, 6 => 0xfff3cf3cf3ddfffb6d27f27cfff27fb6d257fff6db249b57fff2496db6fcfff249249254fffffffffffffff249249254
  | 5, 7 => 0xfffe79e79e76fffe79a69a56fffa69e79674fffa69a69254fffe49659e74fffa49659674fff659e49e56fff659a49a56
  | 5, 8 => 0xfff6dbfc9fd7fff6dbf49f57fff6dbb49b57fff249fc96d4fff249b49254fff6c96c9fd4fff6c9249b54fff2496c96d4
  | 5, 9 => 0xfffb6db6d254ffffdbfdbffffffff9efbffeffffc96dbffcffffc9249b54fffb496db6fcfffb49249254fffefbff9ff7
  | 5, 10 => 0xfffffff7df77ffffffb6db57ffffedfffffcffffffffffffffffffb6db57ffff7dfffefefffb6dfff6fcfffb6dfff6fc
  | 5, 11 => 0xfffffffffffffffffffffffffffffffedfd7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 731 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 731 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 731 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 731 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 11 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 11 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 11 → Z 2 i = true := z2_b0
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
private theorem z3_c3 : span (Z 3) 19 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 115 → Z 3 i = true := span_ok z3_c3
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 115 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 115 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3 : ∀ i, 0 ≤ i → i < 115 → Z 3 i = true := z3_m1_0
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
private theorem z4_c16 : span (Z 4) 15 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 527 → Z 4 i = true := span_ok z4_c16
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
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 527 → Z 4 i = true := range_split z4_m3_0 z4_b16
private theorem z4 : ∀ i, 0 ≤ i → i < 527 → Z 4 i = true := z4_m4_0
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
private theorem z5_c42 : span (Z 5) 22 1344 = true := by decide +kernel
private theorem z5_b42 : ∀ i, 1344 ≤ i → i < 1366 → Z 5 i = true := span_ok z5_c42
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
private theorem z5_m1_10 : ∀ i, 1280 ≤ i → i < 1366 → Z 5 i = true := range_split z5_m0_20 z5_b42
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1366 → Z 5 i = true := range_split z5_m2_4 z5_m1_10
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1366 → Z 5 i = true := range_split z5_m4_0 z5_m3_2
private theorem z5 : ∀ i, 0 ≤ i → i < 1366 → Z 5 i = true := z5_m5_0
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
private theorem z6_c26 : span (Z 6) 26 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 858 → Z 6 i = true := span_ok z6_c26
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
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 858 → Z 6 i = true := range_split z6_m0_12 z6_b26
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 858 → Z 6 i = true := range_split z6_m2_2 z6_m1_6
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 858 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 858 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744043641434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043641434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744043641434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108436__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744043641434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744043641434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108436__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108436__k10

theorem PEqualNP.Outside.V_meta_108436__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595088860172274727124992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108436__k10.Seven.upper, PEqualNP.Outside.V_meta_108436__k10.Seven.lower⟩
