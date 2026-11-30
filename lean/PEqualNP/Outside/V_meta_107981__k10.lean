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

namespace PEqualNP.Outside.V_meta_107981__k10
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
def goal_63 : Nat := 0xfffffefefefafc00fffffefefefafc00fffffefefefafc00fffffefefefafc00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 10), (2, 34), (3, 11), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 10), (8, 12), (9, 11), (9, 13), (9, 25), (9, 41), (16, 17), (16, 20), (16, 48), (18, 19), (18, 22), (18, 26), (18, 50), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 34), (32, 36), (32, 48), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 16, 16, 16, 18, 18, 18, 18, 24, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 40]
def r2sG : List Nat := [17, 33, 10, 34, 11, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 10, 12, 11, 13, 25, 41, 17, 20, 48, 19, 22, 26, 50, 25, 26, 28, 56, 33, 34, 36, 48, 41, 42, 44, 56]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 10
  | 3 => 70
  | 4 => 411
  | 5 => 935
  | 6 => 639
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfcf1dd25ee87db12e8d5f916d978dfca64b22e67620925e22606fff32422b19c16f59ae1072bfc92
  | 3, 0 => 0xe2c4375ddd125561daf41a95d7947785d642d664ca15895ac7193d69c256d4c8c1bb2cf0bfd0b878bb5ba3f2b88b2a39b4f3cf64ac4b3327ac12c039ab0f8b16aa1ea3f4a23484379e1f886798fae603975190c4949a368893a4bccb88402bb284657df483ce9289827590f781ef90a781ea44327f9ef56d7cd14e167bdaa0af795ca9e378768d636c41c90c681822a661692c4d58ee8ab2539b52b04ac3709b49f8299f4994fd3e469d8bac3f02e53139be692c36a8ea6e2d31cf5a2c43a8e72685f9ba24e19ba924d35045246c81902445f3d121dab7131feaca161f2981301ca52cb219b0ae5a185f0de715c6d7ff15b4d9a80f2580ce0778c5bb0630735f
  | 3, 1 => 0xfb650e0df8949454f236a82ff13f3b4ee823831fe3ef0983
  | 4, 0 => 0x24cdbaf2242f61cd2370322b23244b4621404ed221353584201e675e1f82bf861ee1048f1dc2e3c01d25d8a61cf129281c22919f1b27e1791b1d1efc1adb0af219c79525199dd7ca18e16d9018a8dddb1711577c16df258c166f3d0d1652bccf16456522160093a81486c70813e7915b1365dd7b12bb61fa12b6d5f2122ea075110c81bc10a9052910a2d7e6101983c80fb601e80f9a9b160ded0aa50d1b3ecf0cc850160c0502460bbcbba10b5736b60b3a715f0a5411670a12c5bd09f135f309b8b9b608d71dac0847e0b407d65d6606bc62880653204a062e8bfb062591a405487f55039f32be0361dd190336cd9b031a4d5d019ab43801123a0700cdcfbe
  | 4, 1 => 0x501234ce4ffe3ac54ffd10174fe9295e4fa380e84f8bcdde4f4763954f06cde44cfc50064bdca4124bc625bc4bb6d0324ac018ca494dbe224770f2ed4747313644ed509544707c154323b7784226dcdc419fd8d040e5ff93408974f53fa0d7f33e3485ea3b0e94bf3b0594c43ad9e7f739be692c394f41c938bead0938ba38d0389811ca3792982f36c961f036a4583a359bf7e934e1035c33858d893365aa76333f417c330ad20b330478fb325fad1431f33ef931bcd86231798b3630e7229a301c8a5b2fb9d0d22f196c1e2b718e242b491e922ac51b3d29dae9c82980696b297dd494295e078a27f19c1b27dd1bf027a5899a275036c126bb76dd259c2a8e
  | 4, 2 => 0x75c9ca9875287c70751c34cc750ec97074bee03b7381e2d472d67f4972a8f5a4729ddbaf72784c56726a278872558f157033085770272bea70101ca8700d18096fac6ae66e7ca8416dbe879e6db2ff7f6d5a98666b5288ad69873eaf68bdafd1677d1740664be88165bb1f2c658cbc306558b96364cc61a064220e7c63f805f5636c006762dc74a36215642461ef5f476132a06c6081fb15607e2557606965765f9b340c5f9a9c515e041fe55dcc796c5d810bf85d2fafde5cfa93435bd4a5a75b79d64a5aae671f5a6a6e375a490dc4599af03358d31b29565c26ea55fd3b7955488c675517a5d95455d33f52ec5fb5522436e451375092512e625350a9d2b6
  | 4, 3 => 0x9eb739ec9e044fdb9cca77c79cb45b869c849da39c02e7819b9240189aa4accb9a5637e999fcf001989dfb519693872195d02e2095847ceb95210ff494844710933a69fc930b359693096fd492ea0fec92e2b18092b94ea091f225b19140baad911982d7905cb8508fe9e4878f50cdb08de25d3f8d3a73448c54094c8af961f08a9ca6af899d165b898828968957283d8905837287e2929e86bd27ef85b0bbc8855a0dac844d8c5083f0fbae825b45ab823414268026b7f67ffcf2bb7fa249a97e0612dc7db25cac7ccbb4757bdb79f07bdaa0af7b2cee8d7a9a3ab878a1da3f789a4451782b293f77d79b61777840f076fa51f07652dfce762becf27626a07d
  | 4, 4 => 0xc83e7699c669c3d3c60d3331c4777d2ec45106bcc395c8a3c184892ec13c6e11c011f5a8bff60beebfb2c0a0bf7a3732be99a0debe72e73fbd9ff338bd4327cabcdda2dfbcd7f71bbc381b75b88b2a39b7e1057cb7dd0312b7d063b9b67c2e32b4c57c58b4a45cfdb3212061b206a5c8b06babbdaf98003daf4c4f97aefb8eecae725cceae4c19bcae143028acc78684ac4e3bf2ab6221a3aa8d2c56a94ac580a91faaa0a8bcec5da8215a48a7f37b3fa7bfbc35a7bcb682a75c8fd4a6ff3ec9a62e3942a47dd057a4703be0a439890aa4319ba7a3a48570a3756a82a350f4aaa339da70a29e3298a21a05c8a1998c69a0878f729fe8b0ef9f50d3879f4be761
  | 4, 5 => 0xf1377f62f117c66ff0132040efa16a58ee842306ee74c28cee6244c6eda36ba8ecd0f09fec3a4f16eaa73ab4eaa69d77e9c461c9e976ff50e93ddfd0e92c4260e8edf69be8126dfbe782fc76e74ffafae7398914e6d80c04e6b87bebe57b9799e579d39ee533ff3ee48ae524e2df7d25e1e1a86ee14a2c40e0decc6fe0a89bfbdec61852dc5fdf6adc4d3967dc192784db3cddbddb0440bdda065a1cd9a23345d99bf005d92ca6d4d8a7656cd7996a11d724f26ad5e5f376d5bf1e8dd51a18d7d312d9efd278efd3d26a8f85d1fb8fcccfcf1620ce9f28e7ce779551cdbd5ad8ccf0a93fcc0c16e3cb7c80d1cb4bdb2acaf38a42caf3285eca095ba2c8c74b52
  | 4, 6 => 0xffffc279ffbc2abbff83a14dfe1d06f9fd68f87efd0c105efce16136fca74fd1fc7d9276fc58176ffb41b28bfafc2aa9fac7cfc9faa65650fa6ccfaaf8f25d3cf8949454f8844c2ff7993e77f69aee1ff617ec97f5e8c5ccf519235af4c8b208f36f67e8f261c91ef1b36e47
  | 5, 0 => 0x1238fa5010e9b9e910d8d95310b44504103ea61810398f910fce385e0fc3843d0fb601e80f3e842d0f0ea32e0ee4c90c0ebc62820e62efad0dbc86a40d1c1bd70ce0e7820cc80a0a0cc0f8d90bbcbba10b3bc1bf0b38ebe60b15acf40af843b20aec43060a8f191a0a857b820a1f1047098ce866094735c2088fc13e087e210f0864c5f20854beec07034b7f06fc084b06c73e9906ac1f1606aa428206a973f70694026b065d3d5906563d05055c00da04acf9740496347f045dd3cc0413870c03f7a40b030645f90276de4e025e508401f92e3d01f69675019ab4380118874001050fb401016d0600d31b47009da5a0006e7ed500668cc10065c52e003333de
  | 5, 1 => 0x2164de9520f75b5a20f4f61620ee334f20aaa0c62087576820864cb120548b492012dee1200ac8892001fb171fee675a1fea49071f6c2d821f01a0ae1ea91a451e647e261e42873d1e2da6641de9dcf51dbe9c651d7a53361cf129281cab25791c76a24a1c6c83e91c616cc91c6133741c37c9811bdcedd71b2ebe321a59f0a91a3bbaf11a30478719ffae0b19d30e4c19a1ae541980755218ff53d0183b6e9417febdff177c844016dd984f16c82cb9168abb4f1652bccf15dd518d15caaa6215c7d8c515a495a8158a01791504032d14d9ca70147ca217144353ac141e394513ba07fc13a0d241139bfebd135fa73613416f1512e45208125c166f12572066
  | 5, 2 => 0x3384791433292e07331d4d4f31e189b731d5efca3144511730eec06030cf848730cbe07c30a56afb30843acc3058c065304082692fc322622f927d0e2f085c782e672da42e488faa2df5eb342d9c78c92d9753702ca2a8022bc607db2b51c90e2abb43152a9e4c0a2a2216da29b13d06297dd49429136dc028ea49a228bcc3b128b2c6c828787444286fe8c12841f54c2806c1a4279cba0a27855f70276be6b8275036c1271c0af92606092f25bcaa49259485e12560c3fb254a09ad24f23b8224775dce242390d32418bf8f241148c523d4c5c723ad9a93239a67e322b8718f22a98a43227d76022253b8b0224712a0223f0fc422094a8b21ad412121971085
  | 5, 3 => 0x4573acdd45728613455665ca454a8f0c45178d90450e5f3c449f9e9a4461a85d4400deb9438696ef437d7be643432a2f4337495742f869cc41e9a8c4417e354b4158260c40a70fbb3fc54dcb3f847cf53f6d5bb43f658c073f349da03edf0a0e3e8a38803e5889e93dcae61a3d192f863cf125383cd2fbdf3ca6a8643c42916b3b9222443b810c3b3b6cdba33b1828e53b0ce97b3ae911df3ae7d0a73ad5297c3aa243643a14cbfd3a0d2d5f39e0ba1a39c3d618396315143899336d3882791f38518c2f37d9a93537866f113763829b376013c3372dd58e36f4396a36a75b37367ff6ad366ef8023649c63935f0aea2350a92f03460a2d1339ae0f83386b123
  | 5, 4 => 0x5908bdeb58c3bd3f58b05040583462405810537057e6e1e557a85cb25782090f56bf066156b5eb58566ef9fc565c26ea5656736c564bdec555b13bb65545d1d3546fa0ed52d83cd95290449e52407c30523b7da551fe055951e7ed3f51d53b5d51aa1af1518c98525166948f50f19bae50d24404504810334fb632954f7b00dd4f73099e4f4763954f17c0474ef6351e4edf59054ed554144ecae1ba4ea54b154e11a42f4d9404604d6d785c4d0f77744c29d75c4bcd46ba4b6a24814b4823bb4ab798c44a988335491d449549109226484f08b648092e6f47f2a32a47e41fba476695b3473e91e64705726646b58931466710ac4656d159462eaf2545e570f1
  | 5, 5 => 0x69fd30a1692d3cc6690203f568fcfad568d60ea468d384806806c50167f910bb67804c4c677550d3672575146718f1a3660f734a660f2b5f65bbb8a065a6801c6558b96365342028652973c36514c2c464e0059964a54ffb641ab2e064039550639bd41962d0424562ab791062900cb262697a546216db6261ed1e0761d93b0d61ca3121619b7ecf601c48fc5fbd69ea5fa652865f634dc05f5e014b5edb8c485e9562545e1ea9b05df0df425de3ef3e5dc0b3195d83bd515d454e925d26f1e35bb0053b5b8cab0a5b419de15b2f8bbf5b2f67305a82c9205a7fbe6f5a6ee2675a6d8e545a45250c599f16e6598f40cb5983aba25948ee2a591381dd59094521
  | 5, 6 => 0x79ea24357995a45378ef740f78e44bd178a29d887875334a7838b88877d79b61771adf507713dfa7770b906e76707071766b6d2c75dda1ad75c9ca9875c9bd8f7573f641756cde63750ac3d8750a9f48748df5c5740cf7b873a18254737be1037362fa85734368da724e599e7213fbba71eaf3d271df59e571aeb49171acee28718a554a71642a397157192270d54a9770be493a7094df4c707dbe0470778bd670622a80704b95256ffbabf06ff6330b6ff488bd6fde726c6f9c06236ea7c7856e769ed16e7097bf6e67fb316de5c1596dd160f76da0bd8b6d622dac6d5a98666d36c1c66cbc1b146bb49d3b6af087916aef1e7f6ae2d1656a2cb8696a068ca2
  | 5, 7 => 0x8b4211188a3578b789e2b31789bfa00589867d5288a54dd58897308287bb5834878ebd9687613c028759805b87516d7e8747fc018745cc1f87409c6186f4177c86e1e76186a9da7986707ac785b2a79685a6dfa285972e5d8587a68e857d16f885266f5f8517c9578514a14f84d4a58184878b188474fd3c845e68fa83b2c971833f4fdc831ffd5a82b1dc9882954d8881f8d22381e036f7818f83b58189933781831c85814ce78480c29688804f83a1803226f5801a3dd87f0bc3167eff31c87e278df17de025977d92c6597d2293997caf34107ca897257c7ba70d7c7545c07c1ffd6f7bb4f0b37b8a76567b34dd437af13ac27ae098ff7a3223ef7a16977a
  | 5, 8 => 0x9b0878569af3f66e9a74c4299a6f9d9099d686b9996f2f4d9941429c9919bc18991901ba98d6275598cd275a98681648982a4e1d97b1c6cd9796d86c973574c89716d45f96cdb80d969ade589629fe6695eac19095b72b5d952d84f895284da59526b55494a0a44b949861fc945f04c89388040d9387f3139306338592f8097f92ea0fec91f225b191d02bb99193c3f39187ca979171fda39106d41290d264a1908582799054a3699000bee28fb924738f846af88f48c3a58f1b5b5b8ef934e88ee7445a8ec412f08eaeb5308e5fd7478e24b6c48e13a5858e03bf888defd2ca8d9c7ce88d827fa68cf9fc748ce0feb48cbfc2528bcca44d8b7b6bd98b7127fa
  | 5, 9 => 0xaebf4213ae71654cae5dec16ad6b137ead0ef62baccb79afacc78684acc5852facaad9c6aba6a522aba085baab68eedfab40d826ab3a9b2aa9c271cda9728335a8dcee9ba88a08e4a8860ce2a8713b78a7af5e17a7402b2ea73a148fa719dc19a71550b8a70e1893a6d91a4fa6cf8c91a688a08aa68794fea6251607a500f4f5a45c7655a2f7c798a2b4e32ba1f45cc2a17bc44da14033bda128423ca0c89a53a055e729a00a35f49fc4c4d59f6cb7db9f676b669f5d440c9f4a8e769f0a00199e835cd69e7a808a9e1faa109dc023059d8c520f9d7d37fe9d6fc8f59d686a899d4475919d0188169cc6615d9c9444759c64f7779bfc18809b9f18e89b257ca4
  | 5, 10 => 0xc05ef8b4c059da27c058edbcc003e921bffc5d1abfd040cabfcef5f8bf2582a5bf17dff2befa3302be4b8b82be45b7edbe30f80cbd62c6a2bcff705abcbad3a3bc51f8d3bc4af4cebc381b75bc03baedbaf6df54bae1668cb8d98466b8ad7f39b8749894b81a6e94b810a05ab80183a2b7e9bb8ab755253db6e20e49b6d032a5b69aadbfb678cda6b61ca0a8b60b84e9b60a8fb4b5ad79c7b55163dcb51444fbb5058be7b4c57c58b429f758b38e569bb342a566b3212061b2d771ebb2ac420db2426f8bb2295eb9b21d65d5b1dc4f83b184f7d2b1145366b0ea5dc2b0b3f24bb043c4f8b00776ebb0073a8eafe7dc87afa76aa1af8f5173aefee328aef5f4e9
  | 5, 11 => 0xd2310cefd230378dd0fec72ed031ba1ed01d21abcfb5886bcf7e45bacf3c2a5fcf257720cefd3637cefc70a2cec92872ce9abd74cd991f3bccc8eefccc9b7c2ecc3660bccbf93cb1cbccd717cbc2271acb861a34cb7a9215cb3a35afcb28c7e7cb222afccaeed997cabd5f0acaaf2155ca1a7dbbc9ed3531c9b844c8c90bced1c8d6c0e0c8ce6585c8a4b566c88cb24ac857506ec83637e1c800e6b7c7af3e81c7838ac0c74f363ac71c2625c709aed7c6f8458ac65fd4c7c5974038c5938cacc5769d1cc54c2219c53a2607c51487c6c4f8b4ddc4bf4ebec4bce472c4573584c3dd8c8fc395c8a3c3870074c290f99bc288d0d5c1e9a112c1c51241c183ea12
  | 5, 12 => 0xe66051dee65a30e0e5c296c6e58a3785e533ff3ee5212c0be50916fee475dcafe3b25fdde3918820e367f5e0e25fbd7fe2524ca5e235a5a9e20aa6f5e20197e4e1f565bfe1df2c8ee1c8b963e11ef245e0580566e03dd0ede0015e6edfb2d70adf4d1212df31e557df1dbf99de83eaa5de0dba0fddee4a8cddecfb32dd793310dce13289dc8148d5db395629da35f109d9fc28ebd9e1c5ecd9a23345d960ce75d8e4a7ffd8af0c8ed8a27722d8997d34d884918bd86e62a1d7766248d62dfe99d608516dd5f2bbd5d5c70b38d597b4eed5620d4dd5218509d4686ee3d3cd7ec9d3b30d2cd3988779d3915d2ed38e3526d36b7282d3011eefd28779c3d2534c70
  | 5, 13 => 0xf503743ff50128d5f486daccf4336173f4289207f3fdc3b5f3c398d9f397c0b6f38566fef373afa4f32896c1f32330cff2ef1263f2ecd598f2d60a2cf2cf4580f2a62dacf1b36e47f184b01af15dc50df11dbd81f037184ef0132040efeca372efcc3f19efb9b847ef924ed6ef7caca5ef084d43eef44648ee9607f2ee4f8ce4ee3f258fedd55083ed65362eed186046ece57c22ecd0f09fec993de7ec6e3cd0ec5b95a5ec2b8227ec082a11eba9efd5eb485ef3eb2e5504eae10b50ea58f01aea18acbfea08e548e99f107be8ee5800e8ac5fd4e8643945e7934fefe7929591e77744a5e7771acbe754bd06e74fbb2ce71ebad3e6dc491ce6a3e1f4e6742d63
  | 5, 14 => 0xffef6679ffe1985effd6b05fff63f199ff549f7cfee8feb7fe80ce65fe4f2208fe08e54afdc28486fdb04385fd1379f7fd0636a6fcd77fedfc9d3e49fc545ee9fb7b3aa1fac1ce00fab00132fa9fc5abfa4e3850fa2839c3fa11661ef9ba6bfdf9b38f41f959d2aef948513cf8dc9939f7e8d76ff756a9a8f6eacf4ff6d32e34f69aee1ff6658de7f6561caff61e1f9cf617ec97f55a79e4f52c5680
  | 6, 0 => 0x1ab8ea191a8c5d501a3bbaf119ffae0b19421b8b18b7c2af17a1d4e016d3b44a16be2ba416a993be16142662157dfcbb14ba503713d2224a13b45aae137a88fd1318f672127bddfb12518a1a11f189ee11bc967a11806bee1162bb26112e3d68110e5d16108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0e9c72eb0e7f7e710e239eb20d8bff020cfc97570cb26ec30c6db15d0c1f0e000bbdcae60a8f191a0a4423ee089f33cb07ca88f7073a15cb071e3dd906fc084b06ac1f16068b880006726a3205fd5b9805d7fa5504d5ab2904971f270496347f040f9ee503ce0a4501ffb6250143c50100d2cec200bf5a2e00ab1040009da5a0
  | 6, 1 => 0x2ff722cb2f7ab1342e672da42e5ce8c32e33539c2d9753702d15b2c82c90bb082c7a8afd2b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a70021029c0cf4729a703d029999734293ab3902901c84528f9ea3a28de943428b66c2d2844556e27f476ae2783a867272b7689271c0af9265444e025c8794d24de89592458c7552427675d241d4e53241148c523625cbf233e2fb22286e15422847708224712a0216e0155216351582151742e20c46e7420aaa0c6209774912061d50f2050636b20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891e3fc1051e268b4a1dc4750a1dc3efb01d96888e1cbeb3591babc2941abf489a
  | 6, 2 => 0x467a579346502512455ae285450e5f3c4421c37643839dd5437ad2c44318d0d442d74538425f623e42401eb9423d6f4541b38e97416bc30e40cf7f4240cad1fc3faa0f863f904bf93f3fdaf63f08f0b43e3740d13e1787fc3e0563833ce5522f3c87552c3c7b566a3bca0a203bb48dc83b77dcfe3b4b41b53ae7d0a73ad5297c3aca590b3aa8c51f3a90ed8d38ed93633899336d3882791f3800e7bd37f376e33728610b3726a6e33553c0033542839334ee3c5033cfe40333ab47e9337bd49d32dbd398328c7aad3237c454323001793222731331e189b731d5efca31d4a156317830773155c7bc30cbe07c308d52963058c06530426352302f7f7030062a9b
  | 6, 3 => 0x5fa7d13f5f634dc05f4553865ea5d7675e099f4d5d583a295d1606c25cf912485c9d32895c5e339a5c49674a5c3e91185b419de15acdc93c5ac0007d5a9fccc95a2630c3598f40cb58f343c758c48c9856b6aa0b56a42bcf5597d1b054ebfe0954d31b0053d9c1575358ec9352d4c1bf51faf40951940cc751554ac750ce27db50c8629350b4682e5096d816507949fc506dc0425040efe94f7b00dd4e0334ef4dbd02604cbbd8de4c6f61cd4c2c42b44c06b8254a9883354a3abaf449f6935349f314bd49a63be64964c3174926913c490ff18948f3301948a89de648509f2348476cbe47cd49bb4783ed2a4769b008473ddc23470a126f46e268c9468a39f0
  | 6, 4 => 0x7c70acdb7c4e6ee57c12c6ab7b3afd9f7b301d977ae1cc027a3e34e0793b922178ed8fab78e5caf778b717d97826769478247a4177c869c377bc7acf7733446677161f9976cdc7387652ad3775cfafc575c9ca9875a50a60758f919872b5b2607213fbba720dae277202970771819a927147ddb07094e46870008ce66fde726c6e67fb316d2c97716d15c5bb6cbc1b146c83f5186c72d7106c1b06786bd916aa6b39c3ea6a7a24be6a154a5669312ed56903545568d3848068bfd648672bcafc6645b3a565b5203965440bea648dba396424cfef6403955062ab7910626c9aee61ae99546196a409613ba46160f571d260cdd88f608d6d446059882c6058469f
  | 6, 5 => 0x96a2744c960124e295fd810195a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994bb31c0945f04c893d864889387f3139306df019274261d914c0baa900c538b8ee8e5178e2d73338c2ce74c8c2983ba8c1022408c0f4c408b7127fa8b5ee6068b5e8acf8af4ea418a5dd6a789b7e9ab899b077d89917c1f896d46be88a54dd58865dea0868fea9e8654e0008583242f85644ca0854f24588533794e851cbea08517c9578505f60184b43a9184a986b684941f5883cd53da83843cdf82859975823ef06481e036f78191497781752d298115ff0680e9279b804f83a1804e352d800c08e37ed86a567e278df17e20f2177df19bd27d483bb7
  | 6, 6 => 0xb41f1d39b3f83c3eb38e569bb193d19cb01eb719b01037e0afa94676af2e2725ae5dec16adbee75dad78ba00ad0ef62bac25c72dac107241abd1ce00abadfb45aba085baaad70a0aaaca9169aab824efa9578f43a9399454a611b154a547fd17a50cd2f3a49b422ba3bb02e7a3ad0387a39ebac3a33b3f73a291472fa264a4c8a2421a9da228bd1ea1537116a0fedbeda05598a79fb13b5a9fa82ea49f58456f9f47bbb29e7a808a9e0dbd169dcdfd5f9d6fc8f59d4c0f8b9cd7c86e9cc9eb919ca69ca49b13b0519ab8b7ce9a8677eb9a7eca5399a208f79949cbf999330d2b98c0fff498995e8e98758bd39796d86c978f8c23977fb57d97457b5b96d76d9f
  | 6, 7 => 0xcffc5625cfab6502cf764727cf3c2a5fcf14380cce5e7691ce0cb97dcd974070cc576b08cc35c40ccb685021cb222afccafe545ccaf3b50fcaeed997caae8294ca821623ca317b3bc927175ac9202378c74e1866c730abb0c71353fdc5475b0fc53ce369c4cc410ec4421c25c3d6bdf5c25502c8c216fef1c200fca8c1eac250c167c752c11f18b5c0913df2c09048bdc058edbcc0579f48c003e921bf8b44f0bf1e0518be38daecbdc03678bdb3e450bd27e8bbbd1e4c92bc4af4cebc2d8309bc1b571dbb8024b6bb1d02e4ba259ff4b9cdc7a0b9586fefb8bf053ab8b91c13b7f033fdb7cd23a3b7604e59b74b3e38b74203acb5eea7e8b5ae747bb4368c92
  | 6, 8 => 0xe766eb92e6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e556502ce4bbaa12e4a979f7e4716d0fe36a6108e344a98ee334c597e2fe9ca0e2dc33e5e27d7739e26f020fe235a5a9e20197e4e1933521e17d8ef4e1077c27e0015e6edf5125cddeee27ecde00f521dde2ecacddba8595ddb835e9dd53a166dcb6c5f8dcaa4c93dc657821dc2d1153dbacb6aadb399693db395629dafbf2fedab80af6da3cd856d95670aed94ee17bd8e0665fd8d80e0bd8d3399bd8b486f5d8af0c8ed878299ed6abde67d62ae13dd608516dd5bfeeb8d541c232d5067746d4d32304d4a036c4d3c8b82fd3915d2ed2cbfd42d2869fc0d24ada9dd1fce127d14559c6
  | 6, 9 => 0xff63f199feae405dfe80ce65fd54fe89fd2be6b5fcf7cf8afcd77fedfbdf5e92fb579f69fa9f5b04fa0265aef9ba6bfdf979ff51f91bc0fbf8f01c31f8d00aecf82c9525f7d55f41f78bea83f76d0a1af6eacf4ff6e14eaef6a2d07af62e76c6f5ef3d0af566c459f5013eedf50128d5f48b452bf2f22f37f2efe03bf2bf0bd8f2a2b254f226975ef2184e9af101ad9ef0e60ae7f0cdc61bf03126f1f019a1fbf002dfd9efe7f471efb9b847efa6e514ef9df425ef860791ee4d150fee2bd2d8edf56e48edc85178ed80b709ec993de7ec8750edebdb381beaddbe6feac18f0aea18acbfe942fe6fe909a3aee8f85e2ae8e3d4aae8937318e7934fef
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285450e5f3c437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa
  | 0, 3 => 0xf000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 4 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff0000
  | 0, 5 => 0xf000f000f000f000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa
  | 0, 6 => 0xf0fffff000000000000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000000f000f00ff00ff00
  | 0, 7 => 0x22aa22aa22aa22aa00000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0fffff0f0fffff
  | 0, 8 => 0x33330000ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300ff00ff00000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a
  | 0, 9 => 0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff00000000000000000000000000000000000000000000000033ff33ff0000000000000000000000000000000000000000000000000000000033ff000033ff00000000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000
  | 0, 10 => 0x55005500550055000000000000000000000000000000000000000000000000005050f0f05050f0f000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc0000000000000000000000000000000000000000000000004444444444444444
  | 0, 11 => 0x5555ffff0000000000000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500ff005500ff0000000000000000000000000000000000000000000000000055005500ff00ff00
  | 0, 12 => 0x888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000070707070707070700000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff
  | 0, 13 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888800000000
  | 0, 14 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aa00ff00ff00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 15 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000
  | 1, 0 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a
  | 1, 1 => 0xaafaaafaaafaaafa000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 1, 2 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 1, 3 => 0xcc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc00ff00cc00ff00000000000000000000000000000000000000000000000000cc00cccccc00cccc000000000000000000000000000000000000000000000000cc00cc00ff00ff00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 1, 4 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44
  | 1, 5 => 0xccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 1, 6 => 0xccccffffccccffff000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccfcfcfcfc000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000cccccccccccc0000
  | 1, 7 => 0xe0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceecceecceeccee
  | 1, 8 => 0xecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa
  | 1, 9 => 0xeeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 1, 10 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 1, 11 => 0xf000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 1, 12 => 0xf0f03030f0f03030000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f050f050f050f050000000000000000000000000000000000000000000000000f000f000ff00ff00000000000000000000000000000000000000000000000000f000f000f000f000
  | 1, 13 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 1, 14 => 0xf3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000
  | 1, 15 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 2, 0 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 2, 1 => 0xfafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaeaeafafaeaea
  | 2, 2 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf8f8000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0
  | 2, 3 => 0xfcf0fc00fcf0fc00000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfcccfc00fc00000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00
  | 2, 4 => 0xfcfcececfcfcecec000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf8fcf8fcf8fcf8000000000000000000000000000000000000000000000000fcf0fcfcfcf0fcfc000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0
  | 2, 5 => 0xfcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0
  | 2, 6 => 0xfe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcf8fcf8000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcf0fc00000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00
  | 2, 7 => 0xfefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000feaafeaafeaafeaa
  | 2, 8 => 0xff000000ff00ff00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefefefcfc000000000000000000000000000000000000000000000000fefefefefefafefa000000000000000000000000000000000000000000000000fefefefefeaafeaa000000000000000000000000000000000000000000000000fefefefefcfcfcfc
  | 2, 9 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00
  | 2, 10 => 0xff0fff0fff00ff00000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ffffff00ff00000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00
  | 2, 11 => 0xff88ff88ff00ff00000000000000000000000000000000000000000000000000ff88ff00ff88ff00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff55ff55ff00ff00000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff33ff33ff00ff00000000000000000000000000000000000000000000000000ff33ff00ff33ff00000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 2, 12 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 2, 13 => 0xffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | 2, 14 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0
  | 2, 15 => 0xfff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 3, 0 => 0xfffafffaff00ff00000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 3, 1 => 0xffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffafffafffafffa
  | 3, 2 => 0xffff8800ffff8800000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000ff000000
  | 3, 3 => 0xffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000
  | 3, 4 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaa0000
  | 3, 5 => 0xffffccccffffcc00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccfcfccccc000000000000000000000000000000000000000000000000ffffcccceeeecccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000
  | 3, 6 => 0xfffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 3, 7 => 0xfffffafafafaf0f0000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0fffff000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fafaf0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 3, 8 => 0xfffffcfcffff0000000000000000000000000000000000000000000000000000fffffcfcfcfcfcfc000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffc00fffffc00000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffffafafafafafa
  | 3, 9 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000ffffff00ffaaff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcfffffc00
  | 3, 10 => 0xffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaff00ff00
  | 3, 11 => 0xffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff
  | 3, 12 => 0xffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000
  | 3, 13 => 0xfffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 3, 14 => 0xfffffffffcf0fcf0000000000000000000000000000000000000000000000000fffffffffcf0fc00000000000000000000000000000000000000000000000000fffffffffc00fc00000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffffafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000fffffffff0f00000
  | 3, 15 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff0ff00000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffffaaff00000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc
  | 4, 0 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x759c3508df56453f37d5ae45cdf27214137d591508df56bd1737d5c845cdf571d173759c8508df7720883
  | 3, 0, 0 => 0x7c9914c1174759b64cc8847c1914c88847d59145ca94759bb4cc8847d59145cad47bd9145cad47d5914f0f14759c34cc8847d59145cdd4759c74611747c1914c08847d5914d90747d5914b88847c9c84c08847d5b0645174
  | 3, 0, 1 => 0x759c8504f147dd914c08847d5c345cb247cdc2549364801bf548b2475991509184759c34e4b247c9915053047d5c9645174759c84c11747d5ae3c48847d5914711747c9914c0884759c84cc8847e1914c11747cda4549364
  | 3, 0, 2 => 0x7d1c15493647d9914d8884759914c8884759914c10747d5914c11747a991471174759c34e5364759915093047d5914cc8847d5c83c48847bd914cc8847d5913c4d747d5c73c48847c9bb2b48847e9f7645424759914c1174
  | 3, 0, 3 => 0x759914fd184759ae461174801c0549364801c67015247c9c74608847a9b645cb247d591504f14759b645cad4759bb45cad47d5af3c48847d5914e4b247d59145cb247b1914c11747d5c34d91747d5913c4db47d5914ad174
  | 3, 0, 4 => 0x7d5914e53647d5914d91747599146d1747d5915111747d5914d8c34801a2549364
  | 4, 0, 0 => 0x801b8549172c95f56452b3c48857d5914d91845d5d6705524d9175759914ccee2215d66b9524d917575991549363055e56cd523c4b25759b6615362215e568d524d8f15759914b9182215d663d524d91757d59145cf12c95d6645524cc8857e9d6645342215fa7bd9145cb25
  | 4, 0, 1 => 0x795915ad102c95d672d914d9175801bd548f12c95d668d52454b257c191549362215ef6458545cb2575991461173755d6645524751757e9b2644f12215d6645524fd3657c9ba548b22215d66bd524cc8857bdb6549172c95d6645524d90157d5c34d8f12215d664536461075
  | 4, 0, 2 => 0x759bc601072c95f0645524d9075759cf645332215d66451845ca95759c2549364155fa759914d8c357598f549362215f5644f12c88857c1bc549172c95fe759914d8885759915493045d5fa7b1913c4db5759914f1183c55ec645303c4885801cb684f12c95d6645524b5175
  | 4, 0, 3 => 0x759914711726d5fa7a9914cc88579d91549362215d664578484885759915b9362215d664552444dd5759b63c4ad2215d66ecf12b48857e9d66451731d5d6645564d9175759915b0f13716006e1522c8885759914d93045d5d66455245cb657e9e5644f13615d66453645c085
  | 4, 0, 4 => 0x75991549364555d673db03c4cb57c99160d172c95d66d985400b25759c3484b22216006e5522c8885759915493633d5d670d524d91757c1bc548b22216007e9a13c4b257e9de644f13755ea6d8f12c88857e9ec6bcf12215fa759914d9175759914c1172216006f9522c8885
  | 4, 0, 5 => 0x7b1915e12e2215f26455244cb257cda4548f12c95e4691524d8f15795c1548f12c95ea6b9523c4885759b6484b22215f06f15241cb25759914711845d5d6645524ed175759af548f136d604759914cc885801c06e1522c95d66d9524d917575991549233755d6645374d9175
  | 4, 0, 6 => 0x759915ad3645d5fa759914d90757d5914d9173c55fa7c991448b25759c75493645d5f2759914c0885759ae549212215d673d7e45cb25759c96451845d5fa759914c5175759915413645d5d66b9183c4885001f2645302211d6645794611757e9f26450e2c95e56456b3c4d85
  | 4, 0, 7 => 0x75991549222215d66451b3c4885759915493623d5d66f1804d8885759916291845d5d6645524d08857bd91549172c95f5645443c4885759cd645362215fa7a9913c4db57c9ba549362215d66d98547088575991549364215d66454b45cb257c9ba5492c2215e4645523c4dc5
  | 4, 0, 8 => 0x7d5914d897221600639524d88857c9ba60cb22215d66d9172c89b5801c66e1522215f56453645cb257d5914d8f12215ec6b9524b88857c99161d172c95d670d383c4b25791915493645d5f16455245cb2575991549434555f56455245cb257e991609172c960062d524d9175
  | 4, 0, 9 => 0x7d59145cb22215ef645854d88857c9913b8ad2215e568d52440b25759915492a45d5fa7c9bb2c8885759c3461172c95fa7b1914d9175759cf529172c95fa7a9af3c48857d5914d8e62215fa7c9914cc88575991549364315f26452b460885801b8549362215ea6a5793c4885
  | 4, 0, 10 => 0x75991549362295d66453647c8857e9d66451c45d5d6645684d9175759915491731d5d670d364848857c1bc549362215d673d7c4d8885759a95e5212215fa759913f0dd5801a0548f12c95e464552440b25759915493630d5f5645854d8885759cf5193645d5f56c1913c4885
  | 4, 0, 11 => 0x759915493645d5ea645794848857e9e568cf12c95fa6454c4cc885759915e1332216006e1522c88457ede4690f12c95ea645524cc8857cdc2548f12c95f27055245cb25759c66455245d5d66455249d1757a991548f135d5d664552454dc57b1ae5e0f12216006e1ab548885
  | 4, 0, 12 => 0x7c99160d2c2215ef644f12b48857c191601362215d664552484d75001d66453045d1f4645524d90d575991549162c95d66453346088575991549394d95d66d952471175801a1548f12c95f5644f13748857e9ec6452e221600715522c888575991460f135d5d671d183c4885
  | 4, 0, 13 => 0x7e9e1645172c95e568d523c4d85759915493145d5d66454b4d91757bd91615002c95d664552428d857c1914d9182215f2705522c8885791a4548f13515f2645303c48857e9f2645302215f2645834d88857d5913c4a92215d66695245cb25759915490b3755f5644f12b4885
  | 4, 0, 14 => 0x75991621363f55fa6f9912c88857d591484b22215d6645524d9075759cf5f9362215e568d6b3c4b257e9f2645172c95f5645524d91757bd91484b22215f2645894d888575991549363655ef645524d9175759ba5493645d5e4645523c4d8575991549443f15f8645303c4885
  | 4, 0, 15 => 0x759a45a0f13515d6701915493657d591470f12215fe7c1914d88857e9f7645332215d6645524d90f57599145ce02b55d6719c06455257a991548f136d5f2645302c88857e9f8645172c95f06f1802c8885759a35493645d5d6645864d9175759c34e1363c55f3645524d9175
  | 4, 1, 0 => 0x7c591549362215d66456c454b257e991609362215d6645524d91457599145cee2b55d6644f02b48857d5914d9172215ea64517380b257e9d66d9172c95fa759bb45cb2575991549172d15fa75991454b25759c34d91845d5fa759914cd1757c9ba5490e2c95d66452b461175
  | 4, 1, 1 => 0x7e9ec6b8f12215f36f15245cb257a9af548f12215d66451845cb257e9d6645424cd5ec645783c4d7575991549173555ef645854708857e9d66453336d5d6645864d88857e9e4690f12c95d6645334c08857d5c9644f12215f3645524d8885759c84c0f12215d668991549365
  | 4, 1, 2 => 0x7e9d66bd332215f5645383c4b25759915491c45d4007d59145cb24801a1549363c55ef645172c89b5801cb6e0b22215fe7c1bc2c888575991548fc3755f4705523c4b257e9d6645332215d66d98545cb25801b1548f12c95d664539460b25759bc619172c95f26ed522c8885
  | 4, 1, 3 => 0x7d591461172c95d66453045cf157e9d66453045d5d6645834d9175801b8685522c95e568d523c4b257cdbc548b22215fa7c1914d8885759a95e4f132d5f16f1522c88857d5d6645172c95f271d522c8885759c95492445d60072dab3c48857d5f2645362215fa7c9ba2c8885
  | 4, 1, 4 => 0x7d5914d9212215d6645894d91757c991549302215fa7c9914d9175791a45490a2c95e464552454b25801fa6e0b22215ea645793c4cb5759915493644d5fa7adb03c48857a9cf6c0f12215d66455245cda5801ab685523c560062d52454b257d5c33c4b22215ec6b9523c4d75
  | 4, 1, 5 => 0x7bdb6614b22215d664536460c35759915494045d5d66453045cb25759a4549364155fa7c1bc2c88857c9914d9302215d6645303c48857e1915492b45d5d66a5524d91757e9f86453645d5d66f180498885759cf6c1212215f264583438b257bd915491c45d6007e9ab3c4885
  | 4, 1, 6 => 0x759915e13645d5d6645854c088577d91549172c95fa6454f45cb25791a3548f12c95ea645524d9175759bc549132c95d664544461175801c0548f12c95fa7c9914d88857e9d66bcf136d5d6645804d9175759a35490a2c95d6645303988857e9f26452c2215fa7a1914d8885
  | 4, 1, 7 => 0x7c1bc549262215d66ed5245cb2575991549152c95d6645394d9185791a45a0f12c9600689523c4b25759915493345d5ff759914c0885759914d91845d5fa7b1914cc88575991505303c55d6645874d91757e9ec644f135d5d670d5245cb257e9915313645d5d669168428b25
  | 4, 1, 8 => 0x75991541172c95d664552509335759915492f3755d66c1914611757e9f2645312214007d5914d91747c9ba549172c95d6645524ccdb5791a4548f12c95d6645804d888575991611362215f5645303c488575991549173115fa79591440b257a991470f12215d66d95245cb25
  | 4, 1, 9 => 0x1d6645804d90757d5d66453645d5f271d524d8885759914cce02215ea645524b8885759c3615362215f5645384d8f15759bc601172c95f0645524d91757ddf5645362215fa7c99145cad5
  | 5, 0, 0 => 0x75991548f12c8926759915493645c7f675991549363a48867c9b7645522c8886759913c4ee2b488677191548f12c8886001d6645524cc8857a9913c4e02c8886759915ad102c88867e9d66d8f12c888679191548f135088675991600f12c888675991610f12c888675991548f135c9b67e9d66ecf12c8886759913c4e12c8886
  | 5, 0, 1 => 0x7599161cf12c888675991548f13548867c191549173c4b267e991530f12c8886759915491c45cf16759915e0f12c8886795915490d3c4b2675991548f12202c6759af548f12b48867599154917390b26759b0548f12a0886759915e52126c8867599161500380b267a991548f12c88867b191548f135ca967b1d66b9523c4886
  | 5, 0, 2 => 0x75991548f1344b267e9d6645263c488675991484e02c8886001f26e9522c8885759915493649117675991548fa2c88867e9d6644f1360886759915493645ce067e99f644f12c888675991460f12c888675991601073c4b26759a3548f12c8846759a45490a2c8796801cb62cf12c8886759915491a3c48867599c6455245cb26
  | 5, 0, 3 => 0x759915b5524d91767e9d6644f135cb26759ae549173c4b2675991548f1304b2675991549212c8886759915493630c886759b6614f12c88867edd6644f12c8886001f0645524d8885759cf640f12c888675991549173c4d46791a4548f12c879675991549444d9176759915f5522c88867598f549173c4b26759915493645c986
  | 5, 0, 4 => 0x801a162d523c4b267bd913c4b226c8867e9d6644f137469675991548fc374b2675991549013c4b2675991548f12c829678191548f12c8886759cf644f12b48867599162d524d9176759915493622007675991548f13708867e9d6645332c88867bd91549003c4b267c9d66e9522c8886759c1549173c4b2675991548f12cc886
  | 5, 0, 5 => 0x7c191548f12c8886759915a0f1350886759915491c3c488675991549363bc886759915f9524d8886759a4548f12c884675991615182c8886759915491731c88675991549362fc8867c9ba548eb2c88867c1d6645524d88867599d548f12c8886759915493f3c4b26001f5644f12c8885801a1645523c4b26801f2645524d8886
  | 5, 0, 6 => 0x75991578f12c88867e9d66450a2c888675997548f12c88867599160d2c3c488675991639524d88867d5d6644f12c8886002006e1522c8885759c66e191548886759915491c45cb267e9eb644f12c88867e9d8644f12c8886759c9549243c4886759d4644f12c88867a9cf644f12c8886759cb645173c4b267e9d6644f132cb26
  | 5, 0, 7 => 0x7e9d6644f130cb26759a3548f12c87967598f548f12c888675991548f1330886759915493645c886759913c4b22203067f9d6644f12c88867599154936260886759915b4f12c8736759b8645524d88867599b548f12c8886801fa62cf12c888675991549363dc8867e9ea644f12b4886759a6548f12c88867599154917440b26
  | 5, 0, 8 => 0x1d66455245c2557c191549073c4b26801d66e1522c8886759ae548f12c88867e9d6645303c4886759b0645524d91767e9e4644f12c8886801a1548f12c888675991548e22c888675991549032c888675991548f12e488675991548f13508867599160d363c4886759915b4fd3c4b267add66c1523c4886759c2549053c4b26
  | 5, 0, 9 => 0x759915acf136088675991548b22205667599161552470886759a45a0f12c8796759915c1524d88867c9d6645524d9176759cf645212c8886759c96455245cb26001fa759914d9175759915490e3c4b267d591460f12c8886759cf645524d9176759c1548f12c88867599145cf12c80867b191549173c4a96759916151c380886
  | 5, 0, 10 => 0x759cb644f12c88867e1d6645524d917679d91548f12c8886811d6644f12b4886759bc6455245cb2675991549364b8886759915b8f12c8886759915493645cfc6801d66ad523c48867e9f26455245cb2675991549363c484675991548f12c87b6001f06f1522c888575991548f1368886759cf590f12c8886811d6640f12c8886
  | 5, 0, 11 => 0x7599145ce02c89b675991588f12c8886759b86ad9154888675991549102c88867e9d6645173c4b2675991549362b08867e9913c4b222048675991549022c888679591548f12c87f67c1d66f1522c888675991549123c4b26759a4548f12c879675991625363c48867e9f2645363c4886801f26f1522c88867e991604f12c8886
  | 5, 0, 12 => 0x7599154936220546795d6645524d9176759bc639522c88867e1915492b3c4886759914d91845cf16759915493645cdd6759a9549363c488675991548f134c8867c9d6645524b08867e9f8645363c48867a1d6645524d88867b191548f12b4886759bc5493639888675991548f133cb26759bc548ef2c88867bd915491c3c4886
  | 5, 0, 13 => 0x75991549443c469675991558f12c8886759914dd173c4b267c9915492c3ac8867e9d6644f136cb2675991595523c4b26759a1645523c4b267c9d6645524d888675991549153c4b2675991549403c488675991549383c4b26759914c0f12c88867599154936400f16759c5645522c8886759913c4b22200867b191548f12a4886
  | 5, 0, 14 => 0x7599157cf12c888675991601363c48867b1915e0f12c8886759cf6f15245cb267c991549363ac8867b1d6645523c4d76759ba5490e3c4b26759915494c4d917675991549363f088675991548f12202d6759915493641c886759913c4b2220456759915494f45cb267e9f2645172c8886759915493c4d8f16759b6549173c4b26
  | 5, 0, 15 => 0x759915491845cb267e9f2645362c888675991548f133488677d91548f12c88867e99153cf12c88867e9d6644f12c88867a991549363c4886759915492f2c88867e991538f12c88867c99154917434b26759915493645d05675991511183c4886759a4645524d91767e9f2644ee2c8886759915493645ca96759523c4b2220336
  | 5, 1, 0 => 0x759bc6455241cb26759914d9183c48867e9d6644f12202b6795d664552440b267599160136398886759915492645cf16759915b0f12c88867599155cf12c8886759ad645523c4886759c3548f12c88867e991531363c4886759915e1363c48867c9915492b2c888675991549173c4d8675991549363a08867e9d6645172c86f6
  | 5, 1, 1 => 0x759915ad173c4b26001ef6455245cb25759915490a2c87f67e9d6645073c4b26759bb548f12c888675991549353c48867e9d66bcf12c8886759914dcf12c88867c99160ceb2c888675991548f12c82a6759915b4f12c8836759914d91845cb2675991549333c48867e9d6645524cc886759523c4b2220476791915490a2c8886
  | 5, 1, 2 => 0x79191548f12c87f67b991548f12c888675991548f1310886759914d9183988867a9b0645523c48867599151cf12c8886759a3549102c8886759523c4b22203968018c548f12c888675991548f12c8406759915491c45ce06759915e4f12b4886795a3548f12c87f67599154936484886759914d91825c886759b6548f12c8886
  | 5, 1, 3 => 0x759916153646088675991540f12c88867a9915e4f12c8886759b0645183c4886759a9548f1374886801d6645524d917675991461172c8886759cd644f12c88867c9915490d2c888675991549364148867bdd66455245cb26001f5645363c488575991601362c88867c9ba548f12c8886759cc644f12c888675991549083c4b26
  | 5, 1, 4 => 0x759cf6c0f126c88675991548f1374ab675991549263c48868018b549173c4b26759915493645c26675991548f12c88f675991614ea2c8886759bc600f12c8886759b6614e02c88867c191549363c4886759915493639088675991548f13608867599154917428b2678991548f12c88867a591548f12c88867e9f2644f12b4886
  | 5, 1, 5 => 0x7e9d6644f12bc886795a3645523c4b26759915b5363c4736759915e12e2c888675991548fc37488675991548f135cb26759c7548f12c888679191549173c4b267e9ef644f12c8886759915493a45cf16759915e4f132c9b6759b06455248488675991548fe3c4b267d5d6645363c4886759bc54917414b267e9d66e8f12c8886
  | 5, 1, 6 => 0x1d6645524d8c358018e548f12c8886759915492641cf167e9d668cf12c88867f1d6644f12c8836759915a10a2c8886759ae549363c488675991548f1374696645523c4b22205f6759915492c438f16759915acf12c8886759915e5524d9176759b2645523c4886759bc600e62c88867c1915493639888675991549332c8886
  | 5, 1, 7 => 0x791915a0f12c888675991548f12e88867bdb6548f12c8886645523c4b22204d67599159cf12c888675991548f132cb26759915490c3c4b267a9a9548f12c8886801b8548f12c8886759c9645524d91767599154936438f16759915491c45c8867d5914d9183c4886001915493645c0a57a991548f137488679991548f12c8886
  | 5, 1, 8 => 0x795a3548f12c8886759cb645363c48868018b548f12c88867a991548f12b48867e9d6644f12c8276759bc645524d91767bd91614f12c8886001d66455245cc75759915493645c0a6759915490a2c888675991460f137488675991549112c88867e9ec645173c4b26759915491d3c488675991548f1370846759915493b428886
  | 5, 1, 9 => 0x7e9d66c0f12908867599154921374886759915493a3c488679591549363c47f6795d6645523c4d867959f645523c4b26759bc549052c88867a991548f12a4886759a4549363c47967e991530f12b4886759915e0f12b4886759915492d3c48867c191549362c888675991548f130cb26759915493f4b8b26759cf519173c4b26
  | 5, 1, 10 => 0x75991550f12c8886759915e5173c49b6759c4645523c488675998548f12c8886759915b4f12c87e67c1bc548f12c8886759a9549212c8886759b1645523c4b2675991548f13747c6759cf5f0f12c888675991549303c488679191548f12c888675991549364408867e9d66453645cf16801d66f15245cb267e9de644f12c8886
  | 5, 1, 11 => 0x759914d9303c4886759a3548f136088675991548f12d888675991629524d9176759914d8f122008675991548b2220426759915a1173c4b2600200685523c4b2575991548f12c87a6759915493e2c8886759915493645c9b675991460f12a488677591548f12c88867e9d6644f12c8876001d6645524d91757599160d0e3c4b26
  | 5, 1, 12 => 0x7e9ec644f12c88867e9f2645524d8886779d6645523c4dd6759ae5492e2c88867e9d6645332b48867e9d6644f131c88675991548b22206367e9d664517380b2675991549212a48867c1bc548e62c888675991559363c488675991549232c8886759a1645524d8f16759cb6e1912c888675991548f12c88a675991549384d8f16
  | 5, 1, 13 => 0x759915490a374b2675991549393c4b26759a35acf12c888675991470f126c88675991548f1324b26759cf518f12c888675991548f12e0886759915493645ceb6759cb6ad913c48867a991549212c88867e9d66452c3c488675991549173c4b26759915491c400f16759cf644f132cb26759c2645524d9176801d6685523c4b26
  | 5, 1, 14 => 0x759b654917380b26759915492945cb267c991549364ac8867d1915490d3c4b2675991549063c4b2675991548f1328b2675991549253c4886759915493646117675991548f12205267e9d6645363c48867e9d6645173b8b2675991548f12c88c67e9d6644f02c88867c991548ef2c888675991549173c42b675991548f1220536
  | 5, 1, 15 => 0x7599161517380b267e9d66453625c886759915bcf12c8886759cf524f12c888675991548f136cb26759915e4f126c88679191548f1374b2675991548f12c83f67e9d66453645cb26759b868591548b2675991548f12748867c191600f12c8886759c3549363c488675991485182c8886759913c4b222074675991549173a8b26
  | 5, 2, 0 => 0x759b5548f12c888675991601524d8886759914dd363c48867c9d664552438b26759915b4f1320b26759915493645c796759ab68591548f1675991621524d9176759915492e26c886759b0548f1340886759915493645c1867c99160cf12c88867e9d664536398886759b0635523c4886759915493645c226759915a0f12c8886
  | 5, 2, 1 => 0x1d6645524d9075001fa7c99145cb25759913c4b22201667b1915492e2a48867e9d66e1912c88867c991548ee2c888675991471183c4886759915493b3c488675991549173d8b2675991564f12c8886759915493645c696759b66455245cb26759b6549363c4886759a464552428b26645523c4b22203a675991548f1374816
  | 5, 2, 2 => 0x759915e5183c488675991549362888867b1aa645523c4886759d0644f12c88867f5d6644f12b4886759913c4b222059675991548ff3c4b2675991549172c8416645523c4b2220376791a4645523c4b26759915c9523c488675991549172c86f67e9d6645854d888675991548f12c888675991549172c87d67c9915490e3acb26
  | 5, 2, 3 => 0x75991549172c882675991549152c88867e9d6644f12b888675991548f1364b267bd91549173c4b2675991548f1314886759a4631523c4b267e9f27599145cb267fdfa759914d88867e9d6645313c488675991541363c4886759ba549173c4b267e9d66ad913c4886759914d91845c88675991548f12202b6759ae5e0f12c8886
  | 5, 2, 4 => 0x759915b0f12c884675991614e02c88867e9d66452e2c888675991620fd3c4b2675991548b22204368019f548f12c888675991549073c4b26759cf5f8f12c8886759af548f12c88867e9f26f1912c8886759915e552484886759b6549172c888675991548f12c8856759c9645183c48867e9d6644f12c88467e9d6645173c4ad6
  | 5, 2, 5 => 0x7e9d6644f136cad6759915491738cb26759915ad363c4886759915a0f1374b26791a4548f12c8886759915e8f12c888675991621524d888675991548f12c8806759a3549173c4b2675991619173c4b2675991549443c470675991549363c4d76759c7549363c4886759915d0f12c888675991549102c87967cd91549173c4b26
  | 5, 2, 6 => 0x75991549363c4cb6759c0645523c4b267b191548f13588867e9d66a4f12c8886759915e0f126c88675991549282c88867f9f0644f12c888675991614ee2c88867599152cf12c8886759915493645c49675991548f1308b26759916095245cb26759915490f3c4b267e9d66f0e62c8886759d3644f126c88679591548f12c8846
  | 5, 2, 7 => 0x75991549143c4b268018b549363c48867e9d6644f12b488675991629183c48867bd91548f12c8886759b0549173c4a46001d66451845cb2575991549364288867fdd6644ee2c88867b1915e0f12a4886759ba548f12c8886759915493645cfd67e9d6645003c4b2675991548f12206b67c9ba645522c8886759915493645c736
  | 5, 2, 8 => 0x7cd91548f12c88867e9913c4b222034679191549363c48867c9d664536460886759a2645523c4b26759914e1183c4b267e9f2644eb2c88867c591548f12c888675991548f12bc886759913c4b22203167e9d6644fc2c888675991549363c4c36759523c4b22204c67e9d6644f12c48867d591548f12c88867e991608f12c8886
  | 5, 2, 9 => 0x7d5914d8f12c8886759b0645523c4cb67e9ea644f12c888675991549362201f67b1d6645524d9176759b6549003c4b2675991549172c86c6801e5691523c4b26759915493630c976001d6645523f0dd575991549172c8706759a3548f12c888675991618f12c8886001fa759914cc88575991548fb2c888675991549173b0b26
  | 5, 2, 10 => 0x75991548f12a888675991548f12c8276001d664552471175759915492c45cf16801b8645522c8886801b862d522c888675991548f122012675991549443c4986759915492e35cb267e9d66bcf12b4886759b63c4b226c8867bd91614e02c888675991549173c4c7675991548f12c86a67d1d6645524d917675991548e72c8886
  | 5, 2, 11 => 0x75991549172c807675991548f10ac276759915493645cf16759b0548f12908867e9d6645524d917675991548f122051675991549173e0b267b1915492b3c4886759a4548f1350796759915492a3c4886759913c4b2220586759c3460f12c88867e9ec645363c4886759cf528f12c8886759913c4b2278886759bc54926398886
  | 5, 2, 12 => 0x759915493645c976759915493d45cf1675991570f12c8886759ae548f126c8868018b548f12c8846759915493645c25675991549172fcb2675991548f12c88767e9d6644f12cc886001e568d523c4b25001d6645524d8265759d2644f12c8886801f26455245cb26759cf519363c48867e9d6645212c8886801ab62d523c4886
  | 5, 2, 13 => 0x75991548f131888675991548f92c888679191548f12c884675991549364ad17675991601263c488675991548f1374706759915493645ce6675991548f12c88667c1bc645522c8886759914d92146088675991549193c4886759a5548f12c888675991548f1360796759915f95245cb26759915493630cb2675991548f12c8106
  | 5, 2, 14 => 0x759a9548f132cb26759915491731c6f67e9ec6c1913c48867e9f0644f12c88867e9d66451c3c4886759915a1363c4886759915493645c5d675991549332b488675991548f131c8867599154917380b26795d668d523c4b2675991548f32c88867d1d6645524d888675991568f12c8886759915490b2c88867b1ae548f12a4886
  | 5, 2, 15 => 0x7e9d66453645c886801d664552454b26759915491e2c8886759c6645523c488675991549273c4886759913c4b227088675991548f12202e6759915492c3c488679591549102c87f67599160d173c4b2675991548fc37469675991615524d9176759ac645523c4886759915491731cb26759b86455245cb267b1d6645524b8886
  | 5, 3, 0 => 0x759915493645cb26759b65491c3c4886759cb685913c4b267e9d66b8f12c888675991549092c888675991548f12c8286759915493645c6f67e9d6644f1350886759bd645523c4b2675991549202c888675991549363c488675991549173b8b26759ab6455245cf1675991548f02c8886759915e0f135cb267e9ca644f12c8886
  | 5, 3, 1 => 0x759915493645c3567e9f2645173c4b26759915493639888675991549363a888675991548f12c87567a991548f132cb26001d6645303c4885759915492e45cb26759915493645d0d6759915493625c8867e9d66450e3c4b26759b0549243c4886759915493d3c4886759915494044088675991549133c4b2675991548f12c83e6
  | 5, 3, 2 => 0x7c191549263c48867e9d6690f12c8796759bc54917398b2675991548f137498675991549363b4886785d66455245cb26759b8645522c888679591548f1358b267e9ec644f1374886801b7548f12c88867e9d66f19145cb26759916153638088675991549362548867599a548f12c888680dd66455245cb26759915493641cf16
  | 5, 3, 3 => 0x75991549363d0886759915494a45cb26759a4549053c4b26759915492132cb26001fa7c9914d8885759915493641ce6675991548f12948867bd9154917380b26759a9549173c4b2675991548f52c88867e9d6645102c88867e9915d8f12c88867e9e5644f12c87f67599160cf12c88867e9d6645123c4b2675991615524d8886
  | 5, 3, 4 => 0x75991548f12c88467e9ec644f12a488675991549173c4ad675991548f12b8886759be645522c88867e9e1644f12c88867c9d66455245cb267fdd6645524d888675991548f12f48867e9ec644f12b4886759ba5492c3c488675991549313c48867599152d363c488675991584f12c8886759ab645523c488675991548f1374a16
  | 5, 3, 5 => 0x7e1d66455245cb26759b9645522c888675991601173c4b267bd91549363c4886759523c4b22205b6001d664536461175759915492e2c88867e9d6685913c4b267e9f2759914d88867c991549173acb26759a95e4f126c886759ba549363c488675991549173f0b267e9e8644f12c888675991549464d917675991548f1280886
  | 5, 3, 6 => 0x759915493645ca46001d66d95245cb2575991549152c88467a991549173c4b26759914e136460f1675991624f12c8886001d664552454b25759ae548f135cb2675991548b22205567e9f2644f12c888675991548f1300b26759915f1524d88867d591549363c4886001d65493645c18575991549364108867ede4644f12c8886
  | 5, 3, 7 => 0x759c06e191548b26759bc548e62c888675991548f12c88d6759915493645c70675991548f127c886759bc548ea2c88867e991531173c4b26759a3549363c48867e9915a4f12c8886759915e1173c4b26759915493641cb26759b0548f12c0886759915fcf12c888675991549173a0b2675991548f136cad6001d66453645c225
  | 5, 3, 8 => 0x75991549003c4b267a9915e4f126c886759913c4e02b4886759cf645854d888675991549172c8136759915491036088675991461173c4b26759a9548f12c888679591548f13607f6001e4691523c4b257e9f8644f12c888675991548b2220146759b3548f12c8886001d6645804d8885759a8548f12c88867599161d173c4b26
  | 5, 3, 9 => 0x759c34d9183c488675991548f12c4886791d6691523c4b267e9d6645333c4886759914ad183c4886759915492145cb2675991548f12b4886759915493c3c4b2675991549363c4276759915490a35088675991548f12c8896801aa548f12c88867e9915dcf12c8886759ba60cf12c88867bd91549172c888675991609524d8886
  | 5, 3, 10 => 0x795915acf12c87f675991548f12d08867599154939484b267c991548eb2c888675991548fc3c4dd6759bc54907398b2675991548fc2c8886
  | 6, 0, 0 => 0x1d6645783c4b22219f275991548eb2c88877e9d6644f1374b2221dd6645523c4b22203d77a991548f12c89b221dd6645524d8f122049775991609523c4b2221c007a991548f12c888676dd6645523c4b2221dd673d91614f12c88877e9d6644f12c888005dd6645523c4b2220367001913c4b2220220299d6645523c4e32c888775991548f12a49b221c0075991600f12c8886
  | 6, 0, 1 => 0x7e9d6644f12c8ad221e047e9d6644f12c88877e9d66454c3c4b2221dd66455245cf12c87f775991548f13a4b2221c00759523c4b22201868019162d523c4b2221dd6645523c4b22203277a9d6645523c4b2221c0075991460f12c888675991548f135cb2221dd664552518f12c888775991548f12c8880d1dd6645524d8f12207377e9e5759913c4b2221c007e991530f12c8886
  | 6, 0, 2 => 0x75991548f12c8881b1dfa759a4644f12c888775991548f12c888069dd6645523c4b222070778dd6645523c4b2221dd664552484b226c88775999645523c4b2221dfa759913c4b22a488775991599523c4b2221c00759913c4b222022675991549493c4b2221dd6645523c4ec2c888775991548f12c8a4221c0075991549212c8886001d6645523c45d1259d6645523c4dd220697
  | 6, 0, 3 => 0x75991549453c4b2221dd673d52518f12c8887001f0645523c4b2221800759915491c3c4886759915494445cf12c9dd6645523f0b222069775991549173c4b2261dfa7b191548f12c888775991548f1348b2221dd6645523c4b228c887001fa759913c4881259d66455245cf1380b2775991631523c4b2221dec75991549363c488775991548f132cb2221dd6645523c4b2238887
  | 6, 0, 4 => 0x7599154d523c4b2221e007c991548f12c8887759b0548f12c8a4221dd6645523c4b2220727001d66456d3c4b21cd9d673d91518f12c8887805d6645523c4b2221dd6645523c4b22205a77599162d5245cf12c9dd6645523c4b222007775991548f12c8880eddfa75991549363c488775991548f83c4b2221dd66456d549173c4b2775991548f12c8881f9dd6645523c4c32c8887
  | 6, 0, 5 => 0x75991555523c4b2221dd6645523c4ef2c8887759915f9523c4b2221dd664568548f12c8887001d66b9523c4b22219d6645523c4b20d427775991549363c497221dd6645524d8f122025775991548f12fcb2221c0075991548f13508867b1d66c191548f1221df075991548f12c8887759915e5523c49b221dd6645523c4b22207f7001d6645524d9172219d6645524d9173c4b27
  | 6, 0, 6 => 0x75991548f73c4b2221dd6645523c4c72206f77599158d523c4b2221dd775991548f12c8887001d6548b2220350619d6645524d8f12205d775991549243c4b2221c00644f12c88802808675991548f1380b2221dd66458e548f12c8887759ca645523c4b2221dd675591548f12c8887801fa759913c4b2221c00759915490e3c4b2675991549364acf1221dd6645524d8f1398887
  | 6, 0, 7 => 0x759915b5523c4b2221dd6645524b0f12c8887001d672d913c4b2221800645523c4b21740a6759b06455245cf12c9c00759bc6455245cb26001d6644b2220350899d664585549363c488775991549443c4b2221dd6645523c4d72c8a9775991548f131cb2221dd6645523c4b222067775991549173c4b2221dd6645523c4b22608877599156d523c4b2221dd66e191548f12c8887
  | 6, 0, 8 => 0x759915490e3c4eb2c9dd664570548f12c888775991548f12c888141dd6645524d8f12206f77c9d66455245cf12c9c0075991549102c8886001fa7599145cf12c99fa759915e4f12c88877599162d523c4b2221dd6645523c4ee2c8887001e5645523c4b21fda0079591548f12c8887001d6691523c4b21e59d673d91549173c4b2775991548f12c8a1221dd6644f12c888028087
  | 6, 0, 9 => 0x75991548f12c89a221dd6645524d8f122035775991548f1350881e5dd6645524d8b225c887001d6644f12c8880218007b191548f12a4886759915d9523c4b2221de575991548f12c87f7759915492e3c4b2221dd664585548e02c8887001fa644f12c8880299d6645523c4c82c88877b1d6645523c4dd221dd6645524d8f12c888775991548f12c8a6221dd664558548f12c8887
  | 6, 0, 10 => 0x7b1d6645523c4a9221dd66f1523c4e62c888775991549172c8881bddd664552520f12c888775991548f12c8880f1c0075991548f12c85d6785d6645523c4b2221dfa759bc644f12c888775991548f12c888185dfa759913c4b22200a775991548f12c8ac221e0375991548f12c88877599154936398b2221dd665591548f12c8887001d668591548f12c98007c9d6645524d8886
  | 6, 0, 11 => 0x759915b5523c4dd2c9dfa759913c4b226c8877c9d6645523c4b2221c007e9d6644f12c8886759915494a3c4b2221dd6645523c4b22c0887759cf645523c4b2221dd6645523c4b72c888775991548f12c888151de575991549173c4b2775991615524d8b2221def645523c4e02c888775991549173c4dd2c9dd66c191548f12c88877a1d6645523c4b2221dd668d523c4b22207f7
  | 6, 0, 12 => 0x7c991548f13acb2221dd66e991548f12c8887759915494c45cf12c9dd664569548f12c888775991548fc3c4b2221dd66457b548f12c888775991549464d8f1221dd66455241cf12c888775991548f12c888085dd6645523c4b22201977e9d6645903c4b2221dfc75991548f12c8887759cf6456d3c4b2221dfa75991548f12b4887759ab645523c4b2221dd6645523c4b2220007
  | 6, 0, 13 => 0x759915a9523c4b2221dd6645523c4e82c8887001d6645363c4880899d6645523c4b222001775991549363c4a4221dd664577548f12c8887001d66d9523c4b22219d66455245d053c4b27759a46455245cf12c9c00759524d8f122018675991549173c4b22a5dd664573548f12c88877e1d6645523c4b2221c00759914d9183c488675991548f12c888195dd6645523c4b22200f7
  | 6, 0, 14 => 0x75991548f12c888171c0075991548f1360886759ce645523c4b2221dd6645523c4b224088775991548f12c8a8221dd6645523c4b2220137795d6645523c4b2221dd6645523c4dd2c888700191548f1220490299d6645523c4b22206e7759cf6c1523c4b2221dd6645803c4e62c888775991549363c4881c1dd668d91548f12c8887001d66455245cf11259fa759913c4eb2c8887
  | 6, 0, 15 => 0x75991548f12c8a9221c0075991548f135cb267e9d6644f12c8881a5dd6645523c4b22201e7759b0645523c4a4221dfa759913c4b222079775991548f12c8ad221e0475991548f12c8887759915494c3c4b2221dd6645523c4be2c8887759a7645523c4b2221dfa759913c4b2220187001d664552498f12219d664552484f12c88877e9d6644f12c888089c0075991548b2174356
  | 6, 1, 0 => 0x7599c645523c4b2221dd66455245cf12c8267759d1645523c4b2221c0075991548f122049675991548f1390b2221c0075991548f1374696001d66456b3c4b2221a0075991549173c4b2775991548f12c888019c007e9d6644b222035675991549053c4b2221dd669191548f12c888775991549363c4881fddd667d91548f12c8887765d6645523c4b2221dd667991548f12c8887
  | 6, 1, 1 => 0x20062d523c4b22219da75991548f12c8887759915e55245cf12c9c00759915490a2c888675991549444d8f1221df0645523c4e62c8887795d6645523c4dd2c9dd6645523c4b22204e7759915493645cf1221dd6645523c4b22204f775991548f132cb226ddd66d191548f12c88877599154936490f1221c0075991548f132cb2675991549363c4e0221dd6645523c4b2220277
  | 6, 1, 2 => 0x75991548f12c894221dfd7e9d6644f12c88877e9d6644f12c888125dd66455245ce02c888700000759915493645d60075991548f12c8887801d662d523c4b2221c0075991548f83c4b26001e4645523c4b22219eb75991548f12c8887761d6645523c4b2221dd66458b549363c488775991548f12c8881a1c006455245cf12c80a6759915b5524d8f1221c0075991548f130cb26
  | 6, 1, 3 => 0x75991549103c4b2221dd6645523c4b222066775991548f12c8881e1dd6645523c4b22204a775991548f12c8881d9dd664583548f12c8887759915491c3c4b2221de475991548f12c888775991548f12c888099ded75991548f12c88877e9d6644f12c8881cddd66f191549173c4b27795d669191548f12c9dd6645523c4b226488775991549173c4b2029dd6645523c4ce2c8887
  | 6, 1, 4 => 0x759cf645524d8f1221dd6645523c4d42c8887001d6645523c488095800759cf518f12c888675991549173c4b226ddd66c191549363c4887001d664552220490d59d6645524d9172c8887001d66455245cf12c99d664579548f12c888775991548f12c8881b5dd6645523c4b52c8887001fa7b1913c4b222180075991549363c45d6759b86458b548b2221dd6645523c4b2220157
  | 6, 1, 5 => 0x759915d5523c4b2221c00759915e4f126c8867e9f2645523c4b2221dd6645523c4b222048775991548f12c888191e00759b0548f12c88877c9d6645524d8f1221dfa7b1d6644f12c8887759c9645523c4b2221dd6645523c4b2220387001fa759914d8f12219d664552428b222079775994645523c4b2221dd664581548f12c8887759ab6458b548f1221c00645523c4b22200a6
  | 6, 1, 6 => 0x759913c4e02c89b221dd6645523c4e52c888775991549003c4e02c9dd6645523c4b21fc79775991548f137cb2221dd6645523c4b22201d77e1d6645524d8f1221dd66455245cf13acb27001d6645683c4b22219d66f191548f12c888775991548f12c88808ddd6645523c4b22200a779191548f12c8881e5c00758f12c88808818675991548f12c888011dd670991549173c4b27
  | 6, 1, 7 => 0x75991629523c4b2221dd66455245cf12c822775991641523c4b2221de575991549363c488775992645523c4b2221dd6645523c4b222084775991548f12c888091dd6645524d8f1374887759a9645523c4b2221dd6645523c4b226c8877e9d6644f12c897221c0075991549172c86f675991548f12c888111c0075991548f12c8886759bc64552398b2221df275991549172c8887
  | 6, 1, 8 => 0x759915494c4d8f1221df275991549362c8887759915494f3c4b2221dd66455245cf12c86977e9d6644f12c888175dd664552538f12c888775991601523c4b2221dd6645523c4b22588877b191548f12c8a9221dd66455245cf12c8797759916215245cf12c9c0075991548f12202b675991548f12c888045dd66455245cf12c81877e9d6644f1398b2221dd6645523c4b2220057
  | 6, 1, 9 => 0x759b7645523c4b2221dd664571548f12c888775991548f12c8a2221dd669191549363c488700191548b2220350299d6645524d8f12a48877e9915494c3c4b2221dd664578548f12c888775991548f13acb2221c0075991614e02c88867e9d6645853c4b2221dd674d91548f12c8887001d66455241cf12c99d673dbc548f12c8887001d66455245cb20d59d670991548f12c8887
  | 6, 1, 10 => 0x1d66e9523c4b22219d664536460f12c888775991548f12c888039dd6645523c4b222018775991548f12f0b2221dd6645523c4b22202277e9d6644f12c88820ddd6645523c4b22ac887801d6691523c4b2221dd664552400f12c8887759915a0f12c8881e5dfa759913c4b22206f77fdfa759913c4b2221dd664552460f12c8887759b0645523c4dd221dd6645523c4b22201b7
  | 6, 1, 11 => 0x1d664552220350ad9d66455245cf12c8737001d668d523c4b22219d66455245cf12c849775991548f12c8881ddc0075991548b222035675991591523c4b2221dd664552470f1380887001fa759913c4ad2219d6645523c4b222069775991549263c4e6221c007bd91548f12c88867e9d6644f12c8880d5dd673d913c4b226c88775991548f12c8881e5dd664588548f12c8887
  | 6, 1, 12 => 0x7e5d6645523c4b2221dd664552498f12c8887001d6644f12c85d0899fa75991518f12c888775991548f1360b2221dd66455d548f12c8887759915b5523c4b21cddd6645524b8b22a488775991548f1378b2221c00759913c4b2220016759ba548f13acb2221dd664552428f12c8887001d6548f12c85d0619d66455245cfd3c4b27801d6645524d8f1221def75991548f12c8887
  | 6, 1, 13 => 0x7d1d66455245cf12c9dd6645523c4b224c88775991548f12c88807ddec75991549173c4b27001d6645524d9173c59d664579549363c4887001d66c1523c4a42219d6645523c4c32c897775991549102c8881fdc007e9d63c4b2220186759aa645523c4b2221dd6645523c4b22200b775991548f12c888009dd6645523c4b22207c7001d6645523c4b209d9d6645523c4b2220717
  | 6, 1, 14 => 0x7e9d66455245cf12c9c0075991548f73c488675991548fd3c4b2221dd664552534f12c8887779d6645523c4b2221dd6645523c4b2220737759cb645523c4b2221dfd75991548f12c8887759c9645524d8f1221dd6645523c4b222049775991548f1374b21a5c00645524d8f12200a675991548f1374b21e5dd66b991548f12c888775991548f12c88805ddfa759913c4b2290887
  | 6, 1, 15 => 0x75991549173c4b225ddd6645523c4d62c8887801d66f1523c4b2221c00759915492c3c488675996645523c4b2221dd669191548f12c8797001d6645523c4b20999d6645523c4b22204b7759cb6458b3c4b2221e0075991548f12c8847759bc645524d8f1221c0075991548f131c88675991549363c488029dd66456d3c4b2220737001d66455245ce02c99d6645523c4b2220577
  | 6, 2, 0 => 0x759bc6455245cb2221dd66458a549363c488775991548f12c8880bdc00759915493645cb2675991549173c4b2175dd6645523c4b22200d775991548f12c88b221dd6645524d8f126c8877d1d6645523c4b2221dec75991548f12c8887001d6645524d8f12219d6645783c4b22a488775991549173c4e62c9dfa759913c4b22207f7759915490e3c4b2221dd6645523c4b2220087
  | 6, 2, 1 => 0x75991548f12c888181dd6645523c4b222003775991635523c4b2221de5645523c4b22207f7759a4548f12c8881e5c007599154936398886759915492c3c4eb221dd6645523c4b22200977e9d6644f1380b2221c00761d6644f12c8886759916155245cf12c9dd6645523c4b2220207759a16458b548f12c9c0075991548b20d427675991548f12c888205c00759915493625c886
  | 6, 2, 2 => 0x75991548f12c888095dd66c191548f126c887001d6645833c4b222180075991615524d8886001d6644f1220490899fa759915b4f12c888775991548f12c888071c00759b8645522c888675991549363c4eb221dd66455245cf12c86f775991548f12c888179dd6645523c4d02c88877e9d6645523c4b2221c00759523c48812418675991549513c4b2221dfa7599145cf12c8887
  | 6, 2, 3 => 0x75991549173c4b20d5dd6645523c4d82207f7001d66ad91548f12219d6645524acf12c888775993645523c4b2221dd668591548f12c888775991548f1398b2221dfa759914d8f12c888775991548f13a8b2221dd66d9523c4e02c888775991549293c4b2221dd66455245d0d3c4b277599154936460f1221dd6645523c4b225c8877e9d66458b3c4b2221dfa759913c4ee2c8887
  | 6, 2, 4 => 0x75991548f12c891221dd6645833c4eb2c888775991549363c4881a5dd66d991548f12c8887001d6645524b8b22219d664585548f12c888775991549363c4881e5dd6645523c4ed2c888775991549363c488061c0075991548f12c884675991549363c488089dd6645853c4e02c888775991548f12c888175dd6645793c4b226c88775991548f12c895221c007c9d66455245cb26
  | 6, 2, 5 => 0x75991548f12c888119df2759bc645522c888775991548f12c8881bddff75991548f12c888775991548f23c4b2221dd6645523d0f12c888775991548f12c8881f5dd66b9523c4b22a4887001d6645524d8880d59d6645523c4b2220627759915acf12c8881fdc007e9f2644f12c888675991549073c4e62c9c007e9d6644f12c85d675991548f12c8a7221dd6645523d8f12c8887
  | 6, 2, 6 => 0x75991548f12c888209dd66a5523c4b226c88775991548f12c8880ade0275991548f12c888775991581523c4b2221c00759a9548f12c88867e9f2759913c4b2221dd664552434f12c888775991548f12ecb2221dd6645523c4dd26c887759915494645cf12c9dfa759cf644f12c8887001d66f152398b22219d6645523c4b22208377e9d66c1913c4b2221dd6645523c4b2220417
  | 6, 2, 7 => 0x7c991548eb2c888675991548f1220350adc0075991548fc2c8886001d6645173c4b20899d66455245cf12c8a47001523c4b22201802980075991548f12b488675991548f12c888031dd66456b548f12c888775991548f12c8880d5dd66457c548f12c8887001d664552400f12c98007595245cf12c818675991549043c4b2221dfc7e9d6644f12c8887
  | 7, 0, 0 => 0x75991548f1374b2221df275991548f12c8887001fa759913c4b22219d673d91548f12c8887759b0645523c4b2221c0075991548f12c85d675991549363c4b2221dd66458b548f12c8887759915b5523c4b2221dd66455245cf12c888775991548f1380b2221dd6645523c4b22207f7001d6644f12c8880899d6645523c4b2290887001d6548f12c8880619d664552518f12c8887
  | 7, 0, 1 => 0x75991548f12c888061dd6645523c4b222022775991548f13acb2221dd6645523c4b226c887001d6645523c4b22219d66f191548f12c888775991548f12c888029c00645523c4b22200a6001d66455245cf12c99d664579548f12c8887801d6645523c4b2221c0075991548f1220496759a4645523c4b2221dd6645523c4b22a4887759915494c3c4b2221de575991548f12c8887
  | 7, 0, 2 => 0x75991548f12c8880d5dd6645523c4b22206f775991615523c4b2221dd6645523c4b22205d775991548f1398b2221dd6645523c4b225c8877e9d6645523c4b2221dec75991548f12c8887001d6645524d8f12219d6645523c4b222073775991548f12c888125c0075991548b222035675991548f12c8881a5dd6645523c4b2220797
  | 8, 0, 0 => 0x75991548f12c8886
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
  | 0, 0 => 0x7ff80000f007e07c00001e71c7300ffe18e38c00f0ff81f8300ffff8007f000fe07ffff00001ffffff
  | 0, 1 => 0x1e71c73ff00018e38cff001f81f83ff001f8007f0f00007ffff00fffffffff00ffe00000000f01f80000
  | 0, 2 => 0xff000000000f0f01f80000f0001f800000000007ff800000007ff80000f007e07c0000007e07c00001e71c73
  | 0, 3 => 0x7ff80000f007e07c00000071c730f0fe00e38c0f00e001f830f0fe00007ffffffffffffff001ffffff
  | 0, 4 => 0x1e00073ffffe18000cfff0ff80003ff0ffffffff0ffffffffff0f0fe07ffff0f000000000000fe000000
  | 0, 5 => 0xf0f01f80000000f007e07c000f007e07c000f007e07c000f000007c00001e71c7300001e71c7300001e71c73
  | 0, 6 => 0xff000000000fffffffffffffffff8007fff00000000000ffe00000000ffe000000f0f01f80000f0f01f80000
  | 0, 7 => 0x1e71c7300001e71c7300001e01c03fff0e180380fffffffffffff00000000000ffe000000fffffffffff
  | 0, 8 => 0xffe00000000f0e000000f0f01f80000f0f01f800000000007ff800000007ff8000000001f8000001e01c73
  | 0, 9 => 0xffffff81ffffffffffffffff00000000000ffe000000fff0fffffffffffffffffffff0ff81f83ff000000000
  | 0, 10 => 0xf0f001800000000007ff800000007ff800000000e380000f000e07c000f007e07c000f007e07c000f000e00c
  | 0, 11 => 0xff000000000fffffffffffffffe18e38cff00000000000ffe00000000ffe000000f0f01f80000f0f01f80000
  | 0, 12 => 0x70000ffffff8ff8f0000000ff80ffffff8e3ffffffe1ffffffffffffffff
  | 0, 13 => 0x71c00000000000000000000000000000000000000f007007c00001e700730000007007000000000000
  | 0, 14 => 0x1e71c0000001e7007000001e0007300f01f8000000001e00000000000000000000000000000000071c70
  | 0, 15 => 0x1e0000000000071c000000007007000001e01c0300001e000730000000000000000000000
  | 1, 0 => 0x1e0000000000071c00000000700700000000000000001e0000000000071c000000007007000001e00073
  | 1, 1 => 0x1e7fff3ff001ffffff00001e7fff300001e7fc7f00fffffffff00001e7fff300001ffffff00001e71c73
  | 1, 2 => 0x7e000000000000000000000000000000000000fff0fff1ff300001e71ff3fffffff1c7f0f0ffe7ffff
  | 1, 3 => 0xf000007cf0001f800000000007e07c00f01f800000000000000000000000000000000000000000007e070
  | 1, 4 => 0xf007e000000f0070070000f000007c000f0000000000000000000000007e00000000070070000f000e00c
  | 1, 5 => 0x7e00000000070070000000000000000007e00000000070070000f000007c00000000000000f0000000
  | 1, 6 => 0xff0f1ffffff000f007fffc00fffffffff000f007fffc000fe07ffff000f007e07c000f0000000000f0000000
  | 1, 7 => 0x7fc00ffffe1fe3fc000f007e3fcfffffffe07f0f0fe07ffff000fe07e07c000f007fffc000f007fc7f
  | 1, 8 => 0xf007fc7c000f007e07c000f007e07c000f007e07c00001e7fc7300001e71c7300001e71c7300001e71c73
  | 1, 9 => 0x1e7fc73000f1e7e07c000f007e07c000f007e07c00001e71c7300001e71c7300001e71c7300001e00000
  | 1, 10 => 0x1e71c7300000000000000f007fc7c000f007e07c000f007e07c000f1e71c7300001e71c73000f0000000
  | 1, 11 => 0xf1e7fc7f000f007e07c00001e71c73000f007fc7c00001e7fc73000f007e07c
  | 1, 12 => 0x1f8000000000000000000000000000007e00000000071c000000000e38000f01f8000000000000000
  | 1, 13 => 0x7e00000000071c0000000000000000000000000000007e00000000071c00
  | 1, 14 => 0xfff0fffff830f0fe07ffff0000007fff3ff001ffffff0000007fffc00fffffffff0000007ff8000000000000
  | 1, 15 => 0x1e71c7300001e71c7300001e000000000007fff00000007ff800000007ff800000007ff80ffffe1fff8c
  | 2, 0 => 0x1e71c7300001e71c730000000000000001e7ff800000007ff800000007ff8000001e7fc7300001e71c73
  | 2, 1 => 0x1e7fc7300001e71c730000000000000001e71c730000007fff00000007ff800000007ff8000001e7fc73
  | 2, 2 => 0x1e7fff30000007fff00000007ff8000001e71c730000000000000001e71c730000007fff00000007ff80
  | 2, 3 => 0x7ff80000f007fc7c000f007e07c00000000000000f007e07c000f007e07c00000000000
  | 2, 4 => 0xf007fc7c000f007e07c000f007e07c000f00000000000007fff00000007fffc0000007ff800000007ff80
  | 2, 5 => 0x7fff00000007ff80000f007fc7c000f007e07c00000000000000f007e07c000f007ff800000007ff80
  | 2, 6 => 0x1e00000000f007fffc000f007e07c0000007fff00000007ff8000000000000000f007e07c00000000000
  | 2, 7 => 0x1e7fff30000007ff80000f007e07c00001e71c73000f007fffc000f007e07c00001e7fff300001e71c73
  | 2, 8 => 0xf01f8000000f0000000000000000000000f1e7ffff000f007fffc00001e7fff300001e71c73000f007fffc
  | 2, 9 => 0xf0000000000f0000000000f0001e00000f000000000000f0000000000f0000000000f0000000000f01e00000
  | 2, 10 => 0xfff01f80000fff0ff80003fff01fffffffff01f80000f0ffffffffff0f01f80000f0f00000000f0000000000
  | 2, 11 => 0xf0f01f80000f0f01f80000ffffff8e38cfff01f80000fff0ff81f83fff01f80000f0f0ff80000ffffff8007f
  | 2, 12 => 0xf0f01f8000000f01e71c7300001e71c7300f00000000f0f01ff1c00f0f01f80000f0f01f80000f0f01ff0070
  | 2, 13 => 0xf0f01f80000f0f01f80000f0f01ff1c73f0f01f80000f0f01f80000f0001e71c73f0000000000f0f01f80000
  | 2, 14 => 0xf00f007e07cf0000000000f0ff1f80000f0f01f8000000ff007e07c000f007e07c00ff0000000f0f01ffe000
  | 2, 15 => 0xf0f01f8000000f0007ff800000007ff8000f00000000f0ff1fffc7ff0f01f80000f0ff1ffe07cf0f01f80000
  | 3, 0 => 0xf0f01f80000f0f01f80000f0f01ffff80f0f01f80000f0f01f80000f000007ff80f0000000000f0f01f80000
  | 3, 1 => 0xf00000000000000000000000000000f0ff1fffffcf0f01f80000f0f01fffff3
  | 3, 2 => 0xffe000000ffffe18e38cffffff81f83ffffff8007f0fffe07ffff00fffffffff00ffe00000000f00000000
  | 3, 3 => 0xfffe0000000ffe00000000ffe071c0000ffe00000000ffe00000000ffe07007000ffe000000
  | 3, 4 => 0xffe07e00000ffe00000000ffe00000000fffe71c7300ffe00000000001e71c7300001e71c7300000000000
  | 3, 5 => 0xffe00000000ffe000000000f007e07c000f007e07c000f007e07c0000000000000ffe00000000ffe000000
  | 3, 6 => 0xffe00000000ffe00000000fffe7fc7f00ffe000000000f007e07c00001e71c7300ffe07e07c
  | 3, 7 => 0x7ff800000007ff8000001e71c7300ffe07ff8000ffe00000000ffe0000000000007ff800000007ff80
  | 3, 8 => 0xffe000000000f007fffc0000007ff80000f007e07c00ffe00000000fffe7fff300ffe00000000001e7fff3
  | 3, 9 => 0xf0ffff80000f0ffe000000f0f01f80000f0f01f80000f0f01f80000f000000000000ffe07fffc00ffe000000
  | 3, 10 => 0xff001ffffffff000000000f0fffffff80f0f01f80000f0fffffe07cf0f01f80000f0fffff1c73f0f01f80000
  | 3, 11 => 0xff000000000ff000070070ff000000000ff000000000ffffe18e38cfff0ff81f83ffffff8007fff0fe07ffff
  | 3, 12 => 0xff000000000ff000000000ff001e71c73ff000000000ff001e00000ff000000000ff000071c00ff000000000
  | 3, 13 => 0xff000000000ff000000000ff0f1e7fc7fff0f007e07cff0f0000000ff000000000ff000000000ff00007e000
  | 3, 14 => 0xff00007ff80ff000000000ff000000000ff001e7fff3ff000000000ff00007ff80ff000000000ff000000000
  | 3, 15 => 0xfff01ffff80fff01f80000ffff1ffe07cfff01ff1c73fff01f80000fff01f80000fff00000000ff0f007fffc
  | 4, 0 => 0xffffff80000ffffe07ff80ffffe07e07cfffffe71c73ffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x424536d80002702b603400112e30c310066418618400506d00d8100352a800350003602492100000792494
  | 0, 1 => 0x110016514526600018a28c550015016823300128005e0700004924a00776fb6db50077682492100740f92494
  | 0, 2 => 0x7700104924a70741f92494700017924944442457ff804400055b680222702fe07c220002da05c11113e71c73
  | 0, 3 => 0x402406db00020b006c068010120618630e0ac00c3080d00e001b030b09a00006b77777ffffff770017db6de
  | 0, 4 => 0x11113a00073aaac808000c9990b8000037f0bf7fffff0f7feffffff0f0be06db6b0f08804924a080be024921
  | 0, 5 => 0xb0b41a80014222f02ec07c222d02da07c222f02b607c222d028007c11113a6187311113e5147311113e30c73
  | 0, 6 => 0xff88904924abbffffb6dffbbbdba8007fbb88900004a88ffe82492188bda800021f0b41f92494b0f41f92494
  | 0, 7 => 0x11113c61c6311113e31c3311103c01c03ccc0c100380bfbffaedb7fbf88904924a88bfe824921ffbdbfdb6ff
  | 0, 8 => 0x88f7e82492188d0e800901d0f41f92494d0d01d004804442456df8044424537f8044404501f8011113e01c73
  | 0, 9 => 0xfffdff81fffdfdbfd6dfebdf88904924a88dbe824921ffd0ffdbfdfddf7ffb7fb7ddd0fd01f83dd809001202
  | 0, 10 => 0xe0e401820844442455f7804442453ef804442410e380222f028e07c222e02de05c222f02be03c222e008e00c
  | 0, 11 => 0xff88904924aeeffefbefbdeeeec18e38cee88800820888ffe82492188eec004100f0e41792494e0f40f92494
  | 0, 12 => 0x100200200000021001000000070000fffefd8ff8f4442450ff80fffffb8e3ffefefe1efbefffeed7df7de
  | 0, 13 => 0x471c00000000410000000002080000000410400222d02f007c11113a700730001027007000000040040
  | 0, 14 => 0x10101e71c1010111e7047011113e1047310741f9249410101e10410100010000000010080000000010671c70
  | 0, 15 => 0x1100104104210113e30c3100112c71c2100112a7087111113c21c2311113a208730011282082100000000000
  | 1, 0 => 0x11113e71c7311113c71c6311113a718731111386186311101e5145211001471c421101127107211113a41073
  | 1, 1 => 0x15137e7df7377113ffbeff55113f7bef333113efbc7f11777ff7df711537f77df311113ff3cf711113e71c73
  | 1, 2 => 0x2007e000000000480000002002400000000012000ddd1ff71ff355517f71ff3bbbdbef1c7f1f1bfe7df7b
  | 1, 3 => 0x222d029207c70241792494222402da05c20740f924942024029201420000000000002400000000003027e070
  | 1, 4 => 0x2f007e020002f0274070222f02a407c002f002402000080000000202602fe014202502f2074222e029e01c
  | 1, 5 => 0x222e02fe05c222d02fa07c222c02da05c220a007e04822090278078222d02c807c22080048048202f02b6034
  | 1, 6 => 0x772f17ff6fe662f07ff6fc227f6ffedfd226f47fedfc222f62fe97d222f02fe07c222f02fe07c222f006c068
  | 1, 7 => 0x2047fc00eeefc3fe3fc666f43fe3fcbbbfbafe07f2f2fe2ffb7f2a2fe2fe97d262f42ffb7c232f22ff87f
  | 1, 8 => 0x222f06ffc7c222f02ff07c222f02fe87c222f06fe47c11133e7fc7311113e79c7311133e75c7311113e73c73
  | 1, 9 => 0x31373effc77323f1efe47c322f12fe07c223f0afe07c31353ef3c7731113e71c7311353e71c7330341e92414
  | 1, 10 => 0x33193e79c7b3308104904a223f2effc7d223f2afe87d222f02fe07c113f3e75c7311193e71c73003f2824821
  | 1, 11 => 0x4000000000000400000000333f3effc7f333f3aff87f333d3efbc7f332f16ffc7e331b3e7fc7b332f12ff07e
  | 1, 12 => 0x44424525f8000424024900000000000004042057e48040400573c804442451e78040740f9249440400512480
  | 1, 13 => 0x4442406db004440055b6804402007f20044000479e004400004920040424536d800042407e90000424475d00
  | 1, 14 => 0xddd2fd7ff834f4be57ffeb4543657ffe3774257fffde664247fffdc44776ffffb54442457ff804442457ff80
  | 1, 15 => 0x51113e71c7311513e71c7350501f124904443477fff04442457ffc04443457ffa04442477ff90eeeec5fff8c
  | 2, 0 => 0x11537e75d7311113e71c730053682492154525f7ff905442557ff8044524d7ff8051533f7fcf351513f73cf3
  | 2, 1 => 0x55133e7fe7355113e79e735500104924251537f77df344536f7fff144536d7ffa14442457ff8011537e7fd73
  | 2, 2 => 0x55537f7fff355537f7fff355537d7ffe355537e7df735553786db6355513f7bef35543577fff25542557ffc2
  | 2, 3 => 0x606647b6d944466457ff80626f07ffcfc626f07fe4fc626c07da4dc622f02fe07c226f02fe07c60640792494
  | 2, 4 => 0x226f46ffd7c226f42fe97c222f02fe07c006f4024920646747ffff4666647fffdc646647fff946442457ff80
  | 2, 5 => 0x664b477fff8664a457ffc8662f06ffe7c662f02ff27c66080049248626f47fedfc446f457ffa0444a457ff80
  | 2, 6 => 0x70741f92494666f47ffffc666f42ffb7c666f47ffffc666e47fffdc666e47fffdc666f07ff6fc666c07db6dc
  | 2, 7 => 0x775b7f7fffb774a557ffca772f12ff27e77193e79e7b667f6fffffd227f6afe97d75777fffff771753ff3cf7
  | 2, 8 => 0x80f40f9249480f4080000080800000000777f7ffffff777f7ffffff777f7ffffff777d3ffbeff776f57ffffe
  | 2, 9 => 0xf0c01512480f0a41292014f0901e10410f0801000000e0f40f92494c0f40d12480a0f40a9201490f41e10410
  | 2, 10 => 0xfbfc9f924def9f4bf92497f7f41fdb6def7f41fdb6def0f77fb6db5f0f41f92494f0f41800000f0e41792494
  | 2, 11 => 0xf0f41fd24d4f0f51fb24b4fefedf9e79cfefc9f9a69cfdf4ff93f97fdf49f93696f8f4ff92d95fbfdbf924ff
  | 2, 12 => 0xf0f41f9249491f53e71c7391913e71c7380f52820821f0f41ff3c94f0f41fd3494f0f41fb2c94f0f51ff24f4
  | 2, 13 => 0xf0f41fda494f0f61fb6494f1f53ff3cf7f1f53ff3cf7f1f41fd34d6f1913e71c73f1801041042f0f53fb2cb5
  | 2, 14 => 0xf2af12fe07cf2881048048f0ff1fb64b4f0fc1f92494a2ff0afe07ca2af02fe07c80ff0824020f0f61ffe494
  | 2, 15 => 0xf0f41f92494c4f64d7ff80c4c2457ff8080f64824900f3ff3fffcfff3fc1fdb4def2ff1ffe4fcf2fc1fda4dc
  | 3, 0 => 0xf5f41fdb6d6f0f77fb6db5f4f65ffff94f4f65ffff94f4f41fdb694f4c2557ff80f4801049200f0f65fb6d94
  | 3, 1 => 0x88dbe82492188cac02490088af80240208899a82082188888000000f6ff5fffffcf6fc1fdb6dcf5f77fffff7
  | 3, 2 => 0x88ffea34931eeffe9aebadddfffd25fa3bbfffaa497f8fffe86db6b88ffefb6db588ffe82492188fc8800000
  | 3, 3 => 0x9988904104298fffe34d3198fff82492188ffec75d2188ffe86592188ffec34d2188ffea7497188ffe864961
  | 3, 4 => 0x88ffe87e92188ffe86c92188ffe83692199fffe75d7399fff86596399dbfe75d739999be71c739999b861863
  | 3, 5 => 0xaaffeafe97daaffe86c969aaefc2fe97caabfaafe87daaaf82fe07caa888048048a8ffeab6935a8ffe824921
  | 3, 6 => 0xcc888049200c8ffed36da1c8ffe824921bbfffeffd7fbbfff86d96bbbaf92ff07ebb99be79c7baaffeafe97d
  | 3, 7 => 0xdddbfd7ffe3ddcad57ffc2dd99be79e73ccffed7ffa1ccffed7ffa1ccffe86db21ccdbed7ffa1cccac57ff80
  | 3, 8 => 0xeeffe86db69eeefc7ffffceecac57ffc8eeaf82ff27ce8ffefb6db5ddffff7fff3ddfff86db63dddbff7fff3
  | 3, 9 => 0xf8ffffb6db5f8fff824921f8fedfb6d94f8fdbfb2cb5f8fc9f92494f8889000000eeffefffffdeeffefffffd
  | 3, 10 => 0xff8897db6deff88904924afcfffffffb5fcfc9fdb694fafffffedfdfafc9fda4dcf9fffff7df7f9fc9fd34d6
  | 3, 11 => 0xff88945964aff89927927aff89906926aff88925925affeed1cf3ceffd8fd49fcbffbdbac927fff8bf06db6b
  | 3, 12 => 0xff8a906d24aff88905b24aff99be79e7bff99b869a6bff989e5965aff98984924aff889479e4aff889069a4a
  | 3, 13 => 0xffc8955b6caffc8904924affbfbeffe7fffaf92ff27effaf906d26affac92db25effac904924aff8a907f24a
  | 3, 14 => 0xffeed7fffdeffeed7fffdeffec97db6deffdbff7fffbffdbf86db6bffcad57ffcaffcad57ffcaffcad06db4a
  | 3, 15 => 0xfffedffffdefffedffffdeffff9fff6fefffdbffbefffffdbffbefffffc9fdb6defffc984924affefd7ffffe
  | 4, 0 => 0xffffffffffffffffd7ffebfffffaffb7ffffffe7df7bfffff86db6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 517 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 517 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 517 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 517 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 10 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 10 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 10 → Z 2 i = true := z2_b0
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
private theorem z3_c2 : span (Z 3) 6 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 70 → Z 3 i = true := span_ok z3_c2
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 70 → Z 3 i = true := range_split z3_m0_0 z3_b2
private theorem z3 : ∀ i, 0 ≤ i → i < 70 → Z 3 i = true := z3_m1_0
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
private theorem z4_c12 : span (Z 4) 27 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 411 → Z 4 i = true := span_ok z4_c12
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
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 411 → Z 4 i = true := range_split z4_m1_2 z4_b12
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 411 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4 : ∀ i, 0 ≤ i → i < 411 → Z 4 i = true := z4_m3_0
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
private theorem z5_c29 : span (Z 5) 7 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 935 → Z 5 i = true := span_ok z5_c29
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
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 935 → Z 5 i = true := range_split z5_b28 z5_b29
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
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 935 → Z 5 i = true := range_split z5_m1_6 z5_m0_14
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 935 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 935 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5 : ∀ i, 0 ≤ i → i < 935 → Z 5 i = true := z5_m4_0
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
private theorem z6_c19 : span (Z 6) 31 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 639 → Z 6 i = true := span_ok z6_c19
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 639 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 639 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 639 → Z 6 i = true := range_split z6_m3_0 z6_m1_4
private theorem z6 : ∀ i, 0 ≤ i → i < 639 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742969885850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969885850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742969885850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (10 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (10 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107981__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742969885850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742969885850624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107981__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107981__k10

theorem PEqualNP.Outside.V_meta_107981__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558985148769054496197793808384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107981__k10.Seven.upper, PEqualNP.Outside.V_meta_107981__k10.Seven.lower⟩
