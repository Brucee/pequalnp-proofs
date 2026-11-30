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

namespace PEqualNP.Outside.V_meta_113720__k11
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
def goal_63 : Nat := 0xfffffac0f0008000fffffac0f0008000fffffac0f0008000fffffac0f0008000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 38), (7, 15), (7, 39), (9, 41), (11, 15), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 48), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (32, 48), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 44), (40, 56), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [6, 7, 7, 9, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 40, 42, 42, 42]
def r2sG : List Nat := [38, 15, 39, 41, 15, 43, 28, 44, 15, 29, 45, 15, 30, 46, 48, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 48, 41, 49, 38, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53, 41, 44, 56, 43, 46, 58]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [14452952674348, 29867438450217, 29743238882844, 40780935466790, 29846116765481, 25469392791088, 15492570689564, 25439546126374, 38539365000719, 25405321455119, 14410323076636, 25447901178160, 14354487847183, 15492335412774, 15574007090988, 38599258809897, 14354404615695, 29837375183920, 14410322817039, 29786187901212, 46235559668009, 14393058862620, 38543744051471, 38539129267753, 25439546124582, 14393142751260, 46338622099238, 14393023606812, 15509834444815, 29786305539087, 14444364042025, 29747567143183, 14452802719529, 14474495921964, 40742446641196, 29837358799920, 25448135208998, 46295688358953, 40798113442096]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 129
  | 6 => 1443
  | 7 => 964
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe29b075131e7d74410988159
  | 5, 0 => 0x7d5c8a6c7bcffc4d7a4780057659f05b7477ff1070d733a170d6cc0a6fd783116b0a935f6998dc6667ed002b679a54826517036b650d2ee864be07b66272527a62531cc86199562c5fd9e9c25eb8651a5eb419c95ea551bc5e56b7345e50a0a45b0e66d857f66a2e57bccbeb56d8ebbd555c643253a2e3aa515079bc4f29cdb149a7125048ea7d8244f6aff53e400e9938c3bc4f38362414371b9e0236dbcc7e36c5f281365a8cac358995d23307fa4a30aabe1e30a7d7b42ba526642a15381927d7402126c5158124dc393f22e18eb5210111c11fcacef91f7507e51f44884e1f139f521622f349122c67b2054eca9a0524cb04030086590208b0e30093692f
  | 5, 1 => 0xfeaef001fd974dc2fcbe428af8ed028ff6b99ab4f5c30544f2f2f485f2f2dc26f0054e83e779228ee727e803e21c7e53e1528627df2b6513de8cd2b6de7fd883dde20b41db5f6b73db317c3ad769ce4bd70623b0d5a6a7dcd523541cd0d574bfd0bd6664cb3128d0ca8d105dca66f271ca0292c8c891423fc50eb80fc3158424c1d4d811bf0fff74bdb150cebd5515d8b7f6d93fb7d063b9b351db3db2cc4cb8b2bf59abb22d99f9b0b68054af500badadf6b195ab732be0aab4a7e2a905a175a84ab352a69f5c37a630d9d2a4d7fa81a446db679fe39cdc9d1a17a79b34535c95ba3ecf8bdfc32c8a88da658917e7a9819f48388189ade58091d2da7ff4a7a7
  | 5, 2 => 0xff21eb4c
  | 6, 0 => 0xbed97cd0bdbd5160bbe21310adffa400ad0faae0aa819660a3b9de909dde17509db0d9209534d29094735c209308a850917890a0903f87a08d010fd08cea77508c24c0a088fc13e0885999c087600ac0871fc6c084de90c084073f20809d43707ae848407753e17076544d30758d0c707441a2a06fc084b06b19df906aa42820667551905d132ca0578b830053de0eb04e74cd2045a31c5041fddb203f7a40b03b9e4ca03b7937403a46c02033d4fa7032c26c103210a5e031cb997028e06ff0276de4e025e5084020c917501dbd5b801d1a7a201cfc98501c033ac01b0da2c0180b827015e878b012dcb00011524d300d2cec20083fc0b0044de7a002290b3
  | 6, 1 => 0x15a70e4f156585c315231f5a1501900414e0b4fc14b67c2e14800fa2147ca2171478c2a51440bb0014390a6913a1ad8d135011bc133c75d6133622cf130681b1128f11a5128c7367127fcc1a126d6a0c1257206612529928116d304411647fb0112d956e10db8f9d10d19d0710b445041094c6c3108d6dfb10583fa81045747f1031b8821030e22410306e6210130d2d0ff7d9990fe1a8740fb6d44e0f812a900f4cb4460f3e842d0f3bf8150f1d4f220f1cc26f0eb3078d0eabf9e60e7a64700e77218f0e6fec5d0e62efad0e38b01a0e2208050e02c5120de031200dd920b80d8980780d5296360ce0e7820cb26ec30c9536490c8aade10c5b24f60c4cfba4
  | 6, 2 => 0x1f84781b1f64287e1f1d5d6b1f1467ed1f01a0ae1f0113411ef4fbe41ead63031eac8e6b1e9789061e94d6421e2da6641e19118e1df4908f1defd7a31dd579531dcb34721d9d3f6a1d5b138f1d41fc761d2ffa051c83fe771c7200081c4fd5821c1b380d1b793bd51b3c89961b2e92191b24770d1ab036231a8473661a7543dd1a577d011a26422919c2bfe61995accb19801457197777e0195fc4ba195bbb35193ed7f91939724f18f7901a18d2284318a8ff3f18a570001893254218587b7d184038d5180f632b180af29317b577ad17a4fc3a178dd1661762c25d17616bc0172fbdb5172c9edc16c82cb9169a44a5168a56a816764e0015e5469f15c7d8c5
  | 6, 3 => 0x2a24ac5929e98c4a29d6dfe129c38b6a2988b0dc29427218293ab390291d7b1628752437284665fe27f4bb4c27966615276f336c27651b752761067a274262f9271c0af9270e321a26d3986c26c3e2b626b7adad2686b2d4264d853d262f3b9c262c23dc25e88c322583c12225826ef3254d6443250324b124993a06247d35e92476c96f2468e730243361de23c36239239790b3239759de23844d18235f775322ff1e5d22bb2af42288623b227d7602224712a021f09a2a21d9f9f721c625b8215bed4a214fd5662146b70f20f4f61620ee334f20c051c8209e212c20422997203a2c2b2012dee11ffca32d1fe93cb01fcdac661fc70c141fa9db7a1f92d046
  | 6, 4 => 0x36a75b37369cb65335bd609135a464b83585f2f1355a6d10354ed709353ea5f834ce342b34c87da2346bedbe344a042034477e94343d7f8c343038db33d6d3073334e2be33266d19331d4d4f331a168c328f0b85327ceb59321213ce31edca9031d106d0315a4b08315202b630cbe07c308c36d7307af1013058c0653020e8262ff7279d2fd05fd62fbb95322f3f17542ea1ec212e6976b92e672da42e5ce8c32e4278472e30d4252e1bcde82dd3b0c72da6a7942d85d3ab2d80fbe62d1d0b902d15b2c82cd4fb9f2cc8467a2c8ca8e62c6fcbe02c07d9562bdc6d1a2ba593ef2b72a9082b2d316e2b0586a02ae931522ae09e972a5e4fbe2a561c562a4f95b9
  | 6, 5 => 0x459d13fb455665ca4509764244e3398c44d3bb3144b4c39744a5e0ed43c6392d43a44fc642decf6042a671fb41d0b38c411f39114114ea4140bcd0e140bba6ab40a88e5c40224196401fd58040174a3b3fa6ae2d3f6dc2573f4d2ac13ecf576d3e5889e93e3495853e2197f13e1d41e23e1787fc3e13f52c3e121ee63d5d806d3d40ee4f3d0964093cfe6f013ce31c9c3c9b23ae3c998df33c55f1333c22555c3ae911df3ae7d0a73ae393553ad0183e3a8ed1a33a3ec4f93a26f64339efcfc439d715a5395e6935395820513943636d3918baac38d81a4f3882791f381b167137afc7eb378c5ace37866f113758db663751054e37334e0e372947ae36fb7409
  | 6, 6 => 0x501631724fbb12c84fb1da9b4fa25b594f9097724f6cd6a04f5a5bb44f00383b4ea54b154ea3d3374e7817e84e36b7ce4def34be4ddd40bb4dce04254d8f04614d54c2514d5425494d4ed8184d093abf4d0522bd4d0335ce4ce105324cc978274c7f6c6a4c0777b84bc75c214b86fea84b367c5a4b1775224aef72714ae52d904ad9fac64a9d18b04a9b0fa04a811f3f4a5bf5944a1021ad4a0e187849c2f1f649aa6efd49947c724979c319493630344919086e490a157348e048ae48dc2ce348cbcb90481a67fe47a9f97047a13865479e02204771761f4768e364476781d1476695b3472f1f1d46c276fb46c0106846aa366b469a772546061df845a6b8fc
  | 6, 7 => 0x5b0f21b05b0b15e75abdb0d15a9fccc95a82c9205a57b7e95a3ab9d05a3a7f6f5a05e05159ddaddf5951222e592bda1e590cf89558c3bd3f5890fe33581235c857936a2d577fa7ce577cfc8c57701574574da56b56b8adc256934c7f5672e7af565f22df565d7727565d012155e6ae0255d024dc55b48776559bd297557ba261550abdec54daf3df54da633554d8d10d54d31b0054b5fefb54a15171549a0f155485cacc5448f617543736905415a57f53da739953d9e84553d94a1b53b3228f539b2a7153639fec535b9afd5346aa805307999252e5fe1d52e32a1152d83cd95295d8ff5205b3f851d9883e51c8501851042cd050f3d63550bd7cb6502fe964
  | 6, 8 => 0x664c1a9c6632b3ca662d86e865e581fb65acf12965a14d3b6581a16165722f026564cbee65489c2465382343652de1ac652973c36518378f6517036b64cf1649648dba396486675a64678459645365ba64506ced642fc3ac6403955063d49d4f63cc1f8063a95cdc63a192d263767e4c6354f84262d7517862c92c5362ac46246269df11624a6bf46205dfe961cb900d6191bb0f617e5c616176eefd615ffae8614757af61313ef861104d2d603938155ff46bb55ff120485fce5da45fc9a70c5fb4ab965f642c385f23304a5f17fec25e32b7215dd646e05dc0b3195d9d2f0e5d8b21915d06d9565c9ae3205c22b63d5b93656b5b4ba1255b4466685b419de1
  | 6, 9 => 0x733b9f89722597be7206a3bd71d8ab04716052ab715b5fcd71571922714e82a670e8ab1970caec667094df4c707e0a1770778bd6705b80cb704b9525701b844b6fbb97076f99c3356f8e87076f8047b06f6cfdc96f6bc4636f0136706ef81d4b6ea524106e9826c96e75901b6e67fb316e3f9ba66deeb5fd6de88ffb6db828076d72f58c6d4d3f276d07e3fc6ce63a986c6352d66be2a0816bdd55766ba5b0ff6b6be00d6b696c206b50fa1b6a937e0a6a77798b6a5b304c6a5b179069f51ea869a8d664692d3cc6692ce4c468f336c768d60ea468c940dd68955349689226fc68142456679aee0e67961ed3678ebb6b67593f52673af5f16680185866777169
  | 6, 10 => 0x7e203a277dfe098b7de4a6ad7dce46727dc90b447dc42c327d36d36a7cef36237ce4607a7cb2d9547c8c76107c696c817c61a3407c4f83617c0c76ca7c0231e97bac2ddb7b78f9ed7b370d257b0a09c87ae098ff7abafbee7a8400097a2ddffc79fd4a7279dcfad579baccb279aceaf17950fec67926355a791436eb79105b5d78eaae9c78ca4b8378c8c111788e7a78788e6d497854bdc07848c61c782529a177c9e2ae775fc3917730f7cf76e3448f76dffcb676921639760d33a87601fb9d75f1962675c32baf75b4e7477599bfd4757b05b37546442575355c25752b526675033b5d74fd45bd74c1541f74b59e4e749da263746e26a7744e12567362fa85
  | 6, 11 => 0x882df5cc882bd40887a82b51878245b787613c02875c9fc48759805b874118d1871a62ca8719c60586ee53f2867d6375867d37978654e000864adbad861b183485eb5c1885d58be585bfb1f985add12885a6dfa2859f625c859c4fc98587a68e85266f5f84e89ce184d2c2e484bd147584a4658f846d7b4d846abfbb83cd53da83cd50778396663583661999833ea177833ccb0882f6ba2d82f63ec282e5648582b5cbb582435bd381f8d22381f7e2f181ebdfc581e036f781831c858115ff068114caad81029ce380bfad4480bf5fb2809fa5f58091d2da808bda1d8082700e802683fb8011cfdf7f8ce1837ee97d907ec0d3d37e7129a27e685c9b7e5c28fa
  | 6, 12 => 0x9387f3139356fb89932c3d9a930eec589303805892f8097f92e3794a92d7056692c0287b92b15966923b4d4391fca3f391d02bb991a67efe918b802a91563981913376dd90f4a3c290dff35d90aa6d479067e28e90571a8c8fc3eaba8fc3e4568f867e048f7401858f5b1dec8f4780bc8f2c0d788f124cd18ee7445a8ebfe1518e8408d48e28d1bf8e03bf888de8cc398db529bc8d827fa68d7d9de38d5331338cde14a48cd781548c88fafd8c6bdf208c22ca0a8bcca44d8bbcd1228bb440378af03ffe8ad473e48a90f3578a3e9f4289e2b31789b7e9ab899ad29d899ab131896e7f658950959a8921a23c88c39c1988a54dd5888d19cd88659a438847cad2
  | 6, 13 => 0x9f15bd259efb798f9eccec0a9eb5cfe19eaceaa39e7a808a9e687bc49e2917319d704a089d6fc8f59d5ddd8e9d5202199d07c8ca9d0371499d0005a59ce920829cd3274e9c79a0d59c64f7779c3e1d799b947de49b718e509b5960639aafbc649a91fdfd9a6ec14d9a11fa2699b5081e996f2f4d9955506a9941429c993d5a9198f8281698bfbc0898594b849838bfd697eb23e597cf08c6978fe3ee974fb823972b49bc969b27b3969ade58967d50c8964765fe961a901395f2c4f695c8481a957a51329569885d956870619545b3bd952d84f894d8496294b6fe41949861fc945f04c8945ed843944c28d9944591dc9432c46194281a8693e3dbb193888967
  | 6, 14 => 0xa9f65c2ca9f38682a9b615bea9a56cb1a91c932fa9169de4a8e18891a84515efa83ba401a7cb79e9a7af5e17a791a954a7876473a76714d6a74832bda7402b2ea7362f47a70a29ada6fe2c77a6f588d3a6f54e85a6d91a4fa6cf7934a6c6e40fa6b04f5ba69a755ea659fc6ba6402e78a60e9a5ba5eca2d3a5bcd138a59e82b9a5894032a5860be7a582e753a52d92a2a4e5bc20a46cdf88a42185e1a413ad02a3a4d841a3a2a797a35f9fd5a2875fbea2845312a2822732a25d8f3aa258083ca252df2ba1550e8fa138dcc6a137312ea120cef4a109bfc6a0ebf3a6a0c0e1c5a05598a7a04686a99fd10f1d9f90bdbe9f900f289f7e838f9f5d440c9f4c8d88
  | 6, 15 => 0xb53e01f7b4de47eeb4cb32d2b4568036b4368c92b4124c57b3d2d00eb319ff4bb310aa4eb2f9fbd7b2e55436b2cad819b2ac420db22aedb1b20295ffb1f9c332b1d4294db1acf4cfb18b9d34b184f7d2b1072594b0c28d96b0b05f53b0acfa08b092d712b0819fafb07b80feb04949e8b043c4f8b03c4668b01037e0af8d2de0af546144af399e33af18d220aebf4213ae761a3eae2ec3cbae1a46bfade3b66aadd15b64ad5e3b4dad20a9c4acf202e9accb47d3acbe1082acb904a5ac9c265eac87f557ac44923cac0ec2d1abdffac9abcfc589ab89a2ccab6ed3deab6263abab455871ab31f666ab0ef50fab0ef098aad92bafaabbbd70aa8b4e93aa2b33c7
  | 6, 16 => 0xc20ef12ac20b2c20c1a20377c183ea12c17e67d8c14a5b8ec1373910c107291bc0fb0f87c094a830c07d2ccfc018e7bdc003e921bfbd9318bf17dff2be934fb4be70358cbe4b7f02be33f1f2be1a6529bde87088bddaf57fbdd5d4e5bdb150cebd5796cdbd1e8435bd058c1fbcbad3a3bca2df68bc73d320bc0d4457bc094b10bb9e01f2bb1d02e4bae1668cbae11e44baca3eaaba98ebccba5e10acba5b6c0cba3f65f1b9f80dc2b9cb3344b9ae9075b9829e9cb942d370b8d98466b8c2e8eab80a1764b7ed4b8fb7d870d8b7cc6bbeb7b29f24b755253db74203acb72f1013b709cdf7b68a4ec4b6149ba4b6043ba0b5dd9537b5a724e5b587f407b5777071
  | 6, 17 => 0xcd380d04cd03c5cbccf475fccce1b1b3ccd6a789cc5fb16fcc5a1f5acc189842cbd0e412cb7d45eacb72cf32cb6d6a53cb521ba7cb386321caf4afa6ca9bbd7dca6bfb37ca30b0e2c9dcccb0c946554fc937efe0c8fd91fbc8f46d55c8e55ee7c8e3bbe5c8d75c1bc861adecc7af48afc7af3e81c7a76919c77e12b3c71c2625c719b06ec6e5a80bc6afe9e5c69b0de9c652b378c61e8356c619f812c606effbc5cbebe2c59c8622c5938cacc56ca22bc5558a40c5201febc4e4b0cdc4cec32ec4b9b3dbc49133a3c4573584c444b9b7c441f0d2c42541b4c3d57869c396df4cc386462ec36477bcc33d36f0c2e24138c2d4eaadc2a39d95c28fa7b2c243841e
  | 6, 18 => 0xd7a547b1d794942dd7884408d775e161d75d32d1d70c055fd6e942bbd6c33523d6b80a9dd643a811d634f047d5c70b38d5620d4dd5218509d4fd6b31d48eede0d46c1991d43533c4d3fa2926d3edf5f9d3dd6a0ad3ca4879d3b30d2cd38e1a40d31c6b01d312589bd308298fd3011eefd2ce36d3d2a19f05d29ce071d26e1e55d2534c70d24ecfdcd24421bfd2422f7ad1ffb53ed1e0eaddd1d895e8d1729d00d15bca1bd1348cf6d123383dd102c2cfd0f25353d0ef8261d069b8bfd04f4769d046bf35d03ea55ecfee193acf85801dcf6faa1dcf4ab913ce9abd74ce7d85b8ce48c8dfce1e4839cdfd96b0cdd158b1cdc5c0efcd974070cd9594b8cd6f5d7c
  | 6, 19 => 0xe46f7484e438bf1ee429a8c2e4098050e33301d0e31f9a58e3120e08e2cd9d63e2a6c823e29091b2e24d63abe21c3aa4e2044deee1e09a37e1cd63ace1933521e12d3c39e12b4448e1091038e0d059afe047c9dbe0015e6edf580298df4bc824df147c1edf0a453fdecbc8ebdec2fc49ddecb329ddeb6015ddb835e9dd9afd6fdd7a362cdd780f48dd2e1100dcaa4c93dca9a128dc8c2deedc509933dc3b3906dc331ca6dc078996db8b834bdb15c103db0cbae0db0ba4e8db0a85eadae18d5dda80909dda45ffc3da02cdbed9fc28ebd9e6d6b2d976d804d8f6c28dd8e398f2d8af0c8ed8997d34d88ea7e8d84718c9d801cf71d7ecf578d7e3e868d7b0afd5
  | 6, 20 => 0xee692faaee484ac1ee2db70dee114960ee086729edfae1cdedef1a14eddb387eedd0674eedc88810ed559ca8ed28660eed1ce0b4ecf0a546ece17093ecd78c36ecbb064bec765e07ec696376ec661b39ec50413cec1fc9b0ebedbbdfeba47f2aeb955f74eb735b7feb6d7619eb15121beaead4afead0603cea9b73f1ea0a409de9f56816e9eff5dce9d7ef69e9cf6fdfe945fffbe8ee5800e8e2d05ee8423647e83d2b9ce83816a5e832a85be788c630e7661684e73ffacae724024ae6fa9990e6ea679ae6c6a498e6a3e1f4e689cb6ce65b3ebbe64b1fa1e632b7aee5c296c6e59f57d4e598f35be572c578e546899ce507d126e5006501e4dc4e10e47faa4a
  | 6, 21 => 0xfa80feb0fa407ab6f9d7541af997eb12f98ed192f945cee0f8ce71c0f8c33da4f821d21ff813c818f7f7cad5f7a21915f794ffadf786a4aaf75d6678f72fdda0f71b9671f719df12f6846db8f66a53faf6561caff633852ff61a9dc8f5f479e0f58341b2f582fd0ff5392904f50128d5f4ac2c9af48d1ed8f486283cf427506cf3ff4591f3a89d57f37dea94f3521ca4f2ef1263f2ecd598f251f23cf208b645f19d343af17add24f1569b54f118a607f0fdf4d9f0db1644f0d3738cf0c0b67ef0ad81f3f0411a71f0354225f02f1c02f023e901f0223d49f01e1440f0026914efeea7d8efe763c3efd04255efbc91e9ef990b2bef5806eaeed23d48ee70bfd5
  | 6, 22 => 0xfffbb9aaffe9bb3bffbed04cffacf1c7ff6cf4caff63f199ff62afe9ff5c2858ff36f524fee8feb7fed977edfe3526a8fe26e8d5fe1b79eefe182bdcfe0d5df0fe08e54afdfeadd5fdcb1dccfdb58106fd996371fd230ba4fcf7cf8afcd77fedfc7258b5fc20ba72fc194883fc0ae075fc0381f8fbeef878fbc231b3fb88ff90fb7326b3fb3bb51ffaef3f90
  | 7, 0 => 0xefed3900ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbe21310bbdcae60b8506bb0b657f9e0ad3837a0ac395b80ab417a50a4423ee0a3b9de90a3766280a2d9449092efea20916179c090f95ba089f33cb0889bb03086460ee084bb7c307fa652907ca88f7072cc772071954df06fc084b06edc883068b8800065f23a3065beee505fd5b9805c16e280580a2f7053de0eb05165154050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b9e4ca027df79d024753ff020c91750143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee00472e260028900600276699
  | 7, 1 => 0x2061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fcf65a71fcdac661face0891f656e7a1e268b4a1dc4750a1d96888e1d919b581d2c03951c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a9ea57e1a8c5d501a3cac2519a03eb41995accb18fbccf418d2284318723762184038d51824b7dc16be2ba416a993be1660a9ab14d5f4d614ba503714b33fef148099ea14791392145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456271032ba230f1d4f220f13f97e
  | 7, 2 => 0x302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd41b8d2dd3b0c72da2f9af2d85d3ab2d15b2c82cec9af42c7a8afd2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd72783a8672777f9d2271c0af926e9630d269d98d625f1c52f2527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca233e2fb222e70b582284770822641004224712a021fac65c21bd913e216e0155216351582151742e20e67c2620c46e7420bdcc17
  | 7, 3 => 0x3f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a90ed8d3a46a2a23a2c9a1339a906a338ed936338d81a4f3882791f3800e7bd37f376e33751054e3728610b3726a6e3369da7503686c9cc35ee7aef35a0434c35847f2a3542839334c92e343499b06f33cfe40333c0338b33ab47e93380075e337bd49d33645858331a168c32f0feb832e91e7332dbd398328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc30f9371a30da0ebd30cbe07c30ad9865307af1013058c065303dcaf1
  | 7, 4 => 0x4f161cee4e81372a4e0075444def34be4dbd02604d94237d4cf333df4ce293504c7f67984c2c42b44c0b7e384c06b8254bb7b2f94b4314be4a73a3844a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6496505ac4926913c4919086e490ff18948f3301948509f2348476cbe4844a42a47cd49bb47b89e9c479702754769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed0453133a94509764245061d5f44f56578445a49b8443626984421c37643839dd5437ad2c4435117054318d0d442d74538425fb333425f623e422a5d5741d1bbf6416bc30e4114ea4140cf7f42405b27603ffd25853fcbe0843faa0f86
  | 7, 5 => 0x603a407f600317915fa7d13f5ee98ae25ea5d7675e3d3ec55e32b7215e23e5ff5e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359e8706d598009fc591f854a58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005474257c5404d90853d9c15753c9293d5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc5063bd81505828d05040efe95004196a4fed32064f3a9b63
  | 7, 6 => 0x72b011097220167d720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6e86f1a16e69b79a6e67fb316e1475e36d2c97716bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a10869769f51ea8698ccbd569312ed5685cfb2867e78b16672bcafc66846b48668268046645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b1cc9d65a14d3b65440bea6513560f64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a624424396222d9da61e3275261ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f60507374
  | 7, 7 => 0x8438049883cd53da83b40fc983673d73831a15d582f63ec282859975823479d081e3a36a81e036f781c9af7b81752d298115ff0680a0c4e6804e352d800c08e37f29db1a7f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027acd31b57a6335f07a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f578247a4177c869c377a4d5ec7778a69a7733446677161f99765bb5537634d98b75a50a60758f9198754f335c753e177d75033b5d73c9d6b4734110bf733b9f897333f1ae
  | 7, 8 => 0x96d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c894281a8693dd017f93d864889387f3139306df0193002bab92b15966922d4f2d9224dfdb91a67efe9167163a91201bea90ec1f3a904ea41b901a8c90900c538b8f8d75078f8d1c798f4780bc8eb607618de180848dc45a808d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8bbdd7668bbcd1228b5ee6068b5e8acf8af4ea418a3e9f4289b7e9ab899b077d898ed1d7896d46be88a54dd588a158da884a1a7e87d0b47b871e73af871cce66871a62ca868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f58
  | 7, 9 => 0xa835d4b7a7e72ad3a77d2f0ea6e9585ba659fc6ba5bbe715a582e753a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a79fa82ea49f7e838f9f58456f9f47bbb29f15bd259e7a808a9e70e56c9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d2d330c9cd679fa9cc9eb919cb62c479c172ec79be0d8e19b4019af9afd85b69acb4d9c9ab8b7ce9a8677eb9a8478e99a26709e9a14481b99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff498a7e003983672d69831b2f1978f8c239716e5d6
  | 7, 10 => 0xbb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab7f033fdb7d43899b7760c77b756617ab74b3e38b74203acb6d677fbb6c4d658b69ef75fb645ef01b6149ba4b5777071b511a1d5b43a8cbdb4368c92b3f83c3eb3df80e7b32ec8b4b20d9da0b1928328b17e4e9cb151fdb6b0d55eebb07b80feb030705fb01eb719b01037e0afa94676af969bdaaed44ea8aec04cbbae9f33ceae9abaf8ae7dab5fadeb8e97ade3b66aadbee75dad8192d2ad78ba00ad4d1a65acfc9db3acfa5fb3acbe1082abd1ce00abadfb45ab083cc7aaca9169aab824efaaa2ac27aa427bafa98c50e3a9578f43a9399454a9219e7ba9050f13
  | 7, 11 => 0xcbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca9bbd7dca472c2aca3c7572ca33a57dc927175ac9202378c85a12cdc8261d77c82357bdc74e1866c74069bcc730abb0c71353fdc60e06e4c5dfd410c5c1d921c54f379bc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec3b2fe71c39557abc34a5386c33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc003e921bfd79ce2bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc434c84bc2d8309bc1b571dbbd0007fbb8024b6
  | 7, 12 => 0xdbfc72eadbf59c9cdbacb6aadbab524fdb8b834bdb44c7a0db399693db0cbae0dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d866a9d9d801bec7d70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d52d5ae1d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d2d8c274d29d4c98d29ce071d1fce127d1f178f1d1729d00d14559c6d08c09add04f4769d04b8feecfcea77fcfab6502cf14380ccec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccdf37e53cd974070cd9594b8cd5739facd44cd80cd28d144cc576b08cc42b533
  | 7, 13 => 0xee0a67aded80b709ed66da21ed559ca8eced04d8ec8750edebfb57f7ebedbbdfeb734685eae4bbcbeaddbe6fea0da6b3e9e711a8e9bd5441e97a4e34e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee758e99fe6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae56514f8e4bbaa12e4716d0fe3b8f07de334c597e27d7739e26f020fe26bf825e194e30de1933521e16a1d4de15485dbe1470e65e12d3c39e1077c27e0015e6edf033558deee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560
  | 7, 14 => 0xffc22430ffbd0a64ff7b92f2ff63f199fe6ceccffdb58106fd53b015fcf7cf8afcd77fedfc3620f5fc20ba72fc0ae075fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa8d6fedfa42ca62fa0265aef9bc3353f978b0ddf9771726f91bc0fbf8e49492f8d00aecf85d6e15f80d7f7af7f7cad5f7d55f41f78bea83f76d0a1af6dedd7af6a2d07af672b767f65560c0f62e76c6f5013eedf50128d5f4f42780f4b826c9f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9f0026914efea776eefa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8
  | 7, 15 => 0xfffbb9aafffb26d5ffe9bb3bffd2a1d6
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x30300000303000000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xaa000000aa00000055ff000055ff00005555555555550000555500005555000055000000550000003f3f00003f3f00003333333333330000333300003333
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000c0c00000c0c00000aaaaaaaaaaaa0000aaaa0000aaaa
  | 0, 4 => 0xffffffff00000000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xaa00aa00aa00aa00555555005555550055005500550055003333330033333300330033333333330033003300330033000f000f000f000f0000ffffffffffff
  | 0, 6 => 0xff00ff0000000000ff000000ff000000fa00fa00fa00fa00f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa
  | 0, 7 => 0xffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff00ff00ffffffffff00ff00ffff00ff0000ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000f0
  | 0, 8 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a05ff05ff05ff05ff05055555050555550505050555555555050505050505050503033333030333330303030303030303
  | 0, 9 => 0xf0f0f0f0f000f000f0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa
  | 0, 10 => 0xf3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f
  | 0, 11 => 0x131313131313131311551155115511551111ffff1111ffff1111555511115555111133331111333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 12 => 0x3333303033333030333300003333000033303330333033303300330033003300323232323232323230303030303030302222aaaa2222aaaa2222222222222222
  | 0, 13 => 0x333333333f3f3f3f3333333333ff33ff333333333333333333333333333300003333333333003300333333333030303033333333222222223333333300000000
  | 0, 14 => 0x333f333f333f333f3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f33333333ffffffff33333333cccccccc3333333377777777
  | 0, 15 => 0x4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377
  | 1, 0 => 0x55555555444444445555555500000000555555005555550055550000555500005550555055505550554455445544554455005500550055005050505050505050
  | 1, 1 => 0x55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff5555555555555555555555555555000055555555550055005555555550505050
  | 1, 2 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa5555777755557777555555ff555555ff55555555ffffffff
  | 1, 3 => 0x80808080808080807777ffff7777ffff777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 4 => 0x8a8a8a8a8a8a8a8a88cc88cc88cc88cc8888cccc8888cccc8888aaaa8888aaaa8888888888888888888888880000000088880000888800008800880088008800
  | 1, 5 => 0xa8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0009999999999999999
  | 1, 6 => 0xaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00a000a000aa00aa0088008800aa00aa0000000000aa000000aa000000
  | 1, 7 => 0xaaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22
  | 1, 8 => 0xaaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0
  | 1, 9 => 0xaaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaa0a0aaaaa0a0
  | 1, 10 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa80808080
  | 1, 11 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 1, 12 => 0xaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbb
  | 1, 13 => 0xbbbb3333bbbb3333babababababababaafafafafafafafafafafaaaaafafaaaaaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafa
  | 1, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c000c000c0c0c0c080808080c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbaaaabbbbaaaa
  | 1, 15 => 0xc8c8c8c888888888c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0cccccccc
  | 2, 0 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0
  | 2, 1 => 0xcccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0c0c0ccc0c0c0
  | 2, 2 => 0xcccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0c0c0c0c0cccc8888cccc8888
  | 2, 3 => 0xcccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888cccccccc88008800cccccccc80808080cccccccc33333333
  | 2, 4 => 0xccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88
  | 2, 5 => 0xccffccccccffcccccccfcccfcccfcccfccccffffccccffffcccccfcfcccccfcfccccccccffffffffccccccccffffccccccccccccddddddddcccccccccfcfcfcf
  | 2, 6 => 0xddccddccddccddcccfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcccfcccfcccfcccececececececececdcdcdcdcdcdcdcdccffccffccffccff
  | 2, 7 => 0xeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0ddddddddddddddddddddccccddddccccdddd5555dddd5555
  | 2, 8 => 0xeeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00aa00ee00aa00ececececececececececccccececcccceaeaeaeaeaeaeaea
  | 2, 9 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccc
  | 2, 10 => 0xf000f0f0f000f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 11 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0f0c0f0c0f000f000f0c0f0c0c0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000ff00f000ff00
  | 2, 12 => 0xf0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f03030f0f03030f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0
  | 2, 13 => 0xf0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0c0c0f0f0f000f0f0f000
  | 2, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0
  | 2, 15 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f0fff0fff0fff0fff0fff0f0f0fff0f0f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0f0ffffffff
  | 3, 0 => 0xfa00fa00fa00aa00fa00fa00f000f000fa00fa00aa00aa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555
  | 3, 1 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0faf0aa00aa00faf0aa00faf0aa00faaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00
  | 3, 2 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafac8c8fafac8c8fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 3, 3 => 0xfcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0
  | 3, 4 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000
  | 3, 5 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefeccccfefeccccfefeaaaafefeaaaafe00fe00fe00fe00fcfcfcfcfcfcfcfc
  | 3, 6 => 0xff00ff0000000000ff00fa00ff00fa00ff00fa00ff00aa00ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00aa00aa00ff005500ff005500
  | 3, 7 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 8 => 0xff05ff05ff05ff05ff00ffffff00ffffff00ff00ffffffffff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 9 => 0xff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff00ff0fff00
  | 3, 10 => 0xffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88
  | 3, 11 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaa
  | 3, 12 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000
  | 3, 13 => 0xfff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeccccffeeccccffeeaaaaffeeaaaaffccffccffccffccffccffccffccccccffccffccff00ff00
  | 3, 14 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0ccc0fff0ccc0
  | 3, 15 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffcccccfffcccccfffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00
  | 4, 0 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000f0000000ffff0000cccc0000ffff0000aaaa0000
  | 4, 1 => 0xffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 4, 2 => 0xffff555555555555ffff5500ffff5500ffff3f3fffff3f3fffff3333ffff3333ffff333333333333ffff3030ffff3030ffff0f0fffff0f0fffff0f0f0f0f0f0f
  | 4, 3 => 0xffffaa00ffff0000ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff8800ffff8800ffff8080ffff8080ffff55ffffff55ffffff5555ffff5555
  | 4, 4 => 0xffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffff8800
  | 4, 5 => 0xffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0
  | 4, 6 => 0xffffcc00ffffcc00ffffc8c8ffffc8c8ffffc0c0ffffc0c0ffffc0c0ffff8080ffffc0c0ffff0000ffffc0c0c0c0c0c0ffffaaffffffaaffffffaaaaffffaaaa
  | 4, 7 => 0xffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffccc0ffffccc0
  | 4, 8 => 0xffffeeeeffffeeeeffffcfcfffffcfcfffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffff8888ffffccccffff0000ffffccccffcccccc
  | 4, 9 => 0xfffffafaaaaaaaaafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 10 => 0xffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafaffffaaaa
  | 4, 11 => 0xffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffccffffccccffffffccccccccccffffffcc00000000
  | 4, 12 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff5555ffffffffffff55555555ffffffff3333ffffffffffff33333333ffffffff0f0f0f0fffffffff00ff00ff
  | 4, 13 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00
  | 4, 14 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x97a2159d56497a3588556497a356c9564
  | 5, 0, 0 => 0x25e829763747950025e829ba57cdd50025e829875d92650025e955b25d92650025e70d76498c650025e829c35d89c50023f829b75d8dd50025e82959498dd50025e829c35d8a8592a0a6dd56498dd60025e829563dcca50025e8298d5592650025e829c3498ae50025e829c34989a50020a6e176498dd50025e952458c1765
  | 5, 0, 1 => 0x97a358c1c36dd7660025e829263745850025e829562d07d50025e70d7649893500239829c15d8dd50025e8299b3dcb450025e829885d91b50025e558f72d02450025e8d60a558b450025e8d5c35d94d50025e829b2558f750025e829563dc9850025e8d5d470d7650025e885c35d96750025e869c35d94050025e881c35d9265
  | 5, 0, 2 => 0x25e70d63498dd50025e916215d95650020a70d763747150025e915c35d81650025e8295f410be50025e8d5c36c9765001c35d9263742750025e8d1c35d8dd50025e95a456c97650025e829e76c97650025e5d9263743e50025e8860a558f7500245885c35d80a50025e829c357cd250025e6bd76498dd50025e70d76374755
  | 5, 0, 3 => 0x25e829c35a4dd50025e8295642cb450025e931c359cdd50020a70d764988f5002066dd6f498dd5002358c1c35d80a597a45885c35d96b60025e885e370d7650025e829b55d92650025e829863dcdd50025e8d5c36497650025c82956498dd50025e9162170d7650025e829dd558dd50025e8295642cc250025e8c1c35d8125
  | 5, 0, 4 => 0x25e829c33ecdd50025e829563dcc250025e885c35d94f50025e885c35d94850025e8d5c35c8dd50025e829c3578dd50025e8d63070c50500228829c35ad2650025e8295a3dcb450025e8c1c35d93e5002066dd7647cdd50025e829883dcac50025e9162170c5050025e829b257d2650025e8d63070d7650025e8d62170d765
  | 5, 0, 5 => 0x25e829563f4b450024a829bc498dd50025e829563dcb4500224829c35cd2650025e829885b52650027b9524b498dd50024e829c3595265002036f16b498dd50025e828f72d05950025e92e458c1c350020a5d9263743b50020a70d76460dd50020a558f72d00a5001ff70d76498dd50025e8295f410b450025e82976418dd5
  | 5, 0, 6 => 0x25e9162370d765002538296f498dd50025e8d5c35d93d50025e70d263745550025e8295d498b4597a30829dd70d7660025e915c35d947500258829b35d8dd50025e82988404ac50025e8d63070d5650025e8e23070d7650025e8d5c35d81450025e82956448b450025e885bf5d92650025e829c33747c50020a70d76498cf5
  | 5, 0, 7 => 0x20370d6b498d450025e8d6305d83950020a70d6c498dd50025e885c35d81050025e86dc35d94a50025e829c365d6750020a70d263745250025e829764989750025e829563dcba50025e82967558b450025e70d7643cdd50025e916215d83950025e82976498b950025e885c36897650025e9363070d67594e0a5ad56498dd6
  | 5, 0, 8 => 0x25e8298859cdd5
  | 6, 0, 0 => 0x25e829c36a1673758009ce4a829c3498dd60025e829bc5d926375a7197a45829c35d8dd70026a829c35d8cd1b5800979ea5d9043742460025e829765592630980097a0a70d76498c160025e829885d8dd1b580097a3070d763146d697a568296b55926375c0097a0a70d76498b360020a5d92637439029800979c35d9053742460025e8c1c35d86d09180097a0a70d764f4f76
  | 6, 0, 1 => 0x97a4d829b755926375c0097a0a70da25d88b60025e951ae5d92637580097a0a70d76498c260025e915c35d88b09180097a0a7a9b35d8dd60025e8c20a5d86d0e580097a0a70d76498ee60025e91630829c35d9a5e819c35d96b498dd70025e916307f9c35d980097a0a7a5c35d8dd60025e8ee0a70cdd14180097a0a70d763b86260025e91621829c35d980097a4b8c20a70d266
  | 6, 0, 2 => 0x25e9160a5d88b0e580097a0a70d9d5d8dd6001c35d9260901802980097a0a78dc33745060025e70d76448dd09180097a59829c35d8dd60025e82976558f72d180097a0a70d763746960025e70d763dc24061a7197a0a70d6f498dd70025e829c35d92639d80097a0a70d764f8dd60025e80d76498dd0e58009de0a6dd76498dd60025e829c3581263758009aa0a70d965d9266
  | 6, 0, 3 => 0x25e8960a70d761b5800979c35d8dd1882460025e829c35d8f72d180097a36829c35d8dd60025e70d764989809180097a566b976498b460025e829c35d8dd1f580097a0a70cb41b45060020a70d5f498dd02980097a30829c35bd2660027b951fe5d92637580097a3b8c20a70d7660020a5d956498b402980097a0a70d5f3dcdd60025e829c35d9263a5800979c35d926374236
  | 6, 0, 4 => 0x9c65e809c35d926375c0097a3370d763dcdd60025e829f170d2637580097a565d9263743f60024e8c20a70d76499800979c35d8dd0901a60025e82976498b416580097a0a5d9263ac2f60025e70d9a498ac091800979c36c9764982460025e829c35d94c499800979c35d9263742460020a70d76498b402980097a0a79dc33745060025e829c35d93722d80097a0a5d912374396
  | 6, 0, 5 => 0x25e8297c3dcdd0e580097a0a70d3622c5060025e829f955926309800829c35d9262040a60025e9162170d7637580097a0a70d763f4b460025e82976374620e580097a0a769763dcb460025e829c35d92639980097a5681976498dd60025e829c35d8f720580097a0a70d7622c6d697a0a70d76498b4275c0097a0a7a95f410dd60025e82976498980e580097a30829e370d766
  | 6, 0, 6 => 0x25e8c20a79dc35d9800829c35d94f3740a60025e5d9262d03909180097a0a70d763dcd060025e829c35d92737580097a1870d764988460025e829ea5d9042d180097a0a669262b03960025e829b25d9260e58009ba0a799c35d8dd69ca5e829c35d8f7375c0097a0a70d764f52660025e829c35d93237580097a0a5d9263743960020a76976498b402980097a2d829c35d9266
  | 6, 0, 7 => 0x25e95a458c1c35d980097a0a70d764d0dd60025e829c05d92637580097a0a72dc35d8dd60025e829c35bcf637580097a1170d263744d60025e819c3498dd14180097a0a70d7649848600218829c35d926029a5e829c35d9263748a70025e829d65d9262d180097a18829c35d8f7697a0a7cdc35d926375c00979c35d8f93742460025e88a0a70d7649980097a0370d76498b46
  | 6, 0, 8 => 0x25e70d764982406180097a0a70d76448b4697a0a70d6f498dd1b5c0097a0a70d76498ad60025e7e556498dd09180097a4d8c1c358926697a53829c35d8f7375c00829c365d764980a60025e829b75bd2637580097a0a70d76498a460025e87dc35d926375800979c3649764982460025e829c365d763dda5e829c35d9263749970025e9161d70d763758009ee257f9c35d9266
  | 6, 0, 9 => 0x25e829763dceb0e58009c9fe70d76498dd60025e829d15d9262d180097a0a70d5f498dd6001c3498dd1402402980097a378c1c35d92660025e829c347cdd14180097a0a70d76544a360025e829c75d92637580099e0a70d76498cd60027b7f9c35d92622d80097a0a5d956498b460025e70cf7374500918009920a70d764988660025e8d60a70cdd14180097a0a5d926374456
  | 6, 0, 10 => 0x20a70d763dc8b02980097a0a70d763747060020a498dd1403902980097a0a70d763dcd260025e829df5d8f237580097a0a3dcdd1403960025e829c34985005180097a0a70d76498b460025e829764983906180097a0a70d762d062697a45829c35d8dd1d9c0082976498eb0e40a60025e8f60a70d7637580097a0a70d763586d60025e8c20670d7649980097a0a64976498396
  | 6, 0, 11 => 0x23070d764982402980097a30829c35d91f60025e829c3678f737580097a0a70cdd1f46260025e8cdc35d92637580097a45829c35d8cb60025e829c35d8d41b580097a3070d763dc2460025482976498dd02980097a358c20a70d7660025e829bc498dd14180097a1b70d76498dd60020a70d76498d202980097a45829c35d8be60025e82956498f72d180097a54829763dcdd6
  | 6, 0, 12 => 0x25e829c35d12637580097a0a70d983dcdd697a0a79dc35d8dd1b5c0097a0470d76498dd60025e829c35d948375800829885d9263740a60023070d76498c502980097a458c20a70c5060026a829c35d8f733580097a0a76976498b460025e829c25d92637580097a0a621763dcdd60025e829c35d92620580097a3070d763dcc560025e829c35d92621d80097a0a70d7622c106
  | 6, 0, 13 => 0x97a538297655926375c0097a0a70d855d92660025e8620a70d7649980097a0a70d763742b60025e829c95d9262d180097a0a70d76498bc600277829b7498dd1418008c20a5d9260e40a60025e829c35d926341a7197a0a6f176498dd70025e8c20a5d8f70e580097a0a70d8e498dd60025e829c35d94f3758009ce30829c35ad2660025e96e0a6cd7637580097a0a70d26308506
  | 6, 0, 14 => 0x25e829c365d76499800979c35d9263ac2460025e8560a70d7637580097a0a70cdd1f45060025e829c35d92622180097a0a70d764988360020a70d76498e201580097a0a70d8c5d92660025e829c35d926361800979c35d9673742460025e829c35d94749980097a0a70d76498ce60025e829c35d9263a980097a0a70d76498df60025e8c20a6f17649980097a0a70d76498f06
  | 6, 0, 15 => 0x25e829c45d926375800829c35e1263740760025e829c35d94028d80097a0a5d967374396002778c20a6dd7649980097a0a70d263745760025e70d2637450091800829c3498b41400a60025e829c35d8f118180097a0a70cf72d05060025e829c35d911375800829c35d8dd06c0a697a0a799c35d8f7375c0097a0a70d7646ccd60025e829c36c57649980097a0a7e556498b46
  | 6, 1, 0 => 0x25e82926374500e580097a0a7e156498dd60025e8c20a70d761f5a53829c35d96b498dd70025e959ae5d92622d80099a0a70d76458dd60025e829c35c12637580097a0a70c8b1b45060025e8d63070d763758008960a70d764980a60025e829c36a97649980097a0a5d9263ac3960025e829c35d9263b180097a27829c35d92660025e8960a70d763dda5e9160a70d76374947
  | 6, 1, 1 => 0x25e91a0a70d7637580097a0a70d763fcdd60025e885c35d92631580097a3070d764982460025e885c35d92609180097a0a70d763746760025e9520a5d926375800829c35d92622c0a60025e88e0a70d7649980097a0a6d976498dd697a0a70d7647cdd1b5c0097a0a70d76498d260025e92e45829c337580097a0a70d763dc8b60025e5d8dd0e42406d80097a0a70d32374506
  | 6, 1, 2 => 0x25e829ea5d90422d80097a0a70d764981360025e92e3b829c337580097a30829764983960025e829c35d9262c980097a21829764983960025e829cc5d8dd19180097a0a70d343745060025e829c36697646d800829c35d90b3740a60025e8299a621262b18009aa0a70d76498cd60025e829c35d8dd18d80097a0a62176498dd60025e8c1c35d92631580097a0a5d926260816
  | 6, 1, 3 => 0x25e829c35d94e37580097a0a7d956498dd60027782976498dd0f180097a40819c35d8dd60025e829c35d9672d180097a0a559262d05060020a70d7646cdd02980097a10829c3498dd60025e80dc35d92622d800979c3498500901860025e9160a70d6f37580097a2a829c35d92660025e5d92622c3909180097a0a6d176498b460025e8c1d270d7649980097a0a63d56498b46
  | 6, 1, 4 => 0x25e829c35d91222d800829c35d9363740a60025e87a0a70d76499800979c35d8b40901b60025e829c35d8f735980097a0a70d262d05060026e829c35d91637580097a0a5f1263743460025e8c20a70176499a5e9160a70d6b558dd70025e9360370d2637580097a5482976498c960025e829c35d8dd06d80097a0a751c35d86d60020d70d76498dd02580097a0a70d763f08b6
  | 6, 1, 5 => 0x25e829c35d88b18980097a455d90e3743969c65e829c35d9262d1c0097a0a70d765346d60025e829da498b414180097a0a70d7654c9d60025e829c34988114180097a30829c357d2660025e829d370d7649980097a25829c35d92660025e829df5d9043758009f224829c35d92660025e829c36c17649980097a0a70d7649861697a54829765ad26375c00829c35d9263580a6
  | 6, 1, 6 => 0x97a0a771c35d8f7375c009ee5e8d5c35d8dd60025e829c9498b414180097a2170d76498b060025e829c3605764998009edfe70d763746d6001fe70d76498dd00180097a0a70d4f3745060025e829c35d8dd129800829c35d9263500a60025e829c35d8dd04580097a3e80dc35d8dd60025e829c35d92622d80097a0a70d76498bb60025e829c35d8f72e980097a0a70d763dcd46
  | 6, 1, 7 => 0x25e9160670d7637580097a0a70d76524dd60025e829c35d91b375a7697a0a70d76498b470025e8c20a70d7653d80097a31829764983960025e80dc35d926351800979c35d9013742460025e829c365d2614180097a0a70d7606c1860025e9364570d6237580097a0a70d763286d60020a70d76458dd00d80097a0a70d7642cdd697a0a70d76498dd1b1c0097a18829c3498506
  | 6, 1, 8 => 0x25e915c35d90e2d180097a0a70d9b3dcdd60026a97a0a6217649980097a0a5d9013743960025e829db70d7637580097a0a498eb1403960025e829c3498ec1418009ce0a70d6b474dd60025e8fa0a70d7637580097a4570d763741b60025e825c35d926375800979c3558f73742460025e8d60a70d5637580097a0a70d763746a60025e8e20a70d7637580097a19829c35d9266
  | 6, 1, 9 => 0x97a0a70d5f498dd1b5c00915c35d8dd0900a60025e829563dcdd0e5a5e94e30829c35d92670025e829c3498d214180097a0a6f176474dd60025e829c33dc8b14180097a0a70d76468b460025e829c35d926359a5e829c35d8f73748670025e70d76498be09180097a0a70d764989560025e829c35d93637580097a0a7e5564988b60025e82976498eb2d1800979c35d92d3741b6
  | 6, 1, 10 => 0x25e82976498be0e58009aa0a70d263345060025e829c35d8a31698009ce45829c35acdd60025e829c35dd2637580097a0a621263745060025e8c1c3498c51418009620a70d76498dd60025e91a0a70cdd14180097a0a7e55642cdd60025e8c1c349850091800829c3689763740a60025e819c35bd2637580097a0a5d958498dd60025e9520a498dd141800829c34988b1400a6
  | 6, 1, 11 => 0x25e829c35bd1f37580097a0a70d76498e560025e9160a6f17637580097a30829261403960025e829c35d8dd1cd80097a0a70d76498d760025e829c35d933375a5e829c35f976498dd70025e829a95d92637580097a0a70d76498ba600245829763743902980097a0a70d363dcdd60025e829c35d92635180097a0a70d7650d2660025e8ea0a70d7637580097a45829c35d8146
  | 6, 1, 12 => 0x25e8c21870d7649980097a0a70d76404b460025e829c36357649980097a0a70d6a498dd60025e8c20a6217649980097a566b9763746d60025e9160a70d763098009c20a70d76498dd60025e829c35d8dd0cd80097a0a70d76498d160025e70da83dcdd09180097a45781c35d8dd60025e821c35d92637580097a548c20a5d92660025e8c20a6d97649980097a0a70d764a0dd6
  | 6, 1, 13 => 0x26e829c3458dd14180097a0a70d563747d60025e829c35d94a281a5e829c35d96b4d8dd70020a70d763746d029800979c35d91d374246002779160a6dd7637580097a0a5d8fa3743960025e959d46b976499800829c35d95328c0a60025e851c35d8dd0918009ba0a70d763747260025e94a0a70d67375800979c35d90e3741060025e829c33745006d80097a0a5d926374386
  | 6, 1, 14 => 0x25e70d76498dd099a5e829c35d9263745e797a0a6f176498dd22dc0097a25829c34985060025e829c35d96722d80097a0a70d7d5d8dd60025e829c35d8dd1bd800829d470d764980a697a0a70d76498b41d9c0097a0a70d563dcb460025e829c357d262f9800829c34d8dd1400a60025e829c35d8dd0b180097a0a6a0f73743960025e829d470d763dd80097a0a70d76498306
  | 6, 1, 15 => 0x26e8c20a70d76459800979c35d88b0901b60025e5d8dd1b43909180097a0a70d2622c5060025e829c35d9263a180097a4570d7637424600277829b75bd263758009160a70d762d00a60025e9360a70d6737580097a30829c35d81b60025e829c35d92620980097a4b70d2637424698a0a70d76498dd1a1c0097a0a6f976498dd60025e82976474dd0e580097a1482976374396
  | 6, 2, 0 => 0x25e829ea5d8dd1e980097a0a70d764981760025e959ae5d926329a5e829c35d9263486d70025e9160a5d8dd0e58009edfe70d763dcdd60025e829c36257649980097a0a70d0b3745060025e936458c1c35d980097a4b8292637439698a5e829c35d8f7375c00829c35d94d4980a697a56931c35d926375c0097a0a70d76534f760025e80dc35d8dd1b580097a0a70da25d8dd6
  | 6, 2, 1 => 0x25e8c1c35d94b49980097a0a70d8f498ac60025e82976374a60e580097a0a70d764dcdd60025e829c346cdd141a7197a4d829c3498dd70025e829c36a0f72d18009ce0a70d263745360025e819c35d91f37580097a3070d764989460020a70d76498ca02980097a0a70d763dcca60025e829c36a0dd1f5800979c35bd263742460025e8edc35d8dd09180097a0a70d76498446
  | 6, 2, 2 => 0x25e829c35d8dd1b580097a51829c35952660025e8ae0a70d7649980097a0a70d76474b4697a0a70d76498dd1e1e4a829c36dd76498dd70025e829c35d95328d80097a14829c35d8b460025e8296f498dd0e580097a3b829763743960025e8c20a70d7642d8009de0a79db75d8dd60025e829c35d93849980097a0a70d363744960025e829c35d90837580097a0a70d762606d6
  | 6, 2, 3 => 0x25e829c35d92623980097a0a70d263585060025e829d470d7649980097a4570d760901860025e829c35d8dd1ad80097a0a70d363745060025e70d62498dd035a5e829c35d9262d09470025e829c3668ac1b5800829c35d8dd0400a60025e8297b498dd0e580097a0a70db25d86d60025e829c3689925d9800979e370d763742460000097a45885c35d9400829c35d926334046
  | 6, 2, 4 => 0x25e885c35d96249980097a0a70d764bcdd60025e79dc35d8dd09180097a0a78d763743960025e829d55d92637580097a4b829c3498b4697a0a70d763746d06dc0097a0a558f7374b460025e829c35d91e37580097a0a70d76490dd60025e8c20a70d7646d80097a0a62176404dd60025e829c35d8dd15180097a45829c357cdd60025e70d762d06d09180097a4582976558b46
  | 6, 2, 5 => 0x25e9160a70d7620580097a0a5d956498ca60025e829e75d8dd0e580097a0a70d764d8a760025e85e0a70d7649980097a0a70d333745060025e829c35d94d49980097a30829c35d936600277819b75d926375a5e829c35d94f3749470025e829c35d92610d80097a4570d764388b60025e829c3498d414180097a0a70d71498dd60025e829762d06d0e580097a45829c35d8b46
  | 6, 2, 6 => 0x25e829c35d8b81b580097a0a6f176498b360025e829c35bd262d180097a0a7e5563746d60025e829c35d95c37580097a3b829c35d8b460025e9160a70d74375a5e829c35c956498dd70025e829eb70d76499a5e8c20a70db75d8f770025e829c3649761b58009edfe70d76498dd600271829c35ad2637580097a0a70d6b59cdd600273829bc5ad2637580097a45829da5d8b46
  | 6, 2, 7 => 0x20a70d763dcdd029800959ae5d9263740a60025e93562498dd0e580097a458620a70d76697a0a70d763747606dc00829c33746d1400a60025e829c36ad7637580097a566b9763dcdd60025e829c35d92630d80097a0a70d76498ca60026a8920a70d7649980097a0a70d764983d60026c829c35d91637580097a0a70d764e48b600277829b75d91f37580097a0a70d761b4186
  | 6, 2, 8 => 0x25e829c15d926375a5e829c35d8f73749d797a45829c35d96b2d1e5e94e45829c35d8dd70025e70d76498dd08980097a0a70d57498dd60025e8d5c35d8dd09180097a0a70d764048b60025e829c35d8dd04180097a065d9263743960025e9160a70d975d980097a0a78dc35d8b460025e70d76498b609180097a4b829c3444dd697a0a70d7649876185c0097a0a70d7654cc76
  | 6, 2, 9 => 0x20a7a976410dd02980097a0a79dc35d8b460025e829fa70d7649980097a45829763ac3960027370d6b498dd09180097a32829c35d8dd60025e91e0a70d7628d80097a0a70d563dc8b60025e829c3688dd1418008c20a70d761b40a60020a70d6b498dd00980097a0770d76498dd60025e915c33745009180097a0a70d76374a560025e829c35d8dd105800979c35d91f374246
  | 6, 2, 10 => 0x97a30829b75d956499c0097a45829c35d8d260025e6f176498dd09180097a0a70cf73744b60025e9524b8292637580097a45828dd1403960020370d76498dd029800979c35d92631414600176498dd0e42402980097a0a5d91f3743960020a6dd76498dd00580097a0370d763dcdd60025e829de5d8f7375800979763dcdd0e42460025e70d764982405180097a3582976374396
  | 6, 2, 11 => 0x25e9160a6217637580097a458c1c35d8c560025e829c35d9260b980097a30829c36897660025e935c3589262d180097a0a70d764b0dd60025e915c35d8dd1d980097a0a5d9260e41460025e9163070d76091a5e8c20a70d7649886797a0a70d975d92622dc009ce0a5ad263743960025e829763aca60e580097a0a70d764ecdd60025e95245829763758009160a70d7622c0a6
  | 6, 2, 12 => 0x25e829c35d8f7261800979c35d9263901860025e819c35d9262d180097a458c20a5d839697a0a739c35d926375c000025e8d63070d7650025e829c354ca314180097a0a729c35d8dd6002776dd76498dd09180097a0a79dc35d8bc60020a70d76448dd02980097a0a70d763ac6d60025e851c35d8dd0418009aa45829c35d8cd60025e70d76498c209180097a0a70d7645cdd6
  | 6, 2, 13 => 0x25e829c3668f72b180097a0a70db25d8f760025e70d763747d09180097a0a70da83dc8b60025e829c363d262a5800829c35d8dd1880a60025e829c35d8f73758009860a70d263744e60025e829d470d2614180097a0a5d9263083960025e829c35d94549980097a0a70d764988d60020a70d764989802980097a566b976498dd60025e9523b8297637580097a0a70cdd1b4506
  | 6, 2, 14 => 0x97a0a62176498dd22dc0097a0a5d9263a4396001c35d9262d024029800829c35d9263840a60025e829c36457649980097a0a70d7647cb460025e8520a70d7622d80097a0a70da15d8dd60025e829c35d8dd1fd800979c35d8f72d02460025e8d60a70d762d18009edc35d9263742860020a70d9a498ac029800829c36c9764980a60025e82976498e70e5800829c35d9263740a6
  | 6, 2, 15 => 0x25e8c20a70d361418009ce0a70d6b498b460025e91e0a70d7631d80097a0a70d764988960025e92e25829c349980097a0a70cf73744060025e829c35d90537580097a0a5d8dd1f43960025e8c20a70d761b580097a0a70d763f4dd60026082976498dd0dd80097a45829c32d05060025e8860a70d761b5a5e829c35d9263749d70025e829c35d94a28d80097a0a70d764748b6
  | 6, 3, 0 => 0x27b7f9c3498dd14180097a0a6f176498b460025e92e0a70d2622d80097a0370d76498dd60025e829de5d92637580097976498dd0e42460025e829c35a0f737580082976498b40e40a60025e829c34d8a714180097a0a70da43dcdd60025e829c35d92637980097a0a5d8f72d03960025e829ea5d90437580097a458960a70d7660025e829c353526141800979c35d88b1b4246
  | 6, 3, 1 => 0x25e829c35d8f706180097a0a5d9564989860025e8ee25829c35d980097a0a7e5563dcdd60020a70d925d92602980097a4570d7652cdd60025e829ea6e97637580097a0a70d263285060025e829c3649763dda6497a0a70d76498b470025e885c36b97649980097a0a70d763f0dd60025e8297622c6d0e580097a45805c35d8dd60025e9160a70d7622d80097a0a70d5642cdd6
  | 6, 3, 2 => 0x25e8ee0a70d7622d8009ee307f9c35d92660025e70d76498ad09180097a0a6c9765592660025e829c35e926375800979c35d92629024600277829b75d9262d1800829c33dcdd1400a60025e829c35d93537580097a0a7a176498b460020a70d764981802980097a0a70d76448dd69ee71829c35d926375c00829c35d92a3740a60025e921c35d926375800829f9559263740a6
  | 6, 3, 3 => 0x25e829c35d92637580097a0a66d76498b460025e829c35f0f7375800979c35d9263742560025e829c35d8b41f58009ce0a70d975ad2660025e829c9498dd12d80097a5481976498dd60025e70d5f498dd09180097a0a70d763746260025e829c36692626d80097976559262d02460025e82976498dd08180097a0a70d764989860025e829c33745004180097a0a70d6f4988b6
  | 6, 3, 4 => 0x25e70d76498b409180097a0a769764989860025e829c35d92638580097976498390901860025e829c36297649980097a0a70d763741a60025e8298b5d9262d180097a0a789c35d8dd60025e829c3669262b180097a4d70d263745660025e829c360176499a5e9320a70d56498dd70025e92dc35892637580097a0a70db25d926697a0a70d76498dd17dc0097a0a7e526374596
  | 6, 3, 5 => 0x25e70d764988109180097a45885c35d8b460025e915c35d94d43980097a0a70d263740e60025e829da6c97649980097a0a70cf73746260025e8c20a70d7604180097a45829c35d8d660025e82dc35d92637580097a0a57d263743960026e8e60a70d7637580097a0a78dc35d88b60025e829c35d93f3dd80097a0c70d76498dd60025e829c35d91d3518008c20a70d763dc0a6
  | 6, 3, 6 => 0x25e82976498810e580097a0a70d76498c960025e829c35d92636980097a1470d763746660025e9160a70d76351800979c35d94f3742460025e829ec70d7637580097a0a7f1c35d8dd60025e829e770d7622d80096245829c35d8dd60025e829c35d8f937580097a0a70d76458d260025e829c35d94137580097a0a5d9262d03960025e8c20070d76499800979da5d9262d0246
  | 6, 3, 7 => 0x25e829c35d92606180097a1a70d763dcdd60025e829c35d92a37580097a0a70d76498b860025e70d76498ce09180097a0a7e556498dd60025e959ae498dd141800829c35d9263ac0a60025e861c35d92605180097a0a70d925d92660025e861c35d92609180097a0a70d763dceb60025e829c35d9262fd800829c35d9673740a60025e829c35d90037580097a0a70d6f498d66
  | 6, 3, 8 => 0x25e82976498ea0e580097a0a70d762f86d60025e8620a5d9260e580097a0a70d764988c60025e829c35d96437580097a0a70d763745b60025e9160a70d6a37580070d763742406c0a60020a70d2637450029800979c365d764982460025e829885d92628d80097a4d70d624988b60025e87dc35d9262d180097a0a70cf73745060025e829e45d92637580097a0a5d94f374396
  | 6, 3, 9 => 0x26b829c35d91637580097a0a6f576498dd60025e8c20a70d763dd80097a0a7a9043745060025e8860a70d763dd80097a568c1ae5d92660025e829975d9260e580097976498eb0e42469c65e829c35d8f7375c0097a30829c31b450697a0a70d76498d422dc0097a0670d764988b60025e829c35d8dd0c980099a0a70d76498cd60025e829c357d262d180097a0a70d73498dd6
  | 6, 3, 10 => 0x97a30829f670d76499c0097a0a70d763f8dd60025e70d76498d209180097a1b70d76498b460025e829c364d7637580097a0a70d764fd2660025e829c35d91c37580097a0370d263745060025e70d763dc8b09180097a35829c35d88b600230829c35d92602980097926374500e42460025e829c35d926171a5e829c35d94d49876700221829c35d92602980097a0a70d5a3dcdd6
  | 6, 3, 11 => 0x26a70d76498cd0918009ce0a70d6b4988b60025e829c35d9482d1800979885d92637424697a30829c35d9261a1e5e92e0a70db7498dd797a30829c35d926275c0097a45829c322c5060025e8a60370d76499a5e9160a70d763748670025e829e85d90437580097a545d926374246001c35d92622c2402980097a0a70d7647c8b60025e815c35d92637580097a0a70da3498dd6
  | 6, 3, 12 => 0x25e829c35d96637580097a305d9260e42460025e829c34d4dd141a5e829c36ed76498dd70025e829c3448dd141a7697a0a70d763dcdd70025e95a0a6c976499800829764988b0e40a60025e829c3639262d180097a30829ea5d90460025e829c35d94f2d180097a0a63d56498dd60025e82976498d20e580097a0a5d9043742a60025e829763dc8b0e5a7297a0a70d76498b47
  | 6, 3, 13 => 0x25e9360a6f12637580097a0a70cdd1885060025e829c35d92605980097a0a70d995d92660025e829c35d91337580097a0a70d262605060025e819c35d92635980097a0a70d76498eb60026a82976498cd0e580097a305d92631439697a0a70d765c9262d1c0097a0a73d764988160025e8c20370d7649980097a0a70d7659cdd60025e829c35d92621580097a0a6f1764988b6
  | 6, 3, 14 => 0x25e8c20a70d764498009b9c35d91637424600277829b75d92622d80097a29829c35d92660025e92e0a70cdd1b5800829c35d9262d40a60025e829c36c92614180097a0a5d9262d03460025e829f070d76375a5e829c35d9263749270025e70d763742406d800915c35d90e3740a60025e829c35d92137580097a3570d76588dd60025e829c3498dd14180097a1a70d76498dd6
  | 6, 3, 15 => 0x25e8c20a70d761898009d9fe70d76498dd60025e829c35d88b1f580097a0a5d8dd0e41b69c65e829c35d926375c0097a2570d764982460025e9160a751c35d980097a0a775c35d8dd60025e8d5c35d8f337580097a0a70d7647cd660025f70d76498dd08580097a0a70d7642cc260025e829c36696d49980097a0a70d845d92660025e70d262d05009180097a2182976559266
  | 6, 4, 0 => 0x25e829c35d90937580097a25829764983960025e83a0a5d92637580097a0a70d6f3746d60025e829c35d92630180097a0a70d76498a760025e70d764988b09180097a5482976498b460025e829c3498dd14580097a0a7dd56498dd60025e8c20a70d7649980097a0a735c35d92660025e829262d0500e58009720a70d76498dd60026e82976458dd0e580097a21829c35d9266
  | 6, 4, 1 => 0x25e829c34985006180097a0a5d92622c3960027b92dfe70d26375800829c35d9013740a60025e82976498b420580097a0a70d5f410dd60027d8e60a70d7637580097a0a7a9c35d8d260025e70d7642cdd09180097a0a70d9249850600273829c35ad26351a5e829c35d9263747470025e9160a70d7653580097a0a62176498b460025e829c35d8dd07180097a0a70d764c4dd6
  | 6, 4, 2 => 0x25e9160a70d76329800829c55d9263740860025e70d7646cdd09180097a0a5d90b3743960025e829c35d9262f5800829c3558f73740a69965e829c35d926375c000025e829563dcb450025e829c35d8f53758009de0a6dd76498d6697a0a70d763dcdd1d9c0097a4d70da2588dd60025e829c35d92633180097a0a6f176498d460027b915fe70d76375800979c35d82406c186
  | 6, 4, 3 => 0x25e8297646cdd0e580097a30829c33dc5060025e829c35d8f63758009ee3b7f9c35d8dd698e5e829c35d926375c009ba0a70d76458b4697a21829c35d96b499c0097a30829f95592660025e829c35d91a375800829c35d9262f80a60025e829c35d9262d580097a0a70d762d01b60025e915c35d90e37580097a0a70d763dcbe60025e8c1c35d94f31580097a0a78dd470d766
  | 6, 4, 4 => 0x25e829865d92637580097a0a6ddb25d92660025e829c35d92637180097a0a559263742960025e5d958498dd09180097a0a70d5f4988b60025e8be0a70d7649980097a45829c15d8dd69920a70d76498dd219c0097a0a70d975d8ff60025e829bc5ad263758008c20a70d261400a60025e70d76498d609180097a0a70cf73745960025e84a0a70d76375800979c35d936374246
  | 6, 4, 5 => 0x25e70d76498d409180097a0a5d9263743a60025e82976498d60e580097a0a70d763747b60025e829c35d94027d80097a0a5d9363743960025e9360a559262d180097a4d70d623746d60025e829c35d93937580097a0a70d76498d360025e829c35d92606580097a0a7a976410be60025e9162170d76499a5e8d60a70db75d8dd70025e8c20a70d73499a5e92a30829c35d9267
  | 6, 4, 6 => 0x25e829c3498eb14180097a0a70d763746560025e829c35d90b2d180097a0a70d673745060025e829c35c8f737580097a0670d763746d60020a70da83dcdd02980097a0a70d76548a369ee5e829c35bd26375c0097a2b819c35d92660025e829764c0dd0c580097a31829c35d92660025e829c35d92636d80097a1c829c35d95369c65e829c35d91c375c0097a0a70d9c5d8dd6
  | 6, 4, 7 => 0x25e95e0a6c976499800979c3374500901b60025e85a0a70d7649980097a0a70d263744c60025e829c35d94f22d80097a0a70d263b44660025e829c3498dd13da5e829c35d8f73749470020a70d76474dd029a7197a5682976498dd70025e829c3669012b1800979c35e5263741d600214829c35d8dd02980097a26829c35d92660025e82976498d40e580097a0a70d76404dd6
  | 6, 4, 8 => 0x24b829c3498dd02980097a358c1c35d8f760025e829c85d92637580097a56915ae5d8dd60025e92e0a70cf737580097a30829c35d96760025e8f20a70d7637580097a3070d7649818697a0a70d76374941fdc0097a0a70d76524b46001c35d8dd1b42402980097a0a70d7646cb460025e829c35d929375a5e829c35d9263747670025e829c3558f737580097a0a6fd76498b46
  | 6, 4, 9 => 0x27794e0a5d926375a5e9160a7d9c35d8dd70025e829c35d92624580097a0370d76474dd60025e8860a70d2614180097a0a70d764d8b460020a5d8dd1b4390298009160a70d763740a60025e829c35d92632d80097a40829c35d8dd60025e82976498b40b580097a30829c35d91360025e82976498dd0d580097a0a70d761b414600273829c35acdd1b580097a0a70d76498be6
  | 6, 4, 10 => 0x25e70da25d8dd091a5e9160a70d7637468797a45829c35d8dd275c0097a0a77d563dcdd60025e829c3498a7141800979c34988b1402460025e93e0a70d7649980097a0a70d5f374a360025e8d5c36b97637580097a0a6f1763746d60025e8c1c35d82406d80097a0a70d75498dd60026e829c35d91634980097a0a70d76498d560025e8c20a70d26141a5e9320a70d76498b47
  | 6, 4, 11 => 0x25e8292622c500e580097a0a70d763e8dd60025e82976498e80e580097a0a70d824988060025e9157637439091800829c35bd263740a60023b829c35d8dd029a7197a30829c35d92670025e92e0370d2637580097a0a70d763086d60025e829c35bcf737580097a548960a5d92660025e829c36512637580097a0a70d764984760025e829c35d8ee1b580097a0a70d7648cdd6
  | 6, 4, 12 => 0x25e829c35d92e37580097a5678dae5d8dd60025e8296b559262d180097a0a70d76498b760025e829c35591237580097a5d82956498dd60025e9520a5d92622d80097a0a7bdc35d92660025e829c36a0f737580097a4570da05d8dd60025e70d764982405d80097a0a6897637439600277829b75d8dd1b5800979c65d9263741f60025e9160370d7637580097a0a70d76498e06
  | 6, 4, 13 => 0x25e9563070d764998009c60a6dd76498dd60025e70d7654ca3091a5e829c35d9263749470025e829c35d8dd1dd80097a4570d0e3745060025e96a0a70d76375a5e8c20a70d764987470020a78dc35d8dd02980097a0a70da73dcdd60025e829c35d91d375800829c35d8f83740a60025e8520a70d7637580097a44829c35d8dd60025e829885d92622d80097a3570d76438dd6
  | 6, 4, 14 => 0x25e9160a70d7637580097a28829c35d92660025e8297654ca30e580097a358c1c35d92660020a79dc35d8dd02980097a4b829c3498dd60025e751c35d92609180097a45829c35d89860026b829c35d8f437580097a0a70d7f3746260025e70d363745009180097a0a70d76540a360025e9420a70d7649980097a0a70d763741260025e70d763746d091800829c35d8b41b40a6
  | 6, 4, 15 => 0x25e935c3588f737580097a0a62176498ac69ee5e829bc5d926375c0097a0a70da25d8b460025e829d45d9260e580097a4570d762d02460026e829c35d91622d80097a0a785c35d92660025e82936374500e580097a458c1c35d90e60026a829c35d91b33580097a0a70d262b04260025e9160a70d9a2b180097a0a70d7622c1b60025e9160a70db25d980097a0a5d8dd1b4396
  | 6, 5, 0 => 0x25e829c35752637580097a0a70d6f498dd60025e8ee0a70d7637580097a0a70d764981560025e829c35d8ef375a7197a0a70d76498d370025e829764bcdd0e580097a3070d905d92660025e829c3661262b1800829c35d92b3740660025e829c35d926259800935c3589263740a60025e70d765352609180097a0a70d76374a660025e95a0a558f737580097a0a77d56498dd6
  | 6, 5, 1 => 0x25e70d76498ca09180097a0a70d7654d1060025e82976558b41b5a5e829c3669262b08b70025e70d761b42406180097a0a70d76480dd60025e82976535260e580097a0a7a9b25d92660020670d76498dd029a5e829c35d9262501870025e829c35ed2637580097a0a74176498b460025e819c35d8f7375a5e829c35d9263508d70025e829c3404dd14180097a45829762d0396
  | 6, 5, 2 => 0x25e9160a70d7606180097a0a7212637450600268829c35d9262c580070d763dcdd0900a600235829c35d8dd02980097a45829f9558dd60025e829e370d7637580097a0a70d7642c8b60024e829c35d92637580097a0a76576498b460027b7f976498dd0e580097a45829c36497660025e9161470d7637580097a0a70d763e0dd60025e829c357cdd1b580097a45829c35d8da6
  | 6, 5, 3 => 0x25e829c34d8b414180097a2e829c35d92660025e70d763742404180097a0a70d764dc8160026a829c35d9262418009160a70cdd1400a60025e829c360cf7375a7b97a0a70d763dcb470025e82976498ca0e580097a0270d76498dd60025e829c35d8b41b580097a30829c35d90160020a70d7647cdd0298009a20a70d76498cd697a4a829c355926375c0097a0a70d262f8506
  | 6, 5, 4 => 0x25e829c35d8dd03d800829763dcdd0e40a60025e829c35d90a375800829c35d9260500a697a30829c35d9261d9c0097a30829c3558f760025e90a0a70d7637580097a0a79dc35d8dd60025e829c35d93a1f9a5e92a45829c35d8dd70025e829c35d8dd1b9800979c35d8dd2942460025e829c35d91b22d80097a0a70d763dc14600273829c35acf7375800979c355d26374246
  | 6, 5, 5 => 0x2458c20a70d7602980097a0a70d764d88b69925e829c35d8f7375c0097a0a70d76454dd60025e829f45d92637580097a0a70d9a5952660020a6f176498dd02980097a0a5d8dd0e41060025e829c35d92638d80097a0a6f1763dcdd60025e829c35d95b37580097a0a769762d06d60025e90e0a70d7637580097a0a5d95a498b460025e829c35d8811b580097a4d70d62448dd6
  | 6, 5, 6 => 0x25e8c20a70d7648d80097a13829c35d8dd60025e829c3498b71418009de0a6dd763dcdd60025e829c3498dd07980097a3f829c35d8dd60027380dc35ad26375a6297a0a70d76498b470020a70d76498c202980097a0a70d763c06d60025e8620a70d761b580097a4d70d62498dd60025e829c35d8f730980097a0f5d92637436697a0a70d764988b061c0097a0a70d76464dd6
  | 6, 5, 7 => 0x20a70d763747d029800979c33746d1402460025e829c3669673758009ba5e829c357cdd60027b97a2170d7649980097a4c915c35d8dd600262829c35d8dd1a180097a036f176498dd60025e829c365d761b580097a0a70d1d3745060025e819c35d926375a5e829c35d9263749e70025e8520a70cdd141800979c35d9173742460025e829c359d563758009edfe70d76498b46
  | 6, 5, 8 => 0x25e9160a70cdd14180097a308520a70d76697a0a70d76498dd175c0070d76498dd0900a60025e829c35d91f37580097a0a70d76430dd60025e70d763dcdd091800979ae5d9263740b60025e8d60a70d76375800829c35d8f72d00a60025e829763ac6d0e5a5e829e770d765acdd70025e9160a70d763ad80097a0a70d76498b660025e8c20a70da83dda7b97a0a5d956498b47
  | 6, 5, 9 => 0x25e829c367cf737580097a54829763746d600273829c35ad26375800829c35d88b1b40a60025e829c35d8eb299a5e8c20a70d764989470025e935c36496249980097a0a70d763486d60025e91e0a70d76441a5e9160a70d763749270025e828dd1b4500e580097a30829c35d91d60025e95a0a5bd2637580097a0a70d76494dd60025e829b7558f737580097a0a70d762d0106
  | 6, 5, 10 => 0x97a0a5d8f73743960025e829c35d92605180097a0a5d9263740c6
  | 7, 0, 0 => 0x25e935c35d9263742470025e70d76498dd0900a70026497a0a70d76498dd70000097a458c20a70d7660025e829fe70d763746d70025e829c3589263745070000097a0a6f176498dd60025e829c35d9263745370025e829da70d763746d70000082976498dd0e40a60025e829c35d95a498dd70025e829c35d916410dd70020a70d764990e3740a70027797a30829c35d926797a0a70d76498dd22c2480026a97a0a70d764988b7
  | 7, 0, 1 => 0x25e829c36dd764988b70026a97a0a70d7646cdd7000009de0a6dd76498dd60025e829c35d93a4988b70027397a0a70d6b498dd797a0a70d765ad263745080025e829ea70d5f498dd70025e829c35d9263746070025e8c20a70d76498f770025e829c3498dd22c5070000097a0a70d76498c260025e829c35d9262d0a079ba5e829c35d9263746d80025e829c36a1763746d70025e829c35d92622c8670025e829f770d76498dd7
  | 7, 0, 2 => 0x9ee5e829c35d956498dd80025e9160a70d76374c770025e829c3498ed3745070025e829c35d951498dd70000097a0a70d763747d60025e829c35d9264588b70025e829c35d9403dcdd70025e82976498dd0e42f70025e829ea70d76498b470025e829f970d263745070025e829c36b976498dd70025e7f9c36b976498dd70025e9360a5d9263743970025e8c20a70d765892670025e82976498dd0e40a70025e829c35d9263744e7
  | 7, 0, 3 => 0x9de5e829c35d9263746d80025e829c35d953374a370025e829c3498dd2b05070020a70d76498dd0280770027797a0a6dd76498dd70025e70d76499043742470025e829c35d967498dd700000979c35d92637424600000829c35d9262d00a60027b829fe70d76498dd70025e8520a70d763746d70025e829c35d9263744d70000097a0a70d763dcb460026c97a0a70d76498dd70025e8c20a70d764988b70025e91639829c35d8dd7
  | 7, 0, 4 => 0x25e829c35d9263742970025e829c35d926374af70025e82976499043743970026897a0a70d76498dd70025e8720a70d76498dd70025e829d470d76498dd70020a70d76498dd3340a70025e70d76498dd0901b70020a715c35d9263740a70000097a0a5d9263743960025e829c36cd76498dd70025e829c35d96d498dd70025e829c35d926438dd70025e829c35d8f7374cd70000097a0a70d7622c6d60025e8c20a7e5c35d9267
  | 7, 0, 5 => 0x25e829c35d9563dcdd70025e829c35d94d498dd70025e829c35d926434dd70027397a0a70d763746d70025e9160a70d76374b470025e82a0070d76498dd70025e8c20a70d76498ac70025e95a0a70d763746d797a0a70d76498f73746d80025e829c3498dd1404970025e9360a70d76498b470025e829c35d9262d00a70025e829c35d946498dd70025e829c35d926390dd70025e829c35d926374a970025e9160a70d763746d7
  | 7, 0, 6 => 0x25e8c20a70d764985070000097a0a70d76498b460025e829765ad263743970025e829c35d926374ca70020a70d9a5d9263740a70025e829c35d940498dd70025e829c36b576498dd70025e829c3669763dcdd70025e959c36b976498dd797a0a70d76498dd22c6d80025e829c35d916374a370000097a0a70d5f498dd60020a70d76559263740a70000097a0a5d956498b460025e70d765ad2637424700000979c35d926090186
  | 7, 0, 7 => 0x25e829c570d76498dd70025e915c35d926438dd70025e829c35d926374b170020a769c35d9263740a70027b97a0a70d764988b70000097a0a76976498b460025e95a0a6b976498dd70027c97a0a70d76498dd797a0a70dae5d9263742480000097a0a70d764988160025e829c35d9263748470025e829da70d763dcdd70025e829c35d9263740770025e829c35d9263745970025e829c360976498dd70025e829c35d926410b47
  | 7, 0, 8 => 0x25e829f270d76498dd70025e829d670d76498dd70020a70da85d9263740a70025e829c36a1763dcdd70025e9160a70d763741070025e829c35d93c498dd70025e70d76498dd0e42470000097a0a70d7653cdd60025e829df70d763dcdd70020a7f9c35d9263740a70026e97a45829c35d8dd70027297a0a70d76498dd70025e829ea70d76410dd70025e829fe70d763dcdd70025e829c35d926374cd70025e95a0a70d76498ca7
  | 7, 0, 9 => 0x25e82a0370d76498dd70025e829c35d96b498b470025e94e0a70d76498dd70025e82976498dd0e42470025e9760a70d76498dd79ee7397a0a70d76498dd80000097a0a70d975d92660025e70d76498dd28c2470026a97a0a70d763746d70025e829c35d9533746d70025e829c36b9263745070025e70d76498dd3142470025e829c670d76498dd70025e829c35d972498dd70025e829c3498dd1404e70000097a18829c35d9266
  | 7, 0, 10 => 0x25e829c366976498dd70025e8c20a70dae5d92670000097a0a5d9263ac3960025e829ea70d764988b70025e829c35d926404dd70025e82976498dd28c3970025e829cc70d76498dd70025e92e0a70d76498dd70025e829c35fd76498dd70025e829d170d76498dd70025f97a0a70d76498dd700000979c3498dd1402460025e829c368176498dd70025e82976498dd3143970025e829c35d956498dd70025e829c3498dd1404d7
  | 7, 0, 11 => 0x25e829c35d92641cdd70025e829da70d76498dd70025e829c369976498dd70000097a3070d764982460000097a5482976498dd600000829c35d92622c0a60025e829c3559263dcdd70000097a0a70d76498d260025e829c36dd763746d70000097a0a70d763dc8b60000097a0a498dd1403960025e829c34990e3745070025e829c36b176498dd70025e829c35d942498dd70027797a45829c35d8dd70025e829c35d926374a17
  | 7, 0, 12 => 0x25e95a0a70d763dcdd70025e829c365d765ad2670025e829df70d76498dd70025e829c35d9263747e70025e829c35d9262d03970025e8c20a70d763746d700245829c35d9263740a70025e829fe70d76498dd70025e829c35d96f498dd70027797a0a70d6f498dd70025e9160a70d763dcdd7000009aa0a70d76498cd60025e829c35d9163746d70000097a0a62176498dd60000097a3070d76498c560026b97a0a70d763dcdd7
  | 7, 0, 13 => 0x25e9160a70d763748b70025e829c35d9262d0a370025e9360a70d764988b700273829c35d9263740a70025e829c35d92622c0a70025e829c35d944498dd70027397a0a70d763dcdd70025e829c35d926314b470025e829c36a176498dd700256829c35d9263740a70025e829c35d926440dd70025e829c35d9262d02470025e829c970d76498dd70025e9160a70d76588dd70000097a30829764983960025e8c20a70d764990e7
  | 7, 0, 14 => 0x25e8520a70d76498dd70025e70d76498dd0902170000097a25829c35d92660025e829c35d92640cdd70025e829c35d94f374c570025e829ea70d76374a370025e9160a7e5c35d8dd70025e829c35d8f73749f70025e829c36a1263dcdd70000097a0a70d262d0506000009ba0a70d76458dd60025e829e670d76498dd70026a97a0a70d76498cd70000097a0a70d763741b60025e829c369d76498dd70025e829f970d56498dd7
  | 7, 0, 15 => 0x25e935c35d962498dd70025e829c35d9264108b70025e829c366926374ac70025e829c36c976498dd70025e829c35d9263745a70026297a0a70d763746d70000097a0a70d764988b60026797a0a70d76498dd70025e70d76498dd1b42470025e82976498dd0e43470025e829c3498dd33450797a0a7f9c35d96b498dd80025e829c35d9263749870027397a0370d76498dd70025e829c35d926474dd70027e97a0a70d76498dd7
  | 7, 1, 0 => 0x25e829c35d926488dd70025e95a0a70d76498dd70025e8c20a70d76498cd70025e829c35d92d498dd70025e829c35d9263748070027c97a30829c35d92670026a97a0a70d9a5d92670027797a0670d76498dd70025e82976498dd1b43970025e9160a70d76498dd70000097a0a70d7642cdd60026b97a0a70d76498dd70025e70d76498dd2d02470025e95a0a5d956498dd70025e9160a70d76374ac70026e97a0a70d76458dd7
  | 7, 1, 1 => 0x27897a0a70d76498dd70027797a0a70d7647cdd70025e8ee0a70d76498dd70027b97a0a70d763746d70025e829c35d9263740070026a829c35d9263740a70027397a0a70d76498dd70025e829c3559263745070020a70d7654d263740a70027d97a45829c35d8dd70000097a0a70d7646cdd60026a97a0a70d763dcdd70025e829c35d9262d0b070025e829c35d9533dcdd70025e82976498dd2d03970025e829c36d176498dd7
  | 7, 1, 2 => 0x25e829c35d92637418700273829c35d96b498dd70025e829c35d96b4988b70000097a0a70d76498d660025e9320a70d76498dd79c65e829c35d956498dd80025e829d770d76498dd70000097a0a70d764d8dd60025e829c360d76498dd70025e829ed70d76498dd70025e829c364976498dd70025e829c35d9263743770025e9160a70d763745070025e829c35d9263742870025e829c36692637450797a0a70d76498dd2b08b8
  | 7, 1, 3 => 0x25e829c35d9163dcdd70025e829c35d8dd0901b70025e829fe70d263745070000097a0a70d76498d460025e8c20a70d9a5d92670025e829c35d9262d06d70026e979c35d9263742470020a70db75d9263740a70025e829da70d263745070025e829e370d76498dd70025e829c36dd763dcdd70027597a0a70d76498dd70025e8d60a70d763dcdd70025e8c20a70d7655926797a0a70d764990e3747680025e829c35d9263749f7
  | 7, 1, 4 => 0x25e829c35d92622c3970025e8c20a769c35d92670020a70d76498dd0280670025e8b20a70d76498dd70025e829ea70d763746d700230829c35d9263740a70026e97a0a5d9263743970025e829d870d76498dd70025e829c35d965498dd70025e829c35d9263740170025e8c20a70d763dcdd70025e829c36a1263745070025e829e770d76498dd70025e829c970d263745070020a70d76499163740a797a56829c35d96b498dd8
  | 7, 1, 5 => 0x25e829c35d8dd1b468700277979c35d9263742470025e829c35d926450dd70025e829c35d9263741d70025e829c35d9263148b70025e8c20a70da85d92670025e9160a70dae5d8dd70025e8c20a70d764991070025e82976498dd0e43670026a97a0a70d76498dd70025e829c35d92622c2470025e829c35d953498dd700000829c35d8dd1b40a697a4d829c36dd76498dd80025e8c20a7f9c35d92670025e829c35d926374ab7
  | 7, 1, 6 => 0x25e829c35d93a498dd70025e8d60a70d76498dd70025e829c35d8dd1b40a70000097a0a70da25d8dd60025e829c367d76498dd70027797a0a5d9263743970025e9160a70d7659cdd70000097a0a70d2622c5060000097a4570d763742460025e829c35d9263748670025e829c35d8f73747d79925e829c35d9263748b80025e829b75d956498dd70025e9560a70d76498dd70025e829c35d9263acdd70025e829c35d92628c8b7
  | 7, 1, 7 => 0x25e82976498f73743970025e95a0a70d263745070025e829c35d926458dd70025e70d76589263742470025e829c35d9263743170025e829f970d76498c270000097a45829763743960025e9160a70db35d8dd70025e9160a70d76438dd70025e9160a70d263745070025e829c35d92647cdd70027f97a0a70d76498dd70025e829c36dd76498dd70026e97a0a70d76498b470025e9360a70d763746d70025e70d76498f7374247
  | 7, 1, 8 => 0x25e91630829c35d92670025e829cf70d764988b70025e83e0a5d9263743970025e82976589263743970025e829c366976404dd70025e70d76498dd22c2470027397a0a70d263745070025e829c35d9263740670025e8c20a70db25d92670025e829c364176498dd70025e829e370dae5d8dd70025e8c20a70d76498dd70025e8920a70d76498dd70026197a0a70d76498dd70025e8860a70d76498dd70026e97a0a7a9c35d8dd7
  | 7, 1, 9 => 0x25e829c35d8f73c8dd70027797a0a70d76498b470025e8760a70d76498dd70000097a0a751c35d92660025e95a30829c35d92670025e82976498dd22c3970027b829c35d9263740a70025e829c35d9043746d70025e7e5c35d9263742470000097a0a70d363745060025e95e0a70d76498dd70027b97a0a70d763dcdd70025e829c35d8dd1b46470000097a0a70d763746d60025e829c35d95f498dd70000097a0a70d7654ca36
  | 7, 1, 10 => 0x9edfe70d76498dd60026e97a0a70d76498d270026297a0a70d76498dd70025e829c35d9263dcb470000097a0a70d765352660025e829c35d9263747a70025e8297c5d9263743970025e70d76498dd2b02470025e829c35d9263747d70025e70d795d9263742470000097a45829c35d8b460025e829f95d9263743970025e91e0a70d76498dd797a0a70db75d96b498dd80027397a30829c35d92670025e829c35d926374467
  | 7, 1, 11 => 0x97a45829c35d9263746d80026a97a0a70d263745070026d97a0a70d76498dd70026097a0a70d76498dd70025e829c35d9262d08b70025e829c354d263745070025e829c35d926374a270000097a0a70d76498ca60020a7a9c35d9263740a70025e829c35d96b3746d70025e829ea70d763dcdd70025e829c35d92622c6d70025e82976498dd2b03970020a70d764ad263740a70025e829c35d962498b470025e9160a70d76374cd7
  | 7, 1, 12 => 0x25e829c35d926408dd70025e82976498dd1403970025e8c20a70d7654d2670025e829c35d94a498dd70025e829c35d9263c8dd70025e9160a70d76558dd797a0a70d76498dd3348b80027b97a0a70d76498dd70027b979fe70d76498dd70025e829f970d76498b470025e829c35d92622c8170000097a0a70d763741060025e70d76498dd1402470025e8c20a70d7659526700000829c35d8f73740a60025e829764c126374397
  | 7, 1, 13 => 0x24d829c35d9263740a70025e829c35d9263747270025e829c35d926374be70025e829c35d9262d0ac70025e829f870d76498dd70025e9360a70d763dcdd70025e829c35d8f73740a70025e829c35d8dd1b43970025e829c367976498dd70025e8620a70d764988b70026997a0a70d76498dd70025e829c36dd263745070025e829c35d9263744270026f97a0a70d76498dd70025e9160a70d9a5d8dd70026a97a30829c35d9267
  | 7, 1, 14 => 0x25e8c20a70db75d92670025e9160a7f9c35d8dd70025e829c35d92b498dd70025e829c35d8dd28c6d70026e97a0a70d764988b70025e92e0a7f9c3498dd70025e9160a769c35d8dd70025e8c20a70d263745070025e829c35d9263741f70026197a0a70d263745070025e829c35d8dd3146d70025e829c366176498dd70025e829c35d926374a070025e829c3499163745070025e829c35d926374c470025e829c35d8dd1b4247
  | 7, 1, 15 => 0x25e829c35d9043dcdd700000829c35d9263740a60025e829c3498dd1404670025e829c35d9262d05070025e8c224829c35d92670000097a0a70d763dcdd60025e829c35d94f498dd70025e8c20a70d764991670025e829c363d76498b470000097a566b976498dd60025e70dae5d9263742470025e9160a70da85d8dd70000097a0a70cdd1b450697a0a70d9a5d9263748b80025e829ea70d76498dd70025e829c35d926374aa7
  | 7, 2, 0 => 0x25e829c35d8f73d0dd70027797a0a70d764988b70025e95e30829c35d92670025e9360a70d76448dd70020a70d76498dd0280570000097a30829c35d86d60025e829c35d9263746870025e829c35d9263749d70025e829ae5d9263743970020d829c35d9263740a70025e94a0a70d76498dd70025e829c35d9263745670020a70d76499043740a70025e8460a70d76498dd70025e829f670d76498dd70025e8ee0a7f9c35d8dd7
  | 7, 2, 1 => 0x25e829764990e3743970027397a0a70d76474dd70025e70d76498e43742470025e829c35d955498dd70025e829c35d9263742f70025e91e30829c35d92670000097a45829c35d88b60025e9360a70d76498dd70025e829c35d9263743c70025e829c35d9263740a70000097a0370d76498dd60000097976498dd0e42460025e829c35d9263740470025e70d764990e3742470025e829e570d76498dd70000097a0a7a976410dd6
  | 7, 2, 2 => 0x97a0a70d763746260027b97a0a70d263745070025e829c35d8f13746d70000097a0a70d764989860025e829c36b976498b470025e95a45829c35d8dd797a0a70d76499163746d80025e829c35d9624988b70025e829c35d926334a370025e829c35d961498dd79de7397a0a70d76498dd80020a70d765ad263740a70000097a0a70d76448dd60025e829c35d96b3dcdd797a0a70db75d9263746d80025e829c35d9263dc8b7
  | 7, 2, 3 => 0x25e829c35d9263740570025e829fd70d76498dd70025e82a0670d76498dd700000979c35d9262d02460025e8360a70d76498dd70025e829c35d926374d970025e829c35d9263743f70025e8de0a70d76498dd70025e829c35d926410dd70000097a0a70d9a498ac60000097a0a70db25d92660027797a0a70d76498d670025e829c35d9263746470000097a0a70d76498dd60025e9360a70d62498dd70027397a45829c35d8dd7
  | 7, 2, 4 => 0x26897a0a70d76498b470025e829c35d8f73742470025e829f970d7642cdd70025e70d76498dd3342470025e829c36e976498dd70020a70d76498dd0e40a70000097a0a5d9262d03960025e829f570d76498dd70025e829c35d9263d0dd70025e829c35d926438b470026e829c35d926458dd70025e829c35d8f73743970025e829c35d8dd2d06d70027b97a30829c35d92670025e829c35d9263741b70025e829f970d764988b7
  | 7, 2, 5 => 0x25e719c35d9263742470020a70d76498dd28c0a70025e96e0a70d76498dd70025e82976498dd3343970000097a0a70d925d92660025e829c35d8f7374a370025e829ea70d263745070025e9460a70d76498dd70025e829c35d9262b08b70020a70d76498dd3140a70025e829c35d9262d0a970025e829c35d8f7374c570020a70d76498dd0900a79ce5e829c35d9263748b80025e829c36f176498dd70025e829c366976498a37
  | 7, 2, 6 => 0x25e9160a70d7654cdd70025e829c35d9263742a70025e92a0a70d76498dd70025e829e070d76498dd70025e70d76559263742470025e829c35d92642cdd70025e8460a70d2637450797a0a70d76498dd28c9d800000829c3498dd1400a600277829c36dd76498dd70000097a0a70cf73745060025e829e870d76498dd70025e829c35d96b498dd70000097a0a70d764981860000097a0a7e556498dd698a5e829c35d9263746d8
  | 7, 2, 7 => 0x25e8299a5d9263743970025e9360a70d263745070025e829c3498dd1400a79ee5e829c35d9263746d8000008c20a70d764980a60025e82976559263743970000097a30829c35d8f760025e829c35d92646cdd70025e829c35d92622c5070026e97a0a70d763746d70025e829c362d76498dd70025e70d9a5d9263742470026a97a45829c35d8dd70025e829c366d76498dd70025e8c20a7a9c35d92670025f979c35d926374247
  | 7, 2, 8 => 0x25e9160a70d76458dd70025e829da5d9263743970025e70da85d9263742470000097a0a70d7659cdd60025e829c35d926374c570025e829fb70d76498dd79aa5e829c35d9263748b80025e829c35d9263741470025e829c35d9263742470025e7f9c35d9263742470025e9160a70db75d8dd70025e829c35d926334b470025e829c35d936498dd70025e829c35d9263743970025e769c35d9263742470025e829c35d9262d0b17
  | 7, 2, 9 => 0x979c35d8dd0901b60025e829c35d9363745070025e829c35d926374c270000097a0a70d263745060025e829d270d76498dd797a0a70d76498dd22c86897a0a70db75d962498dd80027797a0a70d763746d70026497a0a70d764988b70025e91630829c35d8dd70025e829fe5d9263743970025e93630829c35d92670000097a0a70d76498eb60025e829c35d926374a370025e8c20a70d764980a70025e829c368976588dd7
  | 7, 2, 10 => 0x25e829c35d9623746d70025e829c35d8f7374b470025e829c35d9260901870000097a30829c35d92660000097a21829c35d92660020a70d76498dd1b40a70025e829c35d8f73746d70027197a0a70d76498dd70025e829c366976498b470027397a0a6f176498dd70025e829c36b9764988b797a0a70db75d9263748b897a0a7a9c35d9263746d80025e829c35d956498b470025e829c3499043745070025e829a85d926374397
  | 7, 2, 11 => 0x97a0a5d92622c3960025e829c35d9264388b70025e915c35d9263742470025e829fe70d76498b470025e829c35d8dd22c6d70025e829c35d952498dd70025e829cf70d76498dd70025e829e770db75d8dd70025e829da70d76498b470025e829c35d954498dd797a0a70d76498dd1b46880020a70d76498dd2d00a70025e8c20a70d764990470025e829c365576498dd700000979c35d92622c2460025e91e45829c35d8dd7
  | 7, 2, 12 => 0x25e94630829c35d926700273979c35d9263742470025e9160a5d9263743970025e8e60a70d76498dd70025e829c35d9263740b70025e829f970d763746d70025e829c35d9263740270025e829c35d926374c770025e829ea70d76498be70025e959c35d9263742470025e829c36a176498b470025e70d764b5263742470025e829c35d926374b070027697a0a70d76498dd70025e829c35ad263745070025e829c368976498dd7
  | 7, 2, 13 => 0x25e8297655926374b470025e829c35d9263ac3970027b97a45829c35d8dd70026e97a0a70d763dcdd70025e829c35d8dd2b06d70025e70d76498dd0901870027397a0a5d9263743970025e9060a70d76498dd70025e829c35d9263742170025e8c20a70d765ad2670020a70d76498dd0280870025e829c35d9263c4dd70025e829c35d9263743470025e95a0a5d9263743970000097a4570d76438dd69ee7797a0a70d76498dd8
  | 7, 2, 14 => 0x26697a0a70d76498dd70025e829c3498dd1402470025e829c35d926374b470025e9520a70d76498dd797a0a70d76499043746d80025e829c34d9263745070025e829c3498dd1403970025e829c35d9262d09870025e82976498dd0e43770020a70d76498e23740a70027997a0a70d76498dd70025e829c35d9263746d70025e829c35d953498a370026e829c35d9263740a70025e829c35d8dd1b46270025e829c35d8dd1b4667
  | 7, 2, 15 => 0x25e8c20a70d764983970025e829c35d8dd1b45070025e829c35d9263348b79ee5e829c35d9263748b80020a70d76498dd0280970025e829da5d926374b470025e829c35d9263748170000097a0a70d76404dd60025e829c3498dd28c5070025e829c35d92622c8470025e9160a70d76498b470025e829c362176498dd70025e829c36e576498dd70025e829c3498dd3145070025e829c3609764988b70025e8299a62176498dd7
  | 7, 3, 0 => 0x25e70d76498dd0901d70025e829c35d950498dd70025e8620a70d76498dd70026a979c35d9263742470025e8c20a70d76498c570027397a0a70d76498b470025e70d7654d2637424700277829c35d9263740a70025e9160a7a9c35d8dd70025e829c35d9263747670000097a0a70d563dcdd60025e8c20a70d764981470025e8c20a70d764982470027797a0a70d763dcdd70025e9520a7f976498dd70025e95a0a70d76498b47
  | 7, 3, 1 => 0x25e829c35d926388dd70027497a0a70d76498dd70025e829c35d926334ac70026e97a0a70d76498dd70020a70d76498f73740a70025e829c35d9564988b70025e94a45829c35d8dd70026a97a0a5d9263743970000097a30829c34985060025e829c365d76498dd70025e8297654d26374397000009160a70d763740a60025e829c35d92637408797a0a70d765ad263746d80000097a0a70d76498be60025e8c20a70d76498a37
  | 7, 3, 2 => 0x25e8960a7f9c35d92670025e70d76499163742470025e829c35d926374d270000097a0a70da83dcdd60025e9160a70d763740a70025e829c35d8f73748b70025e829c35d8f73ccdd70025e829c35d8dd1b46070025e829c35d9263744b70020a70d76589263740a70025e9360a70d56498dd70025e82976498eb3743970025e70db75d9263742470025e829c3669764988b70025e829c35d9263741070025e829c35d9623dcdd7
  | 7, 3, 3 => 0x97a0a70d76498dd1b42480025e829f970d763dcdd70026a829c35d926374cd70025e82976498dd0e43170000097a0a70d76474dd60025e829d470dae5d92670025e8c1c35d926374c570000097a14829c35d8dd60025e829c35d9263740970025e829da70d764988b70025e8c1c35d9263742470025e829c36b9763746d70025e829b75d9263743970020a70d76498dd22c0a70025e93645829c35d8dd70025e829c35d926374367
  | 7, 3, 4 => 0x26a97a0a70d76498b470025e829c36a1764988b70025e829c35d9263749070025e8c20a5d9263743970025e829c35d94b498dd70027797a0a70d76498dd700000979c35d8dd1b42460025e829c35d953498b470025e829c36fd76498dd70020a7e5c35d9263740a70025e829c35d92622c7e70025e82976499163743970025e829c35d9263749470025e829c35d9263740370025e82a0170d76498dd70025e829fe70d764988b7
  | 7, 3, 5 => 0x25e829c369176498dd70025e829c3498dd2d05070025e829c35d9263dcdd70025e829c35d9263744070025e9160a70d76410dd70020a70d76498dd2b00a70025e829c35d8f7374ac70000097a0a5d8dd1b43960025e829c35d90e3746d70025e829c3498dd1b45070020a70d785d9263740a70000097a45829c35d8dd60025e829c35d9263742d70000097a4b829c3498dd697a0a70d76498dd28c6d80025e829c366976498ac7
  | 7, 3, 6 => 0x25e829f95d956498dd70025e829c35d9263748b70025e829ea5d926410dd70025e829c35d94d4990e70025e829c35d9263ccdd70025e829c35d926458b470025e8c20a70d764986d70000097a0a70d6f498dd60000097a3b829c35d8dd60025e829c369576498dd70025e83e0a70d76498dd70025e8960a70d76498dd70025e829c35d962498dd70025e7f9c35d962498dd70025e829c36dd76498b470025e829c35d968498dd7
  | 7, 3, 7 => 0x25e95a0a70d764988b70025e9260a70d76498dd70025e829c35d92622c8070000097a0a70d762d06d60025e9160a70d765acdd70025e829f970d76498dd70025e9160a70d764988b70000097a0a78dc35d8dd60025e96e45829c35d8dd70020a70d76498dd1400a70025e829c35d96e498dd70025e829c35d8f73745070025e829c35ad56498dd70025e8c20a70d76498b479de5e829c35d96b498dd80025e8860a70d76498b47
  | 7, 3, 8 => 0x25e829c35d926374ac70027a97a0a70d76498dd70025e829c35d8dd3346d70025e829c35e176498dd70025e829c35e576498dd70025e829c35d926374c870026e97a0a70d263745070025e829c35d9263749b70000097a0a79dc35d8dd60027397a0a70d764988b70025e829c3649765892670025e829c35d926448dd70026097a0a5d9263743970027b979c35d9263742470025e829c35f176498dd70025e829c35d9263b4dd7
  | 7, 3, 9 => 0x25e829d070d76498dd70025e9160a70d763743970025e829c365976498dd70025e70d76498dd0901f70026e97a30829c35d92670025e829c35d930498dd70027797a5682976498dd70000097a4d70d62498dd697a0a70d76498dd31494897a0a70d765ad263748b80025e829c35d926374d670025e829c35d9263746270025e829c35d9263746670025e829c3498dd1404b70027b97a0a5d9263743970027397a4d829c3498dd7
  | 7, 3, 10 => 0x25e829d970d76498dd70025e829c35d92637450797a0a7f9c36dd76498dd80027797a0a70d263745070025e829ee70d76498dd70025e829c35d9563746d70025e7a9c35d9263742470025e9160a70d76374c570025e829c363d76498dd70020a70dae5d9263740a70025e829c35d926374d470025e9160a70d763742470025e829c36b9763dcdd70000097a0670d76498dd60025e829c35d9263744970027d97a0a70d76498dd7
  | 7, 3, 11 => 0x27397a0a70d76498d470025e829c3498f73745070025e829c35d9534988b7000009ce0a70d6b498dd60027b97a0a70d76498b470000097a45829c33745060025e829ea5d9263743970000070d76498dd0900a60000097a0a70d7647cdd60025e829c3669763746d700000979c35d8f73742460000097a35829c35d8dd60025e829c35d9263740d70025e829cc70d763746d70025e829c35fd763746d70025e9160a70d76374a37
  | 7, 3, 12 => 0x97a0a5d8f73743960025e829c35d94a498b470000097a0a70d764981460025e829c35d90e3dcdd7
  | 8, 0, 0 => 0x97a0a70d7654d26375e7397a0a70d76498dd797a56829c35d926375e5e9160a70d76498dd70025e829c35d92622da5e829c36a176498dd797a0a7f9c35d926375e5e829da70d76498dd797a0a70d9a5d926375e5e829c35d956498dd797a0a70d76498dd335c0097a0a70d76498b460025e82976498dd0e5a5e829c35d926438dd70025e70d76498dd091a5e829c36b976498dd7
  | 8, 0, 1 => 0x97a0a70d76498dd091e5e829c35d92637439797a0a70d765ad26375e5e829c35d926410dd70025e829c35d926375a5e9360a70d76498dd797a0a70d76498dd029c00829c35d9263740a60025e829c35d8f7375a5e829ea70d76498dd79ee5e829c35d926375c0097a0a70d763746d697a30829c35d926375e5e829c35d926458dd797a0a70db75d926375e6a97a0a70d76498dd7
  | 8, 0, 2 => 0x25e829c35d92637450797a0a70d76498dd2b1e5e829f970d76498dd797a0a70d76498dd22de5e829c35d962498dd797a0a70d76498f7375c0097a45829c35d8dd69de5e829c35d926375e6e97a0a70d76498dd797a0a70d76498dd2d1e5e829c35d9263746d70025e8c20a70d7649980097a0a70d2637450697a0a70d76498dd28de5e829c35d926374c57
  | 9, 0, 0 => 0x97a0a70d76498dd6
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
  | 0, 0 => 0xff0ff1c00003c3c3383700000cccca1cf800000cccd78c1000000f0f31f2000003fc03c0380000000fff001c0000000003fff
  | 0, 1 => 0x3f00000001f03f03fffc03c038fc0ff0000000e00fffc03ffc00703fff00000001c00003ffffffff00000fffff000000003fc003ff8
  | 0, 2 => 0x1ce3ffffc000038c7fc71933335e307f1c64000038c1fc00000000e303ffffc000007f81ff070f0f31f207fc1c000007c8
  | 0, 3 => 0xfc00000000ffe00fc0003fc3fc703f0000000ff1f803e3c3c33837e00f800000e0dc0000000003807038e6cccca1cf80e3980000073e
  | 0, 4 => 0xffffffffff0003ffffffc03fffffffff00fffffffffffc00003ffffffff00000ffe3ffffc00003fc7fffff000000003f0003fc003ff8
  | 0, 5 => 0x38e600cca001bf1c6400cd78c1007190033500047fc1c003cc7c803f070f0f31f200fc1c003cc000000ff0000f0003fffffffffffff
  | 0, 6 => 0x3fff0000000000000003ffc00003fe600ffa001c0fc0003fc0007e00f800f0ce0dc003e3c3c33837000f800f0c001c0e3980332873e
  | 0, 7 => 0xfffff00ffffffff000003fffff8fffff00fffe31c0ffffffffffff03fffff000ffe00ffffffffc03f03fff00fff001c0fffc03fc0007
  | 0, 8 => 0xe6cccca1cf80039b30028038fffff33fff001ff1c64cc0178c1fc01933335e307f0064cc0140001ff070f0031f207001c3c00c008
  | 0, 9 => 0xfc0ffff00000e3f03fc0000000000000ff00f0003f03e3fc030038fc000ff00000e3803e3c0033837e00f8f000c00c00e39b3002873e
  | 0, 10 => 0xfffffff0ff00e3ffffffc03ffff03f00ff00fff1fffffffc03c7f8fc0ffffffffffff03fc03fc3fc7fc0fffffff00fff03fffc03c038
  | 0, 11 => 0x1c7070f033032071c640ccd40c1fffff03031fffff1c640c0c78c11ff07030311f2071c040c0c40c0ffffffffff00ffffc03fffc003f
  | 0, 12 => 0x3f000f0f31f00000003c3cc0001ff000f0f01f20700003c0007c803f060c0f21f200fc00003c07c0038e60c0c21cf80e01830308708
  | 0, 13 => 0x1ff07ff0ff1fe07fc1c3fffc7cf1ff070f0f31f207fc1c3c3cc0001ff070f0001f207fc1c003c07c01ff070c0c21c207fc1c00000000
  | 0, 14 => 0x1ffff0f0ff1f23ffffc3c3cffffe00f80f0f3e0dfffc7c3c3cffc9fffff0f0f31fe07fc1fffffffff1ff07f0f0ce0dc7fc1cfcfdffc9
  | 0, 15 => 0xe00f830304e0df80060c0c13801fffffff0ff1fe38ffe3c03f07f0fff1f3f0f71f207fffc3fffc7cf1c0f80ff0c1f3c7fc7c3cfdc7c9
  | 1, 0 => 0xfc71930304e007f1c6400000000fc00033335e30000000cccd4000fc70033330e307f0060ccc138c1fc00033000e30001c0000cc38c1
  | 1, 1 => 0xfc719cccca1cfbf1c64fcfdffc9fc719ff33fe3e7f1c64cffff8c7fc71933335e307f1c64cccd4000fc71933000e303f1c6400cc38c1
  | 1, 2 => 0xff8e633ccae31bffc7cccfdf8c1fc7ff3333fe307ffffccccd7fff038e6333351cfbffc7ccccd7fc9fffff33335e31ff1c67ffffffff
  | 1, 3 => 0xc00001bffffcfcfdfffffff1f3f3f7ff278e078f0f1bf09fc7ffff33fe3e401f9b30ceb8f9fc71f3f337e327ffffccffff8c7
  | 1, 4 => 0xe6ccc0a00f8003e303c30037e00f8c0c08e0dc0e39b0302073e000e0c0c0800d8003800000000000000c0c0800000000300000030
  | 1, 5 => 0x38e0c0cc81cdbfe064cf314706038e600cc01cf80e0000330070603800000000000000000330000000000000001c0071f870f0e40f6
  | 1, 6 => 0xe6cc00a1ce00e39b3000073e00000cccca1cf8000033000073800000000001c000000300000030000000000000000000330000000
  | 1, 7 => 0xcccc01ce0003833302073e000e0cc0001ce0003830302003600000ccc081ce0000033300073e00719cc3351ce40e01b30308738
  | 1, 8 => 0xe0cccca00dbf1c673332b8c100000cccca00000000000000000038e0cccc81cf80e0033330073e03800cc0001ce00e00003300706
  | 1, 9 => 0x38e633335e3040e3980000073e038e60000000000e0033332873e000e0cccca1cf8000033332873800000cc0001ce00e00333328706
  | 1, 10 => 0x38e6ccc081cf80e39b30000738038e6c0cc81cd80e39803300706038e6000001c000e39b03020036038e6c000000c00e39803000006
  | 1, 11 => 0x38e6ffccf1cf80e39b33ffc73f038e6cccca1cf80e39b33328738038e6cccca1c180e39b33328036038e6cccca00000e39b3330073e
  | 1, 12 => 0x38feccfce1cfc0ff9f333ec73e038ffccccf1cfbfffff3332bfff03fffcccca1cfc0e39bffffffff038e6fffff1cf80e39b3f3ec7fe
  | 1, 13 => 0x1ff07cfcfb1f200ff9b333e87feff8ffffccf1cf80e39bff33c73e03fffccfff1cfc0ffff3332873e038e6ccfff1cf80ff9b33fe873f
  | 1, 14 => 0xf00e01c00000000038000000000c00001800000000000000000000f00000000000000038001ffe7cfcfb1ff80e39b3f3ec73e
  | 1, 15 => 0xe0c0c0800d80000303c2380700000c0f00e0df80060c3c138071c0070ff03e03c003e003c33807e00f800f00e0dc00003c3c33837
  | 2, 0 => 0xe00e0f0c08e0db8fc1fc03cf830e00f8f0000e0df80003c0003830e000000000000000003c0000000000e0c0f08e0dc0038003c03807
  | 2, 1 => 0x1ff07f0f0c1f2000003c3c300000000000000000380383c3c23837e0000f0f00e0df80003c0003830e000000f00e01c00003c3c03807
  | 2, 2 => 0xe00f800000e0df803e000000000e0000f0f0ce0df80003c3c33830000e0f0f0ce0dc00003c3c338070000000f00e01c00383c3c30036
  | 2, 3 => 0xe00f8f0000e0c3803e303c23837e00f800f00e01f803e000003800e00f8c0c0800db803e300000030e00f800c00001b803e03c3cc7c8
  | 2, 4 => 0xe00f8f0fffe0df803e3c3c33837e00f8f0f0ce0c3803e3c3c33807e00f8f0f0c00db803e3c3c30000e00f8f0f00e0df803e3c3023836
  | 2, 5 => 0xe00f8f0fffe0df803ffc3c3f837ffffff0f0cfffff03ffc3c3383fe00f8fffffffff803e3fffff837e00f8f3f3de3df803e3ffc3f83f
  | 2, 6 => 0xfc0f8f3f0ce3dff03ffffc3f83ffc0fff0f0ce0df803e3ffc3f837fc0f8fff0ce0ff803fbf3c3b83ffc0f9f3f0de0df8ffffc3fff837
  | 2, 7 => 0x38e6cccca1cf80000333f2b807038e6ccfca1cf80e00003f03f070000000fc0e01ff1fe7cfcf78f7e00f8f3f3de0dff1c67cfcf78c1
  | 2, 8 => 0xfcf0c1ce38e39bf332bf3e038e6fccca1cfb80003f0003f3800000fc0001ce38e3e3c3f33f37e00f8f0fcce0dc0e39b33f2bf3f
  | 2, 9 => 0xe00f8fcfcee0df803e3c3c33837038e6fcfce1cf80e39b3332873e00000fcfce0003803e3f3c33f3fe00f8f0f0ce0df803e3f3c33837
  | 2, 10 => 0x3f0000000ff1c0000000003fc0000000000000000000000000000e38fefcfcefcff8e3fbc3c33837e38fecccca1cfb8e3f800000000
  | 2, 11 => 0xf00ff1c0000003c038070000000000ff000000003c038070000000f00e01c0e00003303fc6000ff0000fff03f000000003ff8
  | 2, 12 => 0xff0e01c0000003c038070380000ff01c180fc0003fc07c0fc0ff00ff000e00000003fc0000000000000000000e00003f03fc7
  | 2, 13 => 0x3f0000000ff000fc0003c0380703f0000cc01c180fc03fc03c03803f000000000000000003fc3fc70000000ff0e01c0000003fc3fc0
  | 2, 14 => 0x3f0000fffff1c0fc0003fc3fc703f0000ff0ff000fc0003fc380703f0000ff01c180fc0003fc000003f0000f00ff1c0fc0003303fc6
  | 2, 15 => 0x1ff070fff3ff3c7fc1c3c3cc7c81ff070fff31f200fffc03ffffc703f0000fffff1c0fc1c03fcffc7fffff00ff0fffc0fc03ffffffff
  | 3, 0 => 0xcc0001ce00000000003fc000000cc0001ce0000033000073803fe0c0ff8ffdfffc64cffd7fc7fff1933335e307f1c64cffd78c1
  | 3, 1 => 0x3f00ccff0fffc0fc0003fc3fc703f00cc0001ce00000333fc0738038e6ccccafff80e39b3332873e038e6cccca1cf80000330003ff8
  | 3, 2 => 0x3fe6cccca1cf80ff980000000003f00ccffaff1c0fc0003fc3fc7000e0ccffae0dc0e39b33fe873e038e6cccca1cf80000333fe8000
  | 3, 3 => 0xe3f00f0ff0ffdf803e3c3c33ff7e00f8f0f0ce0df803e3c3c33837e0000f0000ffc00ff9b33febfff03fe6ccffa1cf80ff9803fc3fc7
  | 3, 4 => 0xe3ff800ff0ff1f8ffe3c3c33837e3ff80000000000fc03c3ff3fc703f0000ff0ff1f803e3c3ff3837e00f8f0f0ce0dc00003c3ff0000
  | 3, 5 => 0x3fffff000001c00003fc000000000000000000038fffbf3ffbfffe00f8fcffee0dc0e39bf3ff873ee0000fc000ffe38ffe3c3ff3ff7
  | 3, 6 => 0xfc00000000000000003fc003ff800000ff0001ce000003fc003fc0e0000ff000e0c000003fc00073800000cc0001ce3f0003fc0038c0
  | 3, 7 => 0xfc000ff0000003f0003c0003ff0fc000cc000ffe3f000000003fc0fc000000000003f0003c0003830fc000cc0001ce3f000003ffc007
  | 3, 8 => 0xfc019ff005ffe3ffffffc003ffffc000ffffffffff0003fc03fff8fc000ff000ffe3f0003fc003fc0fc000ff000e0c3f0003fc000738
  | 3, 9 => 0xfc719ff335ffe7f1c64cccd78c1fc719ff335e307ffc1ffc3cfff8fff070f0f31f207fc1ffc3cc7c8fc0ffff00fffe3f0003fc03fff8
  | 3, 10 => 0xff8e6000000003f0003ff32bff8fc000ff000ffe00e39bff32873e038e6cccca1cf800003ff328000ff800ffcc0fffbf0383ff023ffe
  | 3, 11 => 0xfc000fff00fffff0003fc003ff8fc00000f00e01ff00000000000000000fff00e01ffe39bff32bffeff8e6ff000ffe3fe39b3332873e
  | 3, 12 => 0xfc0f8f0f0ce0dff03e000000000fc000fff0cffe3f0003fc003ff8e00f8fff0ce0df803e3c3c33837000e0fff0c1cf800003ffc30000
  | 3, 13 => 0x3800ffff01cf800003fffc0000ff8fefffceffff803e3fff3b837038e6fffce1cfbf03e3ffc33ffffc0f8fff0ce0dff03e3fc003ff8
  | 3, 14 => 0xfff0000ff0ff1fffc0000000000fc000ffff0ffe3f0003fc003ff8fc00000ff000000fc03fffc3fc703f0000ff0ff1f80003fffc3837
  | 3, 15 => 0xfffc0000000000000ffff8ffffcffff803e3ffff3837fffe6ffffafffc0e39bfffe873efff00ffff0ffffffc03fc003ff8
  | 4, 0 => 0xffcca000000003fc00000000000f0ffc00000000333fe80000000000ff00000000000000000000000f0f0c00000000333328000
  | 4, 1 => 0x3ffffffff001c0fffc03ffc00700000ffffffffc00003ffffc03800000fffff001c00003ffffc00000000ffff0000000003ffc30000
  | 4, 2 => 0xfc71933335e307f0003fffff8c0ffffffffff1fe07fc1fffffc7c81ff070f0f31f200fc03ffffc7c0fc0fffffff00e3f03fffc03c038
  | 4, 3 => 0xfffff0000000033000073803800fffff1c1800383ffffc03600000fffff00c000003ffffc006ffffffffffe31ff1c67fffff8c1
  | 4, 4 => 0x38e6fcfce1cf80e39bc3c30036038e6cccca1cf80e3980000000003800fffff1cf800383ffffc73e00000fffff1ce000003ffffc030
  | 4, 5 => 0x38e6fffff1ce00e39bffffc706038e6fffff00d80e39bffffc000038e6ffcca1cf80e39bfc000738038e6ccffa1cf80e39803fc0706
  | 4, 6 => 0xe0000fffffe0c000383fffff83700000fffffe01c00003ffffc00600000fffff00000000003c0380703ffffffff1cfc0e39bffffc73e
  | 4, 7 => 0xe00f8ff000e0c3803e3c3ff3837e00f800ff0e01f803e3f3f3b837e00f8f0f0ce0df803e333328036e00f800000000380003fffff837
  | 4, 8 => 0xe38feffffffcfff03fffffff83fe00f8fffffe0df803e3fffff830e00f8fffffe01f803e3ffffc036e00f8fffff0003803e3ffc33837
  | 4, 9 => 0x3fe6cccca1cf80ff980000000003f00fffffff1c0fc03ffffc00003f0000ff0ff1c0fc000000000000000fffffff0000003ffffc000
  | 4, 10 => 0xff8e6ffffffffbf0003fffffff8fc000fffff0003f0003fc003ff8fc0000000000038ffe3fffffff703fe6ffffffffc0ff9bffffc73e
  | 4, 11 => 0xfffff00000ffffffffc00000000fff00fffffffffffc0000000000fc0f8ffffffffff03e3fffff837fc0f8f0f0ce0dff03e000000000
  | 4, 12 => 0xfffff00cc01c1bfffff03020036fffff33335ffffffffccccd78c1fffff0f0f3ffffffffc3c3cc7c8fffffff00f00e3ffffc03ffc007
  | 4, 13 => 0xffffffcfcefcfffffffc3c33837ffffff0f0c0003fffffc0003830fffff00f00e01ffffff3332873efffffcccca0003fffff30000738
  | 4, 14 => 0xfffffff000ffe3ffffffc000000ffffff0ffcffdffffff33febffffffff00ff0ff1fffffc03fc0000fffff00000ff03ffffc00000000
  | 4, 15 => 0xffffffffffffe3fffffffffffc7ffffffffffe0dffffffffffc73effffffffff0003ffffffffc3fffffffffff0cfffffffffff32bffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x555506d48000014140191200000444402c480000044441040000000505009000000000000000000000000000000000000000912
  | 0, 1 => 0x92000000012009010800000028240420000000a0024a000000005009280000000140000155541b52000005555049000000155541b52
  | 0, 2 => 0x250420000034e922ca0000020854830811110c30520c200000208148200000008200b4908000004a80d202050501b203480800000488
  | 0, 3 => 0x6d24200000b6e926ca155543fd749b2800000b65d825a1414039376096800000a4dd024a00000291725862444403cf89618800000d3e
  | 0, 4 => 0x6db6a55550dbb5b6da800002dbf6db6a00000b6fdb6da800002dbf6db6a00000b6fdb6da800002dbf6db6a0000092b5b490955543ffa
  | 0, 5 => 0x28a40088a001121c6400896081005190022500043d81c0028c48802405050f30900090140028c000000950000f0001b6da955543fff
  | 0, 6 => 0x2dbd00aaf00140925402abc00002dac00aaa00140b4a002a80005609f800a0ca4dc026e143c31917009b800a0c00149e39802228d3e
  | 0, 7 => 0x6ffff00aafb6fdbdb5c02abedba4afbd00aaf82140b6f557ffdb5702dbd55fff6d5c0b6f402abc00502dbd00aaf00140b6f402abc005
  | 0, 8 => 0x240c6cc44a2ce89031a2002802892dbd22aaf001760c64880160819001133115410240044880140001d2070a00312205001c2800c008
  | 0, 9 => 0xb40d7aa00f00a2d035ea803c02890095aa00f0002d034aa8030028b4042aa00000a3827e280032937a00d0a000c00809639a20028d3e
  | 0, 10 => 0xb64d7aa0af00a3f6ffea803edbfd9bbdaa00fb65ef4b5ea803c4a8b40d7ff55f6dead035ffd57db7ab40d7aa00f00a2d035ea803c028
  | 0, 11 => 0x1c6070b033032061c640c8d40c17df6b03031b7fd61c240c0c60c11d603030311320618040c0c40c0b6dffaaaaf00b6db5aaaaa8002d
  | 0, 12 => 0x1b6050f0f31b00490143c3cc2401f6020f0f01b20748083c1406c80f6060d0f21b202d800143c06c0278660c0c23cf81c01830308608
  | 0, 13 => 0x1f6070f0f31b207d81c3c3cc6c81f6070f0f31b207d81c3c3cc6c81f6070f0f31b207d81c3c3cc6c81f6070e0e31a207d81c2828c488
  | 0, 14 => 0x1f6970f0ff1b21ffdbc3c3cefff72d6d0f0f3addd7dc3c3c3ce6c93f6470f0f31ba07d81d7d7cdfda1f6075a5a376687d81c7c7cd6c8
  | 0, 15 => 0xe097830304e4df00460c0c13001bf6d7af0ff1ba2adb42943f06e09f6172f0f71b207fefc3ebfc6cd1dbba0fa5c1b347dc7c3cbdc6c9
  | 1, 0 => 0xd871932325c20761c6488896081d861133335c30241044cccd5040d870833330c30760c60ccc530c1d820033110c30121c2044cc30c1
  | 1, 1 => 0xd871966665ae4f61c64dcdd72c1d871933335c30761c64cccd70c1d871933335c30761c64cccd70c1d871933335c30761c64cccd70c1
  | 1, 2 => 0xdaaa43399ac31369c74ccedf0c1d879d3333fc307f7deccccd7dffb5c733333575fb75c6ccccd74c9d8f3933335c31761c65dddd7bd3
  | 1, 3 => 0x82040c00245bffdfcfcfdffffdf71f3f3f7db271c478f0f1b609fc7dfbb33fc3a5b1f3a64ceb0e9dc71f3b337c3276bef4ceeff0c5
  | 1, 4 => 0x248e6c8c0a24f8827e303830937609e8c0c08a4dc9638b03020d3e208e0c0c0824d8823820202002400080c0c0800008010301000932
  | 1, 5 => 0x238e0c4cc83cda4e0c59b314f162786244cc03cf80e08113300f1603820008801010080011330020001000444403c48e3b870f0e49f6
  | 1, 6 => 0x250c6cc44a3ce89618b31100f3e25042cc4403ce89410b31100f3a25042cc4403ce89410b21000d3a250428800010a00000331100200
  | 1, 7 => 0x27042cccc03ce89638b33120f3e258e2ccc483cf89638b23020d3e250c2ccc483ce89618b33100f3e2555bcc6653cec9c11b31308f3a
  | 1, 8 => 0x228e4cccca2cd928e333332a28102084cccca08000821222228000278e2cccc83cf89e18b33300f3e27862cccc03cf89e18b33300f3e
  | 1, 9 => 0x278e69999a51b09e39a22228d3e278e68888a10b09e39b33328f3e278e6cccca3cf89c31b33328f3a270c6cccca3ce80e29333328f16
  | 1, 10 => 0x278e6cccca3cf89e39b33328f3e278e6cccca3cf89e39b33328f3e278e6cccca3cf89e39b23228d3e278e6c8c8a34f89e39b23228d3e
  | 1, 11 => 0x278e6cccca3cf89e39b33328f3e278e6cccca3cf89e39b33328f3e278e6cccca3cf89e39b33328f3e278e6cccca18b09e39b33328f3e
  | 1, 12 => 0x279feccece3cfc9f39f333acf3e278f7ccccf3cf9befbb3332afbf279eecccca3cfc9e39b77769f7e278e6dddda7df89e39b37368f7e
  | 1, 13 => 0x1f687cfcfb1b20bfb9b373e8ffeb78f7eeccf3cfade3dfbb33cf3e27dffcceef3cfc9f7ff33bbcf3f27cf7cceef3cf89f7bb33ba8f3f
  | 1, 14 => 0x4092850f00e45d024a143c039174092840e00a45d024a0028020050000050f00400100001414039123fee7cfcfb3ff8df39f3f3ecf7e
  | 1, 15 => 0x609e8c0e08a4dd026a343c2391760968d0f00e4df024e1c3c139175492f5af03e47d026e143c339176096850f00e4dd024a143c03917
  | 2, 0 => 0xe08e0f0d08e4db89117c168f932e0968f0500e4df80103c1403932e0040a0000808200003c1401000609e8d0f08e4dd827a343c23937
  | 2, 1 => 0x8d292f0f0c522200243c3c3100080090a0a0c0003827a3c3c23937e0968f0f00e4df825a3c3c03937e0968f0f00e4df024a3c3c03917
  | 2, 2 => 0xe09f8a0a0ca4df827e282832025e09f8f0f0ce4df80343c3c33932e09f8f0f0ce4df026e3c3c33917c09b8f0f0ce45e823c3c3c31936
  | 2, 3 => 0xe09f8f0f0ce4df827e3c3c33937e09f8f0f0ce4df827e3c3c33937e09f8e0e0ca4df827e383832937e09f8e0e0ca4df827e296972265
  | 2, 4 => 0xe09f8f0f0ce4df827e3c3c33937e09f8f0f0ce4df827e3c3c33937e09f8f0f0ce4df827e3c3c33025e09f8f0f0ce4df827e3c3c33937
  | 2, 5 => 0xe2dfdf0fafe4df827f7c3c3f937edbfaf0f0cf6ff927ebc3c3393fe09f8f5f5ceddf827e3d7d73b77e09f8f1f1ce5df827e3c3c33937
  | 2, 6 => 0xf8bf8f3f1ce7dfd27ffebc3f93ff49fffaf0fe4ffc27f7ebc3f937f49fafaf0ce4ff927fbe3c3b93ff09f9f2f0de4df8b7f7c3ebf937
  | 2, 7 => 0x679eeccecabcfd0a6b373f2bb17278e6dcfca7cf90e4a153f03f174292854fc0ec5fe3fe7cfcf79f7f0df9f3f3de5df61e67cfcf70c1
  | 2, 8 => 0xa50d2fcf4c7ceb9e39bf372bf3ea78e6fcdca7cfb9410bf1503f3aa5042fc5407ceb8e7e3d3f33f37e29f8f4fccecdd9e7bb73f2bf3f
  | 2, 9 => 0xe29fcfcfceecdf8a7f3e3e3b937a78f6fcfce7cfa9e3dbb3b38f3e82094fcfce4803967ebf3d33f3fe59faf8f0cf4ff827e3f3d33b37
  | 2, 10 => 0x49b2855550ff5d2480155543fd2492000000092000000155541240e79fefcfcefcff9e7fbe3e3bd3fe79feececebcff9e7faa2a3a42d
  | 2, 11 => 0x49b2855f50ff5d26ca157d43fd749b2855f50ff5d26ca143c03d974092855f50ed5d2e88157743fd6492955555fff49b490955543ffa
  | 2, 12 => 0x42d2855ff0ed5d0b4a143e8391703c2055ff07d582d80157fc16c02644255ff049a00900157fc12400240000aa000012eca157f43fd7
  | 2, 13 => 0x4bf2855ff0ff5d2fca143e83d974bf2844ee0be5d2fca002a824854bf2800aa092152fca157fc3fd74bf2855ff0ff5d2d80157fc3fd2
  | 2, 14 => 0x4bf2855ff0ff5d2fca157fc3fd74bf2855ff0ff5d2fca157fc3fd74bf2855ff0ff5d2fca157fc36c54bf2855ff0ff5d2fca157fc3fd7
  | 2, 15 => 0x5ff2f5fff3ff7d7fcbc3ebce6cd1f6075fff35b212fef557ffffd74bfbd55fffff5d2fcb557fcffd76ff6a55ff0fffd2fca157fc3fd7
  | 3, 0 => 0x6d242dd550ffe9b490b75543ffa6d242cc440bee89410b75541f7a6bfe8d5ff8ffdf6fce5dffd7fd7dbf3933bb5d31769c65dffd72c1
  | 3, 1 => 0x6ff6addff0fffdbfdab77fc3fff6ff6accee0befc9d10b77fc1f7a6fae6ddddafff9beb9b3332afbe278e6dddda7df9b490b75543ffa
  | 3, 2 => 0x6ffeecceeabefdbffba22aaa4ad4bfacddffaff5d2feb377febfd762decddffaeddc9f39b77fe9f7e27ce6cceea3cf80921377fe9240
  | 3, 3 => 0xebf68f5ff0ffdfa6fe3d7d73ff7e9bf8f0f0cf6df827e3d7d73b77e9240f5550ffc9bffbb77febfff6ffeeddffafffdbffbb77febfff
  | 3, 4 => 0xebff8f5ffcffdfaffe3c3eb3db7ebff8a0aac92972fee3d7ff3fd7cbfb8f5ffcff5f8b7e3d7ff3b77e2df8f0face4de09243d7ff1240
  | 3, 5 => 0x90928ff550491640003fd54124090000aa0000003bfffbf7ffbfffe2dfcfdffeedde9f3dbf7ff9f7eed242fd550ffebaffe3d7ff3ff7
  | 3, 6 => 0xfd242aa00092a3f490bfd543ffafd242ff550ffeb64803fd543fd2f0040ff550edcad410bfd541f7ab5042ee4403ceb60803fd5432c0
  | 3, 7 => 0xfd242ff550dba3f490bfd543ffafd242ff550ffebf490bfd543ffafd242ff550dba3f490be9403dbafd242ee440beebf490aa80024a8
  | 3, 8 => 0xfd253ff555ffebf6dabfd543ffffd242ff550ffebf490bfd543ffafd242ff550ffebf490bfd543ffafd242ff550ffebf490bfd543ffa
  | 3, 9 => 0xfd75bff775ffeff5d6eeccd74e9d8719ff775cb07fd91ffd7cfffaff647af0f39ba27d81ffd7cd6c8fd2d7ff55fffebf4b5ffd57fffa
  | 3, 10 => 0xffae6aa88a92b3fcb1bff76bffaff2c6ffddaffeade39bff769f7eb78e6eecca3cfa48213ff769240ffa62ffdd0fffbf6b8bff563ffe
  | 3, 11 => 0xfdb6afff50fffff6dabffd43ffffdb6afaf00f6fff6daaaa8024add0928fff50ed5ffeb9bff76bffeffae6ffddafffbfeb9bbb32afbe
  | 3, 12 => 0xfdbfafaf0cf6fff6feaaa8324adfd2d2fff5cffebf4b4bffd73ffaf09f8fff5ceddfc27e3ebc33937b58f2fff5c7dfa40243ffd71240
  | 3, 13 => 0xb7c62ffff07dfa49003fffc1240ffbfefffdeffffca7f3fff7bb77b78f6fffde7dfbf6febffd73ffffdbfafff5cfffff6febffd73fff
  | 3, 14 => 0xfff6affff0ffffffdaaaaa824adff642ffff0ffebfd90bfffc3ffaff642ffff0dba36fca3fffc3fd7dbf28ffff0ff5fcb5a3fffc3b77
  | 3, 15 => 0x92495aaaaf244a49256aaabc000ffffaffffcffffcb7e3ffff3b77fffeeffffafffedf39bfffe9f7efff6affff0ffffffdabfffc3fff
  | 4, 0 => 0x92495fffff490249257ffffd24092495fffff490249257ffffd24092495fffff490249257ffffd24092495fafaf400249257bbbbc200
  | 4, 1 => 0x92dbdfffff49164b6f6aaabc00592495fffff6d4a49257ffffd24092495fffff490249257ffffd24092495fffff490249257ffffd240
  | 4, 2 => 0xda79dbbbbfc30769a57fffff2c0bf6d7fffff5ba27da5fffffd6c89f697afaff1b226da57ffffd6c0b64d7fffff49a2d935eaaabc028
  | 4, 3 => 0xb74d7fffff59a2dd35fbbbbcf3a93cb5fffff7d5acb3d7ffffdb76b24d5fffff6dca4b2d7ffffdb56dafbdfffffcb1769e77fffff2c1
  | 4, 4 => 0xb7cf7fefef7cfadf3dfebebdd3eb7cf7eeeef3cfadf3deaaabc42cb7cf7fffff7dfadf3dfffffdf7eb74d7fffff7deadd35fffffdf7a
  | 4, 5 => 0xb7cf7fffff7dfadf3dfffffdf7eb7cf7fffff7dfadf3dfffffd66cb7cf7fffff7dfadf3dfffffdf7eb7cf7fffff7dfadf3dfffffdf7e
  | 4, 6 => 0xf24d5fffffedcbcb7f7fffffb77d2dbdfffffed5f4b6f7fffffb57d2dbdfffffc9174b6f7ebebf917b7dfffffff7dfedf3dfffffdf7e
  | 4, 7 => 0xf2dfdfffffeddfcb7f7fffffb77f2dfdfffffeddfcb7f7fbfbfb37f2dfdfafafe4dfcb7f7bbbbeb37f2dfdaaaaf8097cb7f7fffffb77
  | 4, 8 => 0xf7dffffffffdffdb7fffffffb7ff2dfdfffffeddfcb7f7fffffb77f2dfdfffffeddfcb7f7fffffb77f2dfdfffffc997cb7f7fffffb77
  | 4, 9 => 0xfffffeeeefbeffffffeaaabe4addbfbdfffffff5f6fef7fffff6c5dbfbdfffffff5f6fef6aaabe485db695fffffff4b6da57fffff6c0
  | 4, 10 => 0xffef7ffffffffbfdb5ffffffffaff6d7fffffdba3fdb5ffffffffaff6d7aaaaf92a3efff7fffffff7fffffffffffffffffffffffffff
  | 4, 11 => 0xfffffaaaafb6ffffffeaaabe4adffffffffffffffffffeaaabe4adfffffffffffffffffffffffffffffffffafaff6ffffffeaaabe4ad
  | 4, 12 => 0xfffffeeeefbefffffffababedbffffffbbbbff7ffffffeeeeff4edfffffafaffbfffffffebebfe6edfffffaaaaf92b7ffffeaaabe4ad
  | 4, 13 => 0xffffffefeffefffffffebebfdbfffffffafafd2b7fffffebebfdbfffffffafaff6fffffffbbbbefbffffffeeeef9ab7fffffbbbbefbf
  | 4, 14 => 0xffffffffffffffffffffffff6edfffffffffffffffffffffffffffffffffffffffffffffffffff6edffffffffffffffffffffffff6ed
  | 4, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbb7ffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 640 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 640 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 624 = true)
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
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_640 : ∀ i, 576 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_640 : ∀ i, 384 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_640
private theorem wjoin_0_640 : ∀ i, 0 ≤ i → i < 640 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_640
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 640 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_640 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 640 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 3 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_b0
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
private theorem z5_c4 : span (Z 5) 1 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 129 → Z 5 i = true := span_ok z5_c4
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 129 → Z 5 i = true := range_split z5_m1_0 z5_b4
private theorem z5 : ∀ i, 0 ≤ i → i < 129 → Z 5 i = true := z5_m2_0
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
private theorem z6_c40 : span (Z 6) 32 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok z6_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c41 : span (Z 6) 32 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok z6_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c42 : span (Z 6) 32 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok z6_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c43 : span (Z 6) 32 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok z6_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c44 : span (Z 6) 32 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok z6_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c45 : span (Z 6) 3 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1443 → Z 6 i = true := span_ok z6_c45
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
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := range_split z6_b40 z6_b41
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1443 → Z 6 i = true := range_split z6_b44 z6_b45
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
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1443 → Z 6 i = true := range_split z6_m1_10 z6_m0_22
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1443 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1443 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1443 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 4 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 964 → Z 7 i = true := span_ok z7_c30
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 964 → Z 7 i = true := range_split z7_m0_14 z7_b30
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 964 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 964 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 964 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 964 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 15 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446738305300070400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738305300070400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446738305300070400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113720__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113720__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446738305300070400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446738305300070400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113720__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113720__k11

theorem PEqualNP.Outside.V_meta_113720__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512565051112137505517233766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113720__k11.Seven.upper, PEqualNP.Outside.V_meta_113720__k11.Seven.lower⟩
