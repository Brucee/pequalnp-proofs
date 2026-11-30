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

namespace PEqualNP.Outside.V_meta_113053__k11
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
def goal_63 : Nat := 0xfffffffcfeccf000fffffffcfeccf000fffffffcfeccf000fffffffcfeccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (2, 34), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 48), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 26), (24, 28), (24, 56), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 24, 24, 24, 24, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [18, 34, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 25, 26, 28, 56, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [12236481629224, 36314303959586, 26530199185456, 23231881553956, 12185379021330, 36387316900904, 23231663448612, 7744382052364, 23231596732976, 23137108629785, 7838719158306, 36331532202018, 36374196653081, 36314351939620, 36331482329128, 12125248958489, 12236480061992, 7838500661284, 23137107453977, 7787332511769, 26491761724434, 26530199769648, 23193379677202, 23193229203737, 26418899851532, 23137544839698, 23137545097753, 26479029265420, 12142277829145, 36314301998114, 23137545105420, 26418900116492, 12236481498137, 26530367671336, 26479029658649, 23137545102361, 26530132791848, 26478592003097]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 44
  | 5 => 599
  | 6 => 2226
  | 7 => 1083
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb5efed8f4abe816ef7ca6d1df6503c8dcd12d2adc459c78d1bca28bd1a2aefbd0e0a6dfbecf9fd3a817dd87a5c96968a268e4bb8e8a58867d9afcca7c4ce8d67bafe97f74f8f6276f718c9c6efcf23a6e2bcce86e1760a268b1364e5d1255c7548e828a51e6fe8148da9ce048d8fc8d44350e133cf2c6153ba1988435d7b11a30de331f2d64ca652b3f4278243da99f2331ebc71addcfe019c3be5719211d4b179f4ad11739931c11831db4093bed70
  | 5, 0 => 0x1a894daf1a85aaba1a4f146d19d1d0fb197435721814fa5e17e16cbb174baffd172d7a861549555a151482c815098d2114f733c71470ca111461d860142c38d1141af91413fa417b136f256d1357a2b61354ee9512b6d5f212a2e18d1261b36f12334e29119868d310ac97281088f77c10630eb0105b3d3c0fe686f40fa5721c0f9a9b160f6d317e0f5acdfa0f2328be0ef666ae0e89fba30e3fc0e10cdabeaa0c5446f40c0b87bc0b57803c0a7f6ee5095b78d7092e979d09046743074d3b4806f321f4067a7c2a066357e105a1a7180588b0970524cb04045e9e5c03d88313035cc8d10300865902f4294102c109460290942e0242c7850208b0e301c6a7e0
  | 5, 1 => 0x365a15c836444943363425fd361d60623571553f356c98eb354f5a1e34ff70e934ea27ea344926c2340852033339db1c32b225133281c1e23272576831d4e27a31b4b3293108df82309b1b4b304c302c2fdb9ae32f2620952f196c1e2d2881272d01f4252b6d92e42b4b215d2ab8fc932a130f7d2994622d2993c73b288228502806f52d27d74021279c0bf4279293ac26d3d78f26b1e5a023a379772393acae235befb722d30a882205a48621cb273d21aa89d32170df6a21253ea9210111c120e001921fcacef91f44884e1f1472381f139f521e83e0031e55bae71de7a0f81dd738f91dd6835c1dcb49671d32cac11ca7d4641c36e2d91b90e7ca1b7d2e70
  | 5, 2 => 0x4d6722234d5d4ae94d433f184d2c9e974cb7cff94be9da614bb6d0324bafa9704920121648ea7d82489d43b54852ffde4773c1594770f2ed46f3ef8145d4897f4563cc5145480f64453db3c644cf14274403c5fb43720c104363e69042f47a5542a262be42577afe4251db9040897a8d40607c2a405b3b28403c7cf9401bf17b400ca4233fe198b23f88e7583ee0bfce3ec4a2f13e400e993dea08093d46c4a63cb5d6b53c885bd83c25c8fc3bd3d5673bce58383baed5373b8530333b4b4a073b376d603b2db05f3b05c0963ac2b51d3a16e1763a0212f73989357939563f5038cad4ef389811ca3838a92b38092b6d37f2009237bad15e3768f25b370def87
  | 5, 3 => 0x6801858b66efc1f166d5caf26681343f6652bde8661fd6ca64faad0a64dbd4776466d1c56465a10563fd1c4a63b8dbbf62d0c0ea62531cc86243ddfb6212601d61a54c096174c6ce61402c516100d53f60add8c4604f2aa25fd9e9c25e56b7345e4d60fa5dbcd6f25cba7f775c59482a5b2dede75ad42a025a6c2b475a6a6e375a49b68b59d9ca915980e3ff58d510585874286e5846e6525846bcd35817fdfa57d4e30957bccbeb5791d49a577ae49c56f4757f56e710eb56b20eba55fd3b7955660296552097f054d250c9545bb876529dcb2852649a98525c5bbc515079bc512e625350534e355015a0d04f4185224f29cdb14ec4611f4ea6f0c44e121f22
  | 5, 4 => 0x81a55d20810f8150810a8f6580abff9d807d85f67f6ddf227f5f1e237f48cde17f483ee37e3d42517e0612dc7dce52b07dcbbcee7d8186c27d0c770b7ccd7abe7c7b6bcc7c53ff687c26f7ff7bb3daaa7ba7abe87b95da347b1162ab7aea068d7ab231de7aaad45f7a9865ae7a24665a79feac8079f16b8d79a45ba578e18cf778d3160577bed80c77abfcaf770d7f81770674da76c66b177659f05b7647eb0b76340f20760d5d217594d8e87446f23d73cfb16972baa179726e3e3b7230660b71d28da071ce9e767196bdf371103dec70101ca8700d18096fafde676e82a3186df692086ca88f966c7aacfa6c13e7636a8942ec6a54f5646a528db068fb6ff9
  | 5, 5 => 0x9d42def79cc05be09cbb4d049c81411d9bfd86389b30e69d9ac5871e99f1cb7f99d63851995cc5b8993b2e0b993b09e699396993991dece4990f63959864e56c97c246a7978b25a29729607796a2aefc95901ba5956b345995497c0694b2e4419488f860937981eb936400d192e10c0c9295a1ee9293f05391e4643f91ac8b5f90fcb16d90544384903c0f478fff8d0a8dba5d248d50007a8d270cd78bcc6c4d8ad68c478ab1856d8962fb1189058372889c2c308879829687eeaf7987c23548879c3ffd8719c46d870bdb76863432d585eeae5985ddfa5085b3d314859aea7b8489ca58842c7a0a837b95cf835685b983266cd38292c9a5828600cd81c3dadf
  | 5, 6 => 0xb7d063b9b76dbfdfb72c774bb6f89fa8b6bc6e22b6a3cc6fb697e1c2b6958386b68ce971b67a3edcb6479b20b5e2489db56e63a2b560e5b4b4b94bb9b4599ddab423c739b377d0e4b220a5adb1fa8e92b12d859db0b68054b07ac2a9b03388cab00d1fccafbae04faf500badaf26caa8ae6817fcae5ba9deacffb55bac5b8f1dac1a23c3ab9aecf7ab732be0a9ac6ab8a94ac580a90af7a8a905a175a84ab352a7ed0588a7d8ed6da7a02c5ca77b858ea6bb0a37a6514ce3a4bebeffa4a186dca49efea1a362cce0a34d8d29a34232a3a331e88aa2e953dda1f5531ba14c7d9aa0c687a4a0992796a0653c6ca053b1ec9fc800499f49d2059f1a2a099e340a53
  | 5, 7 => 0xd725962cd6fc99abd5e5f376d583c3dad49f69c4d264b85ed24b59b2d1cfd684d19be08cd03bd5b7ce6f477fce38c847ce234197cd8d1d25cd629f71ccee2de7cc46bd39cbaafcdfcb7dc838cb19bdffcaf40ae7caf38a42caf05cc9caedd807ca9f103dc9f370dcc94d14b5c8c74b52c65e6ba8c634af85c59ce7d6c5253237c5153fa3c512b6dac50eb80fc3158424c2609558c1db44e6c1c6d95ec184527ac10940e3c0e147c6c079f4ccbff9f53dbfcef5f8bf9ed573bf5298e8bf06c7edbe72e73fbd71f0a2bd58d15bbd2e41abbc1ef605bc04f445bb7c5740bac199f9ba319b7eba1ee1c6b9937077b92224f9b88d52beb850c4efb80b3b7eb7e13a5d
  | 5, 8 => 0xf478dc3ef3d8d1aef3d5500ff312d809f2f2f485f2f2dc26f2db0d1df2b41d9af1256e4cf117c66ff0a5e246ef542109ef37d8d1eed42098eea9acd4ee573af4ed2eb434ece17079eccaca96eb2a84f8eaea9680e9b38133e940df6ee919624be8184f33e7d6598fe7abc1c2e727e803e6e07243e6b87bebe53e6313e5070073e458ac50e2f4638be2e6b075e2ca023ee21490d4e1e1a86ee175cbade1528627e12c013be00ad251df87fc9bdf4ec131df381366dec61852dd914d75dd32b55cdc9b9335dc4e9026dc015c72db6247fedb5f1970da9885c5da500c74da49c862d9f3d78dd95ec312d91de33cd8d1d876d8894913d81bba56d7efe5e9d769ce4b
  | 5, 9 => 0xff1cd5cfff192a09feb1cdcafddd02f3fd8f7c32fd6789dffcebf0a5fcc85999fcbe428afc9d3d15fb096a52faa535b9fa1027edf9d32d98f8a1d31af867b88bf767be01f6a358e3f675ac2cf63127f8f6227cdef5fbb6fff491430b
  | 6, 0 => 0x74b4eaa0744552d073d06f2073a1e580731e848073171830723b13c06fc084b06c73e9906ac1f1606aa83e806aa428206a973f706a0f18c06859ddc0623cba805a0c981053de0eb050458f204acf974045dd3cc0413870c040f9ee50407dda403f7a40b03cb9f6103c8465603bc4e1f03abddc4038c291503542181032c26c1032bb4cc031c72af0300d05102cf3d8b02c7c3f70282d72b027f61420270f0a702620266025e5084023a8346021c0a0201d1a7a201cfc98501bb348101b0da2c01920da201915bcb015e878b015474d60142607d012911ec0120f50d0110f0d100f0f7d200d2cec200a0b0a5007a657e00635879005c6497004da7b000276699
  | 6, 1 => 0xe62efad0e38b01a0e35ce700e2170140dff27980dd920b80dce77e30dbe9d660d8c2bd40d8980780d73b5410d4965320d28bfdc0ce0e7820cb26ec30c9536490c8aade10c80e6530c6e00580c6a680a0c65614b0c5bd8530c4e1af20c30475c0c3031440c0dd7680bed97cd0be385490bcb394a0bb5193e0b8473b50b845d9d0b38ebe60afd9e660ad0faae0aaa7d3a0aa819660a5e191c0a450ed20a0424c709ef5a5e09dde17509b87a7709ab2daf098ce8660985e6eb09643866094735c209371a260935e1c208e7082508e4bec508d010fd08aec0ce088fc13e0883171b087edc3e087e210f0861316d084de90c07f028d40773eaa80767284d076544d3
  | 6, 2 => 0x14ea855a14d9ca7014b67c2e14a92a141492531c147ca217146edd9c1456a98c1440bb0014390a691426d7f91419d614141710ed1412610513d1216f137b045213416f15130cc59b12fcf00812f4feb712e4520812e25bb912a2e18d127fcc1a125b452f12529928123d766411e323be11d6df9d11bb5fe51188176a11871957117c6c9f116d30441165b80e11647fb0114cacdb112cf0ca10db8f9d10d8d95310b44504108f86a7108d6dfb107ccc2b105df8b2105be58b10583fa8103aa9c110306e62102c0afa10130d2d0fcd11680f78671a0f6bb7840f6adb3d0f4cb4460f3e842d0f3882430f24fd2e0f1d4f220eabf9e60e8ba1f30e892fc40e84ae11
  | 6, 3 => 0x1b69c04a1b3ea7541b2ebe321b2e92191ae79fb71adaa2c01ad872391ac1a00b1ab036231a92d3ad1a85aaba1a77faea1a7543dd1a04c15d19ffae0b19f7b75e19dd435619db805519c2bfe6198014571965cce8195d11de195ba19d191cdc0d19098a7918f7901a18e71bb018a5700018739f7318339628180326041801d73117a4fc3a179426ee177c84401768039c17634af217616bc01756038a174baffd17442904172940b416f4bd9116f2b71316e968aa16e7c4d316ce9ffd16c82cb916c66d2e169a44a51692fa08168abb4f168272041679af0f16764e001642b0ca1602441e15f978b815e7266115c7d8c51575aca9153f610f1513497c15019004
  | 6, 4 => 0x233463e32332c8b522ed074d22d30a8822aa2c5a227d76022251ff68220ed72c22094a8b220256a921c625b821c2d94f21ad412121971085215529a22135e31820f75b5a20ee334f209e212c208757682080c8032079e9312012dee12001fb171ffca32d1fe8adaf1fde25e81fcdac661faaa9621f643d491f5043851f4400ec1f40b1f31f2117ee1f1208151f01a0ae1eac8e6b1e647e261e46412c1e3f4d4a1e2b10ba1de9dcf51de6d6d51ddcb4371ddb27851d9b67cf1d96888e1d7f3d131d793c9f1d6e89f41d5b138f1d3d16731d2f53de1d28f5721ceb01671cc21ae81cb907321c6863f71c67ad571c5e45b51c57ee821c4fd5821c37c9811c06c714
  | 6, 5 => 0x2a348fdd2a33f0f02a14711329faa0ef29e98c4a29bf609629b13d062944d2ec293ab390291e187f291d7b1628f2acd728c9695b28c57cdb28a600a228787444287524372856925a27f9d61427bc766a279c0bf4277100c22761067a274262f9271c0af92710a2c3270e321a270769b426eca7fb26d843e726c174ae26b4c9c9269cf27d2686b2d4266a0530264d853d263971db262f3b9c262c23dc262903e8260614fc25bfb28025a9f5f825939c472583c122254d6443254a09ad24f23b8224c8784b24ac95762468e7302418bf8f241148c523f2c5f123e1773223cb270a23c362392393acae23844d18237f58b423755fe02349fb55234777452335a38b
  | 6, 6 => 0x323f48cf3214d910321213ce31c976653174cb8a31445117313e1908312eb67a310c9c8b30d6747630cf848730cbe07c30ca8a8030a56afb309c702a30843acc3082e2d3306914e63059663c3058c0653020e8262fbb95322f958aea2f8549e32f3723002f25560b2f085c782ee1849e2ec5bb312e82d8542e672da42e61a2d32e5ce8c32e23c6002e1f77a52df5eb342dd4f1a82d9753702d7c113b2d77f2592d6cede02d652c372d15b2c82d152e5e2d06d4eb2cd8b91f2cd4fb9f2ccb393b2c6fcbe02c49028d2c224c902c1706cb2bdc6d1a2bc607db2ba593ef2b8e800e2b2d316e2b0586a02ae931522add4adb2abb43152aa7d91c2a5e4fbe2a5da1ce
  | 6, 7 => 0x396315143958205139506fb63918a00e38e43aef38d81a4f38ca7f2e38b582173882791f383c03dd3833c58f381b167137f3088337e1877237a610c037866f113758db66373305e4372947ae370d76eb36f2859e36ba137536a75b373692e3203687f2d8367ff6ad366f997f3649c639363250b435d6d89a35bd609135adb6fc35a90238359c0255358cfa843575707e3574572e3571c985355c5a49353ea5f8352926d935073c9e34c590fd34964317346868293460a2d134477e943419bd5633bb875633a457e1339ae0f8339273d83386b123337d025e3360491b3334e2be333277b3332e550833292e07331d4d4f331535e13302167e32ec9db632631be5
  | 6, 8 => 0x3fa6ae2d3fa14d473f8917d63f847cf53f6dc2573f4d2ac13f446f073f3a527e3f349da03f2cff073ee6ac603ee0bfce3eb96c723eb7a7fa3ead01383e804b943e65f05e3e2197f13e1787fc3e13f52c3de479643ddade863dc1e23a3d988b833d1fcb703d192f863d1653c73d0964093cf2d1dd3ce31c9c3ca52f1e3c9b23ae3c998df33c7d3ccb3c709b403c55f1333c42916b3c370faf3c32255f3c144d0b3bebdee63bbd796a3b4051343b3165fc3b1828e53b05c0963ae911df3ae7d0a73ae0c0593adf412f3ace85f93ac792173aa243643a947d8d3a8e6cb13a3ec4f93a0d2d5f39efcfc439ddb26639d94ba639d5d0ac399f79f5398166223974e3e6
  | 6, 9 => 0x47abf32c478537a34771761f4737352d472f707946edc15146d93eaa4684d0d546687ce3466710ac46598a494647a56346318b7c463015484618114d45ecefed45d1d18145aa01d445963613457ce9e84572d42b456a0da9455665ca454a8f0c452dd6fb45178d9044ef400344ea626c44809a334471ded44444bb374403c5fb43ce69ec43c88dbf43bb798643b5700a43a44fc64398e790433b7a23430b758942f47a5542e0304d42cfde7242cb120c4251db904220525e4209a8fe41f6af7241d1413241d0b38c419aab8e417e354b417553e0416702884158260c411f391140e4399240af250440998d924069bbff40174a3b3ff1b3ea3fc061a43fbde858
  | 6, 10 => 0x4f2ad7144f17c0474f05ade74efc39e04edf59054eaf5a494ea3d3374e7080e64e51bb324e3aeacd4e30feb04e2f67324e11a42f4dddbd3a4ddd40bb4dd99c784dd581524d9404604d8ea7134d6a632d4d54c2514d5425494d4ed8184d4e38404d0522bd4ce105324c90df3d4c41a5474c18075c4bd252364b6a24814b69f9e04b61e6314b6036db4b213aa84b1234654b0a6fb14aef72714ae52d904ab798c44a925d2c4a923ef749aa6efd4979c319497971f74974297e4962106c4957e920493630344925c428490a15734903a9c548ee2f9648e048ae48dc2ce348cbcb9048b026f148aa915d4895a3e94866a60f481a46ba4814e06448055a2147b220e4
  | 6, 11 => 0x5667706d566162e956301aa355d8b48355ce3f8155b48776556673e855664940555ecc755545d1d3550abdec54da633554d45cb054d31b0054beeeb254ba759954aa3e2f548d40e6546fa0ed5448f617542fa957541fe29d5415a57f540ce6b353f10e8e53d9e84553bc11e753a20266535b9afd5358e49b534f9b83531b27ed52e5fe1d52d83cd9529fba64529f7bf552916cdf5290449e5270a0265242357651fdb54b51d9883e51d53b5d518c985251554ac751042cd050f19bae50ef708950d52bc650cf3ef750ae1bbf50a658f450800a0a505e8cc24fbb12c84fb1818e4fa8ae874fa780704f9eaa684f8a5b4b4f7b00dd4f6cd6a04f5469884f2ff02c
  | 6, 12 => 0x5d454e925d2a777a5d06d9565d017bdb5c8091a95c7e43435c6f92b05c5e339a5c59482a5c52ff2c5c4da0e85c22b63d5c1c8a2d5c1c1f025bbfac375ba1659f5b8cab0a5b67748b5b6021595b2f8bbf5b1c856a5abdb0d15aae4c025a9fccc95a8cb00e5a82c9205a6d8e545a56c5fa5a3ab9d05a2630c35a1edad05a0242a659d783b559ad8ab7599f16e65992ad1d5983aba25951222e5948ee2a59417320592ec8b7592e0344592bda1e59261f815918e547591381dd58df139658da297d58a952bb581f4b2f581edb6c58040cce57e4acff57dc1a7b57d2d91757ada84e579e8b14577fa7ce57701574572a9abb572121135709be0056d28a065694a492
  | 6, 13 => 0x64cf1649649790ec648dba396466d1c5645c31c9644cb143642c7e8c6421cf336403955063eada5663cc1f8063a95cdc63a29e026380de9163767e4c6361f6766354f8426343286f630b7bff62fb132762d7517862d0424562ac4624627534ba626a2d946269df11624a6bf4622335d661dad321617e5c616176eefd615ffae861313ef861104d2d60e511ce60cf8415604a91e86023d3335ff46bb55ff120485fce5da45fcb824a5fc9a70c5fbd69ea5fb8f8545fb4ab965fafd9e55f634dc05f5e014b5f23304a5f1a21be5ee1a3815ec9a9675eb2b33f5e7178405e5dcc0f5e5cf4c55e4a749e5e2a25245df0df425de64c605dc0b3195d6b6dd35d69a163
  | 6, 14 => 0x6ae811116ae617c06ac32f9a6ab5ad066aafcc266aa59c146a937e0a6a8234f66a7784b66a60d4496a5b304c6a5b179069eb9c1569e439ed69d97a0969cf5e9669b07834699eb8cf69877c04697a9e47696691be695fe4d2692ce4c4690ea340690203f568fc125968d60ea468d3848068c940dd6899b2cf6846f5ca6814ae6b68134ca46806c5016801858b67c7112067ade17b679aee0e67921ba3671e27a766ff516766f9818866f62a3366dbc04c66c8d79066bd17f266b62cfb66aa094c668018586632b3ca65fe35a565ccf43a65c3b99765b5203965a6801c6581a161657d22846564cbee65382343652362f06521132165116b2264ec3b3a64e44168
  | 6, 15 => 0x7178a3a4715b5fcd7155393271406e98713f41d670e8ab1970caec6670a9658b709f75877094e4687094df4c707dbe047071a95d7042890470051b006fde726c6fbf14e16fbb97076f9c06236f8e87076f8047b06f7dafcd6f7019226f6bc4636eeef0fd6ea7c7856ea2ace36e9c42ba6e75901b6e67fb316e3f9ba66e3bd3816e2099916e0726606de9794b6de0e53a6ddd8f946dc9b71d6db1567c6d9f6f176d622dac6d55ad396d07e3fc6cccf6586ccbf1b16cbc1b146c73f9c46c6528a86c6352d66c13e7636c0cf96f6c0345aa6c02236f6bec80e66bdd55766bbc49556bb0531f6b9b09886b8e682c6b564fc86b50fa1b6b1075ae6afd88186aed1725
  | 6, 16 => 0x78c733a478b4428778a1f0a5788e6d497875334a7810c3237801950377d3b00277c33c6177a4ca37776215b87730f7cf771adf5076ed538b76bfe6e576a4b293767f7a39766b6d2c76603bd6761af1ea760d5d2175db4fb375d10a4a75c9bd8f75b70d84758349f8756cde637561205675464425750ac3d8750a9f4874fb71a574cc0a5b74b3d2c8749da26374650d0a7459c473741523d573ce6cb273b6ac4373afb86173ae3458738d3c09737be10372ff7ad572e4e7ad72e1686272b5b2607280a18a727e8ec572605ced724acee5724441de7237ac4e722b2f18722597be720714e97206a3bd71f8f1c771f7058d71df159671ce249771c0409971aeb491
  | 6, 17 => 0x81ebdfc581e036f781c588a48199b4cf81831c8581694c888115ff0681029ce380fb55b9809fa5f5808bda1d807199be804f83a1803eebfd803226f5802683fb7fdc51257fd69ac67f99808e7f8d50a47f8677f87f2fcbad7ee97d907e685c9b7e4d9ba47e4c1a387e3d42517e2239197e14bd517df672ba7dc90b447d8f7cb77d36d36a7d34a9007d2293997ca64ce07c8c76107c696c817c6543ea7c21a4f87beb928d7bbcc2a87b54894c7b299c897b15ee987b10ef017b0611457ae098ff7ac4318f7aa70e2c7a7ef0867a74ad4e7a3223ef7a2ddffc7a1b738279fd4a7279cbbf4879baccb2798902d47981b3dc79134aa078ef740f78eaae9c78ca4b83
  | 6, 18 => 0x87cc16fc87be881287bb583487b7621e87a419f1878245b7876e5c8d8768b2ca87613c0287609559875c9fc48735f0b68733c81786ee53f286a9da798661bed6864adbad863c4b9385eeae5985d58be585c92b7c85bfb1f985b2a79685a6dfa285972e5d859703a08594e3ba8587a68e857c14ea8566ac55855bc94d8521f79c84eb2ff984d4a58184c8785b84bd147584a4658f847c4d18846abfbb845dc2508441b93e83f86e1b83eb238383d798bb83d2338383cd53da83c2ec51839bcb6a83827b88836405198344193f833f4fdc833ea177833ccb088331ea9583237196831ffd5a8307be8782e56485828324928256b78f82435bd38215202f81f8d223
  | 6, 19 => 0x8f48c3a58f42f14c8f3ff0668f3df72d8f1b5b5b8f0a429c8ee7445a8ebfe1518e92e91f8e6d4c048e57380e8e5227c38e24b6c48e03bf888dfb23128df2e4368dd4abe98db529bc8d839d798d7d9de38d5331338d50bbf48d1d29358ce0feb48cd781548cd353458cc53a928c66b7398c22ca0a8c1f30358c034e378bf354c18bcd82e58bcca44d8b67f2148b4211188b0dc3298b0d9f6e8aff8d4d8af0845c8af03ffe8ad473e48a90f3578a77288b8a61ad658a44cc9a8a27aab289e2b31789dbd34189b7e9ab899ab13189867d52896fe2f28921a23c88f1e5d288a54dd5889c2c308872819588659a43885bc454884b63138847cad2882bd40887e90ecc
  | 6, 20 => 0x9769c8fa97620dce973574c89728d2d09716d45f970ee745970528f396a3b84f969ade58962ced2c95e17903959b5f1c957a51329569885d95367d1f952d84f89518067294b97759949861fc945f04c8945ed8439455d8aa944c28d99439bc7693fa387993a3241d938889679387f31393566aa393515c12932a29bb9306338592f8097f92e3794a92e10c0c92c49f5a92b72fbd9294944c924d9c75923b4d43920b31a291f0004291d02bb991a67efe919d30bc9193c3f39183b672917a4d849171fda3916aa19a9156398191544f28913376dd907c503390583bbe901f3941901c981a900200c78fd048e28fc3eaba8fbbc5f98f9453f88f8ef6348f740185
  | 6, 21 => 0x9f1ada149f1280a39f0abbef9ec13c549eb5cfe19eb2ed179e7a808a9e687bc49e3889469e2917319e21f99c9e17cbfc9dc023059da4072e9da0a9d29d83e86f9d6fc8f59d58355e9d098c519d07c8ca9ce920829cd7c86e9cd3274e9cc730ca9c79d4429c79a0d59c64f7779c4fe18a9c3e1d799c2513509be5e6819bd032639b8b010e9b5d5b049b50b54e9b4d227e9b4bbc149b44c8329afc5c499af1a6d19acf7e069a91fdfd9a7eb7879a6f9d909a5088a299e249eb99d686b99970388c9955506a9941429c993d5a91990f3f6698f8281698da40c39868164898636bbf98594b8498547015984507759838bfd6979dde0e979933ce979221f79770bcdc
  | 6, 22 => 0xa6dedfa7a6d91a4fa6cf8c91a6c4db7ea6c1cf20a6a02efaa6927e36a68fadf3a688a08aa65e6afda6402e78a620007da60e9a5ba5eb7ddea5e78c65a5c3252ea5860be7a55a74b0a54cc840a5349290a533cea9a52d92a2a4eb6bf4a42185e1a413ad02a4105ff6a3f85c33a3be3583a3ab55e4a3951c9ea37fa95fa34e9104a2f7c798a2e9dc46a2c7907aa2940fd7a2845312a252df2ba21e0a8aa1c2be33a188d53da1550e8fa1520cffa137312ea116c3ada0e6f21aa0d051c2a0cb0629a0c89a53a063340aa05598a7a04686a9a03b1e739fd456449fbca0009fa1757f9f99ae619f9736709f90bdbe9f900f289f6df0e49f6083199f5d440c9f28829d
  | 6, 23 => 0xadd15b64adb1b80dada1eb12ad6f0ce6ad5ea667ad5e3b4dad41bf5ead3d4463ad0ef62bacf202e9acd92b34accb79afacb904a5acac4508ac9ed1a0ac905595ac78252bac54ac7fac2c922eac2ad0f3aba6a522aba085baab905fe6ab6263abab455871ab32ee62ab2ae6f9aaf3f215aaef81dbaaca9169aac1c22eaabbbd70aab6fb82aab09c49aa9cce58aa66187eaa4db952aa4d5ccaaa0c4fd3aa0b27dbaa09bcfba9f65c2ca9f38682a9e6382ca9d900c1a9b615bea9ac6ab8a93f0c6fa927c778a8aa8a6da88a08e4a80b6768a7b51e29a791a954a78ee3f4a7876473a76625afa7413c57a7402b2ea720c412a719dc19a7023bcca6f02346a6e9f232
  | 6, 24 => 0xb65ace33b64679e5b617eccfb5fee40cb5dd9537b5d1bd8fb5ad79c7b5a988f9b58fae63b587f407b57eb71bb5058be7b4ff49ecb4fdb552b4d3b8d7b4124c57b40c0c8bb3985e08b34b8815b33b6ccfb2e55436b2d771ebb2c9f5a5b2ac420db22aedb1b220a5adb2171842b20295ffb1d533d4b1acf4cfb18b9d34b184f7d2b17ffef1b17d5d6cb15941acb13bb3ffb111525ab1072594b0d8eb48b0c28d96b08cf081b0819fafb0657eb3b0655dbeb04949e8b01037e0b0079166afdeaf70afbff875afbdf924afbd5ed0af51d5a9af35fc04aef5f4e9aeed0c4faecef14daebf4213aea18700ae943e4fae6817fcae5f5ab6ae2ec3cbadf0db2aade3b66a
  | 6, 25 => 0xbd50df20bd336f56bd1e8435bd1b794ebcfc5e97bce4059cbccebb4cbcb6816ebcb51456bca2df68bc97ceffbc82cd3abc4c2b63bc4af4cebc44e4cdbc42098bbc03baedbbdbc89abbdb6806bbca9038bbc0b9e7bbaeac0dbb7f30e1bb5cf69abb20fe0dbb1e73e5bb1d02e4baed8d9bbae1668cbaca3eaabaa33badba07fc03b9f80dc2b9be2bf9b9b237d9b99766f6b9740067b9586fefb9483c14b8dffdc6b8d98466b8b723fbb8ad7f39b88b60e6b87f0e88b8749894b8391510b8139d58b81345dbb80183a2b7ed4b8fb7d870d8b7cc6bbeb7b18c90b7a7018eb784a116b755253db74203acb72f1013b709cdf7b7055a36b6efaea4b6d8cd6fb6a9ebdd
  | 6, 26 => 0xc513453dc4f8b4ddc4bce472c4b75487c48f42f4c4573584c452bcf6c444b9b7c43dfe9ac4300942c426d779c405a571c396b020c3922af3c386462ec31d0abcc3019b36c2f26ad5c2d4eaadc2cf8e29c290f99bc26fd132c23c1fbfc22c862bc223ba82c1f999d8c1db44e6c1c6e78bc19962dac184527ac183ea12c14dc631c14dc08dc14a5b8ec10baab8c0d771f9c0d262bac099c14fc094a830c07d2ccfc05682d7c003e921bfcef5f8bf89d1c3bf818b26bf49e520bf2582a5bf176b9dbea01cbabe9e307abe521a44be4b7f02be4b0382be4a5590be43ef97be251f1ebe0a1de6bde87088bdb26f93bd9f050dbd83b7bbbd6784debd62c6a2bd522f4b
  | 6, 27 => 0xcc807bc5cc679555cc5fb16fcc5a1f5acc526e38cc22c925cbefb079cb8e10fbcb6d6a53cb6188e6cb4065b5cac885afcac03323cab28baeca8ab1a8ca7fc677ca6bfb37ca6a809ac9d7e03fc9c73859c9973af8c9723bc0c9189a62c91682c8c90bced1c8f9af64c8f46d55c8e3bbe5c8d6c0e0c861adecc8400c60c828ca87c81f4512c7f3b449c7ea240ec7b194f6c7af3e81c78f3582c765667dc7477ddac73f404fc71c2625c709aed7c6c4477bc6c0ce4ac6bd50f6c6b9f796c6b1f2e9c6afe9e5c6936ca8c65fd4c7c65e6ba8c65e3ff9c63b577dc631aee6c60715a0c606effbc5f545eec5f2776ac59ce7d6c5938cacc5769d1cc56ca22bc54edd83
  | 6, 28 => 0xd447011ad3dd6a0ad3ca4879d3b30d2cd3988779d38e3526d38a77c7d36b7282d32b4f54d31ff20bd3011eefd2e31300d28779c3d27ce222d27b0670d25a025cd2594467d2534c70d24421bfd21f8061d21c960ad2098f46d1f6bef8d1d895e8d1a7b54bd19883dbd189894dd170c263d15bca1bd1370472d123383dd0fec72ed08b30cbd087785ed07dd17dd069b8bfd04f4769d046bf35d00ca78ecfdf0eeacfdba4b7cfd61482cfc5b973cf7e45bacf3c2a5fcf14380cceff9216cefd3637cea0ddaece9bae59ce71e443ce5ac5afce5abbf3ce1e4839ce12717bce0cb97dce05a239ce04f4c9cdfd96b0cdcf0cb5cd9b0d85cd4d26edccc8eefccc9b7c2e
  | 6, 29 => 0xdd88b0f3dd702f30dd2e1100dcde9eaedcc9f9a2dc8c2deedc68c8a8dc3bf838dc123930dbd0fff0db58270ddafe01e9da5e0d86da251fd3d9fc28ebd99b76ead960ce75d90b76c2d8f6c28dd8d3399bd8af0c8ed88dc970d859518dd84f1c7fd842e34cd833f3e3d8220052d801cf71d7ecf578d7b1e63cd7a547b1d7a4c347d79e58a0d78ce627d7884408d7766248d775e161d775d268d750a20ed732f190d70da7f2d70c055fd70a1fe6d7073065d6e942bbd6c76f17d6ae20bad6871de9d64be3f6d643a811d63f1363d634439fd6306b5ad62dfe99d62b9a69d5f2bbd5d5e43837d5c70b38d5bfeeb8d5becfc7d5620d4dd5218509d4fd6b31d48eede0
  | 6, 30 => 0xe572c578e546899ce53e6313e5261609e50916fee507d126e5004e88e4c5bc9de4bf48f6e4953cd9e4109370e3e13b34e3d471ebe3cd2715e37804bce3451700e3433d8ae3120e08e303f5b9e2ee1332e2ddd790e2b37d6ce28233c5e27abc37e25fbd7fe2527401e235a5a9e21c3aa4e210d099e1fe0030e1c8b963e1c42e7fe1933521e16d968be14a12a0e146497be14230dee12b281be11ef245e1091038e1077c27e106812ce0f0fd7ae0c609b9e07e4a0ce077b685e0580566e047c9dbe03b15bde0063bfce0015e6edfd2187cdfb2d70adf31e557df281febdf0a453fdeba314fde9978adde7bc926de00f521ddee4a8cddb835e9ddb1643cdd9afd6f
  | 6, 31 => 0xec118688ebf69771ebe02e10ebc46f2cebbdf64feba4eac2eb735b7feb6d7619eb249dd9eae300c0ea94fe4aea8d3996ea87845bea80d4dcea74cc9cea488acaea208e79ea18acbfea04092de9ffccc4e9f56816e9f4eed3e9eff5dce9ed2fd4e9cf6fdfe9c195fce9bf6018e919624be908ee1ce90016eae8f85e2ae8f04a77e8e2d05ee8dab305e832a85be819b1b5e8194f49e7eb92a8e7d6598fe7cc3454e788c630e76b1472e754bd06e74fbb2ce731a210e6def4f1e6c6a498e6ae5d5de6a54f96e6a3e1f4e689cb6ce6742d63e66b32cee6597bbee643407be5e9e77ee5e696c4e5d8ff68e5c296c6e5bf5f27e59f2db7e598f35be5976cd4e58ab677
  | 6, 32 => 0xf43b6ab1f42d0814f4170662f40755ddf3fdc3b5f3fab505f3c398d9f3adfa2ff3a17601f373afa4f3336a6ff32330cff31f92e1f304dd57f3003d3bf2ef1263f2ecd598f2e0340cf2d68532f219efbff1d18543f19d343af16f0b5cf1662b4cf1365899f126c3acf118a607f0d72f73f0d3738cf0c12065f037184ef0026914efeea7d8efeca372efde14fdefbb2d48ef924ed6ef52b502ef4c0852ef493bb6ef451470ef324156ef102f1cef102adceee49c29eec1b166ee7f03c5ee70bfd5ee679ff3ee1892baee086729edf6860bedd55083edd0674eed9a5f50ed559ca8ed4fbb47ecf0a546ece3ed54ecd78c36ec993de7ec77459cec696376ec2b8227
  | 6, 33 => 0xfac527bcfac4307ffac1ce00fab7042cfab00132faa535b9fa741f6ffa4e3850fa48c11ffa407ab6fa0a95c6fa072445f9ebca0af9c84bc8f9ba6bfdf979ff51f964ae18f95062c4f8f42195f8e35ce1f8dc9939f8ce71c0f8c920f4f8c43d05f8c23d90f8b8da71f8aaeed9f86510bbf8368496f821d21ff81669e9f7b6d36cf7a6b9a4f78ab0eff7759eb3f76dd305f73066ddf72fdda0f720ee6af71b773df719df12f6f17fddf6b8ca74f69be126f6849336f6846db8f6561caff63fdbb0f60e5294f5d240b5f583fd83f58341b2f55b3fc5f55a79e4f52ffd90f52d0b17f5170febf503743ff50128d5f4e73e58f48d1ed8f486daccf48429e9f4429f86
  | 6, 34 => 0xffe65423ffcd5bcdffbed04cffa9ec47ffa4f0bfff995fd2ff982a3aff7b92f2ff6cf4caff63f199ff62afe9fee8feb7febdea76fe9f2fb7fe9d1a96fe95696cfe7c009ffe72dbc3fe4c734cfe2cbfc3fe29f2fdfe1b79eefe08e54afdff2131fdf5ad07fdd331f3fdd2ea63fd54fe89fd49d960fd2716bcfd12f81efcf7cf8afcebf0a5fcb17198fcafc8d1fc9d3e49fc606629fc194883fbeef878fbee2455fbcc25c1fb872f22fb82ba9cfb7326b3fb633f7efb57f77cfb42761cfb3d5542fb2e52b7fb05ef11
  | 7, 0 => 0x1073d4a3106456270f1d4f220ee46b7e0ec8db060eaedc2b0e6bec110e45b9e50e239eb20df434990d8bff020cfc97570cb26ec30cb0c0710c9536490c6db15d0c6a680a0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea20916179c090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f7053de0eb05165154050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f5274030a85b5027df79d024753ff0232bda80143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x1fcdac661face0891f2268931e46412c1e3fc1051e3f4d4a1e268b4a1dfb4ab11dc4750a1d96888e1d919b581d793c9f1cbeb3591ca63d3d1ca116c71c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac2519ffae0b19421b8b18fbccf418723762182129ae17a1d4e016f4bd9116beacff16be2ba416a993be16a299131660a9ab157dfcbb14ba5037148099ea145da40e1426c87513d2224a13bcccb013b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a117ac0b11162bb26114cacdb11228fcc110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9
  | 7, 2 => 0x2ac462452aac4f872a9081922a70021029bf609629a703d029999734299687c8293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af92710a2c326e9630d26e78aef269d98d625f1c52f2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca241148c523e1773223625cbf233e2fb22335a38b228477082264100421e1a5bf21bd913e216e0155216351582151742e20c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a
  | 7, 3 => 0x3aca590b3907abd038ed936338d81a4f38a530ae3882791f3800e7bd37f376e33747a33c3728610b3726a6e3370213113692e3203686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e93380075e337bd49d332af0ac3302167e32dbd398328c7aad3237c454323545cd32227313320176c331fb38f831d4a15631c9766531b123d5317830773155c7bc30f9371a30cbe07c30ad98653058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2da2f9af2d9753702d15b2c82cec9af42cc816092c7a8afd2c224c902be958a62b832bec2b60b1d12b5a38e42b3059cf2ae931522addca162ada4452
  | 7, 4 => 0x49aa6efd49a63be64964c3174926913c490ff18948f3301948a738e648509f2348476cbe47fb653f47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed044f56578443626984421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e423d6f4541f7bc0441d1bbf641b38e97416bc30e4131bcee40cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43eba49d63e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a7
  | 7, 5 => 0x5a9fccc95a2630c359fe078c59f055ac598009fc592ec8b758f343c758c48c98589acb7d584e7c4657eef7d65795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0054ba759953d9c15753cb1d3b53c9293d532813f151f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc506dc042505828d05040efe9500fc61b5004196a4fed32064f7b00dd4e3aeacd4e0334ef4e0075444dbd02604d94237d4cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4b238a544afeec724a9d762e4a5318cb4a3abaf44a13515249f6935349f314bd49d7509b
  | 7, 6 => 0x6a10869769d97a09698ccbd569312ed568f7314968d384806899b2cf68085fc3672bcafc66dbc04c668268046645b3a565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626c9aee6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f7664e15f634dc05ee98ae25ea5d7675e98b8775e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b1c856a5acdc93c5ac0007d5aa9db33
  | 7, 7 => 0x7925775678ed8fab78e5caf778381028782676947825282078247a4177c869c377bc7acf77a4d5ec7778a69a7733446677161f9976d6d9ae7634d98b762b06077608388a75a50a60758f9198754f335c753e177d751d4ba074cc0a5b73cc3af873c9d6b47333f1ae732067517306f3a572b5b2607220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6efad82d6e86f1a16e67fb316d9d83796d2c97716d15c5bb6cbc1b146c1b06786c13e7636bfca8066bdd55766bd916aa6b528ff76b51130e6b50e7f46b3d70826ae617c06a7a24be6a3592ee6a154a56
  | 7, 8 => 0x859ba7a18583242f856bdd2585678de28533794e851cbea0850f19b08505f60184b43a9184a986b684941f588402cd1183cd53da83b40fc983673d738325922d831d3b798285997581e3a36a81e036f781c9af7b8199b4cf819149778164d2ff8115ff0680a0c4e6804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567ec4ae837e6f39f97e584d187e26d7447df672ba7df19bd27dcd5ae67d7db69f7d76abdf7d483bb77ce1ccf97cd795267cd087ee7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157bbcc2a87baac2f97ba446cd7b3afd9f7b301d977b10ef017aee79cd7ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b9221
  | 7, 9 => 0x977d3d9c9716e5d696dc2e2596d76d9f96d169f596a2744c961f70ec960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39306df01922d4f2d9224dfdb91a67efe918653129167163a904ea41b9014d366900c538b8f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8cd412cf8ca504ad8c60d3658c2ce74c8c2983ba8c283f288c0f4c408b9e55908b5ee6068b5e8acf8af4ea418a61ad6589b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a88a54dd58865dea0884a1a7e87a82f6b879233e5871cce6686e89b8e868fea9e8663ed938654e00085a4aeb3
  | 7, 10 => 0xa33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e21acea1e0e7dda1781f09a1537116a13c7f5ea138e8c2a0ca0feca05598a79fbca0009fa82ea49f58456f9f47bbb29ee135369e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d4c0f8b9cec116c9cddf7a59cd7c86e9cd679fa9cc9eb919cb62c479c172ec79be0d8e19b13b0519afd85b69afc5c499acb4d9c9ab8b7ce9a8677eb9a8478e99a6b20e89a5088a299eeea2499e249eb99a208f7997ef51b9955506a9949cbf999330d2b992c389698eb3ddb98c33da398c0fff498995e8e98758bd39847b04f983672d69794ee85978f8c23977fb57d
  | 7, 11 => 0xb6c4d658b676c421b665dce9b65ace33b5eea7e8b5caf07ab5183c56b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b2c3e744b20d9da0b1ce9eb1b193d19cb17e4e9cb17d5d6cb151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676af969bdaaf2e2725aed4c7cdaec04cbbaebe3915ae9f33ceae7dab5fade3b66aadbee75dad0ef62bacfc9db3acfa5fb3ac724a76abf8c158abd1ce00abadfb45aba085baab4cedb1ab083cc7aaca9169aab824efaab6fb82aaa2ac27aa5c6920aa0b27dba98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57f
  | 7, 12 => 0xc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc32c5e84c3210f03c300d66fc2605d6dc25502c8c2374599c216fef1c200fca8c1e72d5ec1db44e6c18aba8dc167c752c13b59b7c11f18b5c0913df2c09048bdc0804dacc0689cc3c0579f48c021465fc003e921bfd79ce2bfbcc91cbf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc770586bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba4012e6ba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7760c77b7604e59b74b3e38b74203ac
  | 7, 13 => 0xd541c232d5067746d4a036c4d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d2869fc0d1fce127d1f6bef8d1f178f1d14559c6d04f4769cffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60cea4683ace5e7691ce5abbf3ce22c4f4ce1679b9ce0cb97dce04f4c9cdffe65ccd974070cd10d5fecc576b08cc526e38cc42b533cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca821623ca472c2aca3c7572ca33a57dca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6936ca8c5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc4edefcc
  | 7, 14 => 0xe26bf825e235a5a9e1c42e7fe1933521e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de0655558e04f2be7e0015e6edeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb925008db4f75d6db399693dafbf2fedab80af6da86b7b4da251fd3da1fed82d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed878299ed7a4c347d70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044
  | 7, 15 => 0xf0cdc61bf0c12065f050fcfcf03126f1f002dfd9f0026914efee9e34efea776eefa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edb739eced80b709ed750da2ed66da21ed559ca8ec993de7ec8750edebfb57f7ebf69771ebcf3f33eaf7c09eeae4bbcbeaddbe6fea4becf7ea3a2400ea18acbfe9e711a8e9bd5441e97bcb6ae920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee7c27ad4e766eb92e6c6a498e6a496e0e6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4a979f7e4716d0fe3c2c3b4e3b8f07de36a6108e3638e9fe3451700e334c597e30e0f1fe27d7739
  | 7, 16 => 0xfffb26d5ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe6ceccffd54fe89fd53b015fd2be6b5fcf7cf8afcee17a1fc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62fa0265aef9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f566c459f5013eedf50128d5f4e98e04f4b826c9f48b452bf4662174f43dba5df36c26d6f33eb280f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82aa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222222220000000011111111000000000fff0fff000000000f0f0f0f000000000a0a0a0a00000000050505050000000000ff00ff000000000000ffff
  | 0, 1 => 0x55ffffff0000000055ff55ff000000005555ffff000000005555555500000000555500000000000055005500000000003333ffff0000000033333333
  | 0, 2 => 0xff00ff0000000000fafafafa00000000f0f0f0f000000000eeeeeeee00000000cccccccc00000000aaaaaaaa00000000aaaa000000000000aa00aa00
  | 0, 3 => 0xf0f0000ffff00000f0f00000f0f0000050500000505000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff0000
  | 0, 4 => 0x55550000555500005555000000000000333333333333000033330000ffff000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f05050f0f
  | 0, 5 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 6 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff1111ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 7 => 0x55005500000000003300ff003300ff003300333333333300330033113311330033003300ff00ff0033003300330033000f000f0f0f0f0f000f000f00ff00ff
  | 0, 8 => 0xf000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055
  | 0, 9 => 0xff00ffff00ff0000ff00ff55ff55ff00ff00ff05ff05ff00ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f0
  | 0, 10 => 0x3030303030303030202020202020202013301330133013301010f0f01010f0f010101010101010100ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 11 => 0x505050505050505050505050000000005050000050500000500050005000500033303330333033303030f0f03030f0f0303030333333333030303030f0f0f0f
  | 0, 12 => 0x5ff05ff05ff05ff0555055505550555050f0f0f050f0f0f050f050f050f050f0505ffff0505ffff050555550505555505050f0f05050f0f0505050555555555
  | 0, 13 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a00000a0a00000a000a000a000a00
  | 0, 14 => 0xf0f0f0f0a0a0a0a0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000e0e0e0e0e0e0e0e0ccc0ccc0ccc0ccc
  | 0, 15 => 0xff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f00
  | 1, 0 => 0x111111115555555511111111111111111111111100000000111100001111000011001100110011000fff0fff0fff0fff0fff0fff000000000fff00000fff0000
  | 1, 1 => 0x151515151515151511ff11ff11ff11ff1155115511551155113333331133333311331133113311331111ffff1111ffff11115555111155551111333311113333
  | 1, 2 => 0x30303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa222222222222222222220000222200002200220022002200
  | 1, 3 => 0x33330000ffff000033330000333300003300ff003300ff0033003300ff00ff00330033003300330032323232323232323030f0f03030f0f030303030f0f0f0f0
  | 1, 4 => 0x3333cccc3333cccc33333333ffffffff33333333cccccccc333333333333ffff3333333333333333333333333333000033333333222222223333333300000000
  | 1, 5 => 0x44cc44cc44cc44cc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333ffff00000000
  | 1, 6 => 0x5555000055550000555055505550555055445544554455445500ff005500ff00550055005500550055000000550000005050f0f05050f0f05050505050505050
  | 1, 7 => 0x55555555555500005555555555005500555555555050505055555555444444445555555500000000555555005555550055555050555550505555444455554444
  | 1, 8 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 9 => 0x55ff000055ff000055aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f
  | 1, 10 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ffffff55ffffff55ff55ff55ff55ff
  | 1, 11 => 0xa000a000a000a00099999999999999998a8a8a8a8a8a8a8a88888888aaaaaaaa8888888888888888888888880000000088880000888800008800880088008800
  | 1, 12 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 13 => 0xaa00ff00aa00ff00aa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa00a000aa00a000aa008800aa008800
  | 1, 14 => 0xaa88aa00aa88aa00aa888888aa888888aa880000aa880000aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ffffaa00ffff
  | 1, 15 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa00aa00
  | 2, 0 => 0xaaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa000000000000
  | 2, 1 => 0xaaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080
  | 2, 2 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00
  | 2, 3 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 2, 4 => 0xaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 2, 5 => 0xaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffff
  | 2, 6 => 0xaaffaaaaaaffaaaaaaff00ffaaff00ffaaff0000aaff0000aafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffff
  | 2, 7 => 0xbabababababababaafafafafafafafafafafafafaaaaaaaaafaf0f0fafaf0f0faeaeaeaeaeaeaeaeaaffffffaaffffffaaffaaffaaffaaffaaffaaffaaaaaaaa
  | 2, 8 => 0xc3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabb33bb33bb33bb33
  | 2, 9 => 0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c0c0c8c8c0c0
  | 2, 10 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000ffffffffcccc0000cccc0000cccc000000000000
  | 2, 11 => 0xcccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000cccccc00cccccc00
  | 2, 12 => 0xccccccccffffffffcccccccceeeeeeeecccccccceecceeccccccccccddddddddccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 13 => 0xcdcdcdcdcdcdcdcdccffccffccffccffccffccff00ff00ffccff00ffccff00ffccccffffccccffffccccffff0000ffffccccffccccccffccccccfcfcccccfcfc
  | 2, 14 => 0xdd00dd00dd00dd00d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cecececececececececccecccecccecc
  | 2, 15 => 0xddddddddccccccccdddddddd55555555dddddddd00000000ddddccccddddccccdddd5555dddd5555dddd0000dddd0000ddccddccddccddccdd55dd55dd55dd55
  | 3, 0 => 0xeaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ddffddffddffddffddddffffddddffffddddddddffffffffdddddddddddddddd
  | 3, 1 => 0xececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eac0eac0eac0eac0
  | 3, 2 => 0xeeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ee00ee00aa00aa00ee00cc00ee00cc00ee00aa00ee00aa00ee000000ee000000ecececececececec
  | 3, 3 => 0xeecceecc00000000eecceccceecceccceecccccceecccccceeccaa00eeccaa00eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00
  | 3, 4 => 0xeee0eee0eee0eee0eeccffcceeccffcceecceecceecceecceecceecceecccccceecceecceeccaa00eecceecceecc0000eecceecccccccccceecceeccaa00aa00
  | 3, 5 => 0xeeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eeeceeeceeeceeeceeeceeeceecceecceeeaeeeaeeeaeeea
  | 3, 6 => 0xeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeececeeeeececeeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeecccceeeecccceeeecccceecccccceeeecccccccccccc
  | 3, 7 => 0xeeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeecceeeeeecceeeeeecceecceecc
  | 3, 8 => 0xeeffeeffeeffeeffeeff0000eeff0000eeeeffffeeeeffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecc
  | 3, 9 => 0xf030f030f030f030f00ff00ff00ff00ff000fffff000fffff000f0f0f000f0f0f000f000fffffffff000f000f000f000f000f00000000000f0000000f0000000
  | 3, 10 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 3, 11 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000
  | 3, 12 => 0xf0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0fafafafaf0f0f0f0fafaf0f0f0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000
  | 3, 13 => 0xf2f2f2f2f2f2f2f2f2f2f0f0f2f2f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0f0fffff0f0ffff
  | 3, 14 => 0xf5f50000f5f50000f5f0f5f0f5f0f5f0f555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f333333333f333f333f333f333f300f300f300f300
  | 3, 15 => 0xf5f5fffff5f5fffff5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f5f500000000f5f5f0f0f5f5f0f0f5f55555f5f55555
  | 4, 0 => 0xfa00fa00aa00aa00fa00f000fa00f000fa00aa00fa00aa00fa000000fa000000f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5fff5fff5fff5ff
  | 4, 1 => 0xfac8fac8fac8fac8faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00ff00fa00ff00fa00fa00fa00fa00
  | 4, 2 => 0xfaf0faf0faf0faf0faf0faf0faf0f0f0faf0faf0f0f0f0f0faf0faf0aa00aa00faf0f0f0faf0f0f0faf0aa00faf0aa00faf00000faf00000faeafaeafaeafaea
  | 4, 3 => 0xfafaeaeafafaeaeafafac8c8fafac8c8fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf8faf8faf8faf8faf8f0f0faf8f0f0
  | 4, 4 => 0xfafaf8f8fafaf0f0fafaf0f0fafaf0f0fafaf0f0faf0f0f0fafaf0f0faaaf000fafaf0f0fa00f000fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaf0f000000000
  | 4, 5 => 0xfafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaf0fafaf0f0fafafaaafafafaaafafafa00fafafa00fafaf8f8fafaf8f8
  | 4, 6 => 0xfafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf0f0f0f0
  | 4, 7 => 0xfcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafffafffafffafffafff0f0fafff0f0fafafffffafaffff
  | 4, 8 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 4, 9 => 0xfeaafeaafeaafeaafe00fe00fe00fe00fdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 4, 10 => 0xfef0fef0fef0fef0fef0f0f0fef0f0f0feeefeeefeeefeeefeccfeccfeccfeccfeccfecceecceeccfeccfcccfeccfcccfecceeccfecceeccfeccccccfecccccc
  | 4, 11 => 0xfefeaaaafefeaaaafefe0000fefe0000fefcfefcfefcfefcfefcfefcf0f0f0f0fefcfefceecceeccfefcf0f0fefcf0f0fefafefafefafefafefaf0f0fefaf0f0
  | 4, 12 => 0xfefefcfcfefefcfcfefefcfcfafaf0f0fefefcfcccccccccfefefafafefefafafefef0f0fefef0f0fefef0f0fafaf0f0fefeeeeefefeeeeefefeccccfefecccc
  | 4, 13 => 0xff0000ffff0000ffff000000ff000000ff000000aa000000ff00000000000000fefefefefefefefefefefefefafafafafefefefeeeeeeeeefefefefeaaaaaaaa
  | 4, 14 => 0xff00ff00aa000000ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00aa00aa00
  | 4, 15 => 0xff00ff00ff000000ff00ff00fe00fe00ff00ff00fa00fa00ff00ff00fa00f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00
  | 5, 0 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff0cff0cff0cff0cff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000
  | 5, 1 => 0xff55ff55ff00ff00ff55ff55aa00aa00ff55ff5555555555ff55ff5500000000ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff11ff11ff11ff11
  | 5, 2 => 0xffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ffffffffff55ff55ff55ff55
  | 5, 3 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000
  | 5, 4 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaa
  | 5, 5 => 0xffccffccaa88aa88ffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffcceecceecceeccffccccccffccccccffcccccceeccccccffcccccccccccccc
  | 5, 6 => 0xffccffccffccffccffccffccffccff00ffccffccff00ff00ffccffccfeccfeccffccffccfcccfcccffccffcceecceeccffccffcceeccccccffccffcccccccccc
  | 5, 7 => 0xfff0f0f0fff0f0f0fff0f0f0faf0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeeeeeeeeeffeeffeeaaaaaaaaffddffddffddffdd
  | 5, 8 => 0xfff0fff0faa0faa0fff0fff0fa00fa00fff0fff0f0f0f0f0fff0fff0f000f000fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 5, 9 => 0xfffafff0ff00ff00fffafff0fafaf0f0fffaf0f0fafaf0f0fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0faf0f0f0
  | 5, 10 => 0xfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcfffc00000000fffafffafffafffafffafffafafafafafffafffaaaaaaaaafffafff0fffafff0
  | 5, 11 => 0xffff0000eecc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aa000000ffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 5, 12 => 0xffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000fefe0000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000
  | 5, 13 => 0xffff3333ffff3333ffff333333333333ffff3030ffff3030ffff0f0fffff0f0fffff0f0f0f0f0f0fffff0505ffff0505ffff00ffffff00ffffff00ff00ff00ff
  | 5, 14 => 0xffff8888ffff8888ffff8888ffff0000ffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff5555aaaa0000ffff555555555555ffff555500000000
  | 5, 15 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000
  | 6, 0 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaeeeeaaaa
  | 6, 1 => 0xffffcccceeee8888ffffcccceeee0000ffffcccceeccccccffffccccccccccccffffcccccccc0000ffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00
  | 6, 2 => 0xffffeeeeaaaaaaaaffffeeccffffeeccffffeeccffff0000ffffeecceecceeccffffddddffffddddffffccccffffccccffffccccffff0000ffffcccceeeecccc
  | 6, 3 => 0xfffff0f0faf0f0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeeeeeeeee
  | 6, 4 => 0xfffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fefef0f0fffff0f0fcfcf0f0fffff0f0fafaf0f0
  | 6, 5 => 0xffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffcfc00000000fffffafafffffafafffffafafafafafa
  | 6, 6 => 0xffffffaaaaaaaaaaffffff55ffffff55ffffff00ffffff00ffffff00fffff000ffffff00ffff0000ffffff00ffccff00ffffff00ff00ff00ffffff00aaaaaa00
  | 6, 7 => 0xfffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccffff0000ffffffccff00ff00ffffffccccccccccffffffcc00000000ffffffaaffffffaa
  | 6, 8 => 0xfffffffcffff0000fffffffcff00ff00fffffffcf0f0f0f0fffffffcccccccccfffffffc00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00
  | 6, 9 => 0xffffffff11111111ffffffff0f0f0f0fffffffff0a0a0a0affffffff05050505ffffffff00ff00ffffffffff0000ffffffffffff00000000fffffffcfffffffc
  | 6, 10 => 0xffffffff88880000ffffffff55ff55ffffffffff5555ffffffffffff55555555ffffffff55550000ffffffff55005500ffffffff33333333ffffffff22222222
  | 6, 11 => 0xffffffffaa88aa88ffffffffaa880000ffffffffaa00aa00ffffffffaa00a000ffffffffaa000000ffffffffa0a0a0a0ffffffffa000a000ffffffff88888888
  | 6, 12 => 0xffffffffaaffaaffffffffffaaaaffffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0
  | 6, 13 => 0xffffffffddddddddffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000
  | 6, 14 => 0xffffffffeeeeaaaaffffffffeeee0000ffffffffeecceeccffffffffeecc0000ffffffffeeaaeeaaffffffffee00ee00ffffffffee000000ffffffffeaeaeaea
  | 6, 15 => 0xfffffffffa000000fffffffff5f5f5f5fffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeeecccc
  | 7, 0 => 0xfffffffffafafafafffffffffafaf0f0fffffffffafaaaaafffffffffafa0000fffffffffaf0faf0fffffffffaaafaaafffffffffa00fa00fffffffffa00f000
  | 7, 1 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffefefefefffffffffcfcfcfcfffffffffcfcf0f0fffffffffcccfccc
  | 7, 2 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe3776cd5e1589400e36e6b15a54e4781cd5e1589400ddb0ca05e140036ec3a81785000d2735ade6340036ec4681899000deee6ad1e140038db9ace589000df6e6b29a540037bb9ac9589000db70fa05e14dbb47a05e148d400e470da05e140037db9ac6589000deee6b1d624
  | 4, 0, 1 => 0x349b9ab2771000d2735c9654400376cc5e1589000db720a056240036dc8a81589000e4714a05e14e478dcc1e1589400e073378562400380b9acb589000e06e6b156240037bb9ab2785000db710a05e140036ec468189d000e470ca0626400374c4a81785000db712a06264
  | 4, 0, 2 => 0x37bb9acb695000d2720a055e400374c5a81785000df6e6b29a940038db9ac8589000db70aa05e1400386b9acf589391e0725a0562500380b9ad058938dddae6adde1500375c5681785000deee6b0d624
  | 5, 0, 0 => 0x349cc6e6785a5500349a05e169832500349b9a8199962500349b99a51e44c500311a05e148c08500349b9a81588e5500349b9ab2a04795d6ee6a05e1588c0600349c8ae0a0562500349b9a81588d3500349b9a135884c5d273ca063778562600349c428178551500349b9a92785b25002e69d5e158923500349a05a51e4325
  | 5, 0, 1 => 0x37bb9acb8dd62500349b9a81859625d26e6a062658840600349b9a8199d4850038db9ac5588c0500349b99e15884d500349b9a8196962500349b76817855f5d26e6a0626588c6600349a062628c32500349b9a817859e500349c968158863500349b9a8184da55d2726b9a818dd62600349b9a8196de150036dc4a818dde15
  | 5, 0, 2 => 0x36ed9711a05e1500349c82e6a04a350036ec4681785c450037db9aca48ca3500349b9a8184d9d500391cc6ff785625d26e6a05e171180600349b9a81588205df76db9a8193123600349b9a818995e500381b9a7478562500349b9aca89962500349c968184562500391c32818dde1500349b9a2628c4c5e4749c9681821626
  | 5, 0, 3 => 0x38db9ac55891c50036dc4a8178523500361c32e6a05e1500349b9a817857050036ec468148c795dbae6b5281785236002e6a0663588195d26e6a0626588c0600349b9a7d58879500349c96e6a065450038db9a7778562500349b9a8128c61500349c32e6a06265ddb49b9ab7a05e1600349b9a7c8996250037bb9a7d785625
  | 5, 0, 4 => 0x36dc4a8191923500349b9a81784d5500349b99ce58923500349b9aad89962500349b9a81784de50037fb9a8178562500349b9ab0a0626500349b9a787756250037bc928158923500359b9a81785a5500384d2725a056250037bb9a8185d62500374b9a81785a5500349c5a817859b500349b76817855e5d2744b9a81785236
  | 5, 0, 5 => 0x349c6e81785a5500349b99e148caa500349b9a8198d6250035ba05e158832500349b9a8158865500349b81e15884c500349b9a8189162500391c328178523500349c96e2a056250037bb9acb58923500349b7a81785b2500349c828158951500349b9a8188d62500349b9ac372962500349b9ac59f562500349a05e1589075
  | 5, 0, 6 => 0x36dd9712a05e150036dc4a81785c4500349b9a81785a9500349b9ab7939e1500349cc5e16b1625002e6899621301950037db9aca8dd625d9749cf28178562600349b9a7d7696250035bb99e15884c500281899620c819500375b9a817859f5d26e6aba0878562600349b9acda0562500349b9a81941e150036ea05e148c245
  | 5, 0, 7 => 0x349b9a815c07950036eb9a81785af500349b82b7a05e1500349a061b5881e500349c96818496250038db9ac548ca350038db9a7489962500349b9ab5899625d26e6a05e1695806002e6a056218419500349b9a8194a26500320b9a81588195d26e6a05e1694bb6e3749cc2e678562600349b9ac8a056250035bb9a81785a55
  | 5, 0, 8 => 0x349b9aa2785a5500349b9a7c78562500349a062658832500391d970ca05e1500391c3281785c450037bd96e6b2d62500349cd68198d6250037bb9acb71162500349cd6b7785ac50036eb9ab59252350036ecb68178523500349c52e6a05e150036db9a8192d235d8754b9a8178562600379dbb11a05e150036dc4a8148c795
  | 5, 0, 9 => 0x349c96ad93123500349b9a81971a5500349a05e122c32500349b9a265884c5d2747a05e158923600349a05e1588ca500349b9a81588545d26e6aca81784c0600349b8e8178562500382deee6b2d625002e6a05e15880f500349b9a819896250035bb9a817859d5d2746b99e1589236e0749b9ab778562600349a05e1719625
  | 5, 0, 10 => 0x38cd973578562500349b9a81899a5500391cea8178523500349cd72582162500349b9a815886150036db9a81785a5500349b99e122c4c500349c82e6a0562500349c961b5884c500349c8ae6a056250037db9aca589235d26e6ae281785c4600349c5681785a55d26e6a3a81785626d26e6a05e16c980600391c328148c795
  | 5, 0, 11 => 0xd26e6a06547845f600349b9a8199626500349b9a81785b1500349b9ab6785c2500349b9a92899625d26e6a06267f562600349c6ecb8f92350035bb9a8184d625e478dd973578562600349b996248c7f50037bb996248c37500349b9a818fa26500349b9a818616250037dc8e8192123500391b6681785a5500391b7281785625
  | 5, 0, 12 => 0xd26f2b9a817856260038db9ad2b1562500349b9acf899625d26e0a05e1588866d26e6a06377f162600349c4681899625dbb11a05e148cc06003499bde15892350038db9ac58dd6250037db9ad7589235d26e69f5e1588c0600349b9a818999d500349a05e148ca750036db9a81785b250036eb828178559500349be28185d625
  | 5, 0, 13 => 0x357b9a81785b2500349c6eb7785c450037dd96e6b296250037db9aca7116250036ec46817850a5002e6a065478419500349b9a8178455500349c928192923500349b9a81785b85003497856248c5150037db996248c385df749b9ad758923600349b9a8184ca3500349b9ab7785b65d0ee6a05e15892360036ec4681925235
  | 5, 0, 14 => 0x349b9ab77848e500312a05e148c0950036db9ab678523500349aca81784325d2745b9a81589236e4749d01e1589236002e6a05e148ca55002817856248c3550036dcba8178523500349b7e81785a5500349cc6e6899625002e6a05e169419500349b82817855b500349b9a81949e1500349cd66e785a550037dc8eca589235
  | 5, 0, 15 => 0x349b9a81951e150036dc96818dd6250036eb9a818995950037db9a7d761625002e6a05e167419500349b9ab79e9e1500349b9a81899b0500349b9ab27844c50038db9ac558923500349cd66e7859d500349b9a9d785a550036db9a81925235d26e6ae281785a5600349a05d458923500349785a513032500361cc6e6785625
  | 5, 1, 0 => 0x361b7a81785625e3749b9a8198d62600349b9a395884c5e3749b9ab7785ac60036ec46b578523500391c7b0ca0523500349b9acb819625002e6adde165419500349b9a9d7859d500371b9a8178562500349b7a8189962500349b9a81785a5500349c7ee6a056250036ec468178502500361b9a81785b0500349b9a8194de15
  | 5, 1, 1 => 0x349b9acea056250036dc4aad7852350038dcce9f78562500349b9ab778593500349b9acb729a550038db9ac5a7d625002e6a05e1588c5500391bee81785625002e6a061358819500349b9a817859d500349c4a817859b500349cd66e84d625003499f5e158832500349b9aa9a05e1500349b9a81919a5500349b9a7b85d625
  | 5, 1, 2 => 0x38dd97337856250037dd02e658923500349b9ab7785be500349c468189d62500349b9ab77859850038dd96e6b1562500391a05e148c2550038db9ac571162500349b8281784a3500349b9a097856250037bc8e8158923500391c32817851f5d26e6a05e1588f360036ec45e148c4c5e4749cd608785626002e6a05a51e4195
  | 5, 1, 3 => 0x349b9a818ad62500349b9a819758450036db828178562500376b66817856250035cb9a817856250035bb9a81784a3500391c2e8178523500349b9aca785a9500349cd6e6951e1500349b9ab77859550037db9aca92123500349c6e818996250036db9ab5785235d26e6a05e1588c56d26e6a0663588c0600372d26e6adde15
  | 5, 1, 4 => 0x35bb9a818996250035dcce8178562500391d2720a056250035db9ac5a0562500349b9a8184d62500391c630ca05e150036ec4681784ec50037bb9a81785a5500349b9a8195079500349c8e81785a55df749d02e6589236d26e6a05e1694276002e6a062628c1950038dcfee658923500391d973178562500349c2a81785515
  | 5, 1, 5 => 0x391c328178502500349b9a817848c50037bb9acb58902500349b9a81895625d26e6a06177f562600349b9a81785a65e3749c82e6a056260038dccec55892350038db9ad6589235d26e6a062660162600349b9a7e7856250037bb9acb83962500349b9a81694795d26e6a0626588bb60036dc4a8178502500349b9a817b8a35
  | 5, 1, 6 => 0xdf6e6b296248cc060036dc49e148c4c500349b9a9c89962500349c968186ca350038db9ac458923500349b9ac9729625d2726b9a81899626e0749c96e6a056260037bb9acb588fe500349cce81785a5500386b9a8188162500349b9a81898a3500349b9a8167479500349b9ac5a05a55d26e6a4281785a5600349b9a81969a55
  | 5, 1, 7 => 0x349a05e15883350035bcd66e78562500391b668189962500361b9a9c7856250037bb2d6248c3250036dc468178523500349b9ab7654795002e0a05e1588195ddb49cd6817856260038dd26e6ac9e150036dc4a817850b500374b9a817856250036db9a8189962500349c96818a562500349c6eb7931235d2720b9a81588c06
  | 5, 1, 8 => 0x2e6a05e458819500349b9ab4a05e150036dc4a81784ec50038db996248c3950036db7681785625e237bb9a8193123600349b9ab1a05e1500349c92818c962500349a066358832500391c31e148c4c500349b9ab6785c4500349b99e16543a5e276db9a8193123600349b9a81785a350037bb9a787856250037bb9a81921235
  | 5, 1, 9 => 0x349b9ac58216250037bb9acb588ec5002daa05e158923500349b82817856250037bb9acb8f923500349cce818ad62500349b99e153523500349b9a8151d23500349c96e69f5625002e6b2d6248c055d26f4b9a81785a560036ec4681784c0500349c4aad9192350035bb9a9d78562500357b9a8189962500349b9a635884c5
  | 5, 1, 10 => 0x349b9ab7a066350037db9a81851625002e6a062658819500391cae817852350037bb9aca589235002e67856248c4f50037db9aca588fd500349cd66e899625d2725baa818dd6260037db9aca589025002e6a05e156923500349b9abea056250035bb9a817856250036da05e148c23500349cce0878562500391c3281784ec5
  | 5, 1, 11 => 0x391cc71e5892350037bb9ab7785c4500349b9ab692d23500349b9ab78994c500349b9a817b9625002e6a05e122c19500349b9a8195962500349b9a81945e15d26e6a05e1694c6600349be281785a550037bb9a8192923500325a061b58819500359b9a8185d62500349b9ab49f5e1500349bf68184d62500349b9a81791625
  | 5, 1, 12 => 0x391cc70c785235d26e6a0654784c060035eb9a8178562500349a056218432500349c828158832500377db712a05e150037db296248c32500349b9aca785a550036dc9681931235002e6b296248c045d26e6a05e1694406e4749cae8178523600349c7ae6a05a5500349785c65884c50034989962130325d26e6ade88785c46
  | 5, 1, 13 => 0x36dc4a81784c05e4749cc28178562600349b9a8148cac5002e6a05e1589185e4781b9a8178562600349b9a818996250038dcceb0785235d26e6a05e1694c0600349b99621844c50038db9ac5ac1235dbb49b9ad6a0523600349c82e65884c5d26e6a06377f562600349c6e8185d62500349b9a81771a55d26e6a05e1589076
  | 5, 1, 14 => 0x2e6a05e159419500349b9a7d784a35d26e6a05e1674c060037db9aca588ec5e3776b9a8178562600391c32ffa05e150035bb9a81588795d26e6a05e17117f600349c9681979625e4749b9ab2a05e1600349b9aad785a550036ec4681785bb500349b9a817848b500349b828158879500349c968186d62500349b9a81925a55
  | 5, 1, 15 => 0x2e6b156248c01500349b9a817843c50037db9aca8b962500281785a50c819500349b9aad785b2500349b9ad0819625d26e6a06635888660038db9ac558902500380b9a81899625d7754b9a8178562600349b9a81785a250035db9a7b78562500391c3281784c0500349c968174da550037bb9acb588c050037bb9ad8589235
  | 5, 2, 0 => 0xd5349b9a81785a56df749caee6a0523600349b9a817856550037bb9a81899625d26e6a0613588c0600349b9a7b785a5500349b7e8178562500349c36e6a05e1500349c8e81899625002e6785a5130195d26e6a062658827600349b9a7877162500387df6e6b29625002e6aca817841950037db9a81761a5500349a056248c7d5
  | 5, 2, 1 => 0x349b9ab2785ca50035dbf28178562500349b9a8122c795def6eb9a8193123600349b9ab0821e1500349c0a8189962500349c7a816b162500349b99e1588f3500349a0654784325d26e69f5e15885f60038db9a74785a5500349c96818dd5e500349b9ab5785a550037bc6ecb5892350038db156248c3250035bbf681785625
  | 5, 2, 2 => 0x38db9ac5588ec50037db9aca588c0500349c96ad8dd62500349b9a8189d625002e69f5e15881950036ec46818dde1500349cce8189962500349b99e16944c500349c3281785ac500349b9ab2a05e15d26e6a428189962600349a05e1555235d2735c96b793123600349c96818d162500349a05e169432500349b9a547844c5
  | 5, 2, 3 => 0x30ca05e148c0050037bb9acb48ca3500349825e158832500349b99e16744c5002e6a056248c7b500349b99e1588ce50036dc4a81785ae500349cc6e6785b8500349b9ab7771c4500349c92818dd62500349bf68189962500349bf281785a5500349a05e16743250036ecf2817852350035db9a8185562500349c4a81899515
  | 5, 2, 4 => 0x349c32e0a05e15002e6a05d958923500349c4681785a5500349b9a81855a5500349b9a7d78562500349b9aaba05e1500349b9a81785a4500349b9a8198ca3500380b9a8178562500349adde16543250037bb9ab7931235e3749cd5e16b16260038db9a9b785625d26e6a05fd785a56dbb49cf28178523600349b9a818e5625
  | 5, 2, 5 => 0xd26e0a05e1588c0600349a0613588325e0749cd6e678562600349b9a8196162500349b9a81922265d26f4b9a818996260036ec4681785235
  | 6, 0, 0 => 0x2e6a05e1588e7065800d26e6a055448c79600349c0e817850228d800d26e6a063878562600349b9a81785ca695800deee6adde158923600349b9a81845e1589b49c8e817856248cc0700349b9a8178562409800b99e15892313019600349b9a81785621c5800d26e67856c589236e4749b9a81821e1589f91d26e6a06787856270037bb9a817716248db65d26e6a05e1588c07
  | 6, 0, 1 => 0x349c2ae6a05e1589800d26e6a064971162600379b9a81785ba589800d26e6a05e132ca360037bb9a819316248d800b9a817856242c196deee6a05e158923301c00d26e6aaa81785c4600349b9ab0a7e81785800df71cb9a81589236d26e6a05e15891c309c00dbb49b9a8189962600365b9a817851528d800d26b77854c48c32600349d06817856248d800d26e6a05e1588fd6
  | 6, 0, 2 => 0x349b9a8178562325800d26e6a05e1588fe600365d2720b9a81589800d26e6b2e0e7296260036eb9a81785bb565800dbb49c4681785236d5349b9a817856248dc00d26e6a05e16b0a3600349b9a81785624fd800d272ea05e154523600365d26e6a0649589800d26e6a0637785a56d26e6a06087856217dc00d268178595588326d26e6a05e158939301c00d270cb9a8148c796
  | 6, 0, 3 => 0x349b9a8191962409800d26e6ab5e171162600349b9a81785b4589800b9a81785a548c196d9749b9a8178562351c00d9749b9ab0a05e16d7749b9a81931e1589c00e36e69d1e158923600349b9a818fa37785800d26e6ad5e158923600349b9a81785624ed800d96e6a062d78562600349b9a81785231bd800d26e6a056247c79600349b9ab0a05e1711800d26e6a05e1588676
  | 6, 0, 4 => 0x349b9a819255148d800d26e6a75e1588e7600349b9a8178582589800d26e6b728178562600349b9a81785624dd800d26e6a05e158811600349b9a818f5e148d800d26e6a8e81785a5600349b9a8158879049800d26fab9a818dd62600349b9a81785624d5800d273ab9a8178523600365d26e6ab5e1589800dbb61b9a8178562600349b99e165562131800d26e6a05e1589336
  | 6, 0, 5 => 0x349b9a818056248d800d26e6a0626588cb600349a05e1588d00c9b49b9a817856248c62700349cd66e785623b1b49b9a818ddfd785627002e6a063e78523065800d26e6b6681785a56def49b9a819316248dc00d26e6a04ec28c79600349b9a81785ab589800b9a817856206416600349c0e8189962409b7dd271cb9a8158923700349b9a818dd621a9800e4731b65e1589236
  | 6, 0, 6 => 0x349b9ab0a05231e5800d26817856221832600349c96818dd62545800d26e6a062678562600377db6e6a05e1589800d26e6a064c785a5600363d26e6a05e1589b8dd9749cd6e678562700365d2725a05d3589800e3749b9a8189962600349bfee6a05e128d800d26e6b2dca589026d26e6a061b78562301c00d9349b9a81785626e3749cd6e6785c4589c00d2725a05d3711626
  | 6, 0, 7 => 0x349b9abda056248d800d27357856248c526d26e6a05e15ed6248dc00d26e6ade819ade1600349b9a817856223d800d26e6785624e443600349b9a81785a5655800b9a81589021e419600349b9a817f56217d800d26818dd62388326d26e6a060e78562199c00d26e6ab56248c79600349b9a818b1e1589800d26e6a05e16b562600349a05e1589230c9800b9a81785623b0196
  | 6, 0, 8 => 0x349b9acb729623f9800d2725a061b785626002e6a05e1588b3065b49b9a81935e1589237d26e6b168158923301c00d26e6a05ef784a3600349b9a8158923169800d26e6a05e158932600349cd6e47856248d800d26e6a05e16c8d96e1f49b9a817856217dc00d26e6a05e1300a3600349b99e1588d0131800b9a81821e158819600384d26e6a05e1589800b9a819e1e1588196
  | 6, 0, 9 => 0x349b9a8178562391800d26e6adde1530ec60038dd86e6a05e1589800d26e68dd623884c600349b9a817856239db49b9a817856248cc470036eb9aaea05e148d800d2711a063778562600349b9a817858a589800d26e6a064b57923600349b99e158923131800d26e6b2e7b589236d2733a05e158923301c00d26e6785622184c6002e6a8de1588ec065b49b99e1588ec300b37
  | 6, 0, 10 => 0x37bb9a81839e1589800d26819196248c326d2725b9a818dd6217dc00d5749b9a817856260037dd2723a056248d800d26e6a065478523600349b9a81785c4601800d25e1588ec13032600349b9a81785624ad800d26f4a05e1588b7600349b9a817856242d800d26e6a05e15892e6e376ed26e6adde148df49b9a81785623006a700349b9a8189962519800df75db9a81785626
  | 6, 0, 11 => 0x349b9a81785c4115800d26e6a061078562600349bb281589231d1b49b9a817857f589237d26e6a061d78562189c00d26e6a05e15886c600349b9a8178562139800c46817856248c196d26e6a05e1589232fdc00d26e6a75e1588ec600365a05e158832065800d26e6b8a8178562600365d52e6a05e1589800d26e6a062674d62600349b9a857856248d800a05e1711620c8196
  | 6, 0, 12 => 0x350d26e6a05e1589800d2681875e15883260037dd96e6a05d8589800d26e6a066a78562600349b9ac5ac28148d800d26e6a0626881626d26e6a05e158923349c00d26e6a060e58879600349a0637588790c9800d273ca05e15892360037db9a81761c4589800e46ffb66817856260036db9a8178562301b49b9a818ddfd588c0700349b9a81785a5341800d26e6a2681785236
  | 6, 0, 13 => 0x349b2dca589230c9b49b9a817856248c3f70037dc8e817616248d800d2733ac28178523600349b9a8178562191800b9a818b9e1588196002e6785c45884c065800d26e6a0626588c06d26f1b9a817856248dc00d26e6a05e15e562600349b9a81785a548d800d26e6a05e1438a3600349b9ab7a05e1655800d26e69196248c4c6d7749cd6e6a05e1589c00d26fca05e1589236
  | 6, 0, 14 => 0x349b9a3758879131800d26e6a064872923600349b9a96785623b1800a056248c790c819600349b9a8178562059800d26e6a05e15890f60038db9a9f9d1e1589800e46dea05e158923600349c8e8178562409800e46d9a05e1588c0600349a05e1694ec0c9800d52e6a05e1588bb600349c6e8178562431b49b9a8178562408277dbb49b9aaea05e148dc00d96e678562130196
  | 6, 0, 15 => 0x349cd6a77856248db65d5349b9a8178562700349cc6e68dde1589800b99e15893913019600349b9abaa05e1589800d26e6b2e818996260034cd26e6a05e1589800d26e69e1e172962600349b9a817851c28db54d26e6a05e171162700000db712a05e148d400deee6a05e158902600349b9a1d78562131800e1ee6a05e158819600349b9a818f9e148d800d2712b9a81785a56
  | 6, 1, 0 => 0x349b9a81589021e5800d26e6aca819e1e16002e6589231e44c065800d2712ab5e154523600349b9ab5785c4589800d26e6a05621e471600349b9a81785a5611800d26e6785a53b04c6df76db9a817856248dc00d26e6a05f7785626002e6a05e128c92065800dbae6a05e157923600349b9a81785623e9800d26e6a05e1588ec600349d02e67856248d800d2735b9a81785a56
  | 6, 1, 1 => 0x349b9a8185de128d800d26e6a06265890e600349a7e81785620c9800d2705a05e158923600331b99e158923065800d26e6a49e158923600349b9a81821e1589800d26e6a06787856260038dd96e69d1e1589800d26e6b2a487852360037dd26e6a05e1695800c96e6a063758819600365d26e6ad5e1589800d26e6a05e15892a6d26e6a05fd7856248dc00e36e69d1e1711626
  | 6, 1, 2 => 0x349c0a8178562409800d26e6a05e167523600303a05e158902065800d26e67856248c73600349c6e817852328d800d26e6a0626588e2600349b9aa3785623b1800d26f9a05e158923600349b9a807856248d800d26817856232cb7600349b9ab7a05e1219800d26e6a05e1588b3600349c86e6a056248d800d26e6a066789962600349a0e817856248d800d26e6a05e1588e96
  | 6, 1, 3 => 0x349b9ab5589231e5800d26e6a05624ec79600349b9a9f785621318000037bb9acb58923500349b9a81919623b1800d26e6a061558923600349b9a8158923121800b9a817856232c19600349b9aa3821e1589800d26e6a8e7878562600349b9a81588fe1e5b49b9a81785a5588c070036dd2712a05e148d800d2729a061b78562600370d26e6a05e1589800d2681785623c0326
  | 6, 1, 4 => 0xd26e6aba818dde1589f49b9a81921e148cc0700349b9a8181de1589800e4749c7a8158923600349c46817856248db49b9a817858058892700365d2681785620c9b61d26e6a05e1588c0700349b9a81785230f580000391c32817852350038db9a74589231e5800d6ee6a066e785626de749b9a8178562301c00d26e6ad5e1545236002e6a05e16b162065800d2681785c4588326
  | 6, 1, 5 => 0x349b9a817856222d800d26e6a05e1588b6600349b9ab7a064648d800b9a81785624a01260037ba05e1589230c9800d26e6a061278562600349b9a8178562479800d26e6a0669921e1600349b9a81801e1589b49b9a81785623e4c0700349b9a81885e1589800d26e6a05e1588b9600349b9a817859c589800d26e6a05e15893860036eb9a818dde1565800d26e6b2e3e729236
  | 6, 1, 6 => 0x349b9a8178542249800d2733a05e15890260034fd26e6a05e1589800d9749b99e15884c600000d26e6a0663589400d26e6b168158902600349b9a819c1e1589800d26e6b2dca588ec600349b9a818b9e1589800d26e6785c45884c600349a05e1589390c9b6ed26e6a05dc58923700349bb2e6a0637589800b9ab7a05e1710196d26e6a428178562409c00d26e6a0660785626
  | 6, 1, 7 => 0x354d26e6a05e128db8dd271eb9a815892370037bb99e158923131800def49b9acb589236002e6a05e658923055800e1f49b9a8178562600349b9a8178562419b49b9a81785ae58889700349a056248c790c9800d26e6adde1655236002e6a05623b079065800d26e6a06265887960035db9a819d1e1589b49b9a817856248c42700349c8de158923131800d26e6a056248cb16
  | 6, 1, 8 => 0x349cd66e78562301b49b9a819ade158886700349b9a81784a3249800d26e6a05e158887600349b9a817756248d800d26e6a91e158923600349b9a81300a31e5800d26e6a05e1701626002ffb9a8178562065800d26e6a065f78562600349b99e158939131800d26e6a05e1504a3600391d270ca05e148d800d26817858058832600349c02e6a05e1589800d26e6a05e148c596
  | 6, 1, 9 => 0x2e6a05e1588c0065800d9749b9a81785a56d26e6a064c51923301c00da6e6a05e158923600349b9a81588e71e5800d2725b9a818dd6260038db9ac59d16248d800d26e6a05e1711a5600349c4a8178551409800b9a81795e158819600349b996248c79131b49b9a81785b2588c0700349b9a817a56248db49b9a817856248cc3700349b9aca7296248db49b9a817859a5888d7
  | 6, 1, 10 => 0x349b9a818f9e1711800d26e6a05e16eca3600349b9a85589231e5800d2703a05e158902600349b99e1588d02cd800d26fda05e1589026d26e6a062658902301c00d268186de1588326d26e6a05e15890b325c00d26e6a063a7856260038db9ac27856248d800d2725b9a819ad62600349b9a815890b1e5800d26e6785805884c600349cc6e67856248d800e37339d1e1589236
  | 6, 1, 11 => 0x349b9a8178596589800b9a817856248c05600349b9a8a7852326d800d26e6a05e1588cb600349b9a81785c43e5800d26e6a064c57123600366d2681785620c9800d9749b9a818f9e1600349b9ab5785623e1b8dd270cb9a8178523700349b9a8184d6248d800d96e6a05e158915600349b9aad931e148d800df349c968158923600349b9a8178562411800d26e6a0632785626
  | 6, 1, 12 => 0x349b9ad1a05e1589800d5b49b9a8178562600349c968177d6248db49b9a81785623b02770037bb9a818f9e148d800d26e6a05a548c79600349b9a1b78562131800d26e6adde1530c0600349b1681589230c9800d26e6a05e148ca4600349b9a957856248d800d271ec32e6a0523600349b9ab7785ca711800d26e6a05e16b162600349b6681785ac589b49b9a817856248cbe7
  | 6, 1, 13 => 0x349bea8178562409800d26e6a062658948600349cd6e6821e1589800d2681785621a832600349b9aca7716248db49c7ae6a056248cc070038cd27357856248d800d26ebb9a8158923600349b9a819d1e1695800ddf49b9a81785626d9749b9a817f5e1589c00d26e6a05e1588b2600349c8e81785623b1800d26e6a05e16a162600349785623004c0c9b49b9a817f5e1711627
  | 6, 1, 14 => 0x349cc6e678562441b49b9a8178581589237002e7a05e158923061800d26e6b156248c4c600349b9a819ba26589b91df749c968158923700349b9a81785b048d800d26e6ade81785c4600349b9a818f9231e5800df749b9a81921236d26e6a05e1588c6049c00dab49b9a81931236002e6a05e15890e065800deee6a05e1588ec60038db99e158923141800d26e6a06558f9e16
  | 6, 1, 15 => 0x349cb2e6a056248d800d26fbb9a8178562600349b99e15886a131b91e3749cd5e158923700349bf6e6a05e1695800d26e6a05623b0796d26ffb9a81785620a1f49b9a817855e48cc070036eb9a817855948d800d2725a064258923600349b9a81785a5565800d26e67b16248c47600349ccde158923131800d7749b9a81784a36d26e6b29e158923301c00d2725b8681589236
  | 6, 2, 0 => 0x349b9ab77716248d800d26e6b7681784a3600349b9a81821621e5800d26e6a067858879600349b9a818d9e1589800d2711a05e171162600349b9a81929dc48d800d26e6a05e158894600349b9a8193de1589800b9a817856247019600349b9ab67855e48d800d26e6a05e1668a3600349b9a817855e47d800d26e6a05e14c0a3600349c0ee6a05e1695800e3b49b9a78785626
  | 6, 2, 1 => 0x349b9a81785c4359b49bd2e6a05e158902700349b9a81939e1589800d26e6a05622cc79600349c6e818dde1589b49b9a817716248cc0700349b99e1589230f9b49c32e6a05e148cc070036db9a817852328d800e1f49b9a7d78562600365d2711a05e1589800dd749b9a817856260037db9a81921d848d80000349a062658832500349b9a99a05e1589800d26ffb9a81785626
  | 6, 2, 2 => 0x349b9a817bde1589800d26e6a05e148c25600349b9a8178562301800d26e6a05e1588f7600349b9a817856201d800d26e6a05e15a523600349b9a818992328d800b9a817856254923600349b9a81795e1589800d26e67856248c9c600349c96817855e48d800d27127855148c4c6d26f0b9a817856248dc00d26e6a05e16b8a3600349b9a81921e1409800d26e6a8d623b0796
  | 6, 2, 3 => 0x349b9a817ede1589800d26e6adde1711956d26e6a05e15891f301c00d2735c96818dd62600391b66817852328d800b66817856248c00600349cd2817856248db49b9ad4a05e158923700349c8e818b9e1589b49b9a817e1e158923700349b9a81784a324180000349b9a265884c500349c4a817855142d800d26e6a06265895160037ed26e6a05e1589800b9a8185de1588196
  | 6, 2, 4 => 0x391d76e6a05e1589800d26e6a05e1448a36002e6a0637784a3065800d26817856248c75600349b9a81785aa589b49b9a817856230012700349b9a937856248d800b9a817855948c08600349b9a817858d28d800d2711a05e154523600349c4681589231e5800d9749a05621e432600349bf6817856239d800d26e6a05e15885660031ba05e158923065800d2681711621e4326
  | 6, 2, 5 => 0x349b9a815d16248d800d26e6a05e1340af600349b9a817f5e128d800d2733a05e1588ec600349b9a818b9621e5800d26e6711621e44c60036db9a81785ae589800d9749b9a8177562600000d2720b9a81589400d2712a05e16b162600349b9ac5a05623b1800d26e6a062258902600000df6e6b296248d749b9a90a05e1588ec7d26e6a064958923301c00d26817856248c1b6
  | 6, 2, 6 => 0x349b9a81784b728d800d26e6a05e148caf600365d2731b99e1589800d2681785a5588326d26e6ac28178523301c00d2732b99e158923600349b9a81785a148d800d66e6a05e158923600349b9a8178562421800e36e69ede158923600349cd681785ac589800d2731b99e1711626d268178562408c02ddc00d26e6a0646588c0600365d26e65887913180000349b9a81588615
  | 6, 2, 7 => 0x349b9ab9a05e1589800d8749a05e158832600349b99624e479131800d26817856217c32600379d2681785620c9b49b9a818dde1588bb700349b9a8178562321800d26e6a05e158901600349b9a817e5e1589800df6e6a0647589236d26e6a05fd785621a9c00e1f49b9a81588796d26e6ab5e158923301c00d26e6a066778562600349b9a8193146409800d26e6a05e15890e6
  | 6, 2, 8 => 0x349b9a8178562331b49b9a818dde160162700349b9acb72962301b8dd9749b9ab778562700349c630cb9a81785800d26e6785624e4ec600349a05e15ad230ad800d2712a05e1544ec600349b768178562545800d26e6a04a324879600349b9ad87296248d800d2681921e148c32600354b9a8178562031800d26e6aca817856260035fd26e6a05e1589800d26e6b8281785626
  | 6, 2, 9 => 0x2e6a05e158892065800d8749b99e15884c600349a05e1408a30c9800d26e67856217c4c600379d26e678562131800d2731b996248c796002e6a056230079065800d2725b9a8187562600349c96ad7856248d800d26e6adde156123600349b9a8178562471800d2681785623e43260037dd26e6b296248d800d52e6a05e158819600349b9a81785a566d800d26e6785a55884c6
  | 6, 2, 10 => 0x349a05e158923089800d26e6a05e15886d6df749b9a8191d6248dc00d271eb9a8158902600349b99e1588f9131800d96e6a056245479600349b9a81784db219800d26e6a05e158911600349b9a817896248d800d2703a056240879600349b9a817856348d800d26e6921e148c4c6d26e6a05e158923309c00d26e6a6e8178562600349a05e15892327db49b9a8178562408c67
  | 6, 2, 11 => 0xd26e6a060e78562301c00d26e6a06265891560036eb9a81785c4565800d26e67850228c4c600349c92817856248d800d26e69d20878562600349b9a81785623d1b49b9a817856240840700349b9a81588cb1e5800d26e6a061778562600391d26e6a05e1695b49b9a81785765892370037db9aca7616248d800d26e6a057358923600349b9a8178592589800d2735b9ab7785c46
  | 6, 2, 12 => 0xd26e6a32817856248dc00d2681785b258832600349b9a817855e409800d26e6a05f5785626002e6a05e1589232a1800d26e6b29e1588fd600349b9a81785624c5800dbb65b9a81785596002e6a05e16ed62065800d26817856248c24600349b9aca78562409800d26e6a05ac58879600349c6e817856248d800d26e6a05e15891d6e3749cf6e67856248df65d26e6aba81785627
  | 6, 2, 13 => 0x349cd66e7852328d800deae6a05e158923600349b9a81785b7589800d26e6a066b784a3600349b9a8183de1589800d26e6a05e163923600349b9a9da0626589800d26e6a05e15888a600349a05621e46a0c9800d26819314648c32600349a05e158923201800d26e6a05e158896600349b9a818dde128d800d26e5a05e158923600349b9ab77855d48db49b9a817856248c897
  | 6, 2, 14 => 0x349b99e16c962131800d26e0a05e158923600361b9a8178562455800b9a81785c436c19600349b9a8177162409b49b9a817856248cc170036eb9a8178523299800d270cb9a81785026d2739b9a817856248dc00d26817855148c23600349b9a81785a53e5b5dd26e6ade8178562700349b9a81851e1589800d26e6a05e15880d600349a0626589020c9800d26e6ade81710796
  | 6, 2, 15 => 0x349b9a8178562221b49b9a8178562408c0700349c8e8178562301800d26e6588791a84c600349bb6817852328d800d26e69314648c4c600281785620c819049b65d26e6a05e158886700349b99e158936131800d26e6a061f7856260036eb9a81565231e5800d26e6a05e1694d86df6e6a05d858923301c00b9a817852328c196d2748b9a817856248df49b9a81785c4588867
  | 6, 3, 0 => 0x349b9a81785c40e9800d26e6a05e158803600392d26dda05e1589800d26e6a0648784ec600349a05e158832031b49bd2e6a05e1588ec7d26e6a41e1589232cdc00db6e6a06377856260037bb9a8178562301b49b9a817856248c8d700349bfee6a05621e5800d26e6899624084c60035db9a8178562065800d26e6a062672962600349b9a81785c2589800d27359fde1589236
  | 6, 3, 1 => 0x349b9a8178562505800d26e6a0626588d9600349b9a81931d148d800d26e6a05e158877600349b9a818de26589800d26e6a05e1588b560035bb9a817856248d800b99e15884c06412600354d26e6a05e1589800d96e6a7a8178562600349c7a81589230c9800d26e6a05e154d236002e6a05e166962065800daee6a05e1589236002e6a05e158930065800d26e6ade81785a56
  | 6, 3, 2 => 0x349b9a81785c456d800d26e6a05e1654a3600349b29e1589230c9800e46d9a063778562600349b9a8178562249800d25e148ca3130326d26e6a05e1588fe301c00d26e6a056230079600379d26e6ade81785800d26e6a05e158934600349c6ecb7296248d800def25b9a815892360038db9a747716248db49b9a817856248cbb7002e6b768178562065800d26e6a0649589026
  | 6, 3, 3 => 0x349c96818de1b589800dbb11a05e158923600349c7ae658923131800b9a818996248c19600349b9a8178562431b54d26e6a05e158812700349a05e1579230c9b49b9a817858058923700000b9a81785a5065400d26e6a061e78562600349b9a8158902185800b9a81785ae588196d26e6ad5e158923301c00e1f49b9a8176962600349b99e15884c031800d26e6a05e1588846
  | 6, 3, 4 => 0x349cb6817856248d800d27359b9e158912600349b9a8178562029800b9a817856238c19600349785624c04c0c9b5dd2725b9a81785627dbb49b9a81931ca48dc00e476ec4a8178523600349b9a8195de1589800d26e6a8e8189962600349b9aad78562409800d26e6adde16694c6d26e6a3e817856248dc00d26e6a060b78562600349b9ab0a05e1409800d26e6a05e16bd626
  | 6, 3, 5 => 0x349c0e817856232d800b9a8178562448196d26e6a2e817856248dc00d26e6a05e1588cf600349b99e157923131800b9a817858d58819600349b9a81931232b5800d26817716248c32600349c3281785230c9800d26e6b668189962600349b9a8178562189800d26e6ad64958923600349b99e171d62131800d26e6adde148cab600349c96819315148d800d26e6a05e16ed626
  | 6, 3, 6 => 0x349b9a817857b589800d26817856247c32600349b9a81785b6589800b9a817f5e158819600349b9a815d5231b9800d26e6a06488b9e1600349b9a81784d028d800d26e6a056243879600349c968174d62409800d2703a05e16b162600349b9a8185d62389800d26e6a064c899626d26e6a062678562301f7bd2725b9a8158923700349b9a81931463b1800df6e6a056248c7c6
  | 6, 3, 7 => 0x2e6a05e158915031800d26e6b1681588c0600349b9a817852328d8000038db9ac558923500349b9a81784a3219800d26e6a05e15890d600349b9ab7a05e16c9800d26e6a05624f102600349b9a81785c436d800d2725b9a81785a5600349b99dc58923131800d270cb99e148c4c600349c96e6a061b589800d26e6a05e16941960038db9ab09d1e148d800d2737b9a81785626
  | 6, 3, 8 => 0x349a05e13b0a30c9800d26e6a056247079600349c6e81785c4589b49b9a81785623f8cc700349a0649589230c9b49b9a818dde15885f700368b9a817856248d800d268174d6248c1e600349cce8178562301800d26e6a0637388a3600349b99ea58923131800d86e6b668178562600349a05e158832049800b9a81785622dc19600349b9a81935e1589800e472fa05e1589236
  | 6, 3, 9 => 0xd26e6a05e171180301c00d26e6a062a78562600000d26e6a0654785400d26e6a0626588616d26e6a05e15890b301c00d26e6a05e158123600349a05e1588ef0c9800d26e67856247c4c6d26e6a066b7856217dc00d26e6a05f6785626d2726b9a817856248dc00d7749b9a81785626d26e6a05e1588ec319f49b9a817856239cc0700349be281785623b1800d9749c6e81785626
  | 6, 3, 10 => 0x386d26e6a0626589800d26e69256248c4c6d9754b9a8178562301c00d26e6a05e16e562600349b9a818a1e1589800d26e6a05e1588bf600349ac281785230c9800d26e6a05e1588b860037bc6e817856248d800d26e67856213012600349b9a9c7856248d800d26e6a05e166962600349c7ae6a05623b1800d26e6a05e1589306002e6a05e158903065800d26e6a05e145ca36
  | 6, 3, 11 => 0x349b9a819192328d800db6e6a05e158923600349b9a8185d621e5800d26e6a0677785626d26e6a06377f56248dc00d2719a05e16b162600349c4a8178551301800d26e6a05e15dd626002e6a05e158927065800a05e1589020c819600349b9a817796248d800d26e6784ec28c4c600349ab5e1589230c9800d26e67856248c3b600349b9adda05e1589b49b9a81785623b0407
  | 6, 3, 12 => 0x349bc6e6a05e158980000349b9a81785a5500349b9a817855e3b1800d271ba056248c79600365b9a81784a3065b49b9a817856248c41700349b9a81785ae589800d9749b8281785626d2736b9a817856248df91d2742a05e15892370038dd26e6b156248d800b9a81785c428c19600349b9a8178562181800d26e0a05e171162600349b9aca785623b1800d26e6a056248c586
  | 6, 3, 13 => 0x349b9a817856f589800d26e6a05e15892f600349b9a817fde1589800d26e6a05e158890600349b9a818dca31e5800d26e6a05e15888e600349a05e15892d0c9b49c96e6ade819312370037bb9acb7856248d800d26e6a05e16954c600349b9ab078523131800df6e6a05d858902600349a05e1715620c9800d26e6a06265892360038dd27337856248db49b9a81785a548cc07
  | 6, 3, 14 => 0x349c4ae6a0626589800d26e6a05e13c8a3600349b9a819aa49589800d26e6a05dc588ec600349b9acb7292328d800d26e6b0e81785626d26e6a063e78523301c00d270cb9a81784ec600349b9a817854048d800d27359ba37785626d8749b9a81931e1589c00d26e6a05e1588e3600349b9a81875e128d800e46d9a05e15892360037bb9a817616248d800b99e158902130196
  | 6, 3, 15 => 0xd5349b9a8178562409c00b9a8148ca31e4196d9749b9a81785622edc00db6e6a064658923600349b9a817852322d800d26e6a05e1588ff600349b9a8178562449b49b9a81785c4588bb700349b99f07852328d800b9a818dde158819600365bfae6a05e1589800d2725a061b58923600349b9ab3a05e148d800dbf49b9a81785626d26f5b9a817856248dc00d26e6a05e1635626
  | 6, 4, 0 => 0x349b9a8178562345800e4749cc5e158923600349b9ab7821e1589800d26e6ade4c72923600349b9a819e9e1589800d26e6a06466b962600349b9a8198de1589800cd66e7856248c19600349a0637588320b5800d272574d6248c4c600360d26e6a05e1589800d26e6a06636b1626002e6a066b78562065800d2735b9a81899626d26e6a05e1588ec301c00e4749c96818dd626
  | 6, 4, 1 => 0x349b9a81785622dd800d2733a05e158911600349a05e1588ee0c9800e36e69d1e1589026e4749cd6818dde1589c00d26e6ad5e158902600349c46817855e48db49b9a81821e1588c07d26e6a067878562301c00df749b9a81899626d9749b9a8178580589c00d2717b9a8178562600379dbae6a05e1565800d2681839e1588326d26e6a05e171180589c00d26e6a05fd785626
  | 6, 4, 2 => 0x3498dde15884c0c9800d5ee6a05e158923600349b9a8173d2328d800d26e6a05621e477600000d26e6a05e1675400d26e6a05e158909600367d26e6a05e1589800d26e6b2a2e78562600354d26e6a05621e5b49b9aa3785623b0c0700349b9ab78dde1531800d26e6a0649588ec600349b9a817316248d800d272bb9a8178523600349bda817856248d800d26e6a05e15893d6
  | 6, 4, 3 => 0x349b9a8178591589b79d26e6a05e158886700349b9a8180562409800df6817616248c32600349b9a8158923261800d26e6a063178562600349b9a817856240d800d26e6a05e1761a5600349b9a817856246d800d26e6a056224879600349b9abaac281785800b9a817616248c04600349b9a8178562415800d26e6a7e81784a3600349b9a0e78562131b6ed26e6b6281785237
  | 6, 4, 4 => 0x36dc4a817856248d800b9a817859558819600349a0638785620c9800dcf49b9a8178562600349b9a817856249d800d26817856240827600349a05e1589020c98007856248c4c0c819600349b9a81921e1301800b9a747856248c01600349b9aad785623b1b49c46817856248cc0700349b9a817c5e148d800d26e6a05e15a1236002e6adde153123065800d26e6ac281784ec6
  | 6, 4, 5 => 0x349c4a81785232a5b8dd26e6a05e16b162700349c46819256248d800d2723a05e148ca36d26e6a062e78562301c00df6e67616248c4c600349c8e8178562435800d26e6a05e15893a600349b9a816ed621e5800d9749b9a81784a3600349c96e6a056217d800d26e6a05e15f1626df76ed26e6a064c48dc00d26e6a05e1710a3600349b9a81975e1589800d2731c7ae6589236
  | 6, 4, 6 => 0xd26e6a05e15893009dc00d26b57856248c32600349c468178562429800d26e6a05e1588eb600379d26e6a05e156db87d26e6a05e1588c0700349b9a817853928d800d2681785623f8326d8749cd6e6a05e1589f49b9a9fa05e158841700000d26e6adde1655400d26e6a05e1588f660037bb9a817852328d800d26e6785624084c600349c968174d623b1800d26e6b4281899626
  | 6, 4, 7 => 0x2e6a05e1588d0065800d27359b9e158923600349b9a81785a5131800d26e6a066b78562600349cc70cb99e148d800db6e6a05e171162600349b9a8148ca31e5800d2681785624c029600349cc2e6a05e1589b49b9a8da05e158923700349b9a81710db1e5800e2f49b9a8178562600349b9a818dde1589800d26e6a05e158868600349b9a818fa0e785800e36747856248c326
  | 6, 4, 8 => 0x349b9a81785622d1800d7749b9a8158879600349b9a81785a50c9800d26e6a062671162600349b9a8193146301800d26e6a0617588df600349b9a8178593589800d26e6a05e159162600349b9a81965e1589b49c96e6a0637588c070034eb9a81589231d9800d26e6a05e1600a36d26e6a05fd589232c1c00d26e6785623f84c60036dd96e6a05e1589800d26e6a05e165d626
  | 6, 4, 9 => 0x391b6681785c4589800d26e6a05e15892c600349bb6817856248d800e46817856248c366002e6a0637588e2065b49b9a817857858923700349b99e158933131800d26e6a05e169502600349b9ad2a05e1589800d2710b9a8178562600365d26e6a0626589b49cc6e67856248cc0700391c32817856248d800b9a817856248c19600349b9a818c9dc589800b9a8178562218196
  | 6, 4, 10 => 0x349b9a81785a536db65b9a8178562454c0700000d26e6a0613589400d26e6785624dc4c6d2703a05e158902301c00a05e1588ec0c819600387b9a818b5e1589800d26e6a061c78562600349b9a8178599589800e4765b668178562600349a0626785620c9800d26e6a064378523600349b9a8178562175800d26e6785624d44c600349b9a81669621e5800d26e6a05624c0796
  | 6, 4, 11 => 0x349b9a8178598589800b9a81785cb58923600349b9a8178562255800d26e67ade1589236d26e6a05e15f56248dc00d26e6a05e1588be60036db9a81589231e5800d26e6a063e78502600349c7affb9a81589800d26e6a061b784a3600349b9a815192315d800d3749b9a8178562600349a05e17356248d800d2ee67856248c4b600349b9a8191a37589800d26e6b7681588796
  | 6, 4, 12 => 0x349b9a818a5e1589800d25e158923130326002e6785623b04c065800d26e6a05e16fd62600349b9a2678562131800d26e6a05e158925600372d26e6a05e1589800d26e6adde153123600000d26e6a05a51e5749b9a81785ac588c0700349b9a816b9621e5800d26e6a05e169d62600349b9a81785be589800d2681784c028c3260037db9a81761623b1800ddb49b9a81785626
  | 6, 4, 13 => 0x349b9a9278562409800d2712b7a8178523600349a05e15890b0c9800d26e6b2e3772962600349b9ac5a052328d800d2681785624b8326d26e6a05fd78562409c00d26e6a067489962600391b6681589231e5800d26e69ede1588ec600349c7ae6a0562301800d26817856239c32600349b9a8178595589b49b9ab8a05e1589237002e6a064658923065800d26e6a95e1589236
  | 6, 4, 14 => 0x349b9a817855e301800b9a81875e158819600349c82e6a05e1589800d26e6ade7978523600349b9a81589121e5800d26e6a05e128c6a6002e6a063758879065800df6e6b29e1589236d5349b9a81785623b1c00d2725a05e16b162600349b9aca78562301800d26e6a058d58879600349b99e1300a3131800d26e6b6e81785626d26e6ade81785c4301c00d2733a05e148ca36
  | 6, 4, 15 => 0x349c0ee6a0626589800d26e67856242c4c6d26e6a05e158923215c00d26e6a05fd588796002e6a05e158923205800de749b828178562600349c6a817856248d800b9acb7296248c19600349b9a8178562185800d26e6a05e128ca1600349b9a817859d409800d26e67856239c4c600349b9aa378595589800d270cbfee6a05e1600349b9a8189962565b6eb9a817855948cc07
  | 6, 5, 0 => 0x37db9a817716248db49b9a817856248c28700349b9a8177162301800d26e6a05622dc79600349c32e6a05e1301800e1b49b9a81785626d26ffb9a8178562301c00d2681785a548c326d9749b9a817856217dc00b9a81785a53b019600349b9a818cde1589800e36e69d1e1588ec6dbb49c6e817856248dc00d26e6a05e158806600349b9a8189a1b589800d26e6ad5e1588ec6
  | 6, 5, 1 => 0x37db9a818b9d8589800d26e6a1d6248c72600000d26e6a062628d400d26e6a05e168162600349b9ab2a05e148d800d26817856248c1f600349b9a7d8dde1589800d26e6a0637588d4600349b9a8178562171800d26e6785c413045600349b99e1589230c1800d26e6a05e1588d0600349b9a81785b236d800dbae6a064956523600349b9a815893d1e5800d2711a05e1589026
  | 6, 5, 2 => 0xdf749b9a817855e48dc00d26e6a05e1694e7600349b9aa8a05e148d800d26e6a0637588e2600349c9681589231f9800d26e6a05e15e962600349b9a817e1e1589b49b9a91a05e158923700349b99e169523131800d26e6a056241479600349b9acb58923209800d26e6a05e158923600349b9a8178562219800d26e6a067d78562600349a063e785230c9800d26e6a06375890e6
  | 6, 5, 3 => 0x349a0678785620c9800db712a05e154523600349c46b57856248d800d26e6a0649588c0600349b9ab78ede148d800d26e6a05e158917600349b9a3e78523131800d2681589021e43260036ec26e6a05e148d800b9a9fa05e158819600349b9a81589022c5800e1f7db9a8176162600349a05e1588ec0c9800d26e6a8de1588d06d26e6a05e16356223dc00d26e6a060d785626
  | 6, 5, 4 => 0x349b99e1588ec131800d2703b768178562600349a8de1588ec0c9800d9749cd66e78562600349a05e1588b30c9800d26e6a061772962600349c8e818dde1589800d27359b9e171162600349c4a81785ae545b49bcee6a05e158923700365d26e6a04a31e5800d26e6a056248c21600349b9aa0a05e1589800d26e6a05c428c796d26e6a06377856209dc00d2681821e1588326
  | 6, 5, 5 => 0x349b9a81785621a5b49b9a8178562438c0700349b9aad78562301800d26e6ab5e1588f7600349b9a0878562131800d26e69e1e15884c600365b9a8178562065800dbb11b9a81785236d26e6a05e1601232b9c00d26e6ac281784c0600349b996240879131800d26e6a05e16f5626002e6a05e171162065800d26e6a06465892360037bb9a818dde1589800d26e6a05e1588446
  | 6, 5, 6 => 0x349b9a81875e1589800d26e6a05e1694a3600349b9a81829e1589800d26e6a05e1588fc600349b9a8177162471800d26e6a063758879600349b99e1588b3131800d26e6a05621e468600349b9aafa05e1589800d26e6a05e158910600349b9a8178562481b49b9a817857e58923700349bbe8178523279b91d26e6b168158923700323a05e158923065800d2731b99e1589026
  | 6, 5, 7 => 0xd26e6a05e15891c301c00d26e6a05e128c5f600379d26e6a05e128db91d9749cd68178562700349b9a81785623c9800d26e6a05e1674e7600349b9acb7296248d800d27359b96248c79600349b9a8184d62409800b9a81785624e419600349b9a819ad621e5800d26e6a06375881e600349b9ad3821e1589800b9a817856206414600349b9a8195208785b65d26e6a05e1588d67
  | 6, 5, 8 => 0x349b9a8178562459800d26e6a05e1588026002e6a056248c79065800d26818b9e158832600349785c45884c0c9800d9749b9ab77854c600349b9a81785a53b1800d26e6a05e128c91600349b99f07856248d800b9a817856206410600349c968174d62301800d26fca05e1588ec6d272ab9a817856248dc00d8749b9a81784a3600349b9aac7856248d800d26e6adde17114c6
  | 6, 5, 9 => 0x349b9a818ddd0589800e1f49a05e158832600349b9a818f9e13b1b7dd26e6ab5e158923700349b9a8178523119800d26e6785624e04c600349c92817716248d800b9a81785805881960038dd26e6ac1e148d800d26e6a05e13e4a3600349b9a81785620d1800d26e6a05e1588c2600349c45e158923131800d97497856213032600349b9a817856214db49baae6a0637785627
  | 6, 5, 10 => 0x349b9a7d7856248d800d26e6a05cf58923600349a05e128c920c9b49b9a818ddfd5885f700349c6e819316248d800d26e6add4c48c796d271ba05e158923301c00d26e68b9e15884c600349785624e44c0c9800d26e6a05e16c102600391d26e6a0626589800d3749b9a81588796d26e6a061778562301c00d271badde158923600349b9aa3785a53b1800d26e6a05e15d9626
  | 6, 5, 11 => 0x365b9a8178562049800d26e6a05e163162600349b9ac5a0637589800e1f49b99e15884c600349c96818dd620c9800b9a8186de158819600349b9a81785623d5800d26e6a05e17095e600349b9a818bde1589b49b9a817f5e1588ec700349589231e44c0c9b49b9a90a063778562700349b9a8178562225800dbae6a05e156502600349b9a9fa05e1589b49b9a81785c4588857
  | 6, 5, 12 => 0x349b99e128c92131800d26e6a05e16c8a3600349ca2e6a05e1589800d26e6a05e1588f0600349cce818dde1589800d27317856248c32600361d26e6a0626589800a05e1588c00c819600349c968174d62439b49b9a817856248c66700349b9a819156248d800d26e6aede165562600349b9acb7716248d800d2725b9a8183962600349b9a86a056248d800d26e6a0595588796
  | 6, 5, 13 => 0x365d26e6a05e1589b49b9a817856247cc1700349c96e68dd62131800d26e6a0626589006e276db9a817856248dc00b9ac5a056248c19600349b99e958923131800d26e6a05e171162600349b9a81785a522d800d9681785624543260037db9a8176162301800d9749b9ab2a05e1600349b9a8128c791a9800d26e6a05e1674ec600000d26e0a05e1589400d26e6a05e1588c16
  | 6, 5, 14 => 0x37dd26e69f5e1589800dbb49b9a81785a5600349a05e16b1620c9800d26e68e9e15884c60036eb9ab57855948d800d2723a05e158923600349b7a8178562409800b99e1588c013019600349b9a81855623b1800cce817856248c19600349b9a818990228d800d26817856232c3260036db9a81931e148db49b9a817856248c27700349b9ad2b1681589800d26e67854c48c3a6
  | 6, 5, 15 => 0x365b99e158915131800d26e6a5281785c4600349b99e158904131b88deee6a05e158923700349b9a8178562051800d2703785624084c6002e6a05e128c19049800e0b49b9a817856260037bb9a817856248d800d26e6a41e1588b3600349c4681785623b1800d2712a063778551600349b9a81785622e9b49b9a817e9e158923700349b9a8178562235800b9a81785621a8196
  | 6, 6, 0 => 0x349b9a81784a3031800d86e6a05e158900600349ade81785c40c9800d26e6a05e158810600349b9a81955e1589800e36e6b15e158923600349b9a819b5e1589800d26e67856232c4c600349b9a818d5e1589800d26e6ade8189962600349b9a8184d6239d8000035bb9a8178562500349b9a8189962381800d26e6a056234079600391d26dda05e1589800d26e6a05e1589396
  | 6, 6, 1 => 0x349b99e158923275800d26e6a05e1601626e4749b9a81921e148dc00d26e6ad5e1588c0600365d26e6a0646589800d271eb9a8148ca3600349b9a81899b2589800b9a81785623b4196d26e6a05e1588c0249f49b9a817856248cc9700349b9a81919c4589b49b9a817f1e158923700312a05e154523065800d26e6a056248c79600349b99e16b162131800d26e6a0562218796
  | 6, 6, 2 => 0xe3749b9adda05e1589c00d26e6adde17104c600349b9a81811e1589800d26e6b29e148ca360034aa05e1589230c5800d26e6a060258923600349a05e14c0a30c9800d26e6a063776962600349b9a81815e1589800002e6a0626588195db749b9a81931e148dc00d2681588ec1e4326002e6a05e158923025800dba817855948c3260038db9a7478562301800d2701b9a81785626
  | 6, 6, 3 => 0x349b9a8186de1589800e3749b9a81785a56d26e6a05e158923099c00d4b49b9a8178562600349b99623b079131800d26817857258923600349c6e81839e1589800d9749b9acb7296260035bd26e6a05e1589800dbae67855948c4c60037dd26e6a0617589800d26e6a064c63546600349c76e6a05e1589800d26e6b2dca711626d26e6a05e16ed62301c00d26ffa05e1588326
  | 6, 6, 4 => 0x349b9a81588791a5800deee6b2dca58923600349bfee678562131800d26e8b99e158923600349b9a817712328db7dd26e6a064c5452370036ed26e6a05e16c9800d96e6a05621e419600349b9a8178562375800d26817856230032600349cc6e6785623b1800d26e6a056248c7a600349a05e15a5230c9800d26e6a05e128c9a6002e6a05c458879065b49b9acca05e1589237
  | 6, 6, 5 => 0x349b9a81875621e5800d26e6a05f478562600349c96e6a0626589800d26e6a0613588ec6d26e6a05e1710db301f49b9a90a05e158923700349b9a8189962065b49b9a817856248c8f700349b9a81785230b1800d26817856248c4a600349b9a819ade1525800db712b9a81785236df749b9ab57856248dc00d26e6a06496ed626002e6a05e158926065800d9b49b9a81785626
  | 6, 6, 6 => 0x349b9a8192237785b49bd2e6a063778562700362d26e6a05e1589800d26e6a05e161962600349b9a81785a5519800d26e6a06197856260037bb9acba056248d800d26e6a065e785626d8749b9ab7a05e1589c00d26e6a05e147ca3600349b99e1588c0131800d2733a05e158923600391c7ad9a056248d800d26e6785623b0b360036db9a817855e48d800d26e6b1681589236
  | 6, 6, 7 => 0x349b9a81589161e5b49bd2817856248cb770038db9a7478562471b49b9aa3a41e158923700349b9a81784a3049800d271ba05e1589026d273eb9a817856248dc00d26e6a05e162d62600365d26e69f5e1589800d26e6a05e1589146002e6a05e169562065800d26e6a05e1588fb6d7749b9a8178562301c00d26e6a05e15886a600349b9a81694ec1e5800d26e6a05e1710926
  | 6, 6, 8 => 0x361b9a8178562065800dd749b9a81785a56002e6a05e15885f065800b9a827856248c17600349b9a81785d3695800de6e6a05e1588196d26e6a05e166962301c00e46d9a05e1579236d26e6a05e158930301c00d26e6a05e1588f8600349b9a81785b5589800d26e6a064948ca36d26e6a05e17118048dc00d26e6a05e1588a1600349cd6737856248db49b9a81785c4600867
  | 6, 6, 9 => 0xd26e6a05e16b962301c00dbae6a05e1564ec600349b9a8178562105800e0f49b9a8178562600349b9a8192d6248d800d2716b9a81785a56002e6a05e1588f9065800d26e6a05e1588ed6db6e6a05e158923301c00d2712a05e154523600349b9a818ddfd589800d26e6ade81785ac6002e6a064878523065b49b9adda05e1588c070036eb9a8191de148d800d268178562438326
  | 6, 6, 10 => 0x349b9a81785a567d800d26e6785624384c600349a05e15891c0c9800d9749c8e8178562600349ceee67856248d800d26e6a7e81588796002e6a05e1408a3065b49b9a818996248cc0700349c8e81785c4589b65d26e6a05e158827700000d26e6a0626589400d26e6ab5e148ca3600391c32e6a05e148d800d26e6a05e1694c0600391c32d9a05e148db49b9a81785c4588277
  | 6, 6, 11 => 0x349b9acba05e1695800e46d9a05e15891f600349b9a818dd85589800db725a05e158923600349b9a818f9e1301800d26e6a05e1589226e4749b9aca7856248dc00d26e67296248c3760037bd96e6a05e1589800d26e6b568178523600349c82e6b7681589b49b9a88a05e171162700349b99e15b56248d800deee6a05e1711626d52e6a05e1589232edc00d26e6a06265894c6
  | 6, 6, 12 => 0x349b99e15891c131800d26e6a05c458879600349b9abfa063758980000349b9a817848b500349c4a819195148db49b9a8178562448c07d8749c96e6a05e1589c00d26e6a066b61562600349c968174d2328d800d26e6a05e166d62600349b9a817857158980000349c968186d62500349b9a81785620a9800d26e6a064c8dd46600349b9ab77854c3e5b49b9a817858d588c07
  | 6, 6, 13 => 0x36db9aad7856248d800d26e6a05e1589266002e6a05e16c962065800d268179de158923600349b9a8178562485b49b9a8178562408bb700349a0617785620c9800d2725b9a818f923600365d26e6a05621e5800d26e6a063c78523600349c12817856248d800e0b7bb9a8178562600349b9a819ae4c519800d26e6a05e16cd62600349b9a81588cb2c5800d6ee6a05e1589026
  | 6, 6, 14 => 0x349b9a81589391e5800b9a818996240819600349a05e15a96248db49b9a81785805890270037bb9a81589231e5800d26e6a0661785626002e6a05621e46a065800d26e6ab5e16b96260036ec46817855948d800d26e6a05e170d626002e6a064c51923065b91d26e6a05dc58923700349b9a817858f48d800d26e67856e48c45600349b9a81951e1589800d2723a056248c796
  | 6, 6, 15 => 0x349c6de158923131800d26e6b169fa0562600349b9a815893e1a9800d26e6a056248c78600349b9a81785a5589800e3365b9a81785626d26e6a063778562179c00d2725b9a8182162600349a05e8589230b5b49b9a817f9e158923700349b9a1778562131b49b9a818dde1588c6700349b9a81839e128d800d26e6a05e1694e26d26e6a05e1589232f1c00d26818dde128c326
  | 6, 7, 0 => 0x349c468178562301800d26e6a05e158891600349b9a81784ec2bd800d26e68dde128c4c600361d26e6a05e1589800d26e6a05e1684ec600359b9a81785623b1800d26e6a05e15885f600349b9a81601621e5800de749b9a81785626002817852328c32065b49b9a818dde158840700349b9a81899d8589800d2733a7e8178562600349c7ae6a0637589800dbb49b9a81925236
  | 6, 7, 1 => 0x349b9ac5a05c4589b65d26e6a428178562700349b9a8184de1589800df6e6a05d848ca3600349b9a81785623e5800c7ae6a056248c19600349b9a818dde1579b91e3765b9a81785627d26e6a4281785c4589c00d26e6a06647856260038dd26e69e1e1589800d26e6a05e148c70600349b9a81921e148db49bd2e6a05e1589237002e6a05e158819031800d26e6b2a37785626
  | 6, 7, 2 => 0x354d2681785620c9800e372fb99e158923600349b9a817856231db91d26e6ac28178523700365d2733a05e1589800a05e1589300c819600349b9a817850228d800b99e148ca313019600349b9a8185de1695b49b9a817856248cbd700353d26e6a05e1589800d2733a05e171162600349b9a817856244d800d9749b9ac5a0562600349b99e1588ec101800d26e6a063f589236
  | 6, 7, 3 => 0x349a05e1588920c9800d26e6a056237479600349a0562300790c9800d2727b9a8178562600349b9a819016248d800d26e6a0637771626002e6a05e157923065800d270cb9a818dde1600349b9a81785a51e5800d26e6a062681962600349b9a817816248d800d26e6a061b58879600349b9ab5785bb589800d26e6a0663589236002e6b29e158923065800d26815c96248c796
  | 6, 7, 4 => 0x349b9a817859d589800d26e6a05e13f8a3600349b9a9c78562409800d5349b99e15884c600349b9a8199246589800d26e6a05e158893600349b99e154d23131800d271ba063e785236df749c46817856248dc00d2731bfee6785626d26e6a063778562301c00d26e6a368178562600349b9a818896248d800d26e6a05e15886b600349b9a817853f28d800d26e6a05e157d236
  | 6, 7, 5 => 0xd2735b9ab7931e148dc00d26e6a06265884c600349b99e158934131800d26e6a063478562600349b9a817f5622c1800d2733a056248c796d27359b9e158923301c00d9749c4a817855160035bb9a817856239d800b9a817716248c196d26e6a066b78562301c00e1f49c96e6a056260030cb9a8178523065800db6e6a05e156523600349b9a81869e1589800d2712a05e1711516
  | 6, 7, 6 => 0x349b9a8192637589800d26e6a062658832600349cc6e678562301800d26e6a05621e46a600349b9a819314648d800d2681785bb58832600349b9a81785624d9800db6e6a05e158902600349c6e81785623b1800d273fb9a8158923600349b99e158892131800e36e69d1e148ca3600349a11e1589230bd800d26e6ad5e148ca3600349b996230079131800d26e6a05e16c9626
  | 6, 7, 7 => 0x349b9aad8dde1589800d26e6a0626784a3600349a05e1710db0c9800b9a819256248c19600349b9ab0a0637785800d2712a055148c79600349b99e16ed62131800b9a817856206412600349b9a818996236d800e46d9a05e158902600349b9a817858e3b1800df6e6b2a81589236002e6a05e15891f065800d26e6a062658902600349b9a81785623c5800d26e6a05e15e1626
  | 6, 7, 8 => 0xb9a817856248d152edc00d7749a05e158832600349c7ae6a056248db49b9a8178595588c0700365b9a81785ba589800e471ca05e1589236d26e6a05e158923179c00d26e6a05f348c97600349b9a8178562031800d26e6b2e0878562600349b9ab778595589b49b9a817856248cc6700349be2817856248d800d26817852328c326d26e6a05e16b162219c00b9a81784ec28c196
  | 6, 7, 9 => 0x349b99e148ca3131800d2733b168158923600349b9a817852316db49b9a818dde15881d7d26e6ade81785c4219c00d26e6a066e785a5600349b9a81785c4525800d26e6785c436c4c6d26e6a05e158923101c00b9aad7856248c19600349b9a8aa05e1711800d26f7a05e158902600349b9a8178523289800d26e6b5a8158923600349b9a81931db48d800b9ab0a05e148c196
  | 6, 7, 10 => 0x349b9a817850b28d800dbae6a05e1564c0600349b7681785620c9b49b9a81785623b0bb700349a05e158930409800d26e6a05e171d62600349b9a81784e428d800d26e6a05715887960038db9aae7856248d800d26e6a05e139ca3600349b9aca7856248d800d26e6a05623885f60035bb9a81785623b1800d26817859a58832600349c96818ddd3589800d2681785624c0326
  | 6, 7, 11 => 0x349b9a8178562335800c968174d6248c19600000d2681785a50c9749b9a8178580588ec700349b9a817855448d800d2681785ae58832600349b9a819315748d800df6e6b0a8158923600349b9a8178583589800d26e6a05e16216260036da05e1589230c9800d7749b99e15884c600357b9a8178562409800d26e6a060c78562600349b9ac9a05e1589800d26e6a05e1579236
  | 6, 7, 12 => 0xe4765d2725a05e1589c00d270cb9a8178523600349b9a81785620a1800d26e6a05e17114e600365d26e6a0648785b91d271ca05e1589237d9749bd2e6a05e1589c00d26e6a05e15889a600349a0626589230c9800d26e67859a5884c600349c0e8186de1589800d26e6a0648785c4600349b99e158930131800b9a817856748c136d26f4b9a81785c4589c00de349b9a81785626
  | 6, 7, 13 => 0x349b99e16b962131800d26e6a05a558879600349b9a817a96248d800d26e6a05e37856260038dd26e6adde1711800db6e67856248c4c600000d26e6aca81785400d4349b9a81784a3600349b9a94785623b1800e0749b9a8178562600349c8e81921e148d800d26e6a064a78523600349a05e15892f0c9800d26e6b75e15884c600349b9a817716248d800dbb49b9ab5785236
  | 6, 7, 14 => 0x349b9ab67856248d800d26e6a05e15891f600349b9aa1a05e1589800b9a81839e158819600349a05e1589120c9800d26e6a05e162562600349b9a81785c4559800dbb49b8281785626d26e6a0637588e2301c00d26e68996248c4c6002818dde15883206580000349b99e16944c500349a05e1635620c9800d26e6a0663711626d26e6a05e158923301c00d26e6a05e1695516
  | 6, 7, 15 => 0x2e6a05e159962065800d26e6a05e158812600349a05fd785620c9800d26e6a064848c79600365d26e6a05e157d800d26e6a05e1694df600349b9aa2785623b1800e46d97856248c4c600349b9a819b9e1675800d8749b9a8158879600349b9a815887917d800de749b9a81588796d26e6a05fb7856248dc00d26e6a0626588e7600349b9a819a5e1589800d7749b9a81785a56
  | 6, 8, 0 => 0x349b9a81785623bd800b9a817856237019600365b9a8178562319800d2681785622dc32600349c82e6a056248d800d26e6785624484c6002e68dde15884c065800d26e6a05e13b0a36def6eb9a817856248dc00d76e6a05e158915600349b99e163562131800d26e6a05623e479600349b9a819256248db7dd272eb9a815892370035db9a81785623a9800df6e6a0637761626
  | 6, 8, 1 => 0x349b9a81785802b9800d2711a05e16ed62600365d26e6a064c519800d26e67f5e15884c600349b9a8178587589b49b9a819196248cc0700349b9a81821e128d800d27359b9e158902600349b9a819e1e128d800d26e6a064c71146600349a05e1589022dd800d26e6a05e15890a600349b9a8158923185800d26e6a05f278523600349b9a81408a31e5800d26817316248c326
  | 6, 8, 2 => 0x349b9a818ddd5589b49b9a81875e1588c0700367d26e678562131800d26817856848c32600349b99e1588b7131800d26e6a05e158929600349b9a817857e589b49cd725adde1589237002e6a05e158902065800e1749b9a8178562600349b9aa3784ec28db54d26e6a063778562700349b9a81784b328d800d26e6ab5e158923600349b9ad77856248d800d26e6ac281785236
  | 6, 8, 3 => 0x349a05e1710a30c9800d26e6a05b2588796d26e6a05e158923331c00d26e6a05e15880e600349c968175d6248d800d26e6a05ed7856260038db9a748dde1589800db6e6a05e1588ec600349b9a81785c5589800d26e6ad63778562600349b9a819d9e1589800d2712a05e157923600349b9a818996228db49cd725a064c589237d2713b9a817856248dc00d26e6b01e1589236
  | 6, 8, 4 => 0x349b9ab77854c409800d2718b9a8178562600349b9a81899623b1800b9a81785623f819600349b9ab7a05e1669800d2707a05e1589236d9749b9a8178562319f49b9a81785a53b0c0700349c46817852328d800d2728c7ae6a0562600349c968174d6248d800d9749a05e128c32600349ba5e158923125800d26e6a05e15892d6d26e6a05e171162319c00d26e6a05e16c9516
  | 6, 8, 5 => 0x349b9a817856220db49b9a81785c458840700349b99e1589230e1800db6e6ade8178523600365d271eb9a81589800e46d9a05e1588ec600349785624084c0c9800d26e6ab64658923600349bbae6a05e148d800b9ab57856248c19600349b9a815893c48d800d26e6a5e8178562600349c7ae6a05c4589800d26e6a05623c479600349b9a81589230b9800d2723a05ca589236
  | 6, 8, 6 => 0x365d26e6b29e1589800d26e6a05e1695156002e6a05e158819045800d26e6a056248c39600349b9a818dd620b5800d46e6a05e148ca0600349b9a81785a53a9800b9a815887906412600365d26e6784a3131800d26e6b29e171162600349b9a817856202d800d26e6ade81785ae6d9749b9a8178562101c00d26e6a062e784a3600349b99e1710a3131800d26e6a05e1500ec6
  | 6, 8, 7 => 0x387d26e6a05e128d800d26819ade158832600349b9a8178562491800d26e6a05e1418a3600391c26817856248d80000349b9a7d78562500365d26e6a05e1579800d2723b29e1589236dbb49b9ac5a056248dc00d268148ca31e432600349c6e8178562301800d26e6a05e13b08b600349b9a81819e1589800d26e6a05e17115e600349b9a81839e1589800d26818dde1588326
  | 6, 8, 8 => 0x2e6a062678562065800d26e6a066878562600349b9a8178562199800d266e7856248c1a600349b99e14e4a3131800d26e6a05e160086600349b9a8178566589b49b9a817d5e158923700349c96e6a0617589800d26e6a05e1588ee6d26e6a05e158939101f49b9a9fa05e1588c0700349b9a8158879031800d26e6a05e1588636dbb49cce817856248dc00d26e6a066e84d626
  | 6, 8, 9 => 0x349a05624c0790c9800d26e6a05e17056260038ddf6e6b2d6248d800d26e648ca31e44c600349b9a817856148d800d2681785624b032600365d26e6a05dc589800d26e6a05e1588dc600365d270cb9a81785800d26e68dde15884c600349b9a81771c4589800d270cb9a81785c460038db9ac5a056248d800a05e1589230c819600000dbb11a05e148d400d26e6a05e1588e86
  | 6, 8, 10 => 0x349b99e158923071800d26e6a06548dde1600349cd66e7856239d800db349b9ab778523600349b9a8158923265b49b9a81785c4588c0700349cc6e67852328d800df6e6a05d8589236002e6a05e1300a3065800d2725a061d74d62600349b9aca589231e5800d26e69ade15884c600349c96e6a063728db6dd26e6ade81785237d2703bd2817856248dc00d26e6a065d785a56
  | 6, 8, 11 => 0x349b9a8178594589800d26e6a055e48c796
  | 7, 0, 0 => 0x354d26e6a05e158923700365d26e6b2e81785627d26e6a05e15892336cc0800349b9acba05e171162700349b9ad9a05e148ca3700349b9a8174d6248c79700349b9a817856253102700349b9a817856248c7c7d26e6a05e158923408c0800349b9aa3a05e148ca3700000d26e6a05e158902600000b99e15892313019600349b9a81785d0589237002e6a05e15895148c197d26e6a05e15892330032800365d26e6a05e1588c07
  | 7, 0, 1 => 0x349b9a817856248c76700349b9a819d1e1588c0700000e36e69d1e158923600349b9a8178580588c0700000d26e6ad5e15892360037dd26e6a05d858923700349b9a817856248c92700349b9a815892330079700000d26e6a05e1588fe600349b9a81785623b0d87dbb49b9a817856248ca3800349b9a81931e148ca3700349b9a8178562300bb700349b9ac5a05e158923700349c96817856248c32700349a05e1589230c8197
  | 7, 0, 2 => 0xd26e6a062678562600349bbee6a05e148ca3700349b9a817856248c7470036cd26e6a05e158923700349c0ee6a05e1588c0700349b9a815893e48c79700349b9a81785bb58923700349b9a8178562564c0700365d26e6a05e1588e2700349b99e15892313043700349b9ab7a05e1588ec700349b9acba056248c79700349b9a81785c4588e2700349b9a819b9e158923700349c96e67856248c4c700349b99e158923130197
  | 7, 0, 3 => 0x349b9a81785da58923700349b9a817856254523700000d26e6a05e1300a3600349b9a81785c448cdb7d26e6a42817856248cc0800349b9a8158923388797002e6a05e15892306415700379dbb49b9a817856270038dd26e69d1e158923700349a05e15894c48c32700349b9a818dde158915700349b9a81785d658923700000d26817856248c32600349b9a81785d858902700000b9a81785623b019600391b9ad9a05e1589237
  | 7, 0, 4 => 0xd26e6a05e15890b600349b9a817856248ce6700349b99e15894c48c4c700365d26e6a05e15887970035dd26e6a05e1589237df749b9a817856256523800349bdee6a05e158923700000d26e6a05e1588e7600349b9a81785c458879700349b9a9aa05e1589237002e6a05e15892345419700349a05e1589230c82b7002e6a0a817856248c197d26e6a06377856248c5f800000d26e67856248c4c600349b9a819c9e1589237
  | 7, 0, 5 => 0x349b9a81785ae58923700349b9a817856254123700349b9a81785624084c70037dd26e6a05e148ca3700349b9a818dde172962700349b9adda05e158923700349cd6e6a05e148ca3700349b9a81589231e46e700349c96e6a05e1588ec70036ed26e6a064c78523700349b9a81785623b019700349b9a817859a58923700349b9a81785624c123700349b9a817856248cdf700349c4ae6a05e148ca3700349b9a817856248c377
  | 7, 0, 6 => 0x349b99e17616248c4c700349b9a817856248d127002e6a06377856248c19700349b9a8178562408db700349b9a817858d58923700349b9a819b1e158923700349cd6819b9e1589237d26e6a05e158923300a3800000d26e6a063e78523600349b9a819ae37785627002e6a05e17296248c19700349a05e17616248c32700349b9a817856240832700349b9a818dde158949700000d26e6a05e169523600349b9a8191962545237
  | 7, 0, 7 => 0xd26e6a05e1588b3600349b9a817856248cb7700349b9a819b9e171162700000d26e6a060878562600349b9ad9a063778562700000d26e6a067878562600349b9a817856248c157e376ed26e6a05e158923800349b9a817856248c82700349b9a817f5e158923700349b9a8178562530ec700000d26e6a056240879600349b9aa3a0637785627dbb49b9a817856248c088d26e6a05e1589233b0c0800000d26e6a05e1588ec6
  | 7, 0, 8 => 0x36ed2712b9a817852370037cd26e6a05e158923700349b9ab7a05e153123700349b9a817856248d15700349cd6e6a05e158912700349b9a819323778562700349b9a82a05e158923700349c4a817856254523700349b9a817856248cea7002e6a8e817856248c19700391d26e6a05e1588c07d26e6a05e158923300b3800000d26e6a8de1588ec600349cd6e69b9e158923700392d26e6a05e158923700365d26e6a066e785627
  | 7, 0, 9 => 0x349b9a81899e1589027d26f4b9a817856248cc0800349b9a81785df58923700349b9a81589231e476700349b9abfa05e158923700349b9a9da05e1589237002e6a064c7856248c19700000d2711a05e158923600000d9749a05e158832600349b9a81785621e46a700349b9a81931e151923700000d2681785c458832600349b9a817858558923700349a05e15892313032700349b9a819ae4c785627002e6b66817856248c197
  | 7, 0, 10 => 0x349cbee6a05e158923700349b99e15892313032700000d9749b99e15884c600365d26e6a05e176962700365d26e6a05e158951700349d0ae6a05e1589237e477dd26e6a05e158923800000d26e6a062e78562600000d26e6785c45884c600349a05e15892336c32700349b9a81785c458951700365d26e6a05e148ca3700349b9a81785c448ca3700349b9a819b96248c79700349a05e15892340832700349b9a84a05e1589237
  | 7, 0, 11 => 0x349b99e15892336c4c700349b9a8aa05e158923700349c7ae6a05e158923700349b9a817cde158923700000e1f49b9a8178562600349b9a96a05e15892370034ad26e6a05e158923700349b9a8178562408e7700000d2681589231e4326dbb49b9a817856248cc0800349b9a81909e158923700349b99e1589234084c700349b9a81785ca58923700349b9a81589231e474700349b9ae1a05e158923700349b9a81785d8588ec7
  | 7, 0, 12 => 0x349c4ae6a063778562700349b9a819d1e148ca3700000d2725b9a818dd62600000d26e6589231e44c600349b9a815895148c797dbb49b9acba05e158923800349b9a819ade158923700000d26e6a05e128c92600365d26e6b768178562700349b9a81785bb58959700349b9a817859058923700349b9a817856248cd9700349b9a818dde158923700000d26e6785624e44c600349b9ab7a05e1588c0700349b9a8178562525237
  | 7, 0, 13 => 0x349c0ee6a05e148ca370038dd26e6adde158923700000d26e6a05e1588cb600312b9a817856248c19700349b9ad9a05e158923700349b9a81785dc5892370038dd26e6a05dc58923700000d96e6a05e158915600349b9a817855948ca3700000d2703a05e158902600349cd6e6a063778562700349b9a817856253923700349b9aa3a05e158923700349b9a81921e158923700000d2731b99e158923600000b9a8178562300196
  | 7, 0, 14 => 0x349b9a817856230019700349b9a817859558923700349b9a8178562408ec700349b9a81931e158923700335b9a817856248c19700349b9a817856255923700349b9a81785623b032700349b9a87a05e1589237e3749b9a817856248cc0800000d26e6a05e16b162600349b9a818b9e176162700349b9aa6a05e158923700349b9a817856248cae700349b9a8178562408a370037dd26e6a063778562700349b9a81785623b04c7
  | 7, 0, 15 => 0x349b9a817856252d23700349b9a81785c461562700349b9a819316251923700000d26e6a05623b0796d26e6a05e15894648cc0800000dbae6a05e156523600349b9aaea05e158923700365d26e6a05e158915700349b9a81785c458915700349b9a81925e158923700349b9acba05ca58923700392d9749b9a8178562700000d26e6ade81785c4600349b9a81785623b0db700349c96e6a05e1588c070037db9a817856248c197
  | 7, 1, 0 => 0xe4749b9a819d1e158923800349b9a817856248c86700351d26e6a05e148ca3700000d26e6a05e1588c060035ad26e6a05e158923700349a05e15892328c32700349c96e6a05e15890e700349b99e15892313047700349b9a815892345479700349b9a817856248cd0700349b9a817856257123700394d26e6a05e158923700349bbee6a05e1589237d26e6a05e174d6248cc0800349a05e1589230c831700000d26ffb9a81785626
  | 7, 1, 1 => 0x365d26e6a06377856270037bb9a81785ca589237d26e6b2e817856248cc0800349b99e15892328c4c700349b9a818dde171162700349c4ae6a05e15892370036ed26e6a05e15890270036ad26e6a05e158923700349a05e1589233b032700365d26e6a05e17296270036ed26e6a05e156523700349c9681785d358923700349b9a8178562530c0700349b9a818dd6248ce2700349b9a81785ca71162700349b9a819c5e1589237
  | 7, 1, 2 => 0x391d26e6a05e148ca3700349b9a817856248c00700349b9aa3a05e171162700000d26e6a05e15890e600365b9a817856248c1970037dd26e6a05e158923700349b9a817296248c797002e6a05e17116248c19700349b9a81785623b0e7700349b99e1589233b04c700349b9a819cde158923700349b9a817856257923700349cd6e6a05e158923700349b9a817856b58923700349b9a819ade171162700349b9a817856248cb07
  | 7, 1, 3 => 0xd26e6a05e15891c600349c8ee6a05e158923700349b9a819d23778562700349b9a9ea05e158923700349b9a8180de158923700349b9abba05e158923700365d26e6b668178562700349b9a81875e158923700349b9a817856248c4b700349b9ad9a05e171162700349b9a817856248c36700349b9a818dd6248c797d26e6a05e158923388c080038ed26e6a05e158923700365d26e6a8e8178562700349c32e6a05e1589237
  | 7, 1, 4 => 0x36ed26817856248c327002e6a06747856248c19700349b9aa3a056248c79700349b9a818dde158959700349b9aaaa05e15892370038ad26e6a05e158923700349b9a81785c46556270038dd26e6a05e158902700365d26e6a064c78562700349b9a81785a548cec700349b9a81931e171162700349b9a817856248cd7700349b9a8178562408cb700349b9a817856248c2970037db9a81785d858923700349b9a81785d8588c07
  | 7, 1, 5 => 0x349b9a9fa05e158923700349b9a81785d558923700349b9a817856251902700349b9a817856248c01700349b9a81931e154523700349b9a819316248c79700349b9ab0a05e1589237d26e6a05e15892330079800349b9a87a056248c797002e6a05e15895948c19700000d271ba05e158923600000d26e6a061778562600349b9a818de1b78562700349b9ad9a056248c79700349c0ee6a063778562700349b9a81785623b0a37
  | 7, 1, 6 => 0x349b99e15892313049700365d26e6a05e158923700349b9a817856230032700349b9a81785c458923700000b9a817852328c19600349b9a81785c458886700349b9a817856248ce170037dd26e6b2e8158923700349b9a81785623004c700349b9a81785d3589027002e6a05e15892306413700349c0ae6a05e158923700000d26e6a0637784a3600349b9ab7a05e148ca3700303b9a817856248c1970036ed26e67856248c4c7
  | 7, 1, 7 => 0xd26e6a056230079600349b9a817856248cbb700349cd6e6a05e171162700349b9acba05e1589027d5349b9a817856248cc0800000d5349b9a8178562600349ccee6a05e158923700349b9a81785624e523700365d2712b9a8178562700349b9a817856236cc0700349c4ae6a05e171162700349b9a817852328ca070038dd26817856248c32700349b9a817856256123700349b9a817856248c2d700349b9a8178562408c07
  | 7, 1, 8 => 0x349c4ae6a056248c79700349b9a817856257523700395d26e6a05e158923700349b9a819d1e15892370036ed26e6a05e1588ec70037dd9749b9a8178562700349c96e6a05e148ca3700349a05e15894648c32700349b9a817858058923700349c1ae6a05e158923700349b9a817852328c1970037dd26e6a05e171162700000d26e6a05e158892600349b9a81905e15892370038dd26e67856248c4c700365d2735b9a81785627
  | 7, 1, 9 => 0x349bfae6a05e15892370034ed26e6a05e158923700349bf6e6a05e15892370036ed26e6ade8178523700349b99e15894648c4c700349cd6e6a056248c79700349b9a817856256523700349b9a8178562408e2700349b9abba05e171162700000d26e6a05e16ed62600349a05e174d6248c32700349b9a817856248c4570038ed9749b9a8178562700349b9acba05e1588fe7d26e6a066e7856248cc0800349c4ae6a05e1545237
  | 7, 1, 10 => 0x349b9a818dde15885f700349b2e817856248c32700349ce2e6a05e158923700349b9a817852328c9b700000d26e6a05e148ca3600349b9a81785d158923700000d26e6a05e1710db600349b9a90a05e1588c0700349ba6e67856248c4c700349b99e174d6248c4c700391d26e6a063778562700349a05e1589233003270037dd26e6a056248c79700349b9a817856248c13700349b9a8186de158923700349c0ee6a05e1589237
  | 7, 1, 11 => 0x349a05e87856248c32700000d26e6b768178562600349b9acb7856248c4c700349c66e6a05e1589237dbb49b9a81785ca58923800000d26e6a05e166962600000d26e6a05e158930600349b9a817856240879700349b9a817856248c6a700000d7749b9a817856260038dd26e6a05e1588ec700349beae6a05e158923700349b99e1589233004c700391b9a817856248c197d26e6a05e15895148cc0800349b9a817854c48ca37
  | 7, 1, 12 => 0x351d26e6a05e158923700349b9ab7a063778562700000d26e6a062658923600365d26e6a05e17116270000000349b9a81785a5500349b9a8178562518ec700000d26e6a05e16b962600349b9a817856248cab700349b99ec7856248c4c700349a05e158923388327d26e6b2e817856248c378d26e6a05e158923454c6800000db6e6a05e158923600349b9a817856248cad700349c96817856254523700349b9a817859a5894c7
  | 7, 1, 13 => 0x349b9a81785623b0c0700349b9a817116248c79700349b9a817856248cda700000d26e6a05e158912600000b9a818dde1588196002e6ade817856248c19700349b9a81785d848ca3700000d26e6a05e163562600349b9a8178562300a3700349b99e1589233884c7002e6a05e159d6248c19700349b9a9fa0674785627df749b9a817856248c04800349b9a81785d3588ec700000e46d9a05e158923600349b9aad78562545237
  | 7, 1, 14 => 0x349b9a819b9e158902700391d26e6a05e158923700391d26d9a05e158923700349b9acba05e1588ec700349b9a8178562300b37d26e6a05e158923300b7800000d26e6a05e1588b7600365d26e6a067478562700349a05e1589231e432700349b99e15b96248c4c700349b9a819d1e1711627d26e6a05fd7856248cc0800000d26e6a05fd78562600365d26e6a056248c7970036dd26e6a05e15892370034bd26e6a05e1589237
  | 7, 1, 15 => 0x349b9a819d16248c79700349b9a817856248c5f700379d26e6a05e1589237d2703b9a817856248c27800349c96e6a0637785627d2725b9ab7a05e158923800365d2703b9a8178562700349b9a817856252923700349b9a818dde158819700349b99e1589231e44c700349c0ee6a05e171162700349b9a81785a558923700349b9a817856250d23700365d26e6a05e1589597d26e6a05e158923454c0800349b9a81785c4589597
  | 7, 2, 0 => 0x349b9a815895948c79700349b9a817856248d00700349b9a817852328c32700000d9749b9a81784a36e3749b9ad9a05e158923800325b9a817856248c19700349b9a817856248ca6700349b9a817856248cf9700000d26e6a05e1710a3600349b9a81785623b0e2700349b9acaa05e158923700349b9a817852328c4c700349b9a818f9e158923700000d26817856240832600349bd2e6a05e1588c0700361d26e6a05e1589237
  | 7, 2, 1 => 0x349b9a817852336ca3700349b9a81931ca5892370036ed26e6a05e1588c07d26e6a05e17296248cc0800000d26e6785624084c600349c7ae6b668158923700349b9a817856254502700349c0ee6a056248c797d26e6a8e817856248c40800349b9a817856248c2f70034ed26e6a056248c79700349b9a8178523408a3700349b9ab7785ca58923700349b9a818c1e158923700349b9a817856248cd8700349b9a8178559545237
  | 7, 2, 2 => 0x349b9ac5a067458923700349b9a81785b258923700349b9a8185de1588ec700000d27359b9e158923600349a066e7856248c32700000d26e6a066b78562600349b9a818dde15894c7e4749b9a81785d858923800000d26e6a052328c796d26e6a06377856248cc0800000d26e6a063778562600349b9ab7a05e158923700349b9a817856248ce0700349b9a81785624c032700349c66e6a05e171162700349b9a8178567589237
  | 7, 2, 3 => 0xdf76ed26e6a05e158923800391d2712a05e1589237002e7b9a817856248c197d26e6a8e817856248cc0800349cbae6a05e158923700349b9a817856248c7e7002e6a05e15894c48c19700349b9a818996248d02700349bb2e6a05e158923700349b9ac2a05e158923700349c32e6b668178523700349cce819d1e158923700000b9a817856248c19600349b9a81589231e46a700349b9a81785623b0797d2712b9a817856248c238
  | 7, 2, 4 => 0x349b9a817856248c0c700349ca6e6a063778562700349a05e15895148c32700349b9aada05e1589237d26e6a064c7856248cc0800000d26e6adde15312360038ddf6e6a05e15892370038dd26e6a05e1588c07d26e6a05e158923300ae800391d2735a05e1589237002e6a05e158923064127d26e6b66817856248cc0800349b9a817856248ca0700349b9a819b9e1588e7700349b9a817856248cd6700349b9a6e7856248c4c7
  | 7, 2, 5 => 0x349b9a817856245502700349b9a8178562518c0700349b99e15895148c4c700391d9749b9a8178562700349a05e15893048c32700349b9a817856228c92700349b9a81785c958923700349b9a817856248c43700391d26e6a05e171162700349b9a818dde1761627e3749c4ae6a05e158923800349c96e6a05e158923700349b9a817856248c50700349b9a817856248c19700000d26e6a05e165562600000d25e158923130326
  | 7, 2, 6 => 0x38dd26e6a05e15891c700349b9a817856248c9b700000d26e6a05e158923600000d26e6a05e158886600349c96e6a05d358923700391d26e6a056248c79700349b9a817854248ca3700000d26e6a05e1588d0600349b9a9da05e158902700349b9a819b9e1588ec700349b9a81785d3588c0700379d9749b9a8178562700349b9a81785d2589237002e6a05e17616248c19700379d26e6a05e171162700349b9a81839e1729627
  | 7, 2, 7 => 0x365d26e6ade8178562700349b9acba05e1588c07d2712b9a817856248cc0800349b9a817856248c12700349b9ab7a05e171162700349b9ad8a05e158923700349b9a81785ca58902700349b9a818dde15884c700349b9ae4a05e158923700000d2681785623b032600349b9ee6a05e158923700349b9a817856248d1f700349b9a817856248c52700349c22e6a05e158923700349b9a817856253123700000d26e6a0637588e26
  | 7, 2, 8 => 0x349b9a819e5e1589237002e6a05e15892313019700000d26e6785623b04c600349b9ac1a05e158923700349b9a817856251523700349b9a8178562544ec7d2735b9a817856248cc0800349b9a8178562408d970036eb9a817856256523700349b9a818dde158902700349b9ad3a0637785627d26e6a05e158923300b0800349b9a81785233b0a3700349cd6e6adde158923700349b9a817856248c2b700349b9a818dde1588327
  | 7, 2, 9 => 0x349b9ab7a056248c79700349ca6e6a05e158923700349b9a8178562388c07002e6a05e15892340819700349b9a81785623b0df70037dd26e6a064c589237002e6a05e1589230c819700000d96e6a05e1588196df749b9a817856248cc0800349b9a819ede158923700349b9a818dde1588db70035dd26e6a05e1588ec7d2712b9acba05e158923800000b9a81785c458819600349a05e15892345432700000d26e6a0646589236
  | 7, 2, 10 => 0x38db9a819d1e158923700349b9ab5a05e158923700349b9a81785d858923700349b9ad9a05e158902700000d26e6b2dca5892360038dd26e6b2de158923700349a12817856248c327002e6a05e15892336c19700349cf6e6a05e158923700349b99e1589234544c700000d26e6a061d78562600349b9aa3a05e158902700349cd725a05e158923700349b9ab7a05e1545237dbb49b9a819d1e158923800000d26e6a0637588796
  | 7, 2, 11 => 0x349b9a818ede15892370034ad26817856248c32700365d2725b9a8178562700349b9a817856248c3a700349c72e6a05e158923700349b9aa7a05e158923700365d26e6a05e158819700349c96e6a05e171162700349a05e17296248c32700349b9a81785c458819700349b9a817856253d23700349bb2e6a056248c79700349b9a81931e158902700365d26e6a05e15880c700000b9a81589231e419600000d26e6a05e1694ec6
  | 7, 2, 12 => 0xd26e6a05e171162600349b9a8178562454ec700349b9a817857558923700349b9a817856248c4c700349a8e817856248c32700349b9a81785623b0ea700349b9a377856248c4c700349c96e6a056248c79700349b9a81589231e419700000d26e6a7e8178562600349b99e17296248c4c700349b9a817856256d23700349b9a81785623007970036ed26e6a05e148ca3700349b9a81839e158923700349a06377856248c327
  | 7, 2, 13 => 0x349b9a817856248cdb700000deee6a05e158923600349b9aa37856248c4c700349a064c7856248c327df749b9a817856248c79800365d26e6a05e15894c700349b9a817856248d02700349b9ad3a05e158923700000d2723a05e158923600349b9a81785c45894c7d9749b9a817856248cc0800349b9a817856248c27700349b9a817856248c32700000d9749b9a8178562600349b66817856248c327d26e6a05e17116248cc08
  | 7, 2, 14 => 0x349b9a81785ca588ec700000d26e6a05e160162600349b9a815894c48c79700349cd6e6a05e158902700349b9a4c7856248c4c700349b9a817856248cfe700000d26e6a056248c79600349b9a98a05e1589237d26e6a05e158923300bb800349b9a818f9e172923700349c4ae6a05e15890270038dd26e6a05e148ca3700391dbae6a05e158923700354d26e6a05e1588c0700349b9ad97856248c4c700000d26e6a05e1589396
  | 7, 2, 15 => 0x349b9a81785d348ca3700365d26e6a05e1761627d2703b9a817856248cc0800000d26e6a061b78562600349b9a818de0878562700349b9a81785d8711627d26e6a05e15895948cc08002e6a05e15892328c19700349b9a817854648ca370037bd26e6a05e158923700349b9a818dde1588ec700349b9a819b9e1588c070037dd26e6a05e1589027d26e6a06747856248cc08d26e6a05e16016248cc0800349b9a818dde1588a37
  | 7, 3, 0 => 0x349b9a8178562544c0700000d2733a05e158923600349c4a817856248c32700349b9ad9a05e1588ec700000d26e6b168158923600349b9a8178523300a3700349b9a81785bc58923700349b9a90a05e158923700349b9ab0a067478523700349b9aa3a05e1588ec700349b9a819256256523700349b9a81785c8589237002e6a05e1589233b019700349c8e81785d858923700349b9a81899e158923700000d268178562300326
  | 7, 3, 1 => 0x349c26e6a05e158923700349b9a817856248c1a700349b9acba05e148ca3700349b9a817856248c04700349b9a817856248d0b700349b9ab7a05e1588f9700349cd6817856248c32700349b9a81931e1588ec700365d26e6a05e15895b700000d26e6a05e15886a600349a05e15ad6248c32700349b9a817856248ce770038cd26e6a05e158923700349b9a817616248c79700349b9a81911e158923700000d26e6785623004c6
  | 7, 3, 2 => 0x2e6a05e15892306417700387d26e6a063778562700349b9a81785c458832700349b9a817856250923700349b9a817856248c4770036ed26e6a063778562700349cd6e67856248c4c700365d26e6a05e15884c700349b9ab7a064c78523700349c4ae6a05e15890b700000d2712a05e1545236e478dd26e6a05e158923800349b9a81785c45884c700349b9a817858d5894670037dd26817856248c32700349c4ae67856248c4c7
  | 7, 3, 3 => 0x349b9a817856248ca3700349b9a81785c4588db70036eb9a817856248c19700349b9a817852328c97700349b9a817852328c9e700349b9a81785624e44c700349b9a8178523388a3700349a05e1589230c829700365d26e6a05e15890270037dd26e67856248c4c700349b9a81785c4589027df749b9a817856254523800349c46e6a05e158923700349b9a817856248c31700365d26e6a05e15883270000000349b9a81899625
  | 7, 3, 4 => 0x349b9a815892340879700349b9a817f5e1588c0700358d26e6a05e158923700349b9a81589231e432700000d9749b9a8158879600349b9a817856248cec700349cc6e6a05e158923700000d26e6a05c458879600349b9a815d56248c79700349b9a81589231e44c700391d26e6a05e157923700349b9a81785623b0d0700349b99e1589231304b7002e6a05e15892848c1970038fd26e6a05e158923700365d26e6a05e1588db7
  | 7, 3, 5 => 0xd26e6a05e169562600349cd6e6a05e1588ec700391d26e6a05e15891f700349b9a817852328c79700349b9a8178562454c07e4749b9a817856248cc08002e6a05e15892306418700349b9aa37856248cec700349b9a817856248cb370038dd26e6a063778562700349b9a815892336c79700349b9a8178562300b7700349c4ae6a05e1588ec700349b9a819d1e158902700349b9a81821e158923700349b9a819e1e1589237
  | 7, 3, 6 => 0x349b9a81785ba58923700391d2725a05e158923700000d26e6a064878523600349bd2e6a05e158923700365d26817856248c327e4749b9acba05e158923800349c0ee6a05e158902700000d8749b9a817856260037dd26e6a05e1588ec700349a05e17116248c32700000d26e6a05e15885f600000de749b9a817856260038db9a817856248c19700349b9a817856248ca9700349b9a817856256502700349cc6e6b65e1589237
  | 7, 3, 7 => 0x349b9a817856248c23700349b9a81785624a123700387d26e6a05e15892370036ed26e6a05e1589237002e6a05e15894648c19700349b9a81785ca588c0700349b9ab57856256523700365d26e67856248c4c700349b9a818dde174d62700349b9a818b9e158923700000d26e6a05e1408a3600349b99e17116248c4c700349b9a817856248c17700000d26e6a05e1588f9600349b9a818dde158946700349a05e1589230c82d7
  | 7, 3, 8 => 0x349b9a817856248c49700349bfee6b668178562700000d26e6a05621e46a600349a05e15895948c32700349b9a817856248d19700000d26e6a064c51923600349c96e6a063758923700000d26e6a05e16c962600349b9a817852328c92700349b9a817856248c727002e6a05e174d6248c19700349c96e6a05ca58923700349b99e15893948c4c700349a06747856248c32700349b9a818dde1588c07d26e6ade817856248cc08
  | 7, 3, 9 => 0x349b9ad9a05e1588c0700365d26e6a05e1588a3700365b9a817856248d15700349b99e15892313045700387df749b9a8178562700349b9a81785c4588a3700349c0e817856248d02700349b9a81921e176123700349b9a817856248c18700349b9aa3a05e1588c0700000d26e6a062658902600349c0e817856248c32700349b9a819b9e148ca3700349b9a747856248c4c700349b9acba0637785627002e6a05e158923300197
  | 7, 3, 10 => 0x365d26e6a05e1588ec700349b9a81931e1588c0700349b9a817856248cc6700349c0ee67856248c4c700349b9a81785ac5892370038dd26e6a05e158923700000d26817852328c32600349b9a81785c4588ec700349b9a819fde1589237002e6b2e817856248c19700349b9a8178562300ae700349b99e15895948c4c700349b9a817856248ccb700349b9a817856248c08700000b9a817856206412600349b9adea05e1589237
  | 7, 3, 11 => 0x2e6a05e15892338819700000d26e6b29e158923600000d2681785624c032600000d26e67852328c4c600349b9ab7a05e171123700349b9a817855148ca3700349b9a815892328c797002e6a05e67856248c19700349c96e6a064c58923700349b9a817856248c407d2725b9a817856248cc08d26e6a05e15892330019800365d26e6a067878562700000d271eb9a8158923600349b9a818dde1588e2700000d26e6a05e15880c6
  | 7, 3, 12 => 0x349b9a81785c46e962700349ba6e6a05e158923700349bfee6a05e158923700349b9a81785d358923700349b9a819d1e1588ec700349b9a81785d758923700349c6e81785ca58923700349b9a81919e1589237d2735b9a81931e158923800349b9a81589233b079700349b9a818de2d78562700349b9a817856206412700000d26e6a05e157923600349b9a817856251923700391d26e6a05e158902700349b9a817856248c577
  | 7, 3, 13 => 0x349b9a81761ca58923700349c0ee6a05e1588ec700349b9a817856240900700349bf6e6a05e1588ec700349b9acb785ca58923700349b9a817856248cc0700349b9ab77856253123700349b9a81785ae58951700349b9a817856251123700349b9a8178562564ec70036db9a817856254523700349b9a818dde158879700000d26e6a05dc58923600361d26e6a05e158902700000d270cb9a8178523600349b9a8191de1589237
  | 7, 3, 14 => 0x349b9ab7a05e158902700349c6ee6a05e158923700349b9a8178562408e0700349b9a8178562300b0700000d26e6a05e13b0a3600000d26e6a064958923600349b9acba05e158923700349c4ae6a05e1588c0700000d26e6a05e158812600387d9749b9a817856270036ed9749b9a81785627002e6a05e1589231e419700349b9a81785db5892370036ed26e6a05e1711627d26e6a05e15894c48cc0800000d26e6a05e15891f6
  | 7, 3, 15 => 0x349b9a817856248d0e700000d26e6ab5e15892360036ed26e6a056248c79700349c46817856256523700349b9a817856248cd4700000d26e6ac28178523600349b9a81785b25890270037dd26e6a05e1588c0700349b9a81875e174d62700349b9a817856255d2370034bd26e67856248c4c700391d26817856248c32700349b9a817b1e158923700349b9a81785624f923700349cd6e6a05e1588c0700349b9aca785d8589237
  | 7, 4, 0 => 0x349b9a817856248d1c700349b9a81785c46b16270038dd26e6a05e1711627e3749b9a817856248c4c8df749c4ae6a05e158923800349b9a817856248c97700349b9a817856248c9e700349b9a81589231e472700391d26e67856248c4c70037dd2725b9a8158923700349b9a817856248ce2700390d26e6a05e158923700349b9a8178523454a3700000b9a817856240819600349b9a81799e158923700349b9a817a1e1589237
  | 7, 4, 1 => 0x349b9a8185de1589237002e6a066e7856248c19700349b9a817856248d1a700349c96e6a05e158902700349b9a817856240819700349b9a817856248c6e700393d26e6a05e158923700349b9a94a05e158923700349b9a818b5e158923700349a05e1589230c82f700349b9a817856e58923700349b9a819ba377856270038dd2735b99e158923700000d2725a05d35892360038dd9749b9a81785627d26e6a05e17616248cc08
  | 7, 4, 2 => 0x365d26e6a05e174d62700349b9a81785d371162700349b9a818dde148ca3700349b9a817856248c1e700349b9a8aa05e148ca3700349b9a817cde148ca3700349b9aa2a05e158923700349b9a817856248c79700365d26e6a05e15894670038dd26e6a056248c79700349b9abca05e158923700349b9a81785ca48ca3700000d26e6a060e78562600349b9a81785c458946700000d26818dde158832600349ade817856248c327
  | 7, 4, 3 => 0x349b9a81785a5588ec700349b9a815894648c797d26e6a05e17116248c86800349b9a81785c4588c0700000df6e6a05d8589236d26e6a05e1589233004c800391d26e6a05e1588ec700000d26e68dde15884c600349b9ab77856248c4c700349b9a818dde158951700000a05e1589230c8196
  | 8, 0, 0 => 0xdf749b9a817856248df49cd6e6a05e1589237d2712b9a817856248dc00d26e6a05e1588c06d26e6a064c7856248df49b9ad9a05e1589237d26e6a8e817856248df49b9a818dde1589237d26e6a05e17296248df49b9a817856248d15700349b9a81785623b1800d26e67856248c4c6d26e6a05e15895148dc00d26817856248c326d26e6a066e7856248dc00d26e6a05e1589026
  | 8, 0, 1 => 0xd26e6a05e158923131f49b9a81785d8589237d26e6a05e15894c48dc00d26e6a05e1589236d2725b9a817856248df49b9a817856248c197002e6a05e158923065800d26e6a0637785626d26e6ade817856248df91d26e6a05e158923700349b9a817852328db49c0ee6a05e1589237d26e6a05e15895948df49b9a819d1e1589237d9749b9a817856248df49b9a81785c4589237
  | 8, 0, 2 => 0xd26e6a05e1589231e5f49b9a817856248ce27d26e6b2e817856248df49b9a817856248cc07d26e6a05e174d6248df49b9a8178562519237e3749b9a817856248df6ed26e6a05e1589237d26e6a05e1589233b1f49b9a817856248ca3700349b9a81589231e5b49b9a817856248cdb7d26e6a05e158923409f49b9a817856248c32700365d26e6a05e1589800d26e6a05e1711626
  | 9, 0, 0 => 0xd26e6a05e1589236
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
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
  | 0, 0 => 0xe380700c000f1c600c03000ffffffffff00f03fffc00f000039c7000c00f00638c003000ffe003fff000001ffffff
  | 0, 1 => 0xffffffffff00fffe38ffff00f1c7ffffff00f1c638c73300f1c600000000f00038c00000ffffffffff00fffe07c0f0
  | 0, 2 => 0xf001ffc000000ff9c73ffc000fc0003ff0000e39ff3fcf000001f83f0f000e39c738cc000e38000000000001c70000
  | 0, 3 => 0xff0001ffffffff0001ffc00f0f000038c003ff0ffe003fffff0001ffffffff0000003fff00ffffffffff00fffe000000
  | 0, 4 => 0xf000038c7330f0000000000fffffe07c0f0ff0001ffffffff000007c0f0ff0001fffffffff03fffc00ffff007ffc00f
  | 0, 5 => 0x1ffc000000fc0003ff0000000003ff0000001f83f0f000001f83f0ff00e39c738ccf00001c738cc0ff1c638c733
  | 0, 6 => 0xff003e00000ffffffffffffffffffe000000fff1c7fffffffff1c7ffffffff0001ffffffff000000000000f001ffc000
  | 0, 7 => 0xf0000000000ff0ffe003ffffffffe07c0f0fffffe00c0f0ff0ffe003fffff0ffe0000f0fff03fffc00fff0ffe003fff
  | 0, 8 => 0xfc0003ff0000001f83f0f000000003f0ff00e39c738ccf00e380038cc0f01c638c7330ff1c638c7330f01c6000733
  | 0, 9 => 0xfff001ffc000fffffe38fffffffffe38ffffff0ffe003fffff000000000000fffe000000000ffe000000000fc0003ff0
  | 0, 10 => 0xfff03e07c000f00038070000fffffe00c0f0fff007ffc00f0ff00600c000ff0fffffffff000fffffc000ffffffffffff
  | 0, 11 => 0xff00638c0030f000000000000f00600000000f00038c000fffffe07c0f0fff03fffc00ffffffe07c0f0fff03fffc00f
  | 0, 12 => 0xfffffe38ffff0ff1c638c733fff03fffc00ffff03e38c00ffff007ffffff0ff00638c733fff007ffc00f0ff1c638c733
  | 0, 13 => 0x1f83f0f000001f8000ff00e39c738ccf00039c738ccf00e39c738ccf00039c7000c000038000000000001c70000
  | 0, 14 => 0xff0039c7000cff000000000000fffe00000000f03e00000000f001ffc00000f001ffc000f00039ff000f000001f83f0f
  | 0, 15 => 0xffc1fffff0fff03fffffff00f03e003ff0ffffffffffffff0fc0003ff0fffffffffffffff03fffc00ffff001ffc000
  | 1, 0 => 0xff1c638c7330ff1c600c0300f000000000000f1c600000000f00000c000ffffffffffffff000000000000fffe000000
  | 1, 1 => 0xff1c638c033fffffe00ffff0ff1c600c733fffffe07c0f0fffffe00c0f0fff1c7ffffff0ff1c638c733fff1c607c0f0
  | 1, 2 => 0xfc00000f0f00e39c700ccf00e380738ccf00e39c738ccf00e39c738ccf00e380700c0000e38000000000000070000
  | 1, 3 => 0xfffe00000000fffe00000000f001ffc00000f001ffc00000f00007c000f00ff80700f0000fc0003ff0000fc0003ff0
  | 1, 4 => 0xfffff83f0fffffffffffffff0001f83f0ffffffffffffffffffe07c0f0fffffe000000ff0e380700c0ff0000000000
  | 1, 5 => 0x383f0f000000380703ffffffffc0ff000fc1f800fffffffe07ffff00f00007ff0fffffffffffffff0000000000
  | 1, 6 => 0xf1c600000000f1c038c73000f00038c70300f001ffc00000f00038c00000f0000000000001c0003ff00001c0000730
  | 1, 7 => 0xff1c60000000ff00038c0000f01c00007300f00003807030f000000000000f1c638c00000f1c600073000f1c6380703
  | 1, 8 => 0xfff1c638ffff0fffffffffff0f0e39c738cc0ffffe3fc7f30ff1ffffc73f0ffffe38ffff0ff1c7ffffff0ff1c638c733
  | 1, 9 => 0xfffe000000f0fe3838f8ccfffffe38c7f3fff1fe38c73ffff1c7fffffff0f1c7c738ccfff1c63fc7f3fff1c7ffc73f
  | 1, 10 => 0x3800fffffe3fc7f3f00e383f07c3fff1ffffc73ff001f9c7073cfff1fe3fc733fffffffffffffffffe38ffff
  | 1, 11 => 0xff1c7c0f83cf00039c7380c000e39c738cc000001c0380c000000000000000000000000000001c00000
  | 1, 12 => 0xe01c038cc0ffe0638f8c3f00e380738c0000e39c738cc000e000038c0000000000000000e00000000
  | 1, 13 => 0x1ffc000f00001c738cc000e39c738cc000001c70000000000000000000000000000000000000000000001c00000
  | 1, 14 => 0x1c70000000001c0380c000000000000000001c738000f01c7c70733f00e39c700c0f00039c7000cff0001ffffff
  | 1, 15 => 0xe01c738cc000e01c738c0000001c70000000e01c70000000e000038c0000e00000000000001c7380c000001c70000
  | 2, 0 => 0xf0e3838c733f00e380700c0f00e39c7000cf00e380038cc000e39c738cc000e38000000000000000000000000000000
  | 2, 1 => 0xe39c038cc000e380038c0000e38000000000e38000000000e39c0380c000e38000000000e39c00000000e38003800
  | 2, 2 => 0xf00e380700c0f00039c7000cf00000000000000e39c738c0000e39c7380c000e39c70000000e38000000000001c70000
  | 2, 3 => 0xf00e38000000f00e01c738c0f00001c7380cf00001c70000f00000000000f00e000038c0f00001c0380cf0f1c638c733
  | 2, 4 => 0xf00ff9c73ffcf00e39ff3fcff00fffc73ffff00e39fffffff00e39c738ccf00e39c70000f00e380038c0f00e39c0380c
  | 2, 5 => 0xff0e39c738ccf00e39fff8ccf00e39c73ffcf00e39ff3fcfff0e39c7f8fcff0e39fff8cfff0e39c73ffff0ffffffffff
  | 2, 6 => 0xf00fffc738ccff0ffe003fff000ffe000000f00ff9c73ffcf00e39c73fcfff0fffc738fcff0e3fc738cfff0e39ffffff
  | 2, 7 => 0xf00ff9c738fcfffe3ffff8cfff0e39c738ccfffe3fffc00ff00e39ff38cfff0fffffffffff0fffc73fffff0e39c738cc
  | 2, 8 => 0xfff03e07ff00000000003f00000000000000000000000000000000000000ffffffc7f8fcff0e39c738ccffffffc7c0f0
  | 2, 9 => 0x1f83f00000001f8380cff0ffff800f0000001f80000000000000000000000000000000001c03f0c000000003f00
  | 2, 10 => 0x3f00000001c0380cff000007c0f0000001f8000f000000003f0f00ffffffffff000000000000000000000000
  | 2, 11 => 0x1c0380c000000000000000001f80000000000003f00000001c0380c00fffe07c0f0000000000000000001f80000
  | 2, 12 => 0xffffffffff000e39ff3fcf000001ff3f0f00f1c7f8ff3f000001ffffff000001f83f0f000001f80000000000003f00
  | 2, 13 => 0xff007f8ff0fff0ffff83fffff0ffe003fffff0ffe003fffff0001ffffffff0001ffffff000001ffff0f000001f83fff
  | 2, 14 => 0xf001f8c0000ff1c638ff33fff03fffff0ffff03fffc00ffff03fffc00f00f03e000000f00039ff3f0f000001ff3f0f
  | 2, 15 => 0xf0001f83f0f0ff1c638c7330f000000000000f1c7f83f0f0ff1c638c73300f1c600000000f001f8ff0f0ff1c7f8c733
  | 3, 0 => 0xf00e39c738cc000001c70000000e00003fc0000000003f00fffffff8fffffff1c7ffffff0fffffffffff0ff1c7f8ff3f
  | 3, 1 => 0x1f83f0f000001f83f0ff00e39c73fccf00e39c738cc000e38003f00f00e39c738cc000e38000000000001c73f00
  | 3, 2 => 0xf00e39c738cc000e38000000000001ff0000000001c70000000001f80000000001c70000000000000000000e01f83fcf
  | 3, 3 => 0x1f83f0f000001f83f0f000001c70000000000000000f00e39ff38ccf00e39c738cc000e39f80000
  | 3, 4 => 0xe01ff3fc0000001ffff0f000001ff3f0f000001f83f0f000001c70000000000000000000001f83f0f000001c70000
  | 3, 5 => 0xe38000000f00e39c738ccf00e39c738cc000e38000000000e38000000000e01ff3fcf000001ff3f0ff00e39ff3fcc
  | 3, 6 => 0xf00e39ff38cc000e39ff0000000e39f83fcff00e39c73fcc000e38003fc0000e39f83f0f000001f83f0f000001f83f0f
  | 3, 7 => 0xf00e39ff38ccf00001ff0000f00e39c73fccf00001f83f0ff00e39c738ccf00000000000000e39ff3f0f000001ff3f0f
  | 3, 8 => 0xff0fffff3fff000ffe000000ff0e39fffffff00e39ff3fcff00e39f83f0ff00e39c738ccf00e38000000f00001ff3f0f
  | 3, 9 => 0xfc00000f0ff003e00000fff0001ffffff000000003ff000ffffffffff000000000000000000000000000000000000
  | 3, 10 => 0xfc0000000000fc0003f00000fc00038c0ff0fc1ffc00f000fc0000000000000000000000000003f00000e000038c0
  | 3, 11 => 0xfc0000000000000003f00000e000038c0000000000000000000003f00000e000038c000f03fffc00f000000000000
  | 3, 12 => 0xff0001ffffff00ffffffffff000ff9c73ffc000ff8003ff000ffc638fff3000ffe003fff000fc0003ff0000fc0000000
  | 3, 13 => 0xf00ff8073ff0000ff8003ff00fffc600fff0ff0ffe003fffff0ffe003fff000ffe003ff0000fc0003fffff0fc1ffffff
  | 3, 14 => 0xffc600000000ffc038fff00ff1c638c73300f00038c000fffffe07fff0fffffe07c0f0fffffe07c0f000f00007c000
  | 3, 15 => 0xffffc7ffffff0fffffffffff0fffc638fff30f0fc0003ff00ff1c638c7330f000000000000ffc6003ff00fffc638c733
  | 4, 0 => 0x1c70000000000000000000001c70000000000000000000fc1c03ffc000fc0003ff0000fc0003ff0fffffe38ffff
  | 4, 1 => 0x1c73f0cf00e39c738ccf00e39c738cc000e38000000f00e39c738cc000e38000000000001ffc000000001c70000
  | 4, 2 => 0xfc1c73ff0000fc0003ff0000fc0003ff0000001c70000000fc0003ff0000fc1c70000000fc0000000f00e39c73fcc
  | 4, 3 => 0xf00ff9c73fcc000ff9c03f0cf00ff9c738ccf00e39c738cc000ff8000000000e38000000000fc1c73ffc000fc0003ff0
  | 4, 4 => 0xff8003ff0000ff8003ff0000fc0003ff0000e38000000000000000000000fc0003ff0000e38000000000000000000
  | 4, 5 => 0xf00e39c73fccf00e39c738ccf00000000000000ff9c73ff0000ff8003ff0f00ff9c738cc000ff9c70000000ff9c03ffc
  | 4, 6 => 0xf00ff9c73ffcf00ff8003ff0f00ff9c738ccf00ff8000000f00fc1c73ff0f00e39c738ccf00001c70000f00fc0003ff0
  | 4, 7 => 0xfc0003ff0000001f83f0f000001f83f0f000001f83f0f000001f80000ff0fffc73fff000ffe003ff0ff0ff9ffffff
  | 4, 8 => 0xfc0003ff0000fc0003ff0000fc1f83f0f000001f83f0f000fc0000000000fc1f83ff0000fc0003ff0
  | 4, 9 => 0xf00e39ff38cc000001ff00000fffc7f8ffff000fc1f83fff000fc0003ff0000001f83f0f000fc0003ff0000001f83f0f
  | 4, 10 => 0xfc1ff3ff0000fc0003ff0f00e39ff3fcf000001ff3f0f000001ff3f0f000001f83f0f000001ff3f0f000001f83f0f
  | 4, 11 => 0xf00ff9c738cc000ff8000000000fc1ff3fff000fc0003ff0000001ff3f0f000fc0003ff0f00ff9ff3ffc000ff8003ff0
  | 4, 12 => 0xff9f83fff000ff8003ff0000001f83f0ff00ff9c73ffc000ff8003ff0000ff8003ff0f00ff9ff3fcf000ff9f83f0f
  | 4, 13 => 0xfff000003fff00f000000000000000000000000000000000f00ff9ff3ffff00ff9c73ffcf00e39ff3fcff00e39c738cc
  | 4, 14 => 0xf00038c000000ffe003fff00000000000000f00000000000f001f8000000f001c70000000001c70000
  | 4, 15 => 0xf000000000000001ff0000000001c70000000000000000000000000000000001ff0000000001f80000000001c70000
  | 5, 0 => 0xfff03fffc00ffff03fffc00f00f001ffc00ffff001ffffffff0001ffffff00ffffffffff00f001ffc00000f000000000
  | 5, 1 => 0xff001ffc0000f0001c700000ff1c638c7330f00000000000ff1c638c733ffffffffc0f0fffffe07c0f00ff1c7ffc030
  | 5, 2 => 0xe3800000000fe01fff8c000f001ffc00000f001fff80c00f001ffc00000f001ffc0000fffffffffff0ff1c7ffc733
  | 5, 3 => 0xf00e39c738ccf0000000000000fe39ffc00000f001ffc000000e38000000f0fe39c738ccf00e39c738cc00fe38000000
  | 5, 4 => 0xf00000000000f001ffff0000f001ffc00000f001ffc000f0fe39fff8ccf0f001ffc000f00e39c738ccf00e39ff38cc
  | 5, 5 => 0x1c7380c00000000000000f001ffc00000f001ffc000000001ff3f0f00f001f83f0f000001f83f0f000001f83f0f
  | 5, 6 => 0xf001ffff0f00f001ffc00000f001ffc000000001ff3f0f000001f83f0f000001ff3f0f000001f83f0f000001f83f0f
  | 5, 7 => 0xffc0003ff0000fc0003ff0000fc0003ff000ffc0000000f0fe39ffffcff00e39ff3fcff00e39c738cc0ff1c7ffff3f
  | 5, 8 => 0xe01c738c0000001c70000000fc0003ff0000000000000000e01c738c000000000000000ffc1ffc00000f001ffc000
  | 5, 9 => 0xf001ffc000000ff8003ff0000ff8003ff00fffc7fffff300ffc1fffff000f001ffc000000fc1c73ff0000fc0003ff0
  | 5, 10 => 0xf001ffc000000fc0003ff0000001f83f0f000000000000f0fff9fffffcf00ff9c73ffcf00e39c738cc00fff9fffff0
  | 5, 11 => 0xe3800000000000000000000f1c6000000000001ffffff00000000000000ffc1ffffff
  | 5, 12 => 0xffffffffff00fffe00000000f00000000000f000000000000ff8000000000ff8000000000fc0000000000e38000000
  | 5, 13 => 0xfffffe07c0f0fffffe07c0f000fffe0000f0ffffffffc00ffff03fffc00f0ffffe38c003fffffe003fffff0ffe003fff
  | 5, 14 => 0xffffc0380c00fffe0000000fffffffffff0ffffe38c7330ffffe0000000f0e380000000ff1c638c7330f0000000000
  | 5, 15 => 0xf00e39c738ccf0000000000000ffffc7000000fffe000000000001c7000000fffe0038c000fffe00000000fffe000000
  | 6, 0 => 0xfffe00000000fffe003f0000fffe00000000fffe000000f0ffffc738ccf0fffe000000f00ff9c738ccf00e39c738cc
  | 6, 1 => 0xe39c0380c000e38000000000001f83f0f000001f83f0f000000000000000e39c0380c00000000000000fffff80000
  | 6, 2 => 0xf00e39c738cc00ffffff3f0f00fffe000000000001ff3f0f0ffffff8ff3f00fffff83f0f00fffe000000000e39f83f0f
  | 6, 3 => 0xfc0003ff0000fc0003ff0000e380038c000000000000000fffe00000000fffe000000f0ffffff3fcff00e39ff3fcf
  | 6, 4 => 0xf00e39c738cc0ffffe38fff300fffe003ff000fffe00000000fffe000000000ff8003ff0000fc0003ff0000ff8003ff0
  | 6, 5 => 0xfffff83fff00fffe000000000fc0003ff0000001f83f0f000000000000f0ffffc73ffcf00ff9c73ffc
  | 6, 6 => 0xf00e39c738cc0fffffffc73300ffffffc00000fffe00000000fffe00000000f001ffc00000f001ffc000000e39c70000
  | 6, 7 => 0xfc0003ff000000000000000ffffffff0f00fffe00000000f001ffc000000001f83f0f000000000000f0fffffff8cc
  | 6, 8 => 0xfffe00000000f001ffc000000fc0003ff0000001f83f0f00000000000000fffffffff000fffe00000000f001ffc000
  | 6, 9 => 0xfff1c600c030fff03fffc00fff0039c7000cfff00638c003ff0ffe003fffff0001ffffffff000000000000ffffffffff
  | 6, 10 => 0xff0000000000fffffe38fffffff1c7fffffffff1c638c733fff1c6000000fff00038c000fffffe07c0f0ff0e380700c0
  | 6, 11 => 0xff0001c7380cff0000000000ff0001c70000ff0000000000ff0000000000ff0e000038c0ff0000000000ff0001c0380c
  | 6, 12 => 0xff0fffc73fffff0e39ffffffff0e39c738ccff0e39c70000ff0e380038c0ff0e39c0380cff0e38000000ff0e01c738c0
  | 6, 13 => 0xfff1c7f8ff3fff0001f83f0fff0000000000ff0001f80000ff0000000000ff0000003f00ff0000000000ff0000000000
  | 6, 14 => 0xff0e39c738ccff0e38000000ff0001ff3f0fff0000000000ff0e39ff38ccff0001ff0000ff0000000000ff0e39c73fcc
  | 6, 15 => 0xff0000000000ffffc638fff3ff0fc0003ff0ff0fc0000000ff0000000000ff0000000000ff0e39ff3fcfff0e39f83f0f
  | 7, 0 => 0xff0ff9c73ffcff0ff8003ff0ff0ff9c738ccff0ff8000000ff0fc1c73ff0ff0e39c738ccff0001c70000ff0000000000
  | 7, 1 => 0xfff001ffff0ffffe39fff8ccfff001ffc000fff000000000ff0ff9ff3fffff0fc1f83fffff0fc0003ff0ff0001f83f0f
  | 7, 2 => 0xffffffffc000fffffe003ff0fffffff83f0fffffffc738ccfffffe000000ffffc1fffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x141003004000408000401000325a92120500301a92000500101882000400200210000100024a001205000000494950
  | 0, 1 => 0x62ca595b550062ca1853150060c2594b510060c21843110060c21002010060801841100054904b4950005490034050
  | 0, 2 => 0x7490db49500056d8cb5b540046c0495b5000365adb1b4500224ad81b05001618c31844001618821004001410c30840
  | 0, 3 => 0x5500016dc95a55000124800a05000020800233024a0036af330000496dfa3300000024aa0076dadb5b550076da921205
  | 0, 4 => 0x7000028c53207000020842266549007c0f06600004dc9f066000005c0f077000124a4aa55301bb6800f55200334800b
  | 0, 5 => 0x4400016dc9502246c0497ff0220000496df011224bf83f0f110001682d0a701619c738cc7000014528c80760c238c733
  | 0, 6 => 0x99002e00000f7776dbffffff7776dbb6b6af7760c37deffb7740816dedfa7700016dedfa77000124a4aa447491ffc950
  | 0, 7 => 0xb0104000422bb09240024aaaa5db40340f0aa49a40040b0aa0b6e0012a5aa09240000a099303e92000f99026e00120f
  | 0, 8 => 0x220b400036a011224ad83f0f11024a00360fb01e38c338ccb00a2800308c0f014628c7330b61c61847330b0146000623
  | 0, 9 => 0xbb7db4db6dfabb6bee1877bfbb2b6e1036afbb0b6e0036afbb09240024aa887ffe921205880b6e001205224fc0497ff0
  | 0, 10 => 0xcc9034068000c01030060000ae89240080a05d800524800a0c8004008000ff0b6f6dffffcc0b6f6ddb55bb7ffedb7fff
  | 0, 11 => 0xda0063080030d800420800208a00610000104a000308000ee99340680a0dd903526800accd4b407c050ccb03e968005
  | 0, 12 => 0xbfab6e30b6af0fa146308623dda02f34800f9da02e30800f7fa0077dedfb0fa00638c5335da00734800b0de0c638c313
  | 0, 13 => 0x11224bf81b0f11200bb0000ff01a3986308cf01039c728ccd01639c7184cd0103986000c801038820004401011860000
  | 0, 14 => 0xdd903da6800edd802524800a88f6fe92120588b03e92000544f491ffc95044b011b68000d1303bb6000f11224bb0360f
  | 0, 15 => 0x66bb51b6b6a0ffb03fffedffaab03edb6df5ddf6ffffdb5fddc6e56ddb5addb27fb6920fddb03fb6800fddb035b6800a
  | 1, 0 => 0xee1c618c3310ec18400c0300e810400802008c18400000004c08000c010ffbb7fb6b6afff892524a4aa88bb7e921205
  | 1, 1 => 0xfe18630c033bfcbee00f6bf0fc1c600c633eec9a405c0f0aec9a400c0b07fc1856dedfa0fc18428c5326ec18405c0f0
  | 1, 2 => 0x224d800140f0f01c398700ccf01e380730ccf01c314728c8e01e38c718c4e01c300700c0801c30020000401410070040
  | 1, 3 => 0x88fffe92120588ddb402000044d4916fc95044f490dfc95044d49007c050e25db00740f0224d80496df0224fc0495bf0
  | 1, 4 => 0x99ddb56a2d0aeefffedfdbf5eeab6edc9ba5eeddb44fc9f0eeddb407c0f0eeddb40680a0ee9d340780e0ee89240480a0
  | 1, 5 => 0x11224a38370f012042380703fffdbfb7c0ff336d8bb140ffffdffe07f6ff55d6da07f65fffddb56fedfaff892524a4aa
  | 1, 6 => 0x8e1c610020106e1c038c73005e0c238c71344e0817dc95004e08038c11000e0801000002241c0496ff00241c0084730
  | 1, 7 => 0xfe1c63086230fe18438c5320fc1c428c7320fa1463887230f81042084220ce1c638c3110ae1c618473109e1c6380703
  | 1, 8 => 0x3fe1c638e7bb0ff7defbdf770f971ce39c660ff5d63bc7730ff1debac7370fe3ce38d7370fe1c679cf730fe1c638c733
  | 1, 9 => 0x88ebee101205b4eaa838f19cafe9e638c7b39fe1ee38c73f7fe1c77deffb78e1c7552ac96fe1c63dc7f35fe1c73cc73b
  | 1, 10 => 0x200403800effdf63fc7f3e13c723f07c3dff1ffbec73fd251f98e473ccff1f63ec733ffebef7dffffbfebee38f7bf
  | 1, 11 => 0x4004108401ec38dc0f83cd01239c6380c101619c3384c100209c0380c100001002008000208801004000001c00800
  | 1, 12 => 0x1410820000300e09c138cc2dae0671b8c3e01e304738c0201e18c338c4200e004138c0200800002080000e00001000
  | 1, 13 => 0x441411efc950701411c728c8401619c71844401411c70840401411860000400001040000001410c30840001411c20800
  | 1, 14 => 0x401619c71844101619c2380c001618821004401611c738404b1557c70e63e01c31c708c0d01439c7084c771411efedfa
  | 1, 15 => 0x701e19c738cc601e11c738c0601c11c728c0401e11c71840201e10c338c0001e10821000501619c7384c501411c72848
  | 2, 0 => 0x871e38aad536e01e388710c4d01e3986100cb01e3882308c801e38c31844801e38821004801c30820000800820000000
  | 2, 1 => 0xb01e39c338cca01e38c338c4a01e38823084801e38c31844901e39c2380c901e3982300c801e39c21804801e38c23804
  | 2, 2 => 0xf01c310720c8f0183986208cf00821042088e01e39c738c4d01e39c7384cc01e39c71844c01e39861004c01c31c70840
  | 2, 3 => 0xf01e3986308cf01e31c738c8f01e39c738ccf01c31c728c8f01c31862088f00e214538c8f00a29c4388cf068e31c6399
  | 2, 4 => 0xf05ef9cf7bdcf03e7bdf3bcdf01e7bc73acdf01e39cf79dcf01e39c738ccf01e39c738ccf01e39c738ccf01e39c6388c
  | 2, 5 => 0xf71e39e7bceef41e39eff9dcf21e39cf7dfcf11e39ef3dcef61e39c7f8fcf51e39e7b8cef31e39c73ceef07efbdf7bdd
  | 2, 6 => 0xf81f7fc73acdbb1f7e8236af881f7e821205f21f79c73eecf11e7bc73ecffa1f3dc738ecf91e3fc738cff71e39effdfe
  | 2, 7 => 0xf25fb9c778fcfdbe3ff7b8cffd9e3de7b8ceddbe3fb6900ff13e3bf738cfff1f7feffffffb1f7fc73eeffb1f3dc73cee
  | 2, 8 => 0xcc92744ebf00000240483f00000000002400000240001200000000480900fedfbdc7f8fcfe9f3dc7b8eceeddb5c7c8f0
  | 2, 9 => 0x2241f83f00102209f8390caa2925f809a0002001f80900000001200000002000900000100249c83f0c000248c83f04
  | 2, 10 => 0x224ad83f0510224bd03a0d66224a95d2f511224bb0120f11224a90360f0076dadb5b5500224a901205000000000000
  | 2, 11 => 0x11224bf03e0f11224bb0360f112001f82d0a110241683f0a110209e03c0e11549123645a11000120240a00224bf81b05
  | 2, 12 => 0x1176dbfb7f5f11365bfb3f4f11365bfb3f4f1162cbf87f1f11224bf97f5f11224bf83f0f11224bf83f0f11224bf83f0f
  | 2, 13 => 0x1da24ff8bf0fbb2b6ff83fafbb0b6f2036afbb2b6e9036af77224bfdffff7700016dedfa55224bfdff5f33224bf97fff
  | 2, 14 => 0x4e081f8c9100fe3c678ff33ddb27ffebf0fddb03fb6a40fddb27fb6920f88b27e921205d1327bfe3f0f51325bfe3f0f
  | 2, 15 => 0x1fa34ff8bf2f1fe1c738e73b1f810520a42a19e3cff83f0f0fe3ceb8d73708e3ce90120515e2cbf8ff1f0fe1c7f8cf33
  | 3, 0 => 0xf01e39cf39cc401411cf0940200e40493fc0000640493f40bfebeff8ffbf7fe3cffdffff1ff7dffbff7f1fe3cff8ff3f
  | 3, 1 => 0x312a4bf83f8f11264bf93f4ff01e79cf3fccf01e39c73ccc801e78ca3f04f01e79c73acc801e78821204401651cf3f40
  | 3, 2 => 0xf03e39d738cc803e38921004403411ff0940401411e70840003411fa0900403411d70840003410920000312e4bf93fcf
  | 3, 3 => 0x51000124240a11365bfb3f4f11365bfa3f0f40365bd71a4500365a921205f03e39ff39ccf01e39e738cc803e39fa1904
  | 3, 4 => 0x603e51ff3fc055365bffff5f51365bff3f4f51365bfe3f0f51365bf73e4f51365bb6360f51224bfc3f0f511411e72c4a
  | 3, 5 => 0x911e39a2340ef03e7bd73acdf01e39c738cc803e7a921205801e38821004713e5bff3fcf713e5bff3fcff03e79ff3fcc
  | 3, 6 => 0xf03e7bff3bcdc03e7bff1b45b13e7bfb3fcff03e7bdf3fcda03e7adb3fc5913e7bfa3f0f913e7bfa3f0f912a6bf83f0f
  | 3, 7 => 0xf13e39ff3dcef13c31ff2dcaf11e79ef3fcef12a6bfc3f8ff11e39e73ccef1082124248ad13e7bff3f4fd13e7bff3f4f
  | 3, 8 => 0xfb3f7fff3fef883f7e921205f73e7bfffffff13e7bff3fcff13e7bfe3f8ff13e7bf73ecff13e7bb6368ff13e7bff3fcf
  | 3, 9 => 0x224d804949f09944ae49495f7744816dedfa224480496df00076dadb5b55004480494950000000000000004480000000
  | 3, 10 => 0x4fc0495b50004fc0483f00204fc0413ac0554fc124920a004fc00012000009000000000046c0497f50204e804979d0
  | 3, 11 => 0x224fc00036a0224fc0497ff0224f80497df0224d80496df0220b40483fa0220f00413ce022391a9224a52209000024a0
  | 3, 12 => 0x7709016dedfa227fdadb7ff5225fd8cb7ff4225fd8cb7ff4226fc2597ff1224fca497ff5224fc0497ff0224fc0497ff0
  | 3, 13 => 0xe25ff04f7ff0a25ff04b7ff02ecfc449fff0bb4fee497fffbb0b6e0036afaa4fee497ff5334fca497fff774fc16dfffa
  | 3, 14 => 0x8efc610120126efc079fff00fe5c679cf7304e48079c950eedff44ffff0eeddb407e4f0eeddb44fc9f044d4904fc950
  | 3, 15 => 0x7fefc77dfffb2fffdefbfff72fefc679fff32fcfc469fff22fe9c638e7b32f890420a4a22aefc6597ff10fefc638d733
  | 4, 0 => 0x401411c70840005490cb4950405491c70840005490820000324fc9c97ffc324fc1497ff8224fc8c97ff4bfefee79ffff
  | 4, 1 => 0x5056d9cf7f5cf05eb9cf79dcf01e39c738cc805eb8cb5954f05eb9c738cc805eb8821004445491efc950405491cf4950
  | 4, 2 => 0x625fd1cf7ff0625fd1cf7ff0624fc14d7ff0621d11c72ce0225fd0cb7ff0405fd1c71a40005fd0821200f05ef9cf7fdc
  | 4, 3 => 0xf05ff9cf3fcc905ff9ca3f0cf05ff9c73accf01f39c738cc805ff8821204801f38821004725fd9cf7ffc225fd8cb7ff4
  | 4, 4 => 0xb25ff9cb7ffca25ff8cb7ff4a25ff0cb7ff0a25fb8cb7df4a25db0cb6df0a24fe0497ff0a21f388234a4a209200024a0
  | 4, 5 => 0xf21f79cf3fecf21f39c73cecf209210424a8e25ff9cf7ff4e25ff9cf7ff4f05ff9cf7bdcc05ff9cf5b54b25ff9cb7ffc
  | 4, 6 => 0xf25ff9cf7ffcf25ff9cf7ffcf25ff9c73eecf25ff98636acf25ff1cf7ff8f25fb9cf7dfcf25db1cf6df8f24fe14d7ff8
  | 4, 7 => 0x226fc0d97ff01166cbf97f5f11224bf83f0f1166cbf83f0f006481f94950fb5fffcf7fffaa5ffecb7ff5f75ff9effffe
  | 4, 8 => 0x3309012024aa226fcad97ff5224fc0497ff0116fcbf83f0f112b4bf83f0f006fca901205226fc1f97ff0224fc1697ff0
  | 4, 9 => 0xf07eb9ff79dc407491ff49503fefcff9ffff336fcbf97fff336fcbf97fff336fcbf97fff334fc1697ffa332b4bf83faf
  | 4, 10 => 0x627fd1ff7ff0227fd0db7ff0f17efbff7fdf5176dbff7f5f51365bff3f4f1176dbfb7f5f5176dbff3f4f1176dbfa3f0f
  | 4, 11 => 0xf07ffbd73acd807ffa921205737fdbff7fff734fc16d7ffa733f5bff3fef227fdadb7ff5f27ff9ff7ffca27ff8db7ff4
  | 4, 12 => 0xb37ffbfb7fffb35ff9eb7ffeb32b6bf83faff27ffbdf7ffda27ffadb7ff5a25ff8cb7ff4f17ffbff3fcf917ffbfa3f0f
  | 4, 13 => 0x33f4909224aa00f490920000009410820000008000000000f37ffbff7ffff35ff9ef7ffef33f7bff3feff31f39e73cee
  | 4, 14 => 0x449411a6800044e0813cc11044824b24920544800124800000f490db495000f491fa090040f491d70840409411c70840
  | 4, 15 => 0x44f491b6800044f491ffc95044d491efc95044d491efc95044c4816dc95044b411ff894044a001fc8900449411e78840
  | 5, 0 => 0xddf4bfffc95fddb03fb6800f55f49bffc95f77f491ffedfa7780016dedfa44f6dbffdb5544f491ffc95044f491ffc950
  | 5, 1 => 0x4ff595ffcd724f9515e78c624fe1c73cc7334f81052484220ff5d6bac733eefdb5ffc9f0eeddb527c0f04ef595ffc970
  | 5, 2 => 0x809e3882100464fe91fff9d064fc91ffe9d054f699fff95c54f491ffe95844f699ffd9544ff7dfffdf774ff5d7ffcf73
  | 5, 3 => 0xf49e39e7b8ccf4882124a088c4feb9ffd954c4fcb1ffc950c49e39a69004f0feb9d738ccf09e39c738cc80feb8921004
  | 5, 4 => 0xf6da92120544f6d1ffff5044f491ffed5044f6d1ffdb50f4feb9fff9dcf4fcb1ffe9d8f4deb9eff9dcf4be39ffb9cc
  | 5, 5 => 0x559619e7bc4e55800124a40a44f6dbffdb5544f491ffc95051b65bff3f4f11f6dbfa3f0f11b65bfa3f0f11a24bf83f0f
  | 5, 6 => 0x55f6dbffff5f55f6dbffff5f55f491ffed5a55f6dbffff5f55e6cbfdff5f55b65bffbf4f55b65bfebf0f55a24bfcbf0f
  | 5, 7 => 0x22ffd0db7ff022dfd0cb7ff022cfc0497ff000ffd0921200f5fefbffffdff5be7bffbfcff59e39e7bcce5ff7dfffff7f
  | 5, 8 => 0x66df91effdf066dd91efedf066cfc16dfff066cd816dedf0669f11e7bce066890124a4a044ffd1ffdb5044fd91ffc950
  | 5, 9 => 0xe6fdb1ffedf0e6dff9effff4a2dff8cb7ff46fffd7fffff366ffd1fffff066fd91ffedf066dfd1effff066dfd1effff0
  | 5, 10 => 0x77fd91ffedfa77cfc16dfffa77ab4bfcbfaf77890124a4aaf6fff9fffffcf6dff9effffcf69f39e7bcece6fff9fffff4
  | 5, 11 => 0x88bf7e92120588ab6e901205889f3c821004889d3482000088e9e610020188892449495088892400000077ffdbffffff
  | 5, 12 => 0x88fffedb5b5588fffe92120588fffe92120588fdb492000088fffe92120588dffc82120488cfe400120088bf7e921205
  | 5, 13 => 0xeefffe97d2f5eeddb407c0f0aafffe9352f5ddffffb6920fddb93fb6800f8dfffeb29207bbfffe9236afbb8b6e0036af
  | 5, 14 => 0x98ffffd23a0d98ffff92320d8ffffefbdf778ffffebad7378ffffeb296278f9f3ca294268fe9e638c7338f8924208422
  | 5, 15 => 0xf89f3dc738ccf88925042088c8ffffd71a45c8ffff961205c89d35c70840a8fffed33ac5a8fffe92328588fffed31a45
  | 6, 0 => 0x88ffffb2120588fffeda3f0588fffe92360588fffeda1b05f8ffffd73acdf8ffff96328df8dffdc73accf8bf7fd73acd
  | 6, 1 => 0x99bf7ff23e0f99bf7fb2360f99bf7ffa3f0f99ab6ff83f0f99ab6fb0360f999f3de23c0e99892520240a88fffffa1b05
  | 6, 2 => 0xf99f3de73cced9ffffff3f4fd9ffffb6360fd9bf7fff3f4f9ffffffaff3f99fffffa3f0f99ffffb2360f99bf7ffa3f0f
  | 6, 3 => 0xaadff4cb7ff0aacfe4497ff0aa9f3cc33ce4aa89240024a088fffedb5b5588fffe921205f9ffffff3fcff9bf7fff3fcf
  | 6, 4 => 0xfa9f3dc73cecaffffefbfff7aafffedb7ff5aafffedb7ff5aafffe9236a5aafffedb7ff5aaefeed97ff5aadffccb7ff4
  | 6, 5 => 0xcc8925248000bbfffffb7fffbbffffb236afbbcfe5697ffabbab6ff83fafbb89252024aafaffffdf7ffdfadffdcf7ffc
  | 6, 6 => 0xfc9f3de7b8cccfffffffdf77ccffffffdb55ccffffffdb55ccffffb69205ccffffffdb55ccfdb5ffc950cc9f3de79844
  | 6, 7 => 0xeecfe56dfff0ee892524a4a0ddffffffff5fddffffb6b60fddfdb5ffed5addab6ffcbf0fdd892524a40afcfffffffbdd
  | 6, 8 => 0xffffffb6b6affffdb5ffedfaffcfe56dfffaffab6ffcbfafff892524a4aaeefffffffff5eeffffb6b6a5eefdb5ffedf0
  | 6, 9 => 0xffc9a524e4baffb93fb6a4afff993da6a4aeffa92734a4abff8b6f24b6afff89256dedfaff892524a4aaffffffffffff
  | 6, 10 => 0xff8b2da4b4aeffebef3cf7bfffe9e77deffbffe9e73ce7bbffe9e734a6abffe9a53ce5baffddb527e4faff9d3527a4ea
  | 6, 11 => 0xff9f3de7bceeff9f3da6b4aeff9d35e7aceaff9d35e7aceaff9d35a6a4aaff8f2565bceaff8d2565aceaff8b2de4bcae
  | 6, 12 => 0xff9f7fe7beefff9f3deffdfeff9f3de7bceeff9f3de7bceeff9f3de7bceeff9f3de6bcaeff9f3da6b4aeff9f35e7bcea
  | 6, 13 => 0xffebeffcffbfffab6ffcbfafffab6fb4b6afffa925fcadaaffa925b4a4aaff8b656cbfaaff8b6524b6aaff89256cadaa
  | 6, 14 => 0xffbf7ff7beefffbf7fb6b6afffbf7fffbfefffbf7fb6b6afffbf3dffbdeeffbd35ffadeaffbd35b6a4aaff9f7defbfee
  | 6, 15 => 0xffddb5a6a4aaffefe77dfffbffcfe56dfffaffcfe524b6aaffcda56dedfaffcda524a4aaffbf7fffbfefffbf7ffebfaf
  | 7, 0 => 0xffdffdeffffeffdffdeffffeffdffde7beeeffdffda6b6aeffdff5effffaffdfbdeffdfeffddb5efedfaffddb5efedfa
  | 7, 1 => 0xffffffffffffffffbdfffdfefffdb5ffedfafffdb5b6a4aaffffffffffffffefeffdffffffefeffdffffffefeffdffff
  | 7, 2 => 0xfffffffffffffffffffffffffffffffebfaffffffff7beefffffffb6b6affffff5fffffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 918 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 744 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_768 : ∀ i, 768 ≤ i → i < 792 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 816 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 840 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 864 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_864 : ∀ i, 864 ≤ i → i < 888 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_888 : ∀ i, 888 ≤ i → i < 912 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 918 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 912 = true)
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
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_720_768 : ∀ i, 720 ≤ i → i < 768 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_768_816 : ∀ i, 768 ≤ i → i < 816 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_816_864 : ∀ i, 816 ≤ i → i < 864 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_864_912 : ∀ i, 864 ≤ i → i < 912 → wireDOK i = true := range_split wcheck_864 wcheck_888
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_918 : ∀ i, 864 ≤ i → i < 918 → wireDOK i = true := range_split wjoin_864_912 wcheck_912
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_918 : ∀ i, 768 ≤ i → i < 918 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_918
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_918 : ∀ i, 0 ≤ i → i < 918 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_918
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 918 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_918 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 918 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 12 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 44 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := z4_m0_0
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
private theorem z5_c18 : span (Z 5) 23 576 = true := by decide +kernel
private theorem z5_b18 : ∀ i, 576 ≤ i → i < 599 → Z 5 i = true := span_ok z5_c18
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 599 → Z 5 i = true := range_split z5_m0_8 z5_b18
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 599 → Z 5 i = true := range_split z5_m3_0 z5_m1_4
private theorem z5 : ∀ i, 0 ≤ i → i < 599 → Z 5 i = true := z5_m4_0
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
private theorem z6_c45 : span (Z 6) 32 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok z6_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c46 : span (Z 6) 32 1472 = true := by decide +kernel
private theorem z6_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok z6_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c47 : span (Z 6) 32 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 6 i = true := span_ok z6_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c48 : span (Z 6) 32 1536 = true := by decide +kernel
private theorem z6_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 6 i = true := span_ok z6_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c49 : span (Z 6) 32 1568 = true := by decide +kernel
private theorem z6_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 6 i = true := span_ok z6_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c50 : span (Z 6) 32 1600 = true := by decide +kernel
private theorem z6_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 6 i = true := span_ok z6_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c51 : span (Z 6) 32 1632 = true := by decide +kernel
private theorem z6_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 6 i = true := span_ok z6_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c52 : span (Z 6) 32 1664 = true := by decide +kernel
private theorem z6_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 6 i = true := span_ok z6_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c53 : span (Z 6) 32 1696 = true := by decide +kernel
private theorem z6_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 6 i = true := span_ok z6_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c54 : span (Z 6) 32 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 6 i = true := span_ok z6_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c55 : span (Z 6) 32 1760 = true := by decide +kernel
private theorem z6_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 6 i = true := span_ok z6_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c56 : span (Z 6) 32 1792 = true := by decide +kernel
private theorem z6_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 6 i = true := span_ok z6_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c57 : span (Z 6) 32 1824 = true := by decide +kernel
private theorem z6_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 6 i = true := span_ok z6_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c58 : span (Z 6) 32 1856 = true := by decide +kernel
private theorem z6_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 6 i = true := span_ok z6_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c59 : span (Z 6) 32 1888 = true := by decide +kernel
private theorem z6_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 6 i = true := span_ok z6_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c60 : span (Z 6) 32 1920 = true := by decide +kernel
private theorem z6_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 6 i = true := span_ok z6_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c61 : span (Z 6) 32 1952 = true := by decide +kernel
private theorem z6_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 6 i = true := span_ok z6_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c62 : span (Z 6) 32 1984 = true := by decide +kernel
private theorem z6_b62 : ∀ i, 1984 ≤ i → i < 2016 → Z 6 i = true := span_ok z6_c62
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c63 : span (Z 6) 32 2016 = true := by decide +kernel
private theorem z6_b63 : ∀ i, 2016 ≤ i → i < 2048 → Z 6 i = true := span_ok z6_c63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c64 : span (Z 6) 32 2048 = true := by decide +kernel
private theorem z6_b64 : ∀ i, 2048 ≤ i → i < 2080 → Z 6 i = true := span_ok z6_c64
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c65 : span (Z 6) 32 2080 = true := by decide +kernel
private theorem z6_b65 : ∀ i, 2080 ≤ i → i < 2112 → Z 6 i = true := span_ok z6_c65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c66 : span (Z 6) 32 2112 = true := by decide +kernel
private theorem z6_b66 : ∀ i, 2112 ≤ i → i < 2144 → Z 6 i = true := span_ok z6_c66
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c67 : span (Z 6) 32 2144 = true := by decide +kernel
private theorem z6_b67 : ∀ i, 2144 ≤ i → i < 2176 → Z 6 i = true := span_ok z6_c67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c68 : span (Z 6) 32 2176 = true := by decide +kernel
private theorem z6_b68 : ∀ i, 2176 ≤ i → i < 2208 → Z 6 i = true := span_ok z6_c68
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c69 : span (Z 6) 18 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2226 → Z 6 i = true := span_ok z6_c69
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
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 6 i = true := range_split z6_b44 z6_b45
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 6 i = true := range_split z6_b46 z6_b47
private theorem z6_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 6 i = true := range_split z6_b48 z6_b49
private theorem z6_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 6 i = true := range_split z6_b50 z6_b51
private theorem z6_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 6 i = true := range_split z6_b52 z6_b53
private theorem z6_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 6 i = true := range_split z6_b54 z6_b55
private theorem z6_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 6 i = true := range_split z6_b56 z6_b57
private theorem z6_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 6 i = true := range_split z6_b58 z6_b59
private theorem z6_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 6 i = true := range_split z6_b60 z6_b61
private theorem z6_m0_31 : ∀ i, 1984 ≤ i → i < 2048 → Z 6 i = true := range_split z6_b62 z6_b63
private theorem z6_m0_32 : ∀ i, 2048 ≤ i → i < 2112 → Z 6 i = true := range_split z6_b64 z6_b65
private theorem z6_m0_33 : ∀ i, 2112 ≤ i → i < 2176 → Z 6 i = true := range_split z6_b66 z6_b67
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2226 → Z 6 i = true := range_split z6_b68 z6_b69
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
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 6 i = true := range_split z6_m0_24 z6_m0_25
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m0_26 z6_m0_27
private theorem z6_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 6 i = true := range_split z6_m0_28 z6_m0_29
private theorem z6_m1_15 : ∀ i, 1920 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m0_30 z6_m0_31
private theorem z6_m1_16 : ∀ i, 2048 ≤ i → i < 2176 → Z 6 i = true := range_split z6_m0_32 z6_m0_33
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2226 → Z 6 i = true := range_split z6_m1_16 z6_m0_34
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2226 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2226 → Z 6 i = true := z6_m6_0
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
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 32 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 7 i = true := span_ok z7_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c33 : span (Z 7) 27 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1083 → Z 7 i = true := span_ok z7_c33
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1083 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1083 → Z 7 i = true := range_split z7_m4_0 z7_m0_16
private theorem z7 : ∀ i, 0 ≤ i → i < 1083 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 16 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060804526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060804526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060804526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113053__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113053__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744060804526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744060804526080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113053__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113053__k11

theorem PEqualNP.Outside.V_meta_113053__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682882760136096177580178145280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113053__k11.Seven.upper, PEqualNP.Outside.V_meta_113053__k11.Seven.lower⟩
