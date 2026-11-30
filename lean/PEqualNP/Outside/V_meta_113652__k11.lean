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

namespace PEqualNP.Outside.V_meta_113652__k11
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
def goal_63 : Nat := 0xffffeae0ec000000ffffeae0ec000000ffffeae0ec000000ffffeae0ec000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (7, 39), (9, 41), (10, 26), (11, 27), (11, 43), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 38), (36, 52), (40, 41), (40, 56), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [5, 6, 7, 9, 10, 11, 11, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [37, 38, 39, 41, 26, 27, 43, 29, 45, 30, 46, 31, 47, 48, 49, 26, 50, 27, 51, 52, 29, 53, 30, 54, 31, 55, 26, 56, 27, 29, 57, 29, 30, 60, 48, 37, 41, 49, 38, 50, 39, 43, 51, 37, 38, 52, 41, 56, 43, 46, 58, 45, 46, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [27638368901680, 38582113344805, 16682124455974, 25353781850141, 27677240930345, 16613640843293, 16643386579497, 27668920021018, 38581944788528, 16673485167910, 25478168582694, 16613674853661, 25409732880669, 38603420211760, 25439513877797, 38547719073833, 48477768784422]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 51
  | 6 => 714
  | 7 => 729
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfcbe428af2f2f485f2f2dc26f01b5552e727e803e1528627e0e1bf1bd769ce4bd1019254c5b202e5c50eb80fc3158424b0b68054af500badad58d6f5ab732be0a905a175a84ab352a64ef2bc8c569e9c83ac1cfc7f1313787659f05b7477ff1069144efb64be07b662531cc85fd9e9c25e56b73457bccbeb54c40a6d515079bc4f29cdb14945a1b848ea7d823fe954fe3e400e993b45ff923a7bc6d033162c163298c17d27d74021210111c11fcacef91f44884e1f139f5215fa426f0af2a2bd0524cb04030086590208b0e3
  | 6, 0 => 0x16e7c4d316c82cb915c7d8c515c0d8ea15ad423315231f5a14d64a5014b67c2e14800fa2130cc59b12572066125299281237712411647fb010e1b16d10b44504108d6dfb10583fa810306e620f8f8bcd0f6adb3d0f3e842d0f1fda390f1d4f220ec97f570e62efad0e38b01a0dff27980de3c6b80dd920b80d8980780ce0e7820cb26ec30c4cfba40bed97cd0b38ebe6094735c208d010fd08cea7750871fc6c0846951a076544d3073d06f206fc084b06b19df906a0f18c05f8968a0578b830053de0eb049ea066045f910d041ed5b403d016c4032c26c102fc949b025e508401d1a7a201cfc98501b0da2c015e878b012a192c00d2cec20083fc0b00094a57
  | 6, 1 => 0x32931cd8321213ce315a4b0830cbe07c305a5ddd3058c0652f085c782e6976b92e672da42e63948d2e5ce8c32e30d4252d15b2c82cd4fb9f2c6fcbe02bdc6d1a2ba593ef2b2d316e2ae09e972a5e4fbe2a5971db29e98c4a2986c81e293ab39029136dc0287524372860e3f226b7adad2686b2d4264d853d262c23dc250324b123b7c92e23844d18227d760221c625b8215bed4a20f75b5a209e212c209296132087576820232cb22012dee12001fb171ffca32d1faaa9621f87832b1f87460b1f01a0ae1ef4fbe41eac8e6b1d5b138f1c37c9811aef822c1ab0362319c2bfe619801457195fc4ba1939724f18f7901a18a5700017febdff17b577ad17a4fc3a
  | 6, 2 => 0x4ae52d9049d4a19249aa6efd49363034490a157348dc2ce3486b64bf4827a5e44768e3644725f22346e501f346c276fb45c07746455665ca44a77b0d449202454471ded4444ca6ac43f18ef8432d97ad42ea2c67411f39114114ea4140e4399240af25043f6dc2573f4d2ac13f0f2d2f3ee2f4bb3e3495853e2197f13e1787fc3d0964093ce31c9c3c9b23ae3c998df33c0eb80e3b2b8c203ae911df3ae7d0a73ae393553a3ec4f939efcfc439d715a539d5d0ac3882791f386752f3383c03dd381b167137866f11372947ae36c989cd36a75b3735bd60913574572e353ea5f834ecdbd434d6527834477e9433a554dc3334e2be332e550833292e07331d4d4f
  | 6, 3 => 0x60f263af60bd3653604a91e86023d3336011f0905ff46bb55ff120485fd17b735fce5da45fb4ab965d9d2f0e5d06d9565c6f92b05c22b63d5b6021595abdb0d15a9fccc95a3ab9d05a1a9878598f40cb592bda1e591381dd58c3bd3f5770157456cf1f1955b48776550abdec54facecc54d31b00548d40e6546fa0ed544c680f5448f6175415a57f53ea0d6b53d9e84552f41fe152e5fe1d5290449e51d9883e518c98525149c4d6511fcf9451042cd050ec5f44505e8cc2501631724fe0b0b34fbb12c84f9097724f6cd6a04ea54b154e24dc4f4e11a42f4def34be4dddbd3a4d5425494d4ed8184d0522bd4ce105324c90df3d4c0777b84b367c5a4aef7271
  | 6, 4 => 0x75f1962675b1bfe57546442574fd45bd749da2637237ac4e722597be7206a3bd715b5fcd70e8ab197094df4c70778bd670744668704b95256ffa79d46fde726c6fc9baf06fbb97076f8047b06e67fb316e3f9ba66d9c24606d11ff776c6352d66c08eb346bdd55766b6be00d6ae811116a937e0a6a77798b6a5b304c695fe4d2692d3cc668d60ea46814ae6b67e98e89679aee0e671e27a76659dae16632b3ca65acf1296581a1616564cbee6538234364cf1649648dba396403955063cc1f8063a95cdc6354f8426343286f63289ee862d7517862c92c536269df1162697a54624a9f34624a6bf4615ffae8614757af61466fcf61313ef8612fbfda6114a115
  | 6, 5 => 0x88a54dd588659a438847cad287b7621e878245b787613c02875f26c0875c9fc48759805b87409c6186ee53f285d58be585a6dfa28587a68e84e8402984bd147584a4658f8478f1b3846abfbb8459391a83edf39383cd53da83b2c971833ea177831b49a482e5648582b2b9ec8284e8cd82435bd381f8d22381f7e2f181e036f7818f83b5818c4e2381831c858115ff0681029ce3808bda1d802683fb7ffe66f27f8ce1837f8a5d0e7ef2026d7e685c9b7dc42c327d36d36a7c696c817ae098ff7a2ddffc79fd4a7279dcfad579baccb27928344578f892e578eaae9c788e6d497869facb77c33c617785fd28776291817730f7cf76e3448f761785987601fb9d
  | 6, 6 => 0x9ebdaad29eb5cfe19e7a808a9e687bc49ce920829ccb56669c965d3a9c64f7779c3e1d799b3834b999e249eb996f2f4d9941429c993d5a9198594b849838bfd697d412319758a7fa972b49bc970ee74596ea78a596a22b22969ade5895a1d7949569885d94e88503949861fc94649efa945f04c8945ed843938889679387f313930eec5892f45d1992e3794a92d70566923b4d4391d02bb9915639819144d80e913376dd90dff35d906b762e8f867e048f4780bc8ef934e88ebfe1518e03bf888dd4abe98cdbbe018cc53a928c7c4eab8c66b7398c52d0778c22ca0a8bcca44d8af03ffe8ae92c2b8a90f3578a27aab289e2b31789b7e9ab8950959a8921a23c
  | 6, 7 => 0xb6c44d14b62a1246b5a724e5b587f407b53933beb5058be7b4de47eeb4a9ac4fb44bd33db4124c57b3487eb5b33b6ccfb2f9fbd7b2e55436b2cad819b1acf4cfb18b9d34b1072594b04949e8b043c4f8b01037e0afe7dc87ae761a3eae1a46bfadd15b64ad7dd02fad5e3b4dacf202e9ac0ec2d1abcfc589ab6263abaacf6b57aabbbd70a9f65c2ca9f38682a93f0c6fa8fb1b0aa8b72938a8860ce2a870f621a84056b2a7af5e17a791a954a7876473a76714d6a74832bda7402b2ea719dc19a6d91a4fa6ba2feda65cca5ba6402e78a60e9a5ba52d92a2a35701e3a34e9104a2875fbea258083ca210f606a137312ea05598a79fa9cfbd9f90bdbe9f5d440c
  | 6, 8 => 0xcc5a1f5acbf93cb1cb6d6a53cb222afccaf4afa6ca30b0e2ca0f04f8c8fd91fbc8f46d55c8d6c0e0c8ce6585c861adecc83ab4abc83637e1c7f3b449c7af3e81c719b06ec6afe9e5c65e3ff9c606effbc5e4b17fc59c8622c5938cacc53a2607c4f8b4ddc4bce472c4573584c444b9b7c2e50f28c2d4eaadc183ea12c003e921bfe4b16abfd040cabf2305cbbe4b7f02be251f1ebe1a6529bdd1f6bdbd9f0e1dbd1e8435bd0ea93fbcdfff23bca2df68bb678bc3bb1e73e5bb1d02e4bae1668cba50f917ba3f65f1b9e46027b9cb3344b91ea207b8d98466b84b0256b8391510b7f7922bb7ed4b8fb7e9bb8ab7d870d8b7cc6bbeb7b29f24b74203acb709cdf7
  | 6, 9 => 0xe59f57d4e598f35be55cd9d3e546899ce52b3227e507d126e5004e88e405556de37aaf6be3451700e3120e08e257233ae235a5a9e21c3aa4e1a8fb4ae1933521e11ef245e1091038e103be0be07e4a0ce0015e6edf0a453fddb835e9dd2e1100dca9a128dc8c2deedc6cf637db6c606cdb15c103dae18d5dda80909dda5e0d86d9c9a431d8f6c28dd8af0c8ed801cf71d7f553e4d7ecf578d7a547b1d775e161d70c055fd6e942bbd6c76f17d694bbb3d643a811d5c70b38d5620d4dd48eede0d3ca4879d38a77c7d3011eefd2b9bc7bd2a19f05d27b0670d2534c70d1d895e8d123383dd0fec72ed069b8bfd046bf35d03fda5ccdfd96b0cdf67203cc5fb16f
  | 6, 10 => 0xfe1b79eefe1216f5fe08e54afcf7cf8afcd77fedfc7258b5fc194883fb7326b3fb37048dfb07ce0cfac1ce00fa81fc75fa407ab6f8ce71c0f80e7297f7f7cad5f777e805f7759eb3f719df12f6d32e34f6cbef38f6561caff58341b2f50128d5f4e4012df4933023f48d1ed8f3521ca4f2ef1263f118a607f0c0b67ef0354225efeea7d8efd04255ef924ed6ef370ff6ee70bfd5ee086729edaed38ded1ce0b4ecf0a546ece3ed54eba47f2aeb955f74eb735b7feb6d7619ead0603cea58f01aea18acbfe9eff5dce9554fb3e924f584e908ee1ce8ee5800e8e2d05ee8715a10e83d2b9ce832a85be7aa6fc9e6c6a498e6a3e1f4e689cb6ce632b7aee60af920
  | 6, 11 => 0xffcd5bcdffbed04cffacf1c7ff982a3aff6cf4caff63f199ff62afe9ff549f7cfebdea76fe94fe9d
  | 7, 0 => 0x137a88fd1318f67212718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a3766280a0eeda6092efea2090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc77206fc084b06edc883068b880005fd5b980580a2f7053de0eb050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0238f22e0143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x2aac4f872a9081922a70021029c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a86726e9630d26c4925a269d98d625f1c52f2527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d5018fbccf41872376216beacff16be2ba416a993be1660a9ab14ba503714b33fef148099ea145da40e13b45aae
  | 7, 2 => 0x405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b39084ce838ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e335ee7aef35a0434c35847f2a3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d328c7aad3237c45431fb38f831b123d5317830773155c7bc30f9371a30cbe07c30ad98653058c065302f7f702ff722cb2fc64b2d2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2addca162ada44522ac46245
  | 7, 3 => 0x55e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064e0075444def34be4cf333df4ce293504c7f67984c2c42b44c06b8254a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948dff8e748a8625348509f2348476cbe47cd49bb47b89e9c479702754769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538422a5d5741d1bbf641b38e97416bc30e4114ea4140cf7f42
  | 7, 4 => 0x6f2c12466f1dcb1d6e67fb316d2c97716bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed5672bcafc6645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5ee98ae25ea5d7675e3d3ec55e099f4d5dfa68305df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3598f40cb58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9
  | 7, 5 => 0x84a986b684941f588438049883cd53da83b40fc982c568298285997581e036f781c9af7b8115ff06804e352d800c08e37ed86a567ec4ae837e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d978247a4177c869c377a4d5ec7778a69a7733446677161f997634d98b75a50a60758f9198753e177d73ca491a73c9d6b47333f1ae724ed3ca7220167d720dae277202970771c040997189da48717442d67147ddb0709395f4704d82d86fde726c6f5bd5f7
  | 7, 6 => 0x9cc9eb919cb62c479c965d3a9c172ec79afd85b69ab8b7ce9a14481b99eeea2499e249eb99a208f7997ef51b99595eda9949cbf999330d2b98c0fff4983672d6978f8c239716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df01922d4f2d9224dfdb904ea41b900c538b8f8d1c798f4780bc8e2d73338dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f4901c871e73af871cce66868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a91
  | 7, 7 => 0xb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b5e5cf7cb511a1d5b43a8cbdb4368c92b3573cd9b32ec8b4b151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3abd1ce00abadfb45aaca9169aab824efaaa2ac27a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada65cca5ba5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa39bc60fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fa82ea49f6e672d9f58456f9f47bbb29e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9cd679fa
  | 7, 8 => 0xcc576b08cc35c40ccba5222acb54035dcb222afccafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5e4b17fc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc003e921bf8b44f0beb4abd8be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fef
  | 7, 9 => 0xe15485dbe1470e65e117b3d2e1077c27e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb399693dab80af6da86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed7f553e4d70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d1fce127d1f178f1d14559c6cfcea77fcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070
  | 7, 10 => 0xf76d0a1af74446bef6a2d07af672b767f62e76c6f5ef3d0af5013eedf50128d5f500897ef48b452bf36c26d6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec8750edebfb57f7eae4bbcbeaddbe6fea18acbfe9e711a8e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e6cbbc2ce6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e235a5a9e1933521e16a1d4d
  | 7, 11 => 0xffd2a1d6ffc22430ffbd0a64ff7b92f2ff63f199fd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa8d6fedfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf7f7cad5f7d55f41f78bea83
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333
  | 0, 3 => 0xffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 4 => 0xcc00cc00cc00cc00aa00aa00aa00aa007700770077007700550055005500550033003300330033000f000f00ff00ff000f000f000f000f0000ffffffffffff
  | 0, 5 => 0xff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00aa00ff00aa00ff000000ff000000f000f000f000f000ee00ee00ee00ee
  | 0, 6 => 0x3030f0f03030f0f0303030303030303030303030000000000ffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff00ff00ffffffffff00ff00ffff00ff00
  | 0, 7 => 0xf0f0f0f000000000f0f00000f0f00000f000f00ff00ff000f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0505050505050505
  | 0, 8 => 0xf0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a
  | 0, 9 => 0x1111555511115555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff
  | 0, 10 => 0x30303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222222222221f1f1f1f1f1f1f1f1515151515151515131313131313131311ff11ff11ff11ff
  | 0, 11 => 0x33333333333300003333333333003300333333330000000033333030333330303333000033330000333033303330333033003300330033003030f0f03030f0f0
  | 0, 12 => 0x3333ffff3333ffff3333cccc3333cccc33333f3f33333f3f33333333ffffffff33333333cccccccc3333333333ff33ff333333333333ffff3333333333333333
  | 0, 13 => 0x4c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f
  | 0, 14 => 0x55555555555500005555555555005500555555555050505055555555000000005555000055550000555055505550555055005500550055005050505050505050
  | 0, 15 => 0x5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 0 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa555f555f555f555f
  | 1, 1 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888888888888888888888880000000088880000888800008800880088008800
  | 1, 2 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0f0f0a0a0f0f0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0
  | 1, 3 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aaaaaa00aaaaaa00aa00ff00ff00
  | 1, 4 => 0xaaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8
  | 1, 5 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa00000000
  | 1, 6 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000
  | 1, 7 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa
  | 1, 8 => 0xbbbbbbbbbbbbbbbbbbbbbbbb33333333b3b3b3b3b3b3b3b3afafafafafafafafafafaaaaafafaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaaeeaaeeaaeeaaee
  | 1, 9 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 1, 10 => 0xccc0ccc0cc00cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc00cccccc00cccccc00cc00cc00cc00cc00cc0000000000
  | 1, 11 => 0xccccc0c0cccc0000cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0
  | 1, 12 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0
  | 1, 13 => 0xcccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000
  | 1, 14 => 0xcccfcccfcccfcccfccccffffccccffffcccceeeecccceeeecccccfcfcccccfcfccccccccffffffffccccccccccffccffccccccccccccffffcccccccccccccccc
  | 1, 15 => 0xdddd5555dddd5555d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcf0f0fcfcf0f0fccffccffccffccffccffccccccffcccccceecceecceeccee
  | 2, 0 => 0xeccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0dddddddddddddddd
  | 2, 1 => 0xeeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00aa00ee00aa00ececececececececececececccccccccecece0e0ecece0e0ececccccececcccc
  | 2, 2 => 0xeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccc
  | 2, 3 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeececececeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 4 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f0f0f000f0f0
  | 2, 5 => 0xf0f0f0f0a000a000f0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 2, 6 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a00000
  | 2, 7 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 2, 8 => 0xf3f3f3f3f3f3f3f3f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0fcfcfcfc
  | 2, 9 => 0xfaf0faf0f0f0f0f0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f0f0f5f5f0f0
  | 2, 10 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0
  | 2, 11 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0
  | 2, 12 => 0xfe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfccccc
  | 2, 13 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff000f00ff000f00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefe
  | 2, 14 => 0xff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00
  | 2, 15 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000
  | 3, 0 => 0xff55ff55ff00ff00ff33ff33ff33ff33ff11ff11ff11ff11ff0fff0fff0fff0fff00ffffff00ffffff00fff0ff00fff0ff00ff55ff00ff55ff00ff00ffffffff
  | 3, 1 => 0xffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff55ff55ff55ff55
  | 3, 2 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00
  | 3, 3 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcccccccccccccc
  | 3, 4 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 3, 5 => 0xffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00
  | 3, 6 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000eeee0000
  | 3, 7 => 0xffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ff
  | 3, 8 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffaa0000000000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff5555ffff5555ffff555555555555
  | 3, 9 => 0xffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000
  | 3, 10 => 0xfffff000fffff000ffffeeeeffffeeeeffffeeeeccccccccffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000
  | 3, 11 => 0xfffffcfcfffffcfcfffffafafffffafafffffafa00000000fffff0f0fffff0f0fffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f000000000
  | 3, 12 => 0xfffffff0ff00ff00fffffff000000000ffffffccffffffccffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000
  | 3, 13 => 0xffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0
  | 3, 14 => 0xffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0
  | 3, 15 => 0xffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeeeffffffffcccccccc
  | 4, 0 => 0xfffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00
  | 4, 1 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1e96dd6e408f05001e95f93c3c07e5001e96dd7e5410b5001e96dd7e424b85001e96dd6e4f10b5001ac5f93c3b0b45001e96dd3c2e0695001e95f93c3c0a35001e96dd7e4f0855001e96dd213c0b85001e96dd7e4f08c5001e96dd7e589065001d86dd7e3c0ae5001e96dd7e3c0935001e96dd7e3c0835001b75d13c3c0b85
  | 5, 0, 1 => 0x1e96dd7e575065001ac5e9383c0b85001e96dd7e5291c5001b75f93c3c07c5001b35cd353c0b85001e96dd02344975001e96dd1f3609f5001e95f9273c0b85001b75f93c2e06350017e4f0f02e01f5001e94f0f02e0335001dd6dd7e3c0905001e95ad3c3c0b85001e95f93c2e0665001b36993c3c0b85001e96dcf02e04b5
  | 5, 0, 2 => 0x1e96dd0d4088b5001e95f93c370b85001e96dd3c3c09b5001c86dd7e4c4f05001e95f8f02e0495001e96cd3c3c09f5001e96dd3c35c9e5001e96dd7e2e06b5001b75f93c3c0aa5001b74f0f02e0305001b75f93c394b85001e96dd7e589175001ad5f93c3c0b85001e96dd3c34cb85001e96dd7e334b857a5c55a93c3c0b86
  | 5, 0, 3 => 0x1b75f92d3c0b85001b75f8f02e0475001e96dd3c3c0815
  | 6, 0, 0 => 0x1e96dd7e4f0f027d8007a5b75f9403c0b867a5e06dd6a4f0f02e1c007a5b75f93c468786001e96dd3c43cf025d8007a5d16dd7e2e0436001e96dd7e4f1173818007f1d86dd7e3c0b86001f36dd7e4f0a81818007a59f4f0d12e01d6001e96dd7e4f0f02798007a5cc5f93c288606001e96dd8e4f0f025d8006dd3c3c0b80b80a6001e95f93c348b80758007a5b75f93c3c0ad6
  | 6, 0, 1 => 0x1e95f93c3c0b80758007a5b74f0e02e02e6001e9725b75f93c1818007a5b75f94b3c0b8600204785ac4f0f02e18007a5b75f93c3c0c16001e95f93c3c0b80718007a57e4f0e02e01d6001e96dd7e4f0c62e18007a5b75f93c3c0c06001e96dd7e4f1173c1800801b75cd3c3c0b86001e96dd7e490f02e18007a5b75f8f02d0436001e9779b75f8f02418007a5e15a93c3c0b86
  | 6, 0, 2 => 0x1e96dd3c3c0b80b98006dd944f0f025c0a6001e96dda947cf027d8007a5b75f90b408b86001e96dd7e3c0b80dd8007a5e36cd3c3c0b86001e96dd7e4b0f02b98007a5b75f93c1e0606001e96dd704f0f02e18007a5b76897e3c0b86001e978d3c3c0b80d18007a5b75f93c3c0526001e96dd7e4ccf02e18007a5b74f0f0308266001e95f9593c0900758007a5b75f93c44cf06
  | 6, 0, 3 => 0x1e96dd623c0b80b98007a5c65f93c3c0b8600204725ac5f93c3c18007a53c434f02e01d6001e96dd7a4f0b81818007a5b75ed3c3c0b86001e96dd854f0f02e18007a5bd5f8f02e03e6001e96cd7e3c0b810d8007a57e588f02e01d6001e96dd7e4f0f22e18007a5c15f93c3c07367a5b75f93c3c0b8095c007a5b7564f02402e6001e96dd7e4f1063458007a5b75f93c410f06
  | 6, 0, 4 => 0x1e97357e4f0f02e18007a5b75f93c2b8606001e16dd3c3c0b80298006dcf02e0430b80a6001e979db74f0f02e19e96dd7e4f0f027c2e7001e96dd7e4f0b11818007a5b762d3c3c09760017e3c0b810c1d0298007a5b75f8e92e0436001f06dd7e4f0f02a1800811ac5f93c3c0786001ee6dd7e4f0f01d18007a5b75f966408b86001e96dd7e4f0f02458007a5a947cf02e01d6
  | 6, 0, 5 => 0x1e96dd7e4f0dd1e1800801b75ccf02e0436001e96dd7e53cf02e18007a5b75f8f027c436001e96dd7e4e8f02e18007a5cb5f93c3c0a26001cc5f93c3c0a20299e96dd7e4f10b2e0787001e96dd3c3c0b80f58007a5b75f92a3c0b86001e96dd944f0f025d8007a5c35f93c3c0b86001e96dd7d4f0f02e18007a5da6dd7e3c0b86002046b17a4f0f02e18007a56e4f0f02e01d6
  | 6, 0, 6 => 0x1e96dd7e1e06010d800725b75f93c3c00a6001e96dd7e4f0f030d8007a5ca6dd7e4f0f067e1e96dd7e4f0f02d1c006dd7e504f02e0076001e96dd7e4e0ec2e18007a57e3c0b810c1d6001e96dd7e4f11b2e18007a5b75f93c31c546001e96cd734f0f02e18007a5b75f93c3c0756001e96dd7e4f0f01c98006dd7e4f0f02f4056001e96dd7e4f0f02cd8007a5b75f93c3c0bb6
  | 6, 0, 7 => 0x1e96dd7e4f11c2218007a5b76193c2e0596001b75f93c360b80298007cdb75f93c3c0a86001e96dd7e4e0f02d18007a5cc5f93c3c0a26002006dda64f0f02e18007a5b75f93c2e05c6001e9785b74f0f02e18007a5b74f0f02e02f6001b75f93c3c0780298007a5b75c93c3c0b86001e96dcf02e0430b98007a5b76a11f3c0b86001e978d6a4f0f01e18007a5b75f9363c0b86
  | 6, 0, 8 => 0x1e96dd453c0b80a58007a5dc6c57e3c0b86001b95f93c3c0b80258007a57e3c0b82481d6001e96dd7e4f1152e1800801b74f0f02e0316001e96dda84d4f02e18007a5bc6dd7e3c0b86001b75e93c3c0b80298007a5b74f0f02e0286001e94f0f01e02e0758007a5b75f93c2e0516001e96dd9f4f0d11e18007a5b75f93c2e0616001e96dd8a4f0f02e18007a5d9745b75f8b86
  | 6, 0, 9 => 0x1e974d3c36cb80b98007a5b75f93c450606001e96dd943c09710d8007a5b75f93c470866001e96dd7e4f0f52e18007a5b75f9573c0906001e96dd8d5f93c3c18007a5c96dd7e4f0f06001e96dd964f0d12e18007a5b75f93c3c0556001b75f93c3c0b10298007a5b75f93c380786001e96dd7e4f0ec2d18007e1b75f93c390b86001e96dd3c4510c3c18007a5dc5f95e3c0b86
  | 6, 0, 10 => 0x1e96dd7e588f01e18007a57e4f10b2e01d6001e96dd7e4d0f02e18007a5cc5b93c3c0a26001e96dd313c0b80b98006dd7e4f0e42e0036001e96dd7e4f0d82e18007a5b75f93c418606001e97497e4f0db2e1800811ac5f93c2e0606001ac5f93c3c0b80018007a57e4c4f02e01d6001e96dda84f0d72e18006dd7e4f0f02b80a6001e96dd7e4f0b80418007a5b75f93c3c0786
  | 6, 0, 11 => 0x1b75f8f01e0430298006dd7e4f11a2e00a6001e96dd7e4f0f02c58007a5b75f93c3c0806001e96dda947cf01e18007a57e4f0f62e0156001e96dd7e4fcf02e18007a5b74f10b2e02e6001e96dd7e3c0c310d8007a5b74f10d3c0786001e96dd7e4f0df2e18007a5b65f93c3c0b86001e96dd7e4f0c52e18007a5b75f93c440b86001e96dd7a4f0f02e18007a5ac5e93c3c0b86
  | 6, 0, 12 => 0x1e96dd7e4f0f02fd8007a5b75f93c2e0656001e96dd7e4f0f02c98007a5b759d3c3c0b86001e96dd7e4f0e82e18007f1b76a12c3c0b86001e96dd7e4f0f02b98007a5b75f8fb3c0b86001f36dd7e3c0a810d8007a5b75f93c22c4d6001e96dd7e4f8f02e18007a5cc5f8f0288436001e96dd7e4f0f12e18007a5b76a51f360b86001e96cd7e4d4f02e18007a5e16dcf02e0436
  | 6, 0, 13 => 0x1b75f93c4708b0298007e1b75f93c2e0646001e96dd7e4f10b25d8007a57e4f0db2e00f6001e95f9383c0b80758007a5e35a93c2e0606001e96dd7e4f1072e18007a57e598cb2e01d6001e96dd7e4f0f01598007a5b75f9483c0786001e95f9023c0b80758007a5b55f93c3c0b86001e96dd6e4f0f01e18007a5b76a13c3c09e6001e96dd7e4d4e92e18007e1e96dd7e4f1066
  | 6, 0, 14 => 0x1e96dd7e3c07810d800801b75cd353c0b86001e96dd6e4f0f02418007a5b75f93c468b86001e97657e3c0b80758007d5b75f93c3c0b86001e96dd794f0f02e18007a5c96dd7e3c0436001e96dd383c0b80b98007a5b7598cb2e02e6001f86dd7e390b810d8007a5b7408f02e02e6001b75f93c2e0600298007a5b05f93c3c0b86001f26dd7e4f0f02a18007a5b75f9463c0b86
  | 6, 0, 15 => 0x1e96dd7e3c0b80ed8007a5b75f9023c0976001e96dd3c3b0b80b98006dd7e4f1063c00a6001e96dd3c430f02e18007a5b75f9662e06c6001e95f9353c0b80758007a5b75f9563c0906001e97457e4f0b80758007a5b767d3c2e06a6001e96dd7e360b810d8007a5d96dcf02e02e6001e95f93c3b0b80758006dd7e4f1143c00a6001e96a13c3c0b80758007a53c2e0600b81d6
  | 6, 1, 0 => 0x1e9745b74f0b80b98007a5b75f93c3fcf06001e95f93c3c0b40758007cdb75f9313c0a86001e96dd7e3f4b80e98007a5b75f93c358b86001e97317e4f1123c18007a5d56dd7e4f0b86001e96dd7e4b8b81818007a5b75f9503c0906001fc6dd7e3c0b81218007a5b35f93c3a4b86001e96dd814f0f02e18007a5cc5f93c3c07f6001e96dd7a3c0b810d9e96dda65a93c3c0b87
  | 6, 1, 1 => 0x1e96dd7e4f0f92e18007a5b763d3c3c0b86001e96dd7e4f0a91819e9715b75f93c3c0b87001e96dd7e4f0ee2e18007a5b74f0f02d02e6001e97816a4f0f02e18007a5b75f8f02c4436001e96dd7e4f0b81798007a57e498f02e00d6001e96dd7e564901818007a5b750cf02e02e6001b75f93c3c0a80118007a5b75f93c2e0606001e96dd7e4f11c22d8007a5b74d4f02e02e6
  | 6, 1, 2 => 0x1e96dd874f0f01e18007a5b75f93c268606001e96dda947cb8181800811ac5f93c3c0b86001fa6dd7e4b0f02e18007a5b74f10d2e0606001e96dd3c4710d22d8007a5c06dd7e4f0f06001e96dd3c3c0b80b58007a5b75f93c450f06002006cd734f0f02e18007a5b75f9622e0606001e974d7e4f0db1e18007a5b75f8f02b8436001e96dd7e4dcf02e18007a5b75f93c3c0776
  | 6, 1, 3 => 0x1e96dd7c4f0f02e18007a5b75f93c42c786001e96dd7e480f02e18007a5b34f0f02e02e6001e95f93c3c0990758007a5b75f962450f06001e35a93c3c0b80298007a5dc498f02e02e6001b75f8b8180430298007a5b75f93c3c0a06001f3721b75f93c3c18007d9b75f93c390b86001e96dd7e4c4f01e1800801b75cd3c3a4b86001e96dd824f0f02e18007a5b75f93c418f06
  | 6, 1, 4 => 0x1e95f93c3c0a20458004f0f02e02e0740a6001e96dd3c3a4b80b98006dd734f0f02e0016001e96dd7e4f0dd2e18007a5b75f902344b86001b767d3c344b80298007f17e4b0f02e01d6001e9771b75f90b2e18007a5b75f93c3c0b06001b74f0f02e0980298007a5b75b93c2e0606001b75f92c3c0b80098007a5b45f93c3c0b86001e96dd7e468b810d8007a57e4f0e92e01d6
  | 6, 1, 5 => 0x1e96dd7e4f0f82e18007a5b75f9303c0b86001e9785d16dd3c2e18007a5b75f8b8180436001e95f93c3c0be04d8007a5b75f91c22c436002005cd3c3c0b80758007a5b74f0f02e0506001b75f93c380b80298007a5b74f111344b86001e96dd3c434f02a18007a57e4f0f027c1d6001e96dd7e4f0f42e18007a5d35f93c2e0676001fc6dd2c3c0b80b98007a5e1765b73c0b86
  | 6, 1, 6 => 0x1b75f9593c0900298007a5b75dd3c3c0b86001e96dd3c3c0c00b98007a5b75f9383c0786001e96dd7e418f02418006dd7e4f0f02e00a6001e96dd7e4f0b81bd8007a5b75f96632c786001e96dd7e404f02e18007b1b75f8f02e03f6001e96dd3c3c0b80c98007a5b75f9023c0786001e96dd3c3c09f0b98007a5b75f93c438f06001e96dd7e4f0f01ed8007a5e35a93c3c0b86
  | 6, 1, 7 => 0x1e96dd9f4f0d12e18007a5b75f9143c0436001e95f93c1e0600758007a5b75113c3c0b86001e96dd7e4f0f01d98007a5d9725b75f8f06001e96dd7e3c0b81098007a5b75f8cb2e0366001e96dd7e4f0d22e18007a5b74f0f02e0986001eb6dd3c3c0b80b18007a5b74f0f03042e6001e96dd7e5493c3c18007a5b75f95f4f0b867e1e96dd7a4f0f02e1c008117e4f0f02e0206
  | 6, 1, 8 => 0x1e96dd7e4f0ec1e18006dd3c434f02e00a6001e96dda84f0f01e18007a5b75f93c418db6001e96dd7e418f010d8007a5b75f92c42cb86001e96dd3c1e0600b98007a5d36bd7e4f0b86002046b17e3c0b810d8007a5b75e9383c0b86001e9765b75f8f01e18006dd7e588f02e00a6001e96dd954f0f02e18007a53c3c0b80b81d6001e96dd7e588cb2e18007a5b75f93c3c0ba6
  | 6, 1, 9 => 0x1e95f93c3c0b80798007a5b34f0f02e0976001e96dd843c0b80f18007a5e16cd3c3c0b86001e96dd7e564f02118007a5b74f0f02e01a6001e96dd7e4d4f01e18007a5b75f92e3c0b86001e9745b75f93c1e18007a57e4f0f02441d6001e96dd7e4bcf02e18007a5b75f93c3f0b86001e96dd7e4f0e02e18007a5b75f93c470ab6001b76a51f3c0b80298007a5d1725b75f93c6
  | 6, 1, 10 => 0x1e96dd3c3a4b825d8007a5e25a93c3c0b86001e96e17e4f0f02e18007a5b75f93c3c0a96001e96dd7e4c4b81818006dd6e4f0f02e00a6001f8741b75f93c2e18007a5b75f962380b86001e96dd944f0f02098007a5b75f93c350786001e96dd985f93c2e18007a5b75e93c3b0b86001e96dd7e564f02418007a5dc5f8f02e04a6001e96dda93c0b81318007a5b75f93c3c0b86
  | 6, 1, 11 => 0x1e971d6a4f0f02e18007a5b75f93c3c09a6001e96dda947cf02e18007a5e35a8f02e0436001e96dd7e4d4f02c58007a5b75f93c2e04e6001e96dd3c434f02e18007a5b75f93c3c0b56001e96fd7e4f0b816d8007a5b75e93c3c0b46001e96dd7e588f02e18007a5b75f93c420b86001e9731ae5f93c3c18007a5944f0f025c1d6001e974d7e4f11436d8007a5b75f8f02e00e6
  | 6, 1, 12 => 0x1e96dd7e4f1053c18007a5b75f9483c0b86001e96dd6e4f0f02e18007a4f02e0430b81d6001e96dd7e4f0f013d8007a5b767cd12e0436001e96dd7e380b82418007a5b75f93c3f8f06001e96cd7e4f0f01e18007a5b75f9393c0b86001e96dd7f4f0f02e18007a5b75f93c3c07a6001b75f8f02e0430298007a5b75f8f02e0536001e97717e498f01e18007a5b76693c3c0b86
  | 6, 1, 13 => 0x1e96dd3c344b808d8007cd7e4f0f02a01d6001fc6dd7e4b0f01e18007a5b75f93c3c0796001e96dd7e408b81818007a5b75f8f02e0446001f86dd7e4f1182e18007a5b75f91c4088b6001e96dd7e4c4f02a18007a5b76793c344b86001e97853c3c0b80758005f93c3c0780740a6001e96dd7e4f0e91e18007a5b25f93c3c0b86001e96dd7e584f02e18007a5b76a5353c0b86
  | 6, 1, 14 => 0x2006dd734f0f01e18007a5d96dd7e2e0606001d35f93c36cb80298007a5b75f93c3acb86001e96dd7e3c0b810d8007a5b75f9664f1066001e96dd7e4f0e12e18007a5b35f93c3c0b16001f36dd3c3c0a80b98007a5b75f93c42ca86001e97313c3c0a20b98007a5b76213c3c0716001e96dd7e3f0b810d8007a5b75f8e02e0436001b74f0f01e02e0298007a5b75f9382e0606
  | 6, 1, 15 => 0x2007a5b74f0f027d8006dd7e4c4f02e00a6001e66dd7e4f0f02e18007e1b74f0e42e02e6001e95f93c3d4b80758007a5b75f966418cb6001ff6b17e4f0f02e1800811ac5f9383c0b86001e96dd7e419023c18007a5c95f93c3c01d6001e976d7e498f02e18007a5b76a13c2e0606001e96dd7e4f0e92c58007a97e4f0f02e01b6001e96dd7e4f0d827d8007e17e4f0e42e01d6
  | 6, 2, 0 => 0x1e96dd7e408f02a18007a57e4f0d82e01d6001e96dd7e3c0b81018007f1b75f92c3c0ae6001e96dd0d3c0b810d8007a5b75f93c2e0166001e96cda94f0f02e18006dd7e4f0f02f00a6001f87a5b75f9022e18007a5c96dd3c3c02e6001e96dd7e5653c42d8007a5ba6dd3c3c0b86001e96dd7e4d4b81818007a5b75f93c3c09d6001e95f93c3c0780758007a5b75f8f02e0456
  | 6, 2, 1 => 0x1e96dd6c4f0f02e18007a5b75f93c2e06e6001e9731b74f10d3c18006dd804f0f02e0086002046b17e4f0ec2e18007a5b74f0d82e02e6001e95e93c3c0b80758007a5b75f8f02e0926002006dd734f0f02c58007a5b74f0f02e02b6001e96dd6e4f11c3c18007a5b75f93c3c0a76001b75f93c42cb80298007a5b75f93c2d0606001e96dd3c3c0780b9800811d96b17e3c0b86
  | 6, 2, 2 => 0x1e95f93c3c0ae0758007a5b74f0f02c42e6001e974d7e588db2e18007a5dc5f9262e0606001e96dd7e4c4f02e18007a5b75f93c3c0ac6001e96dd7e4f0f00518007a5b761d3c3c0b86002046b17e4f0f02d18007a5b75f959408f06001e96dd7e4f0f02dd8007a5b747cf02e0216001e96dd6e3c0b810d8007a57e4f0f02c41d600204745ac5f93c2e18007a5d35f93c36cb86
  | 6, 2, 3 => 0x1e96dd7e3c0b81058007a5b75f95942c906001e95f9423c0b805d8007a5b75f93c42cb86001e96dd3c3c0ae0b98007a5b75f93c2e05a6001b75f9383c0b80298007a5b35f93c2e0606001b75f96632cb80298007a5b75f93c428b86001e96dd7e528f02e18007a5b74f0fa2e0276001b75f9023c0b80298007a5b75f93c470946001e96dd7e4f0f02f18007a5b75f93c3c0b66
  | 6, 2, 4 => 0x1e95f8f01e0430758006dd7e4f0ec2e00a6001e96dd7e4ecf02e18007a57e4f11a2e01d6001e96dd7e4f0f02bd8006dda84f0f02e00a600200781b74f0f02e18006dd3c2e0600b80a6001e96dd3c3c0970918007a5b75f95c3c0b86001fc6dd7e4b0b8181800765b75f8f02e00a6001e96dd7e42ccb2e18005f93c2e0600740a67a5c86dd7e4f0f0289c007a5b75f8f0310396
  | 6, 2, 5 => 0x1e96dd7e4e0f02e18007a5e16dd3c3c0786001e96dd7e598cb2e1800801b75cd3c2e0606001e96dd7e408f02e18007a5834f0f02e0196001e96dcf01e0430b98007a5b75f9493c0706001b75f9353c0b8029800745b75f93c2e00a6001f76dd7e4f0e42e18007a5b74f11a2e02e6001e96dd7e4f09f1818007a5e1725b74f0f06001e96dd7e550f02e18007a5b75f93c3b4b86
  | 6, 2, 6 => 0x1e96dd7e4f11c3398007a5b74f11c22c2e6001e96dd0d408f02e18007a5b75f93c2e05f6001e9765b75f8f02e18007a5b75f9472e0576001e95f93c2e0600758007a57e4f11c22c1d6001e96dd7e4f0b81a18007a5d35f8db2e0436001e96dd6c3c0b810d8007edb75f92c3c0b86001b75f93c330b80298007a5ce5f93c36cb86001e96dd7e4f0f72e18006dd7e4f0f02d00a6
  | 6, 2, 7 => 0x1e96dd7e560f02418006dd7e4f0f32e0066001ff6dd734f0f02e18007717e498f02e00a67a5b75f93c3c0b80d5c007a57e4f1143c01d6001e96dd7e598e02e18007a5b75b53c3c0b86001e96dd7e4f11b2b98007a5b75f93c3b0b86001f86dd7e4f0e41e18007a5b75f93c468976001e96dda84f0f02e18007a5b75f8f0240386001e96dd6a4f0f027d8007a5b74f0b81802e6
  | 6, 2, 8 => 0x1e96dd7e4f0f02d18007a5b75f93c470de67a5c86dd7e4f0f025dc007a5824f0f02e01d6001e95f93c418f00758007a5b75f93c3a8b86001e96dd3c450f00b98007a5cc6dd7e4c4f06001b35f93c3c0b80298007a5b75f9433c0b86001e96dd7e42cb810d8007a5b75f9353c0b86001e9745b75f93c2e18007a5b75f93c3c0126001e96dd3c3e4b80b98007a5b74f11c344976
  | 6, 2, 9 => 0x1e96dd7e4f1001b58007a5b75f93c2e0626001e96dd7e4f1033c18007a5b75e93c3c0786001e95f9203c0b80758007cdb75f93c3c07d6001e9731b75f93c42d8006dd7e4f0e92e00a6001f16dd7e4f0f02a18007a5b74f1063c02e6001e96dd7e4f0d81e1800775b75f93c3c0b86001e96dd934f0f025d800811ac4f0f02e02e6001e96dd7e4f0cc2e18007a5b75f93c350b86
  | 6, 2, 10 => 0x1d46dd7e4f0f02e18007a5b74f0f02e0226001e96f9b75f93c2e18007cdb75f93c468a86001e96dd7e4f4f02e18007a5b75f8f02e0186001b75f93c3c09f0298007a5dc5f9263c0b86001b75f9403c0b80298007a5b75f90236cb86001e96ed3c3c0b80a98007a5b75f93c38cb86001e96dda44f0f02e18007a5b76513c25c606001e97717e498e02e18007a5b75f93c35cb86
  | 6, 2, 11 => 0x1e96dcb8180430b98007a5b75f8f02e0466001e96dd7e4f0ef2e18005f93c3c0b80740a6001e96dd7e4f0e92e18007a5b75f93c364b86001e95a93c3c0b802d8007a5b75f93c3c0996001e9771b75f8f02b98007a5b75f962470b86001e96dd7e4f0f02e58007a5cc6dd7e408f06001e95f8b8180430758007b5b75f93c2e05d6001f06dd7e4b0f02e18007a5b35f93c3c0b86
  | 6, 2, 12 => 0x1e96dd7e3b0b810d8007a5b74f0f02e00c6001e96dd7e574cb2e18007a5b75f8f02e0586001e9785b74f0b81818007f1b75f92c3c0b86001b75f93c1e0600298007a5b75f94c4f11c6001e96dda83c0b810d8007a5b74f0f82e02e6
  | 7, 0, 0 => 0x1e96dd7e5993c2e0607001e96dd7e4f0f01e0747001e96dda75f93c3c0b87001e97717e4f0f02e01d7001e95f93c3c0b80740a7001ee7a5b75f93c3c0b87001e96ddac5f93c2e0607001e96dd7e498f02e04377a5b76a57e4f0f02e02e8001e96dd7e4f0f02e0487001e96dd945f93c2e0607000006dd3c3c0b80b80a6001e96dd7e4f1223c0b87001e96dd7e4f0e4344b87001b75f93c3c0db2e00a7001f37a5b75f93c3c0787
  | 7, 0, 1 => 0x7a5b75f96a4f0f02e0348001e96dd3c3c0b80b8267001e96dda95f8f02e0437001e96dd7e5a93c3c0b87001e96b17e5a93c3c0b87001e9771b74f0f02e02e7001e96dd3c3c0b80b80a7001e96dd7e4f0f02e03f7001e96dd7e5cd3c3c078700000801b75cd3c3c0b86001e96dd7e4f1003c0787001fc7a5b75f92c3c0b87001e96dd7e4f0f02e0547001e96dd7e3c0b81e0437000007a5b75f93c3c09f67e1e96dd7e4f0f02e0608
  | 7, 0, 2 => 0x7a5b75f93c1e0606001e96dd7e4f11c2e08b7001e96dd7e3c0b8240437001b75f93c3c0b8028077002007a5b75cd3c3c0b87001e95f93c3c0d12e01d7001e96dd7e4f1293c0b87000007a57e4f0f02e01d6002046ddac5f93c3c0b87001e96fdb75f93c2e0607001e96dd7e4f0f02e03e7001f67a5b75f93c3c0b87001e9731b75f93c3c0787001e96dd7e3c0c42e0437001e96dd7e4f1193c0b87001e96dd7e4f0f0390787
  | 7, 0, 3 => 0x1e96dd7e4f0f02f8b87001e96dd7e4f0f02e08d7001e974db75f93c2e0607001e96dd7e4f0f02e0217001e96dd7e4f0f02e0947001e96dd3c3c0d12e02e7001f17a5b75f93c3c0b87001e9709b75f93c3c0b87001e96dd8e5f93c3c0b87001b75f93c3c0b82a00a7001e95f93c3c0b8074157001b76017e4f0f02e00a7000007a5b74f0f02e02e6001e96dd7e5bd3c3c0b87001e96dd7e4f1313c0b87001e96dd7e4f0f036cb87
  | 7, 0, 4 => 0x1e96dd7e4f0f02e0a67001b75f9594f0f02e00a7001e96dd7e4f1063c0b87001e96dd7e5a53c3c0b87001e978d7e5a93c3c0b87001b75f93c47cf02e00a7001e95f93c4b0f02e01d7001e96dd7e588f036cb87001e96dd7e4f1143c0b87001e96dd7e4f0f0368b87001fc7a5b75f93c2e0607001e96ddae5f93c3c0b87001e9731b75f93c3c0907001e978db75f93c2e0607001e96dd7e3c0b810c3a7001e96dd7e4f10f3c0b87
  | 7, 0, 5 => 0x1fb7a5b75f93c3c0b87001e96dd9f5f93c344b87001e96dd7e4f0f02e0a87001e96dd805f93c3c0b87001e974d7e4f0f036cb87001e96dd7e4f0f02e0967001b76517e4f0f02e00a7002047a5b75f93c3c0787000007a5b76513c3c0976001e978db75a93c3c0b87002057a5b75f93c3c0b87001e96dd7e4f0f02e0737001e96dd7e4f0f02e0077001e96dd7e4f0f02e04c7001e96dd7e5253c3c0b87001e96dd3c4b0f02e02e7
  | 7, 0, 6 => 0x2047a5b75e93c3c0b87001f37a5b75f93c2e0607001e96dd7e4f11c2e0607001e96dd7e5a8f02e0437001e95f93c3c0b82881d7001e96dd835f93c3c0b87001e96dd7e4f1383c0b87001e96dd7e3c0b810c3f7001e96dda35f93c3c0b87001e96dd905f93c3c0b87001b75f9664f0f02e00a7001e96dd7e5993c32cb87001e96dd7e4f1023c0b87001e95f93c3c0b80b81d7001b76b17e4f0f02e00a7001f87a5d36dd7e4f0b87
  | 7, 0, 7 => 0x1e96dd865f93c3c0b87001e9765b75f93c3c0b87001e96dd7e51d3c3c0b87001e96dd7e4f10b2e0907001e96dd8b5f93c3c0b87001ea7a5b75f93c3c0b87000007a57e3c0b810c1d6001e96dd7e5793c3c0b87001e96dd3c3c0b82882e7001e96dd7e4f11f3c0b87001e96dd7e3c0b810c3e7001e96ddb15f93c3c0b87001e9781b75f93c3c0b87001e96dd3c3c0b80b81d7001e97a1b75f93c3c0b87001e95f93c3c0b822c1d7
  | 7, 0, 8 => 0x1e96dd7e4f0f0354b87001e96dd945f93c3c0b87001e96dd3c3c0d12e0977001e96dd7e5913c3c0b87000007a5e16dd3c3c0b86000006dd7e4f0f01e00a6001e96dd7e5cd3c2e0607000007a5b73c0b810c2e6001e96dd7e3c0db2e0437001e96dd7e5a13c3c0b87001e96dd7e4f10b3c0b87001e96dd7e4f0f02e0897001e96dd7e5653c3c0b87001e96dd9f5f93c3c0787001e96dd7e4f0f0338b87001e96dd3c3c0b822c2e7
  | 7, 0, 9 => 0x1e96dd7e4f10d3c0b87001f87a5b75f93c470b87001e96dd7e5993c3c0b87001e36dd7e4f0f02e00a7001e96dd7e4f0f0378b87001e96dd845f93c3c0b87001e96dd965f93c3c0b87001e96dd7e4f0f02e06d7001e9731b75f93c2e0607001d36dd7e4f0f02e00a7001e96ddac5f93c3c0b87001e96dd7e4f1353c0b87002007a5b75f9353c0b87000007cdb75f93c3c0a86001e96dd7e4f0e42e0607000007a5cc5f93c3c0a26
  | 7, 0, 10 => 0x2077a5b75f93c3c0b87001e96fdb75f93c3c0b87001e95f93c3c0b80741b7000007a5c96dd7e4f0f06001e96dd7e4f0f0340b87001e96dd735a93c3c0b87001e96dd7e598f032cb87000007e1b75f93c390b86001e96dd9c5f93c3c0b87001f37a5b75f93c3c0a87001e96dd7e4f11c3c0a87001e96dd7e5953c3c0b87001e96dda95f91f3c0b87001e9771b75f93c3c0787001fc6dd7e4f0f02e00a7001e96dd7e4f0f01e00a7
  | 7, 0, 11 => 0x1e95f93c3c0b825c1d7001f87a5b75f93c390b87001e97717e4f1263c0b87001e96dd7e4f0f0344787001e96dd7e564f02e0907001e96dd7e5b93c3c0b87001e96dd7e4f0f02e04d7001ed7a5b75f93c2e0607000007a5b75f93c3c0786001f07a5b75f93c3c0b87001e95f93c3c0b81801d7001e96dd3c3c0b80b8297001e96dd7e3c0b82a04377a5b76b17e4f12c3c0b88001e96dd7e4f0f02e0827001e96dd7e4f0f039cb87
  | 7, 0, 12 => 0x1fc7a5b75f93c3c0b87001e96dd7e47cf02e0437001b75f93c470f02e00a7000007a5b75e93c3c0b86001e96dd3c3c0b825c2e7001e96dd7e5c53c3c0b87001e96dd7e4f0f03b0b87001e978db75f93c3c0b87001e96dd7e4f0f63c0b87001e96dd7e4f0f02e0707002007a5b35f93c3c0b87001e96dd3c3c0b81802e7001e96dd7e5653c470f07001e974db75f93c3c0b87000007a5b75f93c360b86001f47a5b75f93c3c0b87
  | 7, 0, 13 => 0x1e96dd915f93c3c0b87001e96dd7e5313c3c0b87001e96dda05f93c3c0b877e1e96dd7e5a93c3c0b887a5b76b17e4f0f02e01d8001e96dd7e54d3c3c0b87001e96dd7e4f0f02e02c7001e96dd7e4f0f02e0207001e96dd7e564f02e04377a5b75f93c3c0b8240788002017a5b75f93c3c0b87002007a5b75f93c3a4b87001e9745b75f93c3c0b87002047a5b75f93c2e0607001e96dd7e4f0f02e0007001f36dd7e4f0f02e00a7
  | 7, 0, 14 => 0x1e96dd9d5f93c3c0b87001e96dd845f8f02e0437001b75f93c3c0e42e00a7001e96ddac5f8f02e0437000007a5b75f93c3c0ae6001f87a57e4f0f02e01d7001b75f9734f0f02e00a7001e96dd945f8f02e0437001e96dd995f93c3c0b87001fe7a5b75f93c3c0b87001e96dd7e4f0f02e0877001e96dd7e4f0f02e0137001fc6dd7e4f12c3c0b87001e96dd7e4f12c3c0787000007a5b75f93c3c0b16001e976db75f93c3c0b87
  | 7, 0, 15 => 0x1e96dd3c3c0b80b82a7001f37a5b75f93c3c0b87001e96dd7e4f0f01e01d7001e96dd7e4f11c3c0b87000006dd7e4f0b81800a6001e96dd7e4f0f02e08f7001e96dd7e4f0f01e02e7001b75f93c3c0b8028067001e972db75f93c3c0b87001e96dd9f5f93c2e0607001cc6dd7e4f0f02e00a7001f87a5b74f0f02e02e7001e96dd925f93c3c0b87001e96dd7e4f1283c0b87001e96dd7e4f0f02e0017001e96dd7e598f02e0437
  | 7, 1, 0 => 0x1e96dd7e4f1003c0b87001e9739b75f93c3c0b87001e96dd7e4f0b81800a7001e96dd7e5753c3c0b87002007a5b74f0f02e02e7000007a5b75f8f01e0436001e96dd7e4f0f02e0747000007a5b75f93c468b86001e9789b75f93c3c0b87001e96dd7e4f0f0308b87001e96dd7e4f0f022c787001e96dd7e4f0b81805d7002007a57e4f0f02e01d7001e96dd7e4f0f0388b87001e96dd7e4f0f02e0177001e96dd7e4f0f0288787
  | 7, 1, 1 => 0x1ec7a5b75f93c3c0b87001e971db75f93c3c0b87001e96dd3c3c0cb2e02e7001e978db75f8f02e0437001e96dd7e4f0f0390b87001e95f93c498f02e01d7001e96dd7e4f0f02e0277001e96dda95f93c3c09f7001e974db75f93c36cb87001e96dd3c4710d3c0b87001e974db75f8f02e0437001e96dd7e4f0f03a4b87002087a5b75f93c3c0b87001e96dd7e5cd3c3c0b87001e9771b75f93c2e0607001e95f93c3c0cb2e01d7
  | 7, 1, 2 => 0x1e96dd7e4f0d12e0607001e96a57e4f0f02e01d7001e9791b75f93c3c0b87001e96dd7e4f0b8180597000007a5b75f93c2e0606001e96dd7e4f1233c0b87000007a5b75f93c4708b6001e96dd885f93c3c0787001e96edb74f0f02e02e7001e96dd3c498f02e02e7001e95f93c3c0b81e01d7001fc7a5b75f8f02e0437001e96dd7e4f0f02e0067001e96dd7e5453c3c0b87001e9731b75f93c3c0b87001e9721b75f93c3c0b87
  | 7, 1, 3 => 0x1e96dd3c3c0b82402e7001b75f93c3ccf02e00a700000811ac5f93c3c0b86001ed7a5b75f93c3c0b87000007a5b75f93c450f06001e96dd7e4f0f02e06a7001e96dd454f0f02e02e7001e95f93c3c0b82401d7001e96dd7e4f0f02e06c7001e95f9424f0f02e01d7001e96dda94f0f02e02e7001e9759b75f93c3c0b87001e96dd7e4f0f02e0397001e9711b75f93c3c0b87001e96dd3c3c0b81e02e7002046dd7e4f0f02e00a7
  | 7, 1, 4 => 0x1e96dd7e4f0f01e0717001e9731b75b93c3c0b87001e95f93c3c0b810c1d7001e96dd3c3e8f02e02e77a5b75f9734f0f02e02e8001f37a5b75f8f02e0437001f77a5b75f93c3c0b87001eb7a5b75f93c3c0b87001e96dd7e4f0f025c787001e96dd7e4f11c36cb87001e96dd7e470f02e0437001e96dd7e4f0f02e08a7001b767d7e4f0f02e00a7001e96dd7e4f12c2e0607000007a5b75f93c418f06001e96dd7e4f0f01e0607
  | 7, 1, 5 => 0x1e96dd7e56d3c3c0b87001e9705b75f93c3c0787001f27a5b75f93c3c0b87001e96dd7e5ccf02e0437001e96dd7e4f0f02e0387001f97a5b75f93c3c0b87002007a5b74f0f02e0977001f37a5cc6dd7e4f0f07001e96dd7e4f0f033cb87001e96dd3c3c0b810c2e7001e9731b75f93c470f07001e96dd7e4f1113c0b87001e96dd7e4f0f0320b877a5b75f93c3c0b82a0788002047a5b75f93c3c0b87002047a5ac5f93c3c0b87
  | 7, 1, 6 => 0x1e9731b75f8f02e0437001e96dd7e4f0f02e0197001ec7a5b75f8f02e0437001e96dd7e4f0b8288607001e96dd7e5613c3c0b87001e96dd7e4f0f02e0887001e96dd7e4f0e436cb87001e96dd7e3c0e42e0437001e96dd7e4f0f02e0a17001e96dd7e4f0b81801d7001dc6dd7e4f0f02e00a7001e96dd7e4f0f02e0647001e96dd7e4f0f02e09c7001e96dd7e4f0f025c907001e96dda85f93c3c0b87001e96dd7e4f0b81802e7
  | 7, 1, 7 => 0x1e96dda65f93c3c0b87001e9745b76b17e4f0b87001e96dd7e4f0d132cb87000006dd7e4f0f02e00a6001e96dd7e3c0b810c3977a5b75f9664f0f02e0368001e96dd7e4f1163c0b87000007a5e35a93c3c0b86001e95f96a4f0f02e01d7000007a5b75f8b8180436001e96dd9f5f93c3c0b87001e96dd7e4f0f02e08e7001e96dd7e4f0f33c0b87001e96dd7e4f0b822c607001f87a5b75f93c3c0787001e9765b76b17e3c0b87
  | 7, 1, 8 => 0x1e96dd7e4f0f02e0047001e95f93c3c0db2e01d7001e96dd9b5f93c3c0b87000007a5b767d3c344b86002007a5b75f93c3c0787001f37a5b75f9313c0b87001e9771b75f93c380b87001b75f93c3c0b8028057001e96dd7e4f0f02e05d7001e96dd7e4f0f02e0867001e96dd6a4f0f02e02e7001b96dd7e4f0f02e00a7001e977db75f93c3c0b87001e96dd7e4f0f02e04a7001b75f93c3c0d12e00a7001e96f5b75f93c3c0b87
  | 7, 1, 9 => 0x2047a5b75f8f02e0437001e96dd7e4f0c72e0607001e96dd7e4f1263c0787001e96dd7e4f1253c0b87001b75f93c4b0f02e00a7000007a5b75f93c380b86001e96dd7e4f0f02a0a27001e96dd7e4f0f032c787001e96dd3c3c0db2e02e7001e95f93c3c0be2e01d7001e96dd7e4f11e3c0b87001e96dd7e4f0f02e0267001e9771b75f93c3c0b87001e96dd7e4f0f02e0317001e96dd7e4f0f02e00a7000007a53c3c0b80b81d6
  | 7, 1, 10 => 0x1e96dd7e4f0f02e0157001e96dda95f93c3c0787001e96dd7e4f0f02e0057001e96ddab5f93c3c0b87001e96ddb35f93c3c0b87001e96e5b75f93c3c0b87001e96dd7e4f0f02e0b47001e96dd7e4f0f02e0347001e96dd7e5993c470b87001e973db75f93c3c0b87001e96dd7e4f0f0344b87000007a5b75f9593c0906002007a5b75f93c3c0b17001e96dd7e4f0f02e0597000007a5b75f93c3c0b86001e9771b75f9263c0b87
  | 7, 1, 11 => 0x1e9779b75f93c3c0b87001e96dd7e4f0f0240787000007a5b74f10d3c0b86001b75f93c3c0b82880a7001b75f93c3c0b80740a7001e96dd7e5e13c3c0b87001e96dda95f93c360b87001e95f93c3c0b82a01d7000007a5b75f9623c0b86001e96dd7e5d93c3c0b87001b75f93c3c0b80b80a7001e96dd7e471023c0b87001e96dda55f93c3c0b87001e96dd7e4f0f0328b87001f86dd7e4f0f0390b87001e96dd7e4f0b825c607
  | 7, 1, 12 => 0x1e96dd975f93c3c0b87001e95f93c47cf02e01d7001e96dd7e4f0f0360b87001e96f5b75f8f02e0437000006dd7e3c0b810c0a6002006dd7e5cd3c3c0b87001e9771b75f8f02e0907001e96dd9e5f93c3c0b87001e96dd7e4f12c3c0b87000007a5b76a51f3c0b86002007a5b76a53c3c0b87001e960d7e4f0f02e01d7001b75f93c3c0b822c0a7001e9795b75f93c3c0b87001e96dd3c3c0b82a02e7001e96dd9f5f8f02e0437
  | 7, 1, 13 => 0x1e96dd594f0f02e02e7001e9771b75f8f02e0437001e96dd7e3c0b810c0a7001e96dd7e4b1263c0b87000007a5b75b93c3c0b86001e96dd3c47cf02e02e7001e96dd7e4f0f0398b87001e96dd7e4f0f01e0437001f87a5b75f93c2e0607001e96dd7e5393c3c0b87001e95f9594f0f02e01d7001e96dd6a4f0f02e0977001e96dd7e5693c3c0b87001ea7a57e4f0f02e01d7001e96dd7e4f0f02e0237001e9761b75f93c3c0b87
  | 7, 1, 14 => 0x1e96dd8c5f93c3c0b87002007a5b75f93c2e0607001ee7a5b75f93c3c0787001e96ddac4f0f02e02e7001e96dd7e4f0f02e08b7001e96dd944f0f02e02e7001e95f9664f0f02e01d7001e96dd7e4f0f02e0a27001e96ddaa5f93c3c0b87001e96dd7e4f0f02e0117001e96dd7e4f0f02e01d7001e96b17e4f0f02e01d7001e96dd7e4f0f02a0977001e96dd7e4f0fd3c0b87001e96dd7e4f0f02e02e7001e96517e4f0f02e01d7
  | 7, 1, 15 => 0x1e96dd945f93c3c0977001e96dd7e4f11d3c0b87001b75f93c3c0b825c0a7001e96dd7e5553c3c0b87000007a57e4f0f01e01d6001e96dd7e4f1262e0607811f87a5b75f93c3c0b88001b75f93c3c0b81800a7001e96dd7e4f0cb2e0607001fa7a5b75f93c3c0b87001e96dd7e4b0f02e0907001e96dd7e5a93c3c0787001e96dd7e3c0d12e0437001e96dd664f0f02e02e7001e96dd7e4f0f02e09f7000007a5b75f8f02e0436
  | 7, 2, 0 => 0x1e96dda95f93c2e0607001e96dd7e4f0f02e0027001e96dd7e4f0f02e0a47001e978d7e4f0f02e01d7001e95f93c3d8f02e01d7001e96dd7e4f0f02e0957001ff7a5b75f93c3c0b87002047a5b75f9383c0b87001e96dd7e4b0f02e0437001e96dd7e5813c3c0b87000007a5b74f0f01e02e6001e96dd7e4f0f036c787001e974d7e4f0f02e01d7001e96dd7e4f0b81e0607001e96dd7e4f11a3c0b87001e96dd885f93c3c0b87
  | 7, 2, 1 => 0x1e96dd7e4f0b8240607001e95f93c3c0b8074137001fc7a5b74f0f02e02e7001e9749b75f93c3c0b87001e96dd7e4f0f02e01b7001b75f93c3c0b8028087001e96dd7e4f0f031cb87001e96dd7e4f0f02e0297001e978db74f0f02e02e7000007a5d35f93c36cb86001e96dd7e4f1063c0cb77a5b76b17e4f0f02e0a88001fc7a57e4f0f02e01d7001e974db74f0f02e02e7001e9741b75f93c3c0b87001e96dd7e4f0f02e00b7
  | 7, 2, 2 => 0x1e96dd7e3c0b810c1d7001e96dd7e4f0f02e0977001e9785b75f93c3c0b87000007a5b75f9313c0b86001e96dd7e3f4f02e0437001e96dd7e3c0b810c2e7002047a5b75f93c3b0b87001e96dd3c3c0b80b82c7001b75f93c3c0bd2e00a7002027a5b75f93c3c0b87001e96dd7e4f0f02e0607001e96dd7e4f11c3c08b7001f86dd7e4f0f02e00a7001e96dd7e4f0b8180577001e96dd7e4f0b81805b7001f87a5b75f93c32cb87
  | 7, 2, 3 => 0x1e9785b76b13c3c0b87002047a5b75f93c3c0b47001e96dd7e4f0b8180437001e96dd7e4f0f02a0787000007a5b75f93c42cb86001b75f93c3c0b8028097001e96dd944f0f02e0977001e96dd7e4f0f02e0717001e96dd7e3c0b822c437001e96dd7e4f0f01e0737001e96dd7e5353c3c0b87001e96dd7e5d53c3c0b87001e96dda95a93c3c0b87001e96dd7e3c0b8288437001e96dd7e5253c3c0787001ef7a5b75f93c3c0b87
  | 7, 2, 4 => 0x1e96dd7e4f0f02a0907001f87a5b75f93c3c0b87001b75f93c3c0cb2e00a7001e96dd7e4f11f3c0787001f37a5b74f0f02e02e7001e96dd7e55d3c3c0b87001e96dd3c470f02e02e7001e96dd7e4f0f02e0087001e95f93c3c0b8074177001e96dd7e4f1183c0b87001e9705b75f93c3c0b87001f37a57e4f0f02e01d7001e9731b75f93c3c0a27001e95f93c470f02e01d7002006dd7e4f0f02e00a7001e96dd7e4f0f02e0677
  | 7, 2, 5 => 0x1e96dd7e4f0f02e02a7001e9725b76b17e4f0f07001e95f93c3c0e42e01d7001e96dd7e4f0f02e0ab7000007a5b75f96632cb86000007a5b75f9023c0b86001e96dd7e4f0b8180547001e96dd7e4f0f02e03c7001b75f93c498f02e00a7001e9771b75f91f3c0b87001e96dd3c3c0c22e02e7001e95f9734f0f02e01d7001e96dd7e5653c3c0787001e96dd7e4f0f02e00f7001e96dd7e4f0f02f4b87001fd7a5b75f93c3c0b87
  | 7, 2, 6 => 0x1e96dd3c3c0e42e02e7001e96dd7e4f0f02e07f7001e96dd7e4f0f02e0037001e96ddaf5f93c3c0b87001e96ddac5f93c3c0787001f36dd7e4f0f02e0a87001e96dd3c3c0b80b8277001e97317e4f0f02e0a27001e96dd7e4f0f02e0097001e96dd945f93c3c07877a5b75f93c3c0b81802e8001e97317e4f0f02e01d7000007a5b75f9383c0b86001e96dd7e5a93c2e0607001e96dd734f0f02e02e7001b75f93c3c0b81e00a7
  | 7, 2, 7 => 0x1e96dd7e3c0b8180437001b75f9414f0f02e00a7001e9771b75f9663c0b87001e96dd7e4f0f02e0247000007a5d96dd7e3c0b86001e96dd7e5653c3c0907001e96dd7e5993c3c0787001e96dd7e4f0f02e07d7001e9731b74f0f02e02e7001e96dd7e4f1123c0b87002007a5b75f93c3c0b87000007a57e4f0b81801d6001e96dd7e4f11c3c0977001e96dd7e5e93c3c0b87001b76a57e4f0f02e00a7001e96dd7e4f0f01e06d7
  | 7, 2, 8 => 0x7a5d16dd7e4f0b86001e96dd7e58d3c3c0b87001e96edb75f93c3c0b87001e9725b75f93c3c0b87001e96dd7e4f1263c0b87001e96dd7e4f12b3c0b87001e96dd7e5893c3c0b87001e96dd7e3c0b825c437000007a5b75f93c3b0b86001e96dd7e4f0f032cb87001e96dd7e4f0f02e0367001e974db75f93c344b87001b75f93c3c0b82400a7000007a5b76a13c3c0b86000007a5b74f0b81802e6001e96dd7e4f0db2e0607
  | 7, 2, 9 => 0x1e975db75f93c3c0b87001e96dd7e4f0f01e0707001e96dda95f93c3c0b87001e974db75f93c3c0787001b75f93c3c0b810c0a7001e96dd7e4f1323c0b87000007a5b75f93c3c0b46001e96dd7e4b11f3c0b87001e9731b75f93c3c0977001e96dda94f11f3c0b87001e96dd7e4f0f02e0787001e96dd9f4f0f0344b87001e96dd7e4f1143c0db7001e96dd7e4f0f0324b87001e96dd7e4f11a2e0a87000007a5b75f9353c0b86
  | 7, 2, 10 => 0x1e96dd7e4f0f02e0907002037a5b75f93c3c0b87001e96dd7e4f0b82a0607001e96dd7e5053c3c0b87001e96dd7e5093c3c0b87001e96dd7e4f0f02e0a57001f87a5b75f8f02e0437001e96dd7e4f0f02e0847001fc7a5b75f93c3c0787001e96dd7e4f0f0380b87001eb7a5b74f0f02e02e7002047a57e4f0f02e01d7001e96dd7e5153c3c0b87001e96dd7e4f0f0310b87001e978db75f93c3c0787001e96dda84f12c3c0b87
  | 7, 2, 11 => 0x1e96dd895f93c3c0b87001e96dd7e3c0cb2e0907001e96dd7e5593c3c0b87001e95f93c3c0b8074197001e96dd7e4f0fa3c0b87001e96dd7e4f11c344b87002007a5e36dd3c3c0b87000007a5dc5f9263c0b86001e96dd7e5992c3c0b87001e96dd7e4f0f02e0b17801e96dd7e4f0f02e02e8001e96dd7e4f0f02e0577001e96dd7e4f0f02e05b7001e96dd7e3c0b810c3c7002047a5b74f0f02e02e7001fc7a5dc6dd7e3c0b87
  | 7, 2, 12 => 0x1e96dd7e4f0f02e00d7001e96dd865f93c2e0607001e96dd7e51d3c2e0607001e96dd935f93c3c0b87001e96dd7e4f0f02e04377a5b76b17e5cd3c3c0b88002007a5b75f8f02e0437001e96dda15f93c3c0b87001e96dd7e4f11f2e0607001e967d7e4f0f02e01d7001e96dd7e5413c3c0b87001b75f96a4f0f02e00a7001e96dd7e4f0f02e0ae7000007a5b35f93c3c0b86001e96dd7e4f0f02e03a7002067a5b75f93c3c0b87
  | 7, 2, 13 => 0x1e96dd7e4f0db32cb87001fc7a5b75f93c3c0ae7001e96dd7e3c0cb2e0437001e96dd7e4f11c3c0787000007f1b75f92c3c0b86001e96dd9f4f0f02e02e7000005f93c3c0b80740a6000007a5b75f93c3a4b86001e96dd7e5653c2e0607
  | 8, 0, 0 => 0x7cde96dd7e4f0f02e1de96dd7e4f11c3c0b877f1e96dd7e4f0f02e1de978db75f93c3c0b877a5d36dd7e4f0f02e1c007a5b75f93c3c07867a5b75f9664f0f02e1de96ddac5f93c3c0b877a5b76517e4f0f02e1de96dd7e5653c3c0b877a5b75f93c47cf02e1de96dd7e4f0f02e0a87001e96dd3c3c0b80b99e96dd7e4f0f036cb87001e95f93c3c0b80759e96dd7e5a93c3c0b87
  | 8, 0, 1 => 0x7a5b75f93c3c0b822dde96dd7e4f0f02e0a277a5b75f93c3c0b8075de96dd7e4f0f02e02e77a5b75f93c4b0f02e1de96dd7e4f0f0344b87001e96dd7e4f0f02e19e9771b75f93c3c0b877a5b75f93c3c0b8029c006dd7e4f0f02e00a67a5b767d7e4f0f02e1e047a5b75f93c3c0b87001e96dd7e4f0b81819e9731b75f93c3c0b877a5b75f93c3c0e42e1de96dd7e5cd3c3c0b87
  | 8, 0, 2 => 0x1e96dd7e4f0f02e04377a5b75f93c3c0b8241de96dda95f93c3c0b877a5b75f93c3c0b81e1de96dd7e4f1263c0b877a5b75f93c3c0cb2e1e007a5b75f93c3c0b877e1e96dd7e4f0f02e1de96dd7e4f0f02e09777a5b75f93c3c0b8181c007a5b75f8f02e0436
  | 9, 0, 0 => 0x7a5b75f93c3c0b86
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe0fe07e1c0000003c79e76000001ccd967b4000038cc9a61200000ff0e18624000007c07e0780000000fff801c0000000001fff
  | 0, 1 => 0xe3e0f0000006247c7fc7c07e0781f1ff0000001e003ffc03ffe00700fff00000001c00003ffffffff00000fffff800000003fc001ff8
  | 0, 2 => 0xe0e00000007e1c707c003c79e761c1f00000079d800738733659ed001ce0000067b7ff8c78cc9a612ffe3100000184b8f83ffc386189
  | 0, 3 => 0xffffffffff8003ffffc03fffffffffff000007fffffffc00001ff8fffff000000003fc003fc001ff8ff000000007fe38380383f81f87
  | 0, 4 => 0x1f000f1e0018007380336400500e3f003e7800c038c400c9a00200e0f000e18004007fc03ffe007001ff0001f8003fffffffffffff
  | 0, 5 => 0xfff00ffffffc03ffc03ffe00700fff00fff800003ffc00000000001ce00fff80140000003ffe00000e0000fe0001c007f803f7c007
  | 0, 6 => 0x1f1ff1f00181e00c03c7c0060080300f000000003ffffc03ffffffff00000fffffe3ffffc03ffe61700fffffffffffc03ffffc001ff8
  | 0, 7 => 0x1f1ff000000000000007c07e0001f000ff0007fe07c0007c0000781c1fe1c01f01e0707c000078070001ce1c01901a07c0c40c01a010
  | 0, 8 => 0x1f1ffe0fe07e1c7c7fffccfe67a1f1ff1ffff81fc7c7fc7c07ffff1f1ff1f01f81e07c7fc7c07e0001f1ff1f00001e07c7fc70064068
  | 0, 9 => 0xffe31e3020984b8f807fc386189e3e01e302080007fffc7fffe07f1fe001ffe001ffffffc7c07ffffe0e001f01ffe1c7c7ffffffffff
  | 0, 10 => 0xe0e00e00e0060400738703641e9001ce1c0c167b40003870304189fffffff03f81e3ff8c78c09a010e3e0fff02180238ffff8fffe007
  | 0, 11 => 0xe3e0fff0e180038f83ffc000188e3e0f00000000383803fc38618100000ff0e180038f803fc380189e3000ff00006238380380381f87
  | 0, 12 => 0xfffffff0e1fffc707c3fc387e76fffffff0e187e78f83fffffffffe3e0f00f1e79db8f83fffffe18fe3e0fff0e1ffff8f83ffc386189
  | 0, 13 => 0x1c1f00031e19c8700c003c79e761c03000306184bffffffc3fe1f9fcff0e00fe07c78ffffffffe18fe31f0fff1e063b8fffffc3fe189
  | 0, 14 => 0xffe31e33268003ff8c78c000610ffe31e0320180bff8c40000000000000e33268003ff8038cc80612ff000e300018438380380c80602
  | 0, 15 => 0xfffffe3326fffc0073b8cc9b9edffe31fffffffffff8c4733659edffe31ff33f99ebff8c78fffe617ffe31e3326ffffff8c78cc9a612
  | 1, 0 => 0xc006013ff8fffcf9e79b1c03e1c3c71e6fffffffccfe67ae0fcefc33919abfffff8fffe617ff1cee3cd91857fffff8ccfe612
  | 1, 1 => 0x3300000000000000066038ff078f0e3864001c000c18619000700000000000000000c1800000000000001860
  | 1, 2 => 0x1c00067a00000000000000000001c000000000700033619e51f03103cc6e6578380003301f87001ce00cc067b40000003301985
  | 1, 3 => 0x1ccc067b400000700019e80000000cc0661400700730619ec00e311c326e7a800038703059e9001ce1c00067b400003fc001ff8
  | 1, 4 => 0x1ccd967b400000733659e8000001ccd966140070073365864ffe311ccd9184800000733640000000000000000000700733619ed
  | 1, 5 => 0x1ce00cd867940073803301985001ce00cc000000073800001980001ce00c1861900073b8cc9a612001ce1c0c106240073800000000
  | 1, 6 => 0x1ce1ccd967a00073873365985001ce1ccd961900073873364000001ce1ccc067b400738730619ec001ce1c00067a00073870000000
  | 1, 7 => 0x1ff1ccdfe7b7ffffc73365fff001ceffffffffc0073873f7dfff001ce1fcdfe7f40073873fff9ef001ce1ccd97ffc00738733659ed
  | 1, 8 => 0xe3fcfffcf9e7b78ff3ffc386189e3e0fffce1e6347c7fc7f37f9fd001ce1fcdfe7b403ffc73fff9ef001ce1cfffe7b4007f873f7d9ef
  | 1, 9 => 0x70003c61e660300f1ff01f8380000003c79e760000000f00781800000000000000000000f0000000000000001e00
  | 1, 10 => 0x1c0000000079c00000003c01e061c1c000c1879d0700c000c19e721ce0f000e1f9c4707c000001e761c0000000079c07000000000000
  | 1, 11 => 0xf1e00000070003c798641c03000f1e184b8f83c03c781890000000f1e000000000000000001c1c000f1879d87000003c01e76
  | 1, 12 => 0x1c1f000f007818707c0030618641c1f0ff0e18624707c0000000001c00000f1e79d87000003c79e70001c000f1e79980000003c79e06
  | 1, 13 => 0x1c1f000f1e79c0707c003c79e061c1f000f1e6190707c003c780001c1f000f0079d8707c003061e741c1f00000079c0707c000000000
  | 1, 14 => 0x1c1ff00f1ff9dbffffc03c79fff1c1fe00f1e7ffc7c7fc03c79e7e1c1f0ffffffffc707c003fffe771c1f000f1e7ffc707c003c79e76
  | 1, 15 => 0xffe31e3f3e984bff8c78fc9be161f1ff1ff1ff9f87c7fc03c79e761f1ff1ff1f81e073ffc03fffe771c1f000ffff9d8707f803f7de77
  | 2, 0 => 0x1c1f000f1e7fd80073873f65fef001ce1ccd967b40073873f659ed001ce1ccd97fb40000003f01f870000000cc06617fffc78fcfbe76
  | 2, 1 => 0x1c1ce1ccd97ff400738733659ed1c0001c0007fe000000700019e81c1f000fde7fdc707c003c79e760000000fde7e1c707c003f79e76
  | 2, 2 => 0x1ce1cfdf7fbc707c073f7de761c1f000f1e79d80073873f7d9ed001ce1ccd967b40000073f7c0001c1f01cf1e7ff8707c003c79e76
  | 2, 3 => 0xe0000e00007e03800000000000000000e00000000707f873f7dfff1c1fe00fde7fdc707f803c79e761c1fe1ccd967b4707f800000000
  | 2, 4 => 0x1f1ffe0fe001e00000383f80000000000000000038000383f01f87e0000e0f007e1b8000383301f85e01ffe001ffe038380380001f87
  | 2, 5 => 0xe0e000000066038380380380181e0e001f01f81e38380000000000e0000e0fe07e000000383f81f8700000e0fe078180000383f81985
  | 2, 6 => 0xe0e00e0f007e1b8380383301f85e0e00e00007e038380380000000e0e0000fc07e1f8380003c01e06e0e0000cc066178380003300000
  | 2, 7 => 0xe0e00e3fe6fe5f8380383ffff87e0e00e0fe07fff8380383f81f87e0e00e0fe07e038380383f81e06e0e00e0fe066178380383f80000
  | 2, 8 => 0xe3e0ffffe1fe3f8f8078ff83f87e0fffe0ffffe1f83ffc03ffe007e0e00e0ffffe1ffffff83f81fffe0e00fffffffff8380383ff9ff7
  | 2, 9 => 0xe0e00e0fe07e1f8073bf3365fede0000fc0007fa383f0383fe1fe7e0e00e0ff87e1f8380383f81fe7ffe31e3fe6fe5f838038ff9bf87
  | 2, 10 => 0xe0fce1ccd967b783f3800000000e0e00fcff97e1f8380383f81f87001cefcff967b400738733659ed00000fcff9000383803f3f81fef
  | 2, 11 => 0x1c1f000f1e79d80000383ff8000fce00e0fe07fdf8380383f81f87fc1f0e0f1e7fdbf000380001ff0e0fcefcff97fbf83f3b83f81f87
  | 2, 12 => 0xfc000fc0007fe3f3fc383ff9ff7fcff0e0fe07e1ff3fc003c79e76fcff00000000038380383ff9f87e0e00e0fe07e1c707c383ff9e76
  | 2, 13 => 0x1c000ff00079c000003fc0019e800000ff00000007c003fc00007800fffff000001c00003fc00000000000000000003f3ffbf3ffdfff
  | 2, 14 => 0xff0001c0007fe3fc00000001e70ff0001c00067a3fc00003ffe007ff00000000000380003fc001fe8e0000ff0007e0070003fc001ff8
  | 2, 15 => 0xff000ff0007ffffc003fc001ff8ff000ff0007e03fc003fc001e70ff000ff00067a3fc003fc000000ff000e00007fc3fc00380001f80
  | 3, 0 => 0xffe31ff0007fe3ff83ffc387ff9ffe01ff020ffe3fc7fffc07fff8fffffff0007fffff803fc001fffffe31ff0007febfc003ffffffff
  | 3, 1 => 0xff000ff0007fe00073bff3659ed001ce1ccd967b400003ff364000ff000ffcc07ff7fc003fc001ff8ff1c0ffc187ff3ff8c7fcc9bffa
  | 3, 2 => 0xfff1e0003fc003ffc01ffeff000ff0007fe3fc73bff365ffdff1ceff0007fe3fc738733659edff1ce000000003fc003ff365ff8
  | 3, 3 => 0xff1f0fff1e7ffbfc7c3fc001ff8ff1f000f1e79dbfc7c000000000ff000fff1e7fe3fc003fc001ff81c1f0fff1e79d8707c003c79e76
  | 3, 4 => 0xffe00e0fe07e1fff80000000000ff000fffe07fe3fc003fc001ff8e0e00fffe07e1f8380383f81f8700000fffe00003fc7fbfff7dfff
  | 3, 5 => 0xf1e0000000007336400000000000007ffc0000000000000ffff0ffffe7ffffff3bfffe5fffffe00fffe07fffff803fc001ff8
  | 3, 6 => 0xfffff800000003fff8000000000fff1e000000003ff36400000000ff00000000000383ff800000000e0fe000000000073f7c000
  | 3, 7 => 0xe3e0ffffff86278f83ffc3861891f1fffffff81e07c7fc7c07e07800ffffffff801c03ffc03ffe00700000ffffffffc00003ffffe007
  | 3, 8 => 0xfffffe7a000003ffffe0000000000000000000003fffff98500000fffff800000703fffff864ffe31fffff984bff8c78cc9a612
  | 3, 9 => 0x1c000ffffff9c000003fffffe0600000fffff80000073bfffff9ed001cefffff80000073873f7d9ed001ce1ccd967b40073800000000
  | 3, 10 => 0xe0000ffffffe00707fbffffffff1c1fe00f1e79d8707f8000000001c1f0ffffff9d8707c3ffffe0001c1f000f1e79d8707c000000000
  | 3, 11 => 0xfcff0fffffffdf83f3bffffffefe0fce00000000383803ffffff87e0e00fffff80038380383ff9f87e0e00e0fe07e1f8380000000000
  | 3, 12 => 0xffe00ff0007fe3ff80000000000ff1f0ffffffffbfc73bfffffffdff000fffffffe3fc003ffffe000ff000ff0007fe3fc00000000000
  | 3, 13 => 0xfffff00c186193fffff8cc9a612fffffff0e18627ffffc7c07e078fffff00fff801fffffc00001ffffffff000000003ff803ffffffff
  | 3, 14 => 0xfffff00f1e0003ffffc00001e70fffff000000003ffffc03c01e06fffff1ccd967b7ffffc73364000fffff1c00067a3ffffc03301985
  | 3, 15 => 0xfffffff0000003fffff83ff9ff7ffffffcff97fbffffff83f81f87fffffe0fe00003fffff80001f80fffff1cfdf7fffffffc03c79e76
  | 4, 0 => 0xfffffffffffe1fffffffffffe76ffffffffffe7b7fffffffffe000ffffffffe07ffffffffffc79ffefffffffcd97ff7ffffffc001ff8
  | 4, 1 => 0x3ffffffffffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x685402a000000115428a30000002c44822800000104408210000002804002000000014028030000000000000000000000000000
  | 0, 1 => 0x2120600000042414210140280780508400000012001948000000070065200000001c00001b5528ab0000006d54a2ac000001b5528ab0
  | 0, 2 => 0x6865200000541d3134115429e764c4d000000511894b18b11219ed252c600000453521041044086124841000000100884818a0100189
  | 0, 3 => 0x6d6d66d54a7ffdb5b580000154f6d6d600000553db5b580000154f6d6d600000553db4211b5529ff86d084000005521a1949a1501f87
  | 0, 4 => 0x57000a14001800d280224400500e3b002a5800c030c40089200200a0b000a18004004a40005600000129000158001b5b59b5529fff
  | 0, 5 => 0xf7b00ab5801c03dec02ad600700f7b00ab5801c03dec02ad600700b6b00ab58014024a402ad600000e5200aa0001c01de802a54007
  | 0, 6 => 0x708d1200181200c034480060080300d120018021b7ffc02ad754f6d9ad00ab5d52123dec02ad640700f7b6dfffaadc03dedb7ffeab7
  | 0, 7 => 0x171ad120158120484a45c07e030170847f54a2be05c2105c028078151ac1501f01e050680140780700518c1401901a0480840c01a010
  | 0, 8 => 0x171ad7a555ab205c6b55c47e278171ad1701f81e05c6b45c07e078171ad1701f81e05c6b45c07e078171ad1701f81e05c6b458076068
  | 0, 9 => 0xcac1182020900a0a006a8182080828018202080005fffc5eafe07f17ed617aaa01fdfdffc5c07f57f7a77b1701fd4dc5c6b5fd57eaf8
  | 0, 10 => 0xa0a02a80e0060494e38f03641e9252ce380c1473484838e0304189979ad9703f81e24a0860c09a0108380d9202180220bdee0aad6007
  | 0, 11 => 0xa3a0fba0e186268e83ee8386189a3a0f920a184268a82ee838618182809ba0e182028e81ae8380189a3004ba0400623a394aa0381587
  | 0, 12 => 0xefedfba0e1d73f3b366e83874c6a7a8fba0e187268e83ffd7aebb9a3a0fd75abace68e83ee8386189a3a0fba0e186268e83ee8386189
  | 0, 13 => 0x5c5b04531e19c9610c115c38e325843041306184adeebefc3fe1f9b4ba2ad0fe07c68fdfeeabd618fa3574baa54063a8ecbee83d6189
  | 0, 14 => 0xdac31c3326984b6b0c70cc9a612dac31c2324980b6b0c60889240292821c332688436b0430cc88612da000c310218432304300c80602
  | 0, 15 => 0xffef7c3326dd7edeb9f0cc9b35ddac31ef76ebacb6b0c6b99b2ca2dac31c732e98cb6b0c70cc9a612dac31c3326984b6b0c70cc9a612
  | 1, 0 => 0x4000c006013ef8ffecf9e79b7963e793c71e6f7f6f75ccfe67acdd9cd433919ab6bdef0eede617da34ac399318576b4e70ccde612
  | 1, 1 => 0x2024200880441400000a3300880200002844066021a7061b0e3864041c004c18619010700020410440010004c1820801020011021860
  | 1, 2 => 0x250843c44867a09421040001148000003c448228090f08b33619e5322632bcc6e655a1948a3301d87252c628cc0673480908a3301985
  | 1, 3 => 0x252c63ccc867b494b18f33219ed252c638cc0673494710f31619ec25cb53c66ce7a894a38f13259e9252c63c44867b494211f5529bf8
  | 1, 4 => 0x253ce3ccd967b494630f33659e82034a3ccd9669410720f33658e4485183ccd9328800420f33648a00010810891000094f18f33619ed
  | 1, 5 => 0x253ce3ccd967b494f38e33459cd253ce38cd1673494f38e33459cd253ce14c9965b494f394664d35d253ce388d1473494f384224514d
  | 1, 6 => 0x253ce3ccd967b494f38f33659ed253ce3ccd967b494f38f33659ed253ce3ccd967b494f38f33659ed253ce3ccd967b494f38f33659ed
  | 1, 7 => 0x253ef3ccdde7b5b5f78f3365def253ce7dddb6ff494f39f776dbfd253ce3dcdb67f494f38f33659ed253ce3ccd967b494f38f33659ed
  | 1, 8 => 0xa7bcfbecf9e7b69ef3eea3c71cda3a4fbace1e634dcfbcff37f9fd373ef3fcdfe7f497ffcf3bf79ef25bef3cefde7b495ff8f3b759ef
  | 1, 9 => 0x100004550a28c13174113c61e664b45d52f01f8392114117c29e364845040f00781921140028014060000040f0028012000101401e00
  | 1, 10 => 0x5c4d045f0a79d96114117c29e365c1c045d1a79d1712c115c39e725ca8b455abf9c57134115429e765c0804550a79c17020000001440
  | 1, 11 => 0x5857045f1e78d85078117c79a745853045f1e38c8c4c9917c78b391012045f1e28c040480028500005c5d045f1a79d97134117c29e76
  | 1, 12 => 0x5c5f040f147919717c013871c665c5f028a545319717c0028514465c5f045f1e79d97068117c79e705c5f045f1e79d9615c117c79e36
  | 1, 13 => 0x5c5f045f1e79d9717c117c79e765c5f045f1e79d9717c117c79e765c5f045f1e79d9717c117c79e765c5f045f1e79d9717c117c79e76
  | 1, 14 => 0x5c5f945f1ff9d9f5fd917c79f7f7d7f645f1e7dfd757d117c79e7e5c5f06df5e7bd9717c117c79e765c5f045f1e79d9717c117c79e76
  | 1, 15 => 0xdad31c7f3eb8cb6b1c70fc9be165f5fd57f1ff9f97d7f55fc7fe7e171ad57f1fa9e173fed17effe775cdf945fbff9d971fe917e7de77
  | 2, 0 => 0x7c5f06df5e7fd9b5f79f3f65fef6d7de3ced977bc94f39f3f65bed6d3ce7cdd97fb5a1949a3f01f876865228ec0761f7b7c71fcfbe76
  | 2, 1 => 0x7d3ce7dddb7ff4d4f39f776dbfd7d0847d54a7fe0d4211f5529bf87c7f26dfde7fddf1fc917e79f77787726dfde7edd717c1b7f79ef6
  | 2, 2 => 0x7d7fe7dfdf7ffd717e1f7f7def65c5f855f9f79d8d4fb9f7f7dbfd353ee3cedd67b4404a1f7f7cab07d5f47df5e7ff9f57d157c79f7e
  | 2, 3 => 0xe8000e85407e03a00020000150080000e85402a01f5ff9f7f7dfff7d7fe7dfdf7ffdf5ff957e7df7f7d7fe3cedd77bdf5ff842a5554f
  | 2, 4 => 0x85884e8fe02b2202003a3f80a808080080aa00003a194ba3f01f87e8450e8f407e1ba090ba3701f85e8129e8555fe03a194ba1501f87
  | 2, 5 => 0xe8e52a8ee0761fa394aa2b81587e8e5285aaa54dfa394a02a81507e8800e8fe07e03a394ba3f81f87c8c50e8fe07a1a8290ba3f81b85
  | 2, 6 => 0xe8e52e8fe07e1fa394ba3f81f87e8e52e8fe07e1fa394ba3f81f87e8e52e8fe07e1fa394b03e81f07e8e52a8ee0761fa394aa3b81d87
  | 2, 7 => 0xe8e52e9fe27e5fa394ba3f81f87e8e52e8fe07e1fa394ba3f81f87e8e52e8fe07e1fa394ba3f81f87e8e52e8fe07e1fa394ba3f81f87
  | 2, 8 => 0xebe5ffafe1fe3fab94fabf83f87e8f7be8ff5fe1fa3dee02ad7507e8f7be8ff5fe1fb7b5ba3f81fcfe8e52edfea7edfa394bb7fa9fb7
  | 2, 9 => 0xeded6f8fe07f3fb4f3bf3765feded084fc5487fa3b3f4bb3fe1fe7e8f52ecff87e9fb3b4bb3fa1fe7fae73ebfe6fe5feb9cfaff9bf97
  | 2, 10 => 0xedfdebcef977bfb7f7a42ac554fe8f5afcff97e9fa3d6be3fc5f87a5bcefcff96fb696f3af3be59ed80908fcff92a83b7b5bf3fa1fef
  | 2, 11 => 0xdcdf0c5fbe79da42483b7ff8ab0fced2edfea7fdfe394bb7fa9fb7fc5f0edf5e7fdbf0203b5529ff0edfdefcff97fbfb7f7be3fc5fcf
  | 2, 12 => 0xfd084fd54a7fe3f3fcbb7ff9ff7fcff2e8ff47f1ff3fcb17ef9f77fcff280ab4551fe3dcbb7ff9fb7f8f72e8ff47e1f737c3b7ff9ef6
  | 2, 13 => 0xde080ff54a7bc2dc213fd529bf8b7084ff54a6fe25c213fd528af892652ff54a2ade48003fd528ab092000920000003f7ffbf7ffdfff
  | 2, 14 => 0xff084ff54a7fe3fc2135d429f78ff084be44877a3fc21248001548ff084920005523fc213fd529ff8fa000ff54a7ec3fc213fd529ff8
  | 2, 15 => 0xff084ff54a7fe3fc213fd529ff8ff084ff54a7fe3fc213fd529ff8ff084ff54a7fe3fc213fd529ff8ff084ff54a7fe3fc213e9501fc8
  | 3, 0 => 0xffcb5ff76effebfea3ffd7afff9ff885ff56affe3fc6b7fd57fff8ff6d6ff54a7ffffdb5bfd529fffff494ff54a7febfc213fd529ff8
  | 3, 1 => 0xff18cffddb7fe2dcf3bff76dbfdb73cebecd967b648423ff76cab0ff2c6ffdca7ff7fcb1bff729ffdff1c4ffd5a7ff3ff2d7fddbbffa
  | 3, 2 => 0x92120fff5e2ac3fd353ffd29ffeff4d4fff4a7ffbfcf3bff76dffdff3ceffddb7ff7fcf3afb365dedff3ce928915537fc633ff76dff8
  | 3, 3 => 0xff5f4fff5e7ffbfd7d3ffd79ffeff5f4d7f1e7dfbfd7d24a85154eff1a4fff5e7fe3fc693ffd79ff8de5f0fff5e7bdb797c35fc79e76
  | 3, 4 => 0xffed6fafe07f3fffb5a4aa8154fff884fffea7fe3fe213fffa9ff8fae52fffea7edfeb94bebf81f8792800fffea2ac3fdffbfff7dfff
  | 3, 5 => 0x92929d7fbfa8c24a4a6fbbf68a09292992ab580024a4a64aad6000ffff6ffffe7ffffff7bfffedfffffed6fffea7fffffb5bfffa9fff
  | 3, 6 => 0x92929fffffaac24a4a7ffffeab092929fffffaac24a4a7ffffeab092929fffffaac24a4a7ffffeab092929faff5aa024a4a7ffffeab0
  | 3, 7 => 0xb3b2ffffffaee6cecbeeabd6189979adfffffabe25e6b65eafe07892f7bfffffaade4bdee4aad600792929fffffaac24a4a7ffffeab0
  | 3, 8 => 0xb79adfffffefe2de6b7fffffbf8b79ad92ab5c522cadaffffffbb5b2b6bfffffeed65a7a7fffffaf4dad39fffffbacb6b4e74eede612
  | 3, 9 => 0xde9a9ffffffbc36b5e7fffffeb6dad79ffffffadadefbffffffbfdb7beffffffeff6defbffffffbfdb7befbeefde7b6defbe4aad714d
  | 3, 10 => 0xfa929ffffffec3ffffffffffffffffffd7fbffdffffffe4aad754fdedf9ffffffbdb7b7e7fffffef6dedf9d7fbff9db7b7e64aad7446
  | 3, 11 => 0xfeffbfffffffdfffffffffffffffffff92ab5d53febdefffffffb7faf7bffffffedfebdefffffffb7faf7bfaff5fe1febdee4aad7507
  | 3, 12 => 0xffffffffffffffffffe4aad754fffdfdffffffffbfefbffffffffdff9adfffffffe3fe6b7fffffff8ff9adfffffffe3fe6b64aad7548
  | 3, 13 => 0xfffff96ebdf5bffffff4eedf75ffffffbaaf5d73fffffe5eaff57ffffff92ab5d53fffffe4aad754ffffff92ab5d53ffffffffffffff
  | 3, 14 => 0xfffffd7fbffdfffffff5fefff7ffffffd7fbffdfffffff4bed7f4ffffffbeefdf7bfffffefbbf7deffffffbeefdf7bfffffeebbd7dcf
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffeffdffbffffffebfd7fcfffffffaff5ff3ffffffebfd7fcffffffffffffffffffff5fefff7f
  | 4, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 1 => 0x3fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 521 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 521 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 17 504 = true)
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
private theorem wjoin_480_521 : ∀ i, 480 ≤ i → i < 521 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_521 : ∀ i, 384 ≤ i → i < 521 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_521
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_521 : ∀ i, 0 ≤ i → i < 521 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_521
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 521 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_521 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 521 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 19 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 51 → Z 5 i = true := span_ok z5_c1
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := z5_m0_0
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
private theorem z6_c22 : span (Z 6) 10 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 714 → Z 6 i = true := span_ok z6_c22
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 714 → Z 6 i = true := range_split z6_m0_10 z6_b22
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 714 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 714 → Z 6 i = true := range_split z6_m3_0 z6_m2_2
private theorem z6 : ∀ i, 0 ≤ i → i < 714 → Z 6 i = true := z6_m4_0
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
private theorem z7_c22 : span (Z 7) 25 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 729 → Z 7 i = true := span_ok z7_c22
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 729 → Z 7 i = true := range_split z7_m0_10 z7_b22
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 729 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 729 → Z 7 i = true := range_split z7_m3_0 z7_m2_2
private theorem z7 : ∀ i, 0 ≤ i → i < 729 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 11 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446720850485837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720850485837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446720850485837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113652__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (26 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (26 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113652__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446720850485837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446720850485837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113652__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113652__k11

theorem PEqualNP.Outside.V_meta_113652__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938528074048639674337765133123584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113652__k11.Seven.upper, PEqualNP.Outside.V_meta_113652__k11.Seven.lower⟩
