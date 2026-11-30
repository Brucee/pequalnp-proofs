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

namespace PEqualNP.Outside.V_meta_113599__k11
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
def goal_63 : Nat := 0xfffeffccf0800000fffeffccf0800000fffeffccf0800000fffeffccf0800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (6, 38), (7, 23), (7, 39), (8, 40), (9, 41), (10, 42), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (18, 50), (19, 23), (19, 51), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 26, 26, 27, 27, 32, 32, 33, 33, 33, 36, 36, 36, 37, 37, 37, 48, 48, 48, 48]
def r2sG : List Nat := [34, 35, 38, 23, 39, 40, 41, 42, 43, 28, 44, 29, 45, 30, 46, 31, 47, 49, 50, 23, 51, 28, 52, 23, 29, 53, 23, 30, 54, 28, 56, 29, 57, 30, 58, 31, 59, 34, 40, 35, 41, 49, 38, 44, 52, 39, 45, 53, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [23248911476788, 24280257671447, 24395869073716, 29846083475234, 40746725679656, 29845982025521, 52867123065905, 29777816986135, 16583492708380, 29893326550056, 29893342994993, 16583491727639, 40746710277160, 40772377715252, 29782111957276, 16587971638300, 29781927407895, 29782111755287, 29845981241905, 52871501918516, 24254488851479, 40776672684084]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 54
  | 5 => 457
  | 6 => 1693
  | 7 => 955
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa2e88eca
  | 4, 0 => 0xfe7705b0fd3b5c6bfac4f45efa87640cf8d0bf7bedf36d4ae6f9376fe549eeb7d798d4d7d6ba4fe0d0aa4f93cd9f5f19cd3ba0ffcb3fbd57ca825425c6ffb0a7b6083862ac416fefa2985d67a09e96009f13d5f19dd8ac549cc295899bd5a96c8fbd208a8983d028845cb79e84311d187dc6c7ad778b5d21777defe37617ff4e6be50a54662f28b2624648036142e2e35dddb2045795587454839d01528ba8ca44c21ad5428312ed414afed03acc2f8231f2fa7e2ed8f0ea1ed3a4bd1dbf19531a5d0675199570f713dfd41c10ed7cf60982de6101a3f771
  | 5, 0 => 0x2470e348245fcfb823b9acd02185e4ee21497304210111c120e74a1e1ff789f21fcacef91fb802061fa9bdcd1f44884e1f22d84f1f139f521d11e80a1cad8aaf1ca9f9f51c14bdd01bb2c29b1b3d68a11aba74cf1a8eda491a479bac19603bf3193165811871341c1750fdfa174b782d1553da60152c4a01150591b41432ccd41404082111465b900fef1e940fac70840f8dc0ad0ea4a2060ddbad140dc862850db2a2c50d271e310c66f62e0a912eb90a1e45b609f0ea0f097b373b095fc77f090cc3c408821f0308677478070cbd9a06abcf200682295606611230054af27b053149a70524cb0404eb51e9030086590242c7850208b0e301a1f4ad004bfe2f
  | 5, 1 => 0x46726874454d593a450d2f674500298e43ebdd0a43e646a0431eccd042f3763b429f2d2040b955f5405063893ffe56cc3fe156323f707a3d3edb76883e400e993d9080fd3c16ee013be6648e3b9901c73b27b2213afe0cea3afd5bfe3ac968a238f61a9838b098f6388236b836f8d6b5366e1b46365e3e1a35cc2b4f357193223521495534366985342b8281336c8c44330e0cbc3233669d31aa33e0318dd6812fcff8be2f13b71d2e41991e2de8c24b2c94ada42c64992e2c5a67df2bdfe0492bde628e2b838e802b7097f12af80fd12a40e1a92a023ae529e3846729998841280bcdc727f3747927d740212650513a26452237261addbb25b9dc0b24912bb8
  | 5, 2 => 0x67080cc466f4ea7a66c07c9964e459546457126763fd1c4a62531cc86246480362104ee261b114cf61714cf2611b02cd60e01156603e23f5601c51895fe435dc5fd9e9c25fb095635f17d3855eb013de5e56b7345d5d6dd85d2605315caf196c5c92ee1c5c4d33055c3467fb5c1f82d85b3c65ae5ad89b685a091bd459444100593c648058c4369c58b26dab57bccbeb57b56a735772aa1d53d1e9a752c9242e528e0e85527813085239a437519c4805515079bc4fc51ec24f29cdb14eece22a4ed04d274e5bcac04d6f69e44cf47a334ce580594c63c6ef4c18aa804b5a8af04ab1d6734a69c2f34a4e7c9b49f0b86448ea7d8248b23efa46b3d1c5468a7fb2
  | 5, 3 => 0x84512a7b83afc83583a25af782ff54ad82d71077825c6114823c6a6281d50445819b260e8099da848094f9e2808461bc7f9675647ec589077ddb4d387d62123e7c1f8b6f7bdfb9337ba7abe87b70612e7b3b335879e75b4b79cadea379375e397901303778f1e18978dac51278436553777ee9bd7702482c769160a17659f05b75d4670f755ecc4274c0060c7463fc79742070ce73eb2e157391a87a735abd46731fc45a72d82491725d8a26725393c671ce80e471c03b997147203d70df3b4b6fd6f0c26fa88db86f6676396f430c506e9ad5856e6ab3176df692086d674df76d180d116c71805a6c2519fa6bc48eea6abed97b6a933aa16a021d1869374250
  | 5, 4 => 0xab732be0ab72f65bab384105ab2c61c5a9da11f9a96a1416a905a175a8e7009da8a1620fa89fdcaba84ab352a7d762a9a6f9d952a68e5ac3a381a09da32cb695a2b04a1fa1948740a1791040a07a668ca0577c11a0499e06a03c46779fd493839f71ea799eb42f149e276db39d6b36519c329f659be18b9e9b9446d89b6bb9349b0851249ab0609e99ed661898243d2b96d35c849678a55495deefa295a83b3c957a26569465271d928704099122b18f90e5213d9077f4538fc4f8ad8f817abd8f4c38c78f2e7cac8e300d648e17043e8d278fcb8c5f358f8bcc6c4d8bc0d6398bb119fb8b7972fa8b4db1eb89a051de8997c9fd86f664f785bf871d8481c356
  | 5, 5 => 0xd6a6bf39d5d9951cd588939dd5729820d4042d0ad3861045d3439404d333ec04d3339784d3241bbbd27ccc86d2785173d2282e1dd2032c5dd1e93899d16f6feacdeef412cab28ffcca5db799ca217507c9fa59f1c9d69b36c9ae1a57c9787c77c975fa23c953dc8ec785c82fc70db0a2c70be432c622d478c5e1a4fbc5cdf464c50eb80fc3a90a52c377e35cc3158424c2f9036dc284ced8c206e0c6c0b33dc6bf49d553bf3392a7bd67ec1eba505e8eba4a0ab3b9c23ab8b8ec5473b89e7cafb79095f1b6f07b0fb66bbaf6b5749505b53161eeb4cdce85b3e4821ab296cad9b130fd69b0b68054b07b8179af8f32bcaf500badaed019caad25d58aacd56b27
  | 5, 6 => 0xfa17d85ef9c45634f8e5341bf8a40534f88e8c6cf7f97addf7ea7ba8f71af5e6f56fc5b4f5514b32f53df9e4f43b6f35f39d48a7f37b58bcf2f2f485f2f2dc26f21c5d39f16e59cbf10af599f03bfb15ef042acdee92c42cee00051fedf315a5ed9600e9ecda2ea4eb9962eeeb8f3380eb702dffea3f1bfee9016c72e8e965fbe7e9509ee798b589e76056ade727e803e64288c1e4cde00fe38e08b5e36de3c2e2debaf4e261be00e1a3d7d2e1528627df7d9282df610db5dee70cfbdebb176ade074fd9dddf9e19dddb61b0ddb766a4dd3efef6dd39bb12daf6b135da6d2f35da6b174bd99fc390d9600c13d917d903d7de1650d7a8bc01d769ce4bd6ba4fe0
  | 5, 7 => 0xfeb577bbfe50d47cfd6a6054fcbe428afb63672efb3f738bfaf26e5cfaddff45fa364ad6
  | 6, 0 => 0x88fc13e088378050883171b087ac7bd087600ac0850a853081875440809d43707e8fdfb07b1435207958bad078fef9a0770402e07441a2a073a1e58072c6d1f07026a5906fc084b06ac1f1606aa83e806aa428206a32ec706a0f18c0689f03306736059062e5cea0625450a060f498d05f6320805e8c14805c4336a05b9719605a0c98104e9f20204c8704804b2f78004acf974049fc885045dd3cc045a31c50422c1b203f7a40b038203d6033d4fa702e750dd02cf3d8b0282d72b0268e32c0265807202620266025a327d023ba15d021bc785020c917501e368a901d1a7a201cfc985016264f8015e878b0153c5a000f0f7d200d2cec2005fda4900094a57
  | 6, 1 => 0x13d1216f13bfec821357029e1333d47012e25bb9125b452f12529928123d7664123aa32011e323be11a009f6119e07e2117c6c9f11647fb0110fbcfd10f3629410e4d0ef10db8f9d109a4845108d6dfb107ccc2b10583fa810550f1f103572de0fc6c43a0f3882430f1d4f220ea401460e7799c10e67f23c0e62efad0e5418110e38b01a0e205aa30ddbb0630dd920b80dd66c7f0dbe9d660d8980780d645c5f0ce0e7820cd761e00cb26ec30c8aade10c7069430c5b24f60c1b642b0be45d6c0be385490b9362a20b8e07950b1253e10adb2b910ad9e2cf0a7e2dff0a450ed209f0ea0f09c3c08009b87a7709b48a70095078aa0935e1c208df58de0898f0cd
  | 6, 2 => 0x1c9201191c662a131c1389a81aef955f1adbcd6b1ac90d1a1ab7c6f01a861a521a2642291a00182819ffae0b19f39cb519e56f5f19801457195d11de195bbb35195ba19d194b8945194600dd1939d2791939724f19030d8418f7901a18ba1e4518a6594c18a5700018770a9c183566f6181fee2e17fd081a17f8e33f17b3edb617a4fc3a1768039c1766b2a617616bc0173201d616f4bd9116f2b71316e21eed16c82cb916c65a8716c5481d16b599cd168272041642b0ca163fa4f0161f92bc15fdbf6f15f978b815ad4233159fa24f15996de6157410cf15231f5a151f003d150591b41501900414b67c2e14a68a17145a67be1456a98c14390a691418187e
  | 6, 3 => 0x240b145c23d2b7b723c362392391042423844d182375690e236fe341235c62ab2349fb55233463e32332c8b52312e30e22ff1e5d22ed074d228e2dfd227d76022251ff682244764d2226ea7e220ed72c22094a8b220256a921ce3b2421a7a706215bed4a2150b51520f75b5a20f4f61620ee334f20ed810720e6c00d209e212c2079e9312028733520232cb22017b6c12012dee1200fae581ffca32d1ff5872e1fe8adaf1fa9db7a1f87832b1f8163731f5be6b11f5043851f1208151f01a0ae1ef4fbe41ea40c521e9cb68c1e94d6421e9138521e87e4731e647e261e19118e1d9d3f6a1d9b67cf1d8298bc1d793c9f1d6ad6331d6ac6a41d5b138f1d143c49
  | 6, 4 => 0x2cdd53ec2cd39e7e2ca3193e2c6fcbe02c64992e2c1bf5062c1706cb2c07d9562bf745972bdc6d1a2bce28e12bb941c02ba593ef2ba33f772b7ab0b22b023bcf2affde8e2ad2fc432ac4d0fb2ac2e44e2a79ba832a24ac592a22907b2a10d2a92a023ae529e98c4a29c3892e29b13d062986c81e294708c5293ab390291e187f28e4c13a288c9a65287524372856925a281380c527bad7dc27b7a75327a22e8b277100c227651b7527627947275769892756271f271c0af926d5b18426c08f6126b7adad26b44233266c06c0264d853d262c23dc26077a6225fc606325a9f5f825939c47257bfd9a25315ca8250324b124fc525924f23b822439fa14241148c5
  | 6, 5 => 0x35a90238357ba9c235561907354ed70934ecdbd434ce342b34b71d25349cce1f34477e94343038db342b828133bb875633b4777d33a87a17337d025e3334e2be333277b3332e550832e485a032dea30832905c96328c0c51326f47aa326b7eba323f48cf3227d8ad321213ce31e189b731d106d031c976653174cb8a31445117312ed1bd30cbe07c30b596cc309ef2f4309c702a30843acc306914e6305a5ddd3059663c3058c0652fd678f22fc6aae72fbb95322f53ef9a2f3c85fe2ef8ef9b2ec5bb312ec403f42e9aff9b2e907fb22e63948d2e61a2d32e5d1e8f2e5ce8c32e264caf2dd3b0c72daa50022d7c113b2d6dde182d6cede02d6715cd2d15b2c8
  | 6, 6 => 0x3fa6ae2d3f72ef1b3f6dc2573f64bba13f4d2ac13eff1f403ee405013eb96c723ea870b43e9565c43e3495853e19c86e3e1787fc3ddade863dce9ef43d192f863d0964093d03a79b3cc57a963c9b23ae3c998df33c97f3253b9901c73b97efe33b4544f43b01c0263ae911df3aba668c3a8d9b7c3a7822b43a55ec7f3a0d2d5f39d94ba639d5d0ac39a4d0d8399f79f5397c9a5139716f60391a45e638b67adb3882791f387ed2f33873d9773846ebef381b16713800b96037fd586237f3088337d6cd713795c12237334e0e372947ae370d76eb36b318cd36a75b37369a03a83697cfcc3687f2d83635d497363250b43626a5f93604e1be35bdf35535bd6091
  | 6, 7 => 0x4a1021ad49ce16ee498ebe6549109226490a157348f4880a48dc2ce347abf32c47a4be2947852f7b477548e04773439a476781d14732a8f046d93eaa46c276fb469a7725468fb748466710ac4661748a465f6048464c8f624618114d45ecefed45e9275245d1fbe345d1d18145cf542245bf80f745aa082f45aa01d4455665ca452dd6fb4511bfb54509764244bc1bd744a77b0d44a5e0ed4454dee843dfae5643d99d0543ce69ec43c9bef143a44fc64398446242cb120c4282a92e42261df3420720ff41f6af7241d0b38c41aa190a4195fe364158260c4122f784411f3911411c88f440af2504409e540e40998d92405afc84403b691d402a721a3fed9b6e
  | 6, 8 => 0x5295d8ff5290449e52816c53525ae40e51d9883e51c85018518dd0ae5170c53451042cd050f19bae50e67cac50ae1bbf50a658f4504f3d4b5046d9af502fe964501ff7e94fbf89bc4fbda97a4fa8ae874fa780704f6cd6a04f5a5bb44f4337e44f10a9f74f0644884efc39e04ef52f784ebb874b4e93893b4e51bb324e17a6214def34be4dd487be4dd467a74d94e8e84d9404604d5425494d4ed8184d4e38404ce105324cc978274cb16f3d4cb051ee4ca021844c90df3d4c7ac5014c4f74084c280b0b4bd252364bb914fa4b88744f4b6f44bd4b6a24814b3cfb964b213aa84affe19c4ae52d904ac096314aadfa604a6bb54b4a5bf5944a423f4b4a3793cc
  | 6, 9 => 0x5c28062e5b8cab0a5b4466685b0ef8d65ad89b685abdb0d15a9fccc95a884db65a8035d45a73293c5a7008ea5a091bd45a0242a659d5a08d599f16e65990e1035956c09e592e034459261f815918e54758e28c0958df139658c3bd3f5890fe335888a78f580ac76057acaa7c57936a2d578abe4257597cbb5722f9d85717507156cf1f1956bf06615694a49256934c7f5672e7af561c13c355d024dc55b4877655a79284559d9ac655972db9557ba261550abdec54d6aa0e54d31b0054b5fefb549a0f155485cacc54800d33546fa0ed5448f617541789245415a57f53d9e84553c5a94f53b3228f5346aa80531e0e3952f41fe152e5fe1d52d83cd952aeeac6
  | 6, 10 => 0x670b46bb6668dcbc66515f76664c1a9c662d86e865f6216f65de2bf365c3b99765bdfac26581a161657d22846568ac146564cbee6560cf946518378f65116b2264e4416864cf1649649790ec648dba3964694223644cb1436403955063767e4c6343286f62d75178627534ba626a2d946205dfe9620031cf61cb900d6191bb0f615ffae861313ef8612fbfda61104d2d60cd62da609a0c0d6070411f605f4d41604a91e85ff654bb5ff46bb55fbd69ea5fb4ab965f98a71c5f7c0a1b5f634dc05f23304a5ec9a9675ec0e3c15eae62c05e4e28745df0df425de385605dc40cbe5dc0b3195d6b6dd35d69a1635caf196c5c8091a95c7b13fb5c6f92b05c614ea7
  | 6, 11 => 0x6ebd60ee6e7c94f06e6ab3176e67fb316e4be9c46e3bd3816e2d326a6e0726606de88ffb6dd57fe36dd068d16dc5831e6db1567c6d180d116d07e3fc6d047c6a6cff71ca6cfd091c6cfb25046cccf6586c35b3346c203a6c6c1f7fc56c0d15956c08eb346be2a0816bd500776bd055516bc4638e6bb22c416bab8e4b6ba3feaf6b748c796b50fa1b6b3c3e996b324e146af1b4856aed17256a937e0a6a933aa16a77798b6a60d4496a5b304c69e439ed69e3cd76699eb8cf6981d8ec695fe4d269374250692ce4c46919ac69690ea34068f336c768d60ea468d3848068c1a9c46899b2cf68719e196858d30f6846f5ca68142456679aee0e671e27a767179b19
  | 6, 12 => 0x793c78257920f92c79134aa078f1e18978eaae9c788e6d497875334a7872e561780195037791cc42776f8041775caee97730f7cf771adf507713dfa776f3bc5276ed538b76e3448f76bfe6e576a0680476530340760ff42c760f0f2b75f1962675ea0aa775db4fb375c150cf75becae675a9e0d475a54467757b05b3755bad6475441889750a9f4874fd5d9b74cc0a5b74b3d2c874650d0a741523d573ce6cb2738e49c9736e908172e4e7ad72a45890729c434e722597be7206a3bd715b5fcd713f41d670caec6670c8d47c709fcdf1709f7587707b7d7b7071a95d705ed8b7705513877041abca6fd6f0c26f8047b06f7596346f35b4276eeef0fd6ee778c4
  | 6, 13 => 0x8337ebd5832abff28326b3408314c47582e5648582c47a0382b5cbb581f8d22381f7e2f181e036f781cdeb3081c36c7d8188e41a813201a18115ff0681029ce380e471208099da84808bda1d8088678d8082700e806969cb8044dbe2803226f5802683fb7fd69ac67fb6138e7f99808e7f4fc0ba7ebaa5a57e5c93067e22dcb97df672ba7df2ebf87de4a6ad7dbe13de7d36d36a7d2293997d08a3037d03a65f7c7403567c696c817c25af6a7c13cd037c0c62c27beb928d7bdfb9337bccf8cc7b6ccb7a7b68a77f7b49288e7b4643357b370d257b12a20e7b04fdf57ad66d417a8400097a33a75f7a2ddffc7a1b738279fd4a7279baccb2799a9955798b4acb
  | 6, 14 => 0x8bbae0788b9cda448b7d14a98b754cd58b6eadde8b67f2148b5fd40d8b0dc3298b0d9f6e8af03ffe8ae92c2b8ac883928a71e7b58a600ee68a40c1ba8a3e9f4289fb05d889e2b31789d915ed89b7e9ab89882ff289867d52897f8acf8931e2d488d3eed288d341da88a54dd58884cad28847cad287d5f9cb87ce933e87cc16fc87bb583487a215718792ab948768b2ca875f9e6c875f26c0875c9fc486ee53f286422742862824eb861b183485e4d3c685a6dfa2859e6bb585972e5d8587a68e8561e7fe855bc94d854e05638549ee918521f79c85164c9d84d4a58184ca2eeb84bd147584b1aa2884a4658f845dc2508459391a83cd53da8365d59b833ea177
  | 6, 15 => 0x93f7fb7393a3241d938889679387f3139383c39093733b599338ca979333da5b932a29bb9328d5d392f8097f92e3794a92b72fbd92ad004f9295b202928b6c4492798bb7923b4d4391e6983d91e499f591e3f231919d30bc919859b69196b97d9193c3f3917a4d84915fe2a691544f2891502b8d913bbc769125eb369117e9bb9075958f904d46d090221365901f39419008da148f42f14c8efb7b8b8ee7445a8ebfe1518ea382ca8e944cba8e80cc288e5fd7478e57380e8e5685c68e24b6c48dd4abe98dc0ea388dbf91228d7d9de38d78b3178d5a8a078d5331338d4ed89d8d2f9f898cea68328cbe45988ca8ccd08c22ca0a8bf354c18bebacde8bcd82e5
  | 6, 16 => 0x9f4a8e769f3da6159ec531a99eab6f1d9e7a808a9e687bc49e3bf33e9d62765a9d1529409d098c519cfd33679cee21cd9c9c5f679c86de5b9c64f7779c3e1d799bd7889c9b6bb9349b5366a49b3834b99b2fec0e9b1a73469b0878569b0851249aff55069a91fdfd9a7eb7879a6137be9a2c86ee99b5081e9970388c993d5a91993a2a0898aed9f89876d71797f5104797eb23e597e5414d979dde0e9758a7fa973574c89728d2d09716d45f970528f396a3b84f969c488a967d50c8962ced2c961a901395f2c4f695c4bcf295bc7cc9957a26569569885d952d84f89520ac12951334ec949861fc94649efa945f04c8945ed843943bb55b9432c46193fa3879
  | 6, 17 => 0xaaf3f215aad92bafaad3ffbdaacf6b57aabbbd70aab14985aa594d6daa4d5ccaaa362f84aa00f7e4a9f65c2ca9f38682a93f0c6fa8f6e57ba8b72938a89b8acda812217ea7f6a03ba7876473a76625afa74832bda7402b2ea70a5da0a6fe2c77a6f02346a6d91a4fa6d4cbb2a6c6e40fa656e7c3a6402e78a5eb7ddea5e78c65a5894032a5860be7a567be8ca52d92a2a4bd223ba49c5c7aa42185e1a4105ff6a38efe62a384db62a37fa95fa34f6f14a343322fa2f7c798a2f6125ca2845312a2822732a28133fda258083ca210f606a2035ab6a1fbcc14a19e916aa188d53da137a7d3a116c3ada0e22303a05598a7a04686a99f99ae619f90bdbe9f5d440c
  | 6, 18 => 0xb45cd7a1b3fbcdbdb3b8172cb3b59421b3a3c63eb398d622b37b4efcb373c1e4b3487eb5b32c20e1b31e4466b2e55436b2d771ebb2c9f5a5b2b2d4fab2ac420db2727b01b24e74b2b2107fccb1d54ba3b1acf4cfb19242abb18b9d34b17f4a1cb16f8c8ab13bb3ffb0b4d9f3b099040ab084ab98b075012cb04949e8b043c4f8b01037e0aff6ec09afbdf924af8f32bcaf8f22b2af5121a9aee7049faecef14dae5f5ab6ae2a8a69add15b64adb1b80dada1eb12ad8f8560ad5e3b4dad25d58aad1d1593acf202e9acbb13a3acb904a5ac9ed1a0ac9c265eac9a9a26ac7be725ac091eb8abcbc8e9aba6a522ab96558dab6263abab32ee62ab0e05ddab0c0567
  | 6, 19 => 0xc003e921c003a5b8bfe667e2bf9ebaa6bf882416bf2b98dbbf176b9dbee9fca7bee5df8ebe934fb4be8a1780be6944fcbe5131aabe4b7f02be33f1f2be251f1ebdd1f6bdbdc05edfbd9f050dbd539bc1bd02ac46bceda041bce07baabca2df68bc73d320bc71a72fbbfc223cbb5099a3bb1e73e5bb1d02e4baeee8e9baed8d9bbae4a408bab32979ba5b6c0cba47a2a9ba400d25ba07fc03b9cb3344b99d6e0db932a6a5b8f9d63bb8b723fbb8749894b8509e1fb7f4c097b7931664b755253db74203acb7055a36b6d032a5b68a4ec4b6043ba0b5c26ed5b587f407b5664f79b5225dc5b51e74c3b4d1c03db4c5cd23b4c447bfb4a9ac4fb47a33c7b46cd2de
  | 6, 20 => 0xcb28fda8caf4afa6cadde730cac03323caaf2155caa23b18ca9f4341ca6dc8b2ca6a4f5aca3d6618ca10f85cca0f04f8c9fa896ec9e51381c9d7e03fc975c925c965b441c931deecc92d85f3c90bced1c8f46d55c8e55ee7c8c0ee98c89eb40dc861adecc838169cc7af3e81c7abe21cc7219602c71c2625c719b06ec71556c1c6e5a80bc6716a9dc66edc57c606effbc5ebaa19c5de68a4c520eeb2c4f8b4ddc48f42f4c4573584c444b9b7c40cffeac396b020c392987bc34afc7cc335ee35c324740bc2f26ad5c2c4fbdfc2ae613ec2958696c26fd132c26d7433c23c1fbfc20ef12ac1db7b48c18feadcc184527ac167fde2c155cd02c10baab8c0a48c8b
  | 6, 21 => 0xd5ce376ed5becfc7d59a6537d588939dd5620d4dd5218509d4fd6b31d4e31113d4d3708ad48eede0d433ae71d41250c8d3dd6a0ad3ca4879d3988779d38a77c7d3218eabd312589bd3011eefd2ce36d3d2a19f05d28e64c0d28779c3d274ab32d2473c3cd24421bfd2422f7ad23138add215c1add2098f46d1f6bef8d1f13f63d1d895e8d1aaa292d1961a81d18e0e53d15bca1bd12f3652d123383dd069b8bfd0157797cfe7f674cf7e45bacf468f73cf257720cf205c8ccef61161cec41f20cea0ddaece624ca0cdfd96b0cdc5c0efcd5693e6cd4d26edcd19dcd5ccbbfb4bcc6d8373cc679555cc5fb16fcc30f845cc29e880cbd0e412cb6d6a53cb57fdbb
  | 6, 22 => 0xdf0a453fdef647bfdec2fc49dea24debde4c9931de279771ddb835e9dd8be815dd7c1569dd780f48dd2e1100dcde9eaedcd6f890dcd025a5dc8c2deedc711ea0dc68c8a8dc331ca6dc181b07dc0f5572dc078996dbf491e5dbd0fff0db8b834bdb6c606cda85435ada7cb18ada7b5f73da76f003da76c366da6d2f35da64f6a4da5e0d86da499a3bda45ffc3d9f7de8ad9c9a431d9b42b69d99eb7f3d99b76ead951336cd93e137cd930685ed8af0c8ed88dc970d801cf71d7ecf578d7eb5f71d7b1e63cd7b0afd5d7a547b1d794942dd79085d4d778a424d775e161d775d268d757e2dad7456f5cd72b0c30d6c76f17d6ae20bad63f1363d62dfe99d62b9a69
  | 6, 23 => 0xe731a210e727880ee71c239be6f60d7fe6ae5d5de68f825fe679d7f5e6742d63e66d584ee65ca490e62948a4e5fadc58e5d8ff68e5c42ea4e5b5097ae59f57d4e59f2db7e598f35be5602ee4e55cd9d3e546899ce51d3065e50bb6ebe5006501e4c5bc9de3cd2715e36ac637e3460fc4e3451700e3433d8ae3337c46e33301d0e3120e08e2debaf4e2ddd790e28233c5e25fbd7fe24f79efe24d63abe21c3aa4e1fe0030e1c42e7fe1933521e190c29ee16d968be14a12a0e148ad8ce1091038e0d86159e0c609b9e07e4a0ce077b685e04e7595e047c9dbe03dd0ede036e48ce009497adff76d0edfce65c5dfbe3302dfb2d70adfaa7b59df7d60e7df580298
  | 6, 24 => 0xf1d18543f1c0a5baf19d343af16f0b5cf1365899f118a607f0f24b23f0872a99f0026914eff5aa1cefeea7d8efeca372efcc3f19ef990b2bef924ed6ef493bb6ef492c0bef370ff6ef333455ef102f1cef102adcef0e1ff4eee96a41eed5bc1deeacb159ee862914ee7f03c5ee1e5f4eee092241ee086729edf6860bedd0674eed9600e9ecc0297eecba97b9ecb5b2dcec993de7ec84bbd5ec48cb62ec27dc44ebedbbdfebeb0905ebb6cdb6eb6d7619eb60b92eeb489f06eb44d4bdeb0b780feafc0852eaed0ffbead5e3b9ea18acbfea04092de9ffccc4e9f56816e9cf6fdfe9a7be00e96c277ae93b2e1ce8f0a687e8ee5800e8d5d039e798b589e76f9db5
  | 6, 25 => 0xfab7042cfab00132fa970b5efa5c7d51fa407ab6fa1e55e0fa152de4f9ba6bfdf97d1e85f971c79ef8e35ce1f8de5194f8ce71c0f8c33da4f8a40534f88a61d5f86e98e6f85d38cdf83a78a0f821d21ff813c818f7cfb602f7b39e94f7aa620ff7a7a401f720ee6af71af5e6f6f17fddf6e2eb91f6cbef38f69be126f66aa5d1f641f30df61a9dc8f61a6ac5f60e5294f5ee19f6f5ce449df5b8ad2bf55b3fc5f55a79e4f5216e14f5170febf50dd10ff50128d5f49aef1af497472af496cb4af493232ff48d1ed8f486daccf427506cf3ac8a1cf39aeafff395b4daf38193bef32330cff2ef1263f2b5422df26d34e9f266f3d5f261284cf251f23cf21c5d39
  | 6, 26 => 0xffcd5bcdffc1b3bbff9fc3d0ff995fd2ff63f199ff62afe9fed977edfec8bf2dfebcfa88fe92c84afe675092fe4c734cfe40c84dfe1b79eefe08e54afdff2131fdd0f259fd538b24fd52a7abfcf7cf8afc9d3e49fc7ac8b7fc606629fc194883fb46d7f9fb2895e1faff73f6faefb676fac1ce00
  | 7, 0 => 0x108d6dfb107e9cd91073d4a31064562710550f1f10472cc60f1d4f220ee46b7e0eaedc2b0e7799c10e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb0898f0cd086460ee07fa652907ca88f707b7d8dc072cc772071954df06fc084b06edc88306ac1f16068b88000625450a05fd5b980580a2f7050d062a04d5ab2904c8704804b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0232bda8022cc5a5021bc785020c917501f2afb10143c50100fce9f100f0f7d200d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x20bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee1200fae581fe5ed231fd30aa21face0891f8163731e3e72911e268b4a1dc4750a1d96888e1d793c9f1cbeb3591c9201191c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a44c5b719ffae0b19a03eb418fbccf418723762183566f6182129ae180c4f2217e6a14b177ca58616f4bd9116be2ba416a993be16a299131660a9ab157410cf14ba5037148099ea145da40e145a67be1418f1d313b45aae137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111bc967a119e07e21162bb26110e5d161109cf3b10ba07d310a735d61095f667
  | 7, 2 => 0x2ff722cb2f7ab1342eec600d2eb078632e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2bcf76f72b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a55b8a429a703d029999734299687c8293ab390290b4a5328f9ea3a28d748e828b66c2d28a752cd286c676f2844556e27f476ae27bd9fd727b7a7532783a867271c0af926e9630d26c4925a269d98d625f1c52f255e3d8d2527789824fc49b024de895924b442f72458c7552452cdc42427675d241d4e53241544ca241148c523d2b7b7233e2fb2232a2f9123068a01228477082264100421bdd8fa21bd913e216351582151742e20c46e74
  | 7, 3 => 0x3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c97f3253c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53b2b78583aca590b3ab4eac63a8d9b7c3a8189a33a46a2a23920297239084ce838f8099238ed93633882791f385989453800e7bd37f376e3379f1bc6373fe0343728610b3726a6e336e93c0f3626a5f935ee7aef35c14f9935a0434c35847f2a3542839335092c4e3499b06f33cfe40333c0338b33ab47e9337bd49d32fa1c9832dbd39832d852ca328c7aad3237c454323545cd31fb38f831e189b731d4a15631c9766531b123d5317830773155c7bc30cbe07c30ad9865305e65283058c065302f7f70
  | 7, 4 => 0x4fed32064f161cee4e2b8c134e0075444def34be4d02db804cf333df4ce293504c7f67984c2c42b44c06b8254b238a544b22cbbf4a9d762e4a3abaf44a1f669f4a13515249f6935349f314bd49d7509b49a63be64926913c4913bc09490ff18948f3301948a8625348509f2348476cbe47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f0467a579345ecefed45dd327745bf80f7455ae285453eb0fa45315ed04509764244a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538425f623e42261df341d1bbf641a8a422416bc30e4131bcee40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b4
  | 7, 5 => 0x600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ec0e3c15ea5d7675e4e28745e099f4d5df407db5d3fcaab5d1606c25cf912485cb94f8c5c9d32895c93f7045c64ad2c5c5f41475c5e339a5c49674a5bfab1675ade54f15acdc93c5ac0007d5a9fccc95a2630c359f055ac591f854a58f343c758c48c98584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d53b866f5532813f15283cb5c51f3fa1b51cf165451940cc75153fc53513ad29951362ac950ce331750c8629350b4682e509dca56507949fc505828d05040efe95004196a4ff8981e
  | 7, 6 => 0x720dae277202970771dc8eb771c04099717442d67147ddb070caec66709395f47051442e704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36d2c97716c35b3346c1b06786bd916aa6b528ff76b51130e6a933aa16a7a24be6a4240da6a154a566a108697698ccbd569312ed568d38480689d6acd6899b2cf68085fc3674fca3a673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba3964452b846424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600333f3
  | 7, 7 => 0x8402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff0680a0c4e6804e352d800c08e37fc9e4ab7ed86a567ec4ae837eae52a37e584d187df672ba7dcd5ae67d7db69f7d4d035b7d483bb77ced3f907ce1ccf97cd795267cd087ee7c8343cb7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b6ccb7a7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b922179257756790f0c3278f7d80b78f1e18978ed8fab78e5caf777c869c377a4d5ec7733446677161f997608388a75a50a60758f91987580196f755bad64753e177d74cc0a5b73c9d6b47333f1ae7246ca777220167d
  | 7, 8 => 0x96a2744c961f70ec95fd81019526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df01929ce33c9274261d922d4f2d9224dfdb9186531290ec1f3a90d6153c904ea41b901a8c90900c538b8f8d1c798ee8e5178e2d73338dc45a808d78b3178d69d10f8d5e72bd8cc4b79b8cbe45988ca504ad8c2ce74c8c2983ba8b754cd58b5ee6068b5e8acf8af4ea418a3e9f4289b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f62e2887b401de879233e587271649871cce66868fea9e865812738654e00085a4aeb38583242f856bdd258533794e851cbea085164c9d850f19b084b43a9184a986b684113e8c
  | 7, 9 => 0xa656e7c3a5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda19e916aa1537116a13c7f5ea138e8c2a137a000a0f1c4f4a08bd44aa05598a79fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9d1529409cec116c9cd679fa9cc9eb919cb62c479c71b1e49c467e799c172ec79b2fec0e9b1a73469b13b0519afd85b69ac7edde9ab8b7ce9a8677eb9a2c86ee99eeea2499a208f7997ef51b9949cbf9993a2a0899330d2b98c33da398c0fff498995e8e983672d697b44c86978f8c239716e5d696d76d9f
  | 7, 10 => 0xbc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7b81514b7760c77b74b3e38b74203acb6c4d658b65a9a98b566e058b53e2772b5225dc5b511a1d5b43a8cbdb4368c92b3df80e7b379c6fbb32ec8b4b2c3e744b2601deab151fdb6b0e3d783b0e18d4fb0d55eebb01eb719b01037e0afa94676af2e2725aed4c7cdaec04cbbae9f33ceae7dab5fadbee75dad4c29b9ad1d1593acfc9db3acfa5fb3abd1ce00abadfb45ab0e05ddaaca9169aab824efaaa2ac27a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ad
  | 7, 11 => 0xcc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9f4341ca6dc8b2ca472c2aca3c7572ca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5622e4dc55711b9c54ce7a6c54bd80dc5475b0fc4cc410ec488a302c4421c25c40e18f6c3f5a761c3c4d2fec335ee35c32c5e84c3281db1c3210f03c300d66fc26d7433c2605d6dc25502c8c216fef1c200fca8c18feadcc18aba8dc11f18b5c0913df2c0804dacc0579f48c021465fc003e921bf982cf8bf1e0518be855e35be713df6bdffebbcbdc03678bdb3e450bd8d1813bd87199fbd27e8bbbd1e4c92bca54e74bc7ede10bc434c84
  | 7, 12 => 0xdcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb70b12adb44c7a0db399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d930685ed8e0665fd8d24cefd8b486f5d8af0c8ed74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d57aeb5ed541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed3460116d2cbfd42d29d4c98d295d5b1d1fce127d1f6bef8d1f178f1d1e29dcad1961a81d14559c6d0028e09cfcea77fcfab6502cf48df1fcf14380cced8a4abcec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd10d5fecc743a09
  | 7, 13 => 0xefee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed7d2d17ed750da2ed66da21ec993de7ec8750edec2f8c84ec2db48eebfb57f7ebedbbdfeae4bbcbeaddbe6feadcbe92ea18acbfe97bcb6ae924edcee909a3aee8f85e2ae8e3d4aae8937318e6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae5627e90e4bbaa12e4716d0fe3b8f07de3b4f0e8e3451700e334c597e30e0f1fe27d7739e26bf825e21f8cf5e1c42e7fe1933521e173b94ee16a1d4de15485dbe148ad8ce1470e65e1077c27deee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4
  | 7, 14 => 0xffc22430ffbd0a64ff7b92f2ff63f199fe675092fe40c84dfd980ea3fd53b015fcf7cf8afc7ac8b7fc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa2d8d55fa0265aef9ce9059f9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f7ac38b7f78bea83f76d0a1af6fa4ecdf6a2d07af672b767f62e76c6f59d2901f50128d5f48b452bf42f49e8f2efe03bf2bf0bd8f2b3260af2aa8548f24db3b8f226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf0ac8b34f0a05725f050fcfcf03b6c13f03126f1f002dfd9f0026914
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb29b2fec0e94c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000ffff000033330000333300000f0f00000f0f000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xffff0000f0f00000ffff000000000000ff000000ff000000fafa0000fafa0000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000555500005555
  | 0, 3 => 0x330033007700770033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0f0fffff0000ffff0000ffff
  | 0, 4 => 0x55555500555555005500ff005500ff005500555555555500550055005500550055000000550000003333330033333300330033333333330033003300ff00ff
  | 0, 5 => 0xcc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa000000aa000000770077007700770055ffff0055ffff
  | 0, 6 => 0xff00ff00ff000000ff00ff00f000f000ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc
  | 0, 7 => 0x30303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff
  | 0, 8 => 0x5550555055505550505ffff0f0fffff0505ffff0505ffff0505050555555555050505050f0f0f0f05050505050505050333033303330333030303030f0f0f0f
  | 0, 9 => 0xf0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 10 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c
  | 0, 11 => 0x11111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff
  | 0, 12 => 0x30303030f0f0f0f0303030303030303022aa22aa22aa22aa22222222aaaaaaaa2222222222222222115511551155115511331133113311331111111155555555
  | 0, 13 => 0x333333333333000033333333303030303333333322222222333333330000000033330000ffff0000333300003333000033003300ff00ff003300330033003300
  | 0, 14 => 0x3333ffff3333ffff3333cccc3333cccc33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f333333333333ffff3333333333333333
  | 0, 15 => 0x50505050f0f0f0f0505050505050505044cc44cc44cc44cc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 0 => 0x55555555505050505555555544444444555555550000000055555500555555005555505055555050555544445555444455550000555500005500550055005500
  | 1, 1 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f555555555555ffff55555555555555555555555555550000
  | 1, 2 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f
  | 1, 3 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777777007700770077006666666666666666
  | 1, 4 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88ff88ff88ff88ff88cc88cc88cc88cc88aa88aa88aa88aa
  | 1, 5 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0
  | 1, 6 => 0xaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000a0a00000aaaa000088880000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55
  | 1, 7 => 0xaaaa8888aaaa0000aaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aa
  | 1, 8 => 0xaaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaa8888aaaa8888
  | 1, 9 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88
  | 1, 10 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000
  | 1, 11 => 0xaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 1, 12 => 0xaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaff
  | 1, 13 => 0xbbaabbaabbaabbaabb33bb33bb33bb33babababababababaafafafafafafafafafafafaf0f0f0f0fafaaafaaafaaafaaaeaeaeaeaeaeaeaeaaffaaffaaffaaff
  | 1, 14 => 0xc8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 15 => 0xcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000
  | 2, 0 => 0xcccccccc33333333cccccccc00cc00cccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc00cccccc00cc
  | 2, 1 => 0xcccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000cccccccc88888888cccccccc88880000cccccccc80808080
  | 2, 2 => 0xcccccccccfcfcfcfccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0
  | 2, 3 => 0xccffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccffccccccffccccccccccffffffffccccccccffccffccccccccccdddddddd
  | 2, 4 => 0xe0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555ddccddccddccddccdd55dd55dd55dd55cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcccfcccfcccfcc
  | 2, 5 => 0xeeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ecececececececececcceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaa
  | 2, 6 => 0xeeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00
  | 2, 7 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaa
  | 2, 8 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaa
  | 2, 9 => 0xf0f08080f0f08080f0f05050f0f05050f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000
  | 2, 10 => 0xf0f0f000f0f00000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a000f0f0a000
  | 2, 11 => 0xf0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000
  | 2, 12 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0
  | 2, 13 => 0xf0f0fffff0f0f0f0f0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0ffffffff
  | 2, 14 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f3f30000f3f30000f333f333f333f333f300f300f300f300f0fff0fff0fff0fff0ff0000f0ff0000f0f0fffff0f0ffff
  | 2, 15 => 0xfaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 3, 0 => 0xfafa0000fafa0000fafa0000faaa0000fafa0000f0f00000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaa
  | 3, 1 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaa
  | 3, 2 => 0xfcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0
  | 3, 3 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccf0f00000fcfcccccccccccccfcfc0000fcfc0000fcfc0000f0f00000fcf0fcf0fcf0fcf0
  | 3, 4 => 0xfefe0000fefe0000fefe0000f0f00000feccfeccfeccfeccfeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 5 => 0xff00aa00ff00aa00ff003300ff003300ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefef0f0f0f0fefefefeaaaaaaaa
  | 3, 6 => 0xff00ff00f000f000ff00ff00f0000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00
  | 3, 7 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00
  | 3, 8 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff0cff0cff0cff0cff00ffffff00ffffff00ffff0000ffffff00ffccff00ffccff00ff00ffffffffff00ff00ff0fff0f
  | 3, 9 => 0xff55ff55ff55ff55ff55ff5555555555ff55ff00ff55ff00ff555555ff555555ff550000ff550000ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 3, 10 => 0xffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff80ff80ff80ff80ff55ffffff55ffff
  | 3, 11 => 0xffaaff00ff00ff00ffaaff00aaaa0000ffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 12 => 0xffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaff88ffaaff88ffaaff88ff88ff88ffaaff00ffaaff00ffaaff00ff88ff00
  | 3, 13 => 0xffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaa
  | 3, 14 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffffffaaffffffaaffaaffaaffaaffaaffaaffaaff00
  | 3, 15 => 0xffccffcceecceeccffccffccccccccccffccffccaa88aa88ffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffcceeccffcceecc
  | 4, 0 => 0xffccffccffcc0000ffccffccffc0ffc0ffccffccff88ff88ffccffccff88ff00ffccffccff80ff80ffccffccff00ff00ffccffccfcccfcccffccffccf0c0f0c0
  | 4, 1 => 0xfff00000fff00000fff00000f0f00000ffeeffeeffeeffeeffeeffeeffaaffaaffeeffeeaaaaaaaaffccffccffccffccffccffccffccff00ffccffccffcccccc
  | 4, 2 => 0xfff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 4, 3 => 0xfffafffafffafffafffafffaffaaffaafffafffaf0f0f0f0fffafffaaaaaaaaafffa0000fffa0000fffa0000ffaa0000fffa0000f0f00000fff0fff0fff0fff0
  | 4, 4 => 0xffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcf0f0f0f0
  | 4, 5 => 0xffff0000ffffffffffff0000ffff0f0fffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000
  | 4, 6 => 0xffff8888ffff0000ffff5555ffff5555ffff3333ffff3333ffff0f0fffff0f0fffff0f00ffff0f00ffff0c0cffff0c0cffff0505ffff0505ffff00ffffff00ff
  | 4, 7 => 0xffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffff8888ffff8888
  | 4, 8 => 0xffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 4, 9 => 0xfffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 4, 10 => 0xffffffccffff0000ffffffcc00000000ffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 4, 11 => 0xffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0ffffffccffffffcc
  | 4, 12 => 0xffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88880000
  | 4, 13 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 4, 14 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x25a815853
  | 4, 0, 0 => 0x969d4615154829d75240a49b614454b649d212454b6496a0a5fd494969be6150a496a0561d66496a0a61d46496a0a7694949b60a524b6496a0a75d5a496a0a7c585495a0a75d66496a19829f149b5e152515496a0a75c5c4
  | 4, 0, 1 => 0x96a1a82966495a0a7c549496a0a5252e496a0a75d554969d75241e496a05524b64969e165149496a0a75d59496a0a77149496a0a7845c4969d25253c496a0a61966496a0a75d49496a0a75d58496a0a524264969e2525154
  | 4, 0, 2 => 0x8adfc7c566496a0a525304969e152533496a0a785494969e1659494969e152535496a0a75d52488a077c566496a0a524284829e15240a4959f57c5664969d45253c4969f778549496a2d81590496a0a791494969e0525154
  | 4, 0, 3 => 0x9be13454b6496a1b82946496a04524b6496a0a5f5494969e15241e496a0a78d494
  | 5, 0, 0 => 0x25a8b60d7516650025a91e0a75d6650025a829be524c050025a961f57c56650025a6f97d5251559be5a6f987454da60025a6f9524549350022d751665040a50025a6f9853687050025a8b5be454ab50025a829f15c01850025a8b5be4549650025a8b5d25993c50022d6cd66454da50025a949d75991550025a8b60a75d495
  | 5, 0, 1 => 0x25a8b60a7b56650025a8b60a7c56050022d829663780a50025a8b5815981e50026b6f949414b650025a829f11501850025a8b60a7716650025a75dbe4545c50025a6f9494ecb650025a829d7524da50025a6f957454b650025a9520a75d6650025a8b60a6045450025a6f9152d85c50025a91a0a7c56650025a86dbe519155
  | 5, 0, 2 => 0x1be61d152a00a50025a6f949428b650025a6e949454b650025a6f9153005c50025a8b5d75981e50025a8b605598b650022d829660900a5002656f949454b350025a6f9492d81e50025a5251524c3850025a8b61f8294650025a8b60a7c59050025a8b6217c54750025a8b60a75c5450025a8b5d45994150025a7c566078185
  | 5, 0, 3 => 0x1be615153680a50025a8b60a6456650025a8b604598da50025a8b60a7c96650025a829e15994950025a6f966454bb50025a8b5664d42450025a8b60a7c45c50025a8b5be5989850025a8b60a580da50025a8b60a598de50025a8b545454da50025a6f950454b650025a8b5be598a450025a865f16f91550025a8b5d4525415
  | 5, 0, 4 => 0x1be524b61c00a50025a865be454da50025a8b5f87c56650025a769be5251550025a6f9874549750025a8b60a5982450026d6f949454b650025a8b60a7c16650025a8fe0a75d6650025a829be5249350025a8b5663687850025a815663681850025a6f949454c950025a8b60a5992e50025a7c5be6151550025a94a0a524da5
  | 5, 0, 5 => 0x25a6f99d3c8b650025a8b5e05991550025a6f985454da50025a6f954454bf50025a6f987454d15002568b60a7c56650025a8b60a5242450025a8b5d45045450025a8b5665042950026f8b613454da50025a8b6017a96650025a8b60a6916650025a525153103850025a6f987454a850025a9560a75d6650025a8b6087bd665
  | 5, 0, 6 => 0x25a6f99c454b650025a829be524c450025a6f9494548f50025a6f9492d87050025a6f94f454b650025a6f949454c850025a6f9875191550025a6f91524c5c50025a8b5f77856650025a8b60a7c55a50025a8b5be6410a50025a829e15251550025a8ae0a7c56650025a829493683350025a75149454b650025a8b60a791665
  | 5, 0, 7 => 0x25a6f9494542a50025a6f954454b650025a6f999454b650025a8a5e15991550025a6f949454c250025a8b5663681f50025a8b60a76d66500256829be524da50025a8b5d45993c50025a8b602598cf50025a6f9845251550025a8b5fd7c56650025a77d49454b650025a75dbe524705002758b60a7956650025a6f966454925
  | 5, 0, 8 => 0x25a8b6007c56650026d8b60a524da50025a6f97f5251550022d829664c80a50025a6f9493007050025a8b6067c56650025a8b5660901e500266969be6151550025a6f987575155002668b605598ca50022d829d95980a50025a6f949454be50025a8b5153685d50025a8b60a7bd6650026d8b60a598da50025a8b60a150245
  | 5, 0, 9 => 0x25a8a60a598b650025a6f957454c650025a6f949454bf50025a599153683d50025a8b6055988950025a5251531c3850027888a0a7c56650025a839be454b650025a549152d83850025a524b60e02e50025a8b5d46411550025a8b60a5f96650025a6b566454da50025a8b60a7c56150025a6f9663687650025a6f9153105c5
  | 5, 0, 10 => 0x22d6f9663687450025a829493e8b650025a8b60a7b1665001d76f9494540a5001be599153681a50022d829e15980a5002567d5be598da50025a8b60a5993250025a6f99b524b650025a8aa0a7c56650025a8b60a5982350025a8b6087c5665002768b5fc7c5665001be525152d80a50025a8b60a7656650025a8b60a5f9495
  | 5, 0, 11 => 0x25a8b5e16596650025a829be524c750025a829815981850025a9620a75d6650025a8b60a5253250025a8b5e15993550025a6f94c454da50000096a0a75d4940025a829be548b650025a8b60a7654959825a8b5be5993c60025a8b603598da50025a8b60a5982850025a759be5251550022d7c5664d40a50025a78549454385
  | 5, 0, 12 => 0x25a8b5f15993550025a89a0a7c56650025a829e16f94950025a6f9494549150025a785495091550025a75dbe5251550025a8b5e15993350025a75dbe5611550025a8b60a7856650025a6f94924c705001be525153000a50025a8b5f16956650025a8aa0a598da50025a6f949454b650025a6f9494542650022d829f15980a5
  | 5, 0, 13 => 0x25a8b60a5992f50026d8b614454da50025a8b60a7854950025a8b60a79d6650025a829492d83859be5a6f987454b660025a8b60a7756650025a6f9494d9155002748b612454da50025a78549454ad50022281dbe598da50025a6f9865991550025a829d75981850025a8b60a5982750025a6f9152a04550022d829f15240a5
  | 5, 0, 14 => 0x25a8b5d95981e50025a6f949454c050025a8b60a5993050025a8b6097c56650025a8b61e8296650025a8b5d45993f50025a6f91531c5c50025a8b60a4c85450025a8b6055993e50025a8b60a7c56650025a6f9494f09d500263969be61d1550025a8b5f15253550025a86e0a7c56650025a8b60a7645450022d6f9664548d5
  | 5, 0, 15 => 0x25a8b60a78d6650025a75dbe5651550025a771be5251550025a6f949454c550025a82949508b650025a829c4524da50025a785be4545c5969be61d152a08960025a829e1524da50025a8b60a7c54950025a6f9493107050025a88a0a7c54950025a8b60a7c55850025a8b5664c81e50025a78549454af50025a8b60a599405
  | 5, 1, 0 => 0x25a6f98b5251550025a8b5e15981e50025a751665041850022b7f1be598da5002226e966444da50025a8b5f14d45450027494e16454da50025a8b60a7c5705001be5251524c0a50025a8b60a7a16650022d7c5660780a50025a8b60a7845450025a949f15251550025a454b61703850022d829f11500a50025a6f951454b65
  | 5, 1, 1 => 0x25a8b5f15981e50025a829f25981850025a8b6056496650025a849be454b650025a8b60a6494650025a829be2d85c50025a8b60a7c55950025a75dbe5551550025a8b60a7c454500274969e15251550025a9520a7c54950025a8b604598b650025a8b60a5f56650025a91e0a7c54950025a8b5d45993d50025a8b605598ca5
  | 5, 1, 2 => 0x25a8b5f15241e50025a6f985454b650025a729be524b650025a8b60a5986250025a94e0a7c56650025a6f9494ecda50025a6f949454b45001be525153100a50025a8b616829f150025a8b6057c56650025a6f994524b650022d815663680a50025a6f949454b550025a6f9494b91550026f6f948454b650025a6f949454935
  | 5, 1, 3 => 0x2236f966454da50025a6f94931c7050025a791be5251559865a8b5be5993c60025a85142454b650025a61d152a03850025a8b5663ecda50025a869be5991550027496a0a524b650025a829f161d6650025a8b5be3d8da50025a8b60a7c55550025a8b60a7c44e50025a6f9522d87050025a6f9854549f50025a82966090185
  | 5, 1, 4 => 0x25a8b5f11501e50025a6f949454c65002566f949454da50025a779be5251550025a8b60a7696650025a8b605524da50025a785be5247050025a6f949430b650025a615153683850022d599153683b50025a6f9494549050025a6f949454c450022d6f96641cda50025a6f949454bc50025a8b605598da50025a829d7599495
  | 5, 1, 5 => 0x25a8b5be3687a50025a8b6055994150025a525150e02a50022d6f966454cc50025a7ddbe524b650025a829d75251559be5a6f985454da60025a829be614da50025a785ac5251550025a8b60a7c56250025a6f949424b650025a6f949444b650025a6f987454a650025a741be5251550025a829be61ca850025a524b61c0385
  | 5, 1, 6 => 0x25a6f949454c35001be5251531c0a50025a8b5d45993e50025a8b5f15986150025a84d49454b650025a6f9875990a50025a8b6053685450025a6f94942cb650025a8b60a7a56650025a8b6017c56650025a829be524c850025a7f9be524b650025a6f9494e91550025a6f949454c150025a8b620829f15001be549152d80a5
  | 5, 1, 7 => 0x25a6f9494542850025a829664c81850025a6f952454b650025a6f9492d82e50025a6f9a6454da50025a829ac524b650025a899be63d1550025a6f985454b550025a829d9598185001e16f9494540a50025a8b6077c56650025a77d49454da50025a8b60c8296650025a8b60a7c5a25001be525152dc0a5002666f985454ca5
  | 5, 1, 8 => 0x2746c949454b650025a8b60a7a96650022d829815980a50025a80949454b650025a6f9152d85a50025a6f989454b650025a6f8b61c05c50025a6f949454c750025a93a0a7c54950025a8b60a7b96650025a75dbe5491550025a6dd49454b6500149454b60e00a50025a8b60a5fd6650025a6f9153685b50000096a0a785494
  | 5, 1, 9 => 0x25a6f985454a850025a525152d83850020a6f9492d80a50025a6f966404da50025a829e1598185002708b60a7c55b50025a751875991550025a8b60a5992850025a785be5251550020a7c5660600a50025a6f949454b750025a8b566454b050025a6f949454bd50025a785495111550025a8b61d829f150025a6f985454895
  | 5, 1, 10 => 0x25a829f15981850025a6f9494c11550025a6f996524b650025a8b60a5984750025a829e1524b650025a6f985454d150025a6f9494d4b650025a8b5e25991550025a8b60a6056650025a9620a7c54950025a8b5ff7c56650025a8b60a7c55250025a75d494543850025a6d949454b650025a7c5664d41850022d829d75980a5
  | 5, 1, 11 => 0x25a78dbe5251550025a829f15241850025a525153003850025a8b60a75d6650025a88a0a75d6650025a6f9494ccb650025a8b60c8156650025a829be524b650025a74949454b650025a6f9153684650025a8b60a6054950025a8b60a5982650025a82949510b650025a8a60a524da50022d6f9153685650025a8b566454945
  | 5, 1, 12 => 0x25a829f175d4950025a8b5d45985f50025a6f9872a07050022d6f95c454da50025a95e0a7c56650025a6f9494f09f50025a829d76f94950025a829f1524b65001be454b61700a5
  | 6, 0, 0 => 0x25a6f949454b627580096a2d7f9e66f9666002768b5fc6f966369800969be64949454b660025a8b5f1599150e180096a2d6dd66454da60022d829f16f96602980099a2d6f9663287060025a829663e8da06180096a2d6f9815251560025a8fdbe598b61c180096a2d829be5988160025a8b5be599152d98008b566454da0e00a60025a8b5be5991509980096a2d6f966454d06
  | 6, 0, 1 => 0x25a8b5be5991524580096a2d829d9598da60025a8b5d76f96645580096a2275dbe5991560025a8b618605444558006f949454da0600a60026b8b5be5993e41580096a2d829b0598da60025a8b60a6b14936980096a2d6f966454ed60025a8b5be454eb36980096a2d821be598da60025a8b5be640da1c180096a2d6f96624c7060022d6f966454c002980096a2d6f966454ce6
  | 6, 0, 2 => 0x25a7c5be525152d98009d22d6c966454da60025a8b6025991536980096a2d6f966454e96002668b5be6396645580096a0a6f9662d81860025a8b5be454d6151a5a8b6226f966454e770025a919be5511536980096a2d829f1598ca60025a8b5be5491536980096a2d6f9493682e60025a8b5ef6e966455800969f16f9494541860025a8b60a785be5998006f949454da2d80a6
  | 6, 0, 3 => 0x25a8b5be6556636980096a226f949454b660025a8b5f16f9664d58008b549454da0e00a60025a8b5f76f8da151a6e96a2d82966454da70025a6f966454da11580096a2d6f9663686d60025a8b5be454ea15180096a2d6f949454d060025a8b5be561152d980096a2d829664c8da60025a961be5251536980096a26599153683860022d6f9664d4da02980096a2d6f9661c0246
  | 6, 0, 4 => 0x25a8b618511152d980096a2d6f8da1c05c60025a8b5f16f99659980096a2d6b966454da60025a6f9a3525152d9800969f175dbe5251560025a8b60a598b60e18008b5be659663680a600000969be454b617140096a2d7c5494543860025a8b5be5993645580096a2d6dd49454da60025a8b5d45991522580096a2d78566454ad60025a8b5be5991532d80096a2d6f949454b66
  | 6, 0, 5 => 0x25a95166454da0f980096a2d829f15994460025a8b5be454da16980096a2d599153a02b60025a8b5be625153698008b5be454b61500a60025a6f992454a806180096a2d81566454da60025a8b5be599384558008b60a599443680a60025a6f966454da06180096a2d7f9be3685460025a8b5d76f94945580096a2d6f9664908960025a8b5be54d1536980096a4b6f949454da6
  | 6, 0, 6 => 0x25a8b5be5993e4298009ae2d7f1be598da60025a8b60a7c59259980096a2d599153683860025a8b6186dd153698008b5f1599152bc0a60022d829be598da029a7396a2d82966454da7001be5c1153681802980096a2d6f9664f09d60025a8b5be598891c18009d22d6c949454da60025a8b5cf6f96645580096a54829ac598da60025a8b6106f91536980096a2d80949454da6
  | 6, 0, 7 => 0x25a8b5c55991536980096a2d6f970454b660025a6f958454da06180096a2d6d966454da60025a8b5be6956636980096a2d6f966454e260025a8d9be5991520580096a2d6f966454c060025a8b5f173d6645580096a2d6f966454e560025a8b60a598da17980096a2d829f16f96660025a8b5be599152a980096a2d649152a03860025a7c5be5c115061800969be5d566368706
  | 6, 0, 8 => 0x25a8c5be5991536980096a576f966454da60025a8b5ba598da1c180096a467c5be5991560025a8b60a7c5663f1800969be52515368b660025a8b5bb59915369800969be454da1704e60000096a2d7516650540096a2d725be598da60025a8d1be454da13980096a4775dbe5991560025a6f949454da061800919be599153680a60025a8b5e1599152bd8008b60a7c5663680a6
  | 6, 0, 9 => 0x25a86144454da06180096a537f9be598da60025a8b566454a90e18008b5be63d664540a60025a8b558454da0e180096a2d6f9664d4da60025a8b5be598c41c180096a2d88a0a7c56660025a8e9be5991536980096a26829be598da60025a8b5be524891c180096a5475dbe5991560025a8b6167f9be36980096a2d6f9814545460025a829663683806180096a2d73dbe525156
  | 6, 0, 10 => 0x2748b5e66c966455800969d76f949454da60025a8b60a7c5be52580096a2d829f168d666002638b5be5991532980096a2d829ac36854600278889be5991522580096a2d829c4598da6969be61d66454da225c0097e2d6f9664548560025a91dbe525152d980096a2d525153683860025a88949454da0e18008b60a6f9493680a60025a8b60a78566369800969be62966454b66
  | 6, 0, 11 => 0x25a8b60a599443698009c25a6f949454b660022d6f966454de02980096a2d6f8da1502e60025a8b5b652515369800969f16f9151501860025a8b5f15993536980096a546f949454b660026f889be5991536980096a2d771be5991560025a8b5be6596636980096a2d52d153683860025a8b5be525153018006f915368540600a60025a8b5be5991531580096a2d6f9664f89f6
  | 6, 0, 12 => 0x25a8b5be598d11c180096a2d7c5151503860025a8b5be5253536980096a2d6dd153685460025a8b5ac598da07980096a2d829ca598da60025a8b5d2599153698008b5be5991533c0a60025a8b5be598da1cd80096a2d6f966454e160025a8b60a7556636980096a2d6f9152d85460025a8b60a7f1f159980096a2d7c5be5811560022d454da15038029800969be64185454da6
  | 6, 0, 13 => 0x25a8b5be635152a180096a2d7b5be5991560025a8b5be55915369800969be59952454b660025a8b5f1599152bd80096a2d829be598da60025a8b5bd5991536980096a528b5f15991560025a6f9664549320580096a2d6f96645486600278889ba59915369800969be5c1153681860025a6f98a525152d9800969c36f966454da60025a799be5991506180096a406f966454da6
  | 6, 0, 14 => 0x25a8b5be454da0c980096a2d6f992454a660022d6f990454da0298008b5be5991524c0a60025a8b5f15f16645580096a2d7c5b45991560026f889be5251536980096a2d6f996524da60025a8b5be5911536980096a2d75dbe4545460025a8f9be599152d980096a276f966454da60025a8b5be59933369800969be63549454da60025a8b60a6f9922a18008fdbe599152d80a6
  | 6, 0, 15 => 0x25a8b60a598fc36980096a2d829f1598da60025a8b5be598da08580096a2d6f966454ef6002748b5b2454da15180096a2d87dbe5191560025a8b5f16f99045580096a2d5c1153683860025a8b602598ff36980096a2d809153685460025a8b5be454e9151a6296a2d6f949454da70025a8b5be5991533580096a2d799664543860025a8b6096f96636980096a2d6f982454da6
  | 6, 1, 0 => 0x25a8b5be5991521d80096a2d829be560da60022d6f966454240298008b5be5991537c0560025a8b5be59915355800969be599152d81360025a8b566224380b980096a2d6f98b5991560025a8b5be5991520d80096a2d835be598b160025a8b60a5995f36980096a2d6f966454dc60025a6f9665251531d80096a2d86196510da60025a8b60a5254436980096a466f966454da6
  | 6, 1, 1 => 0x25a9522d829f159980096a2d859b7454da60025a8b5be598f018d80096a536f966454b660025a91d49454da0e180096a2d7c549454af60025a8b60a6f94936980096a22829be524da60025a8b6166f9152d980096a2d6f966428ca60025a911be5251536980096a2d829c7598da60025a6f949454da02d80096a2d6f98f5991560025a91e2d829f1599800969be52515368c06
  | 6, 1, 2 => 0x25a8b5cf6f9151518008b5be454da1700a60027096a2d829f15998009d25a8b5e159915600270969be61d1536980096a2d70166454da60025a95149454da0e18009ae2d7c5be5990560000096a2d829660914008b5be5a1153680760025a91dbe5251530180096a2d6f966454ba60025a8b5be5891136980096a266f966454b560025a6f9153685406180096a2d829664b4da6
  | 6, 1, 3 => 0x22d829be368540298009d65a8b60a7c566600266969be525152d980096a546b16645489600000969be61d152a140096a2d7c5be4545c60025a8b5be599151818009862d6f966414da60025a6f949505152d980096a2d6f960454da60025a8b5be5991537980096a466f949454da60025a8b5be22470151800969be525153681660025a8b60a7c54936980096a2d8620a510da6
  | 6, 1, 4 => 0x25a8b5be454c015180096a2d6f98f52515696a22829f56f966369c0096a2d829f17956660025a8b566454da0e58009d2536c966454da60025a8b60d829f15998008b5be599152240a60025a8b60a7c5be15180096a2d6f966454cf60025a8b5f26f9664558009d22d859b2454da60025a785be5994945580096a476f9663fcb660025a6f949368701a980096a2d454da150386
  | 6, 1, 5 => 0x25a8b5be5b11536980099a2d6f966454ca60025a949be52515369800969be61d66454b660025a8b5be599152e180096a2d6f9915991560025a8b5be5993e1c180096a2d6f962454d660025a8b5c5454da15180096a3f6f966454b660025a8b5be555152d980096a2d751663687060025a8edbe599152d980096a2d598700e02b60025a8b5d45994127d80096a2d6f9152d84e6
  | 6, 1, 6 => 0x25a859be454da06180096a2d6f9663687160025a8b60a6bd6636980096a2d829be5c0da60025a8b5be599152d5800969be61d664549f60025a8b60a799be5998008b5be598da0780a60025a8b5be5992e45580096966525152d83860025a8b5ca598da1a180096a2d6f990454da60025a8b5be6496642980096a2d6f9664549360025a8b5be599412c580096a2d6f9a3430da6
  | 6, 1, 7 => 0x25a8e5be599152d980096a2d6f949454cf60025a8b566418da0e18008b5be5990a3680a60022d6e966454da02980096a266f9664548969865a8b5be599152d9c0096a2d6f9a2430da60025a599152243806180096a3f75dbe59915600000969be6151536940096a2d871be5991560025a8b5f16f966079800969be6c949454b660025a8b5be4d4da15180096a2d829663e8896
  | 6, 1, 8 => 0x25a8b5ca6f9662d980096a47829be524da60025a8b5d96f9661c18008bdbe599153680960025a8b616454da0e1800969be52515414b660025a8b5be5993b36980096a2d6f966454b460025a8b5f16f96642980096a2d6f9963685460025a8b5f16e9664558008b5be599153100a60025a8b5be599150918008b5be525152240a60025a8b5f06f9664558009d22d599153683c6
  | 6, 1, 9 => 0x25a8b5be599321c180096a2d6f966444d660025a9520a6f94936980096a2d6f96639c7069d25a8b60a52515369c0096a2d6f9494549360025a8b60a510da15180096a366f949454da60026b8b5be5990536980096a5575dbe599156002668b5be52515329800969be61d49454b660025a8b572454da0c580096a3f6f949454b660025a8b60a6c56636980096a5359915368386
  | 6, 1, 10 => 0x25a91d663fcda0e180096a2d6f957454da699e5a8b5be52515369c0096a2d7c5152bc5460025a8b5be5994126980096a2d829be36854600000969be524b61c1400969be555153681860027596a2d8296636980099a5a8b60a7c56660025a8b5d86f966455800969be454da1381860025a8b5be454da17180096a226f9153685c60025a8b60a7c56650580096a2d6f9a4599156
  | 6, 1, 11 => 0x25a8b5be5e16645580096a2d5551536838600278889be598da1c180096a2d6f98a454a66002226f966454da0018009d25a8b60a598b660025a6f949454da03980096a476f9663fcc060025a8b566510da07980096a2d454da1383860022d6f966454d10298008b5be599193680a60025a8b5be5991522580096a2d6f96646cda60025a8b5be5251509180096a2d59915368696
  | 6, 1, 12 => 0x25a8b60a7c5b2599800969be599153680c60025a8b5be598c71c180096a0a6f966524b660025a8b5e46f96645580096a2d74d66454da60025a8b5be555153018008b5be599053680360025a8b5d45991532980096a466f9663fcda60025a8b5ca598da07980096a466f9153685460025a8b60a7c4da15180096987599153683860026b8b5be52505369800969be5d566454da6
  | 6, 1, 13 => 0x25a8b5be599152f180096a2d829f15990560025a8b5be5990a36980096a2d6f9584548960025a8b5ba5991536980096a266f966454d160025a8b60a598da00580096a2d829c73685460025a6f96d454da06180096a2d6f921454da60025a829be5988906180096a2d6f98f4545460025a729be598da06180096a2d6f98c454b660025a6f949454da0cd80096a2d6f9663681e6
  | 6, 1, 14 => 0x25a8b5be598da1b980096a2d85a0a6f8da6002708b5be681153698008b5f16f9661c00a60025a8fe2d829f1599800969be525153689360025a8b5be68cf42d980096a2d6f966454c460025a8b5f1598da07980096a2d815be598da60025a8b5be598811c180096a256f949454da60025a8b5be5251522580096a226f9494548960025a8b5be598da1f580096a2d6f9664d0da6
  | 6, 1, 15 => 0x25a8b5b75990c36980096a2d6f9493681e60025a8b60a7c56651d80099a5a8b5be6411560025a8b6185111522580096a2d6f966430b660025a6f966474da04980096a2d82dbe5991560025a8b60a598890e1800969be52537454da60025a94e0a6f96636980096a2d72966368386002708b5be56d0c36980096a2d6f962454b660025a8b5be5991524180096a2c6f966454da6
  | 6, 2, 0 => 0x25a8b5be5982e0ad80096a2d779be5991560025a8b566454da26580096a2d751925991560025a899be56d15369800969be599153686b60025a8b61451115369800969be598b61c0186002758b5e56f9664558008b5be454891500a60027496a0a598da06180096a558b60a7c56660025a91dbe454da17180096a2d6f91533c5460025a8b5e16f9661c180096a2d6f915368436
  | 6, 2, 1 => 0x25a8b5be5991534580096a2d829815991560025a8b5be5991936980096a2d6f949454c460025a8b5be5991512980099a2d6f9153285460025a8b5be5989f17d80096a2d6f966454c660025a8fdbe454b615180095a2d6f966454da60025a8b5be5250a3698009e25a6f949454b660025a8b60a598e836980096a2d6f966458da60025a951be454da17180096a2d6e949454da6
  | 6, 2, 2 => 0x25a8b5d06f96645580096a2d6f950454da60025a829be61d663698008b5be5993e4540a60025a6f966454da03d80096a2d6f966454d460025a8b5be5992036980096a2d76dbe5991560025a8b5f15991f4558008b5d4599153680a60025a8b5662d8700e180096a2d829be554da60025a8b5be5ad153698008b566454380ac0a60025a8b5be4549315180096a2d829be3684e6
  | 6, 2, 3 => 0x25a8b5be598da0c180096a2d6f9664acda60025a8b60a598da0b980096a0a7c5664541860025a6f9a33d0da06180096a477d5be598da696a2d75166454da269c0096a2d832025991560025a8adbe5991536980096a2d82966438da60025a8b5be5c11522580096a2d6f966444b660025a8b5be5dd6645580096a2d7c5d459915600265969be525152d980096a2d6f96645cda6
  | 6, 2, 4 => 0x25a8b5663d4da0e180096a54765ac5991560025a6f966454b61718009962d6f966454ca60022d6f9665049f02980096a346f966454b660026b8b5be598da1d5800969be598ff3680e60025a8b5be599092d980096a2d599153683660025a8b5be56915369800969be525152d8b360025a6f962454da06180096a546b1663687060026d8b5be5991536980096a2d6f915150246
  | 6, 2, 5 => 0x25a8b562454da0e18009c22d6f98e454da60025a951ba5991536980096a2d6f9663687260022d765be5991502980096a2d7c5be5987060025a8b5be598da08980096a2d68cf43683860025a8b5e16b16645580096a476f9494548960025a8b5be5251534580096a2d6f9664542d60026b8b5be414da15180096a2d7bdbe5991560022d6f96636870029800969be5990c368186
  | 6, 2, 6 => 0x25a8b5f76f9662d980099a2d795be5991560025a8b5be599003698008b5be599324540a60025a8b60a75d664558008b5be5991539c0a60025a8b5b95991536980096a2d5990c3683860025a8b5ea6dd6645580096a2d835be5989f60025a951be52515225800969be599153681960025a8b566454a00e180096a0a6f949454b660025a929be52515369800969be525152d8a66
  | 6, 2, 7 => 0x25a6f949454b617180096a2d6f9665050a60025a899be598da1c18009e25a8b60a7c5666000006f949454b602940096966368700e01860025a8b5be45489151800969be5c149454da60026d8b5be52515369800969be599150ac1860025a6f949454da3118000025a8b60a7656650025a8b5be689152d980096a2d599150e02a60025a8b5be68d47369800969be5253c454b66
  | 6, 2, 8 => 0x25a951ac5991531d80096966454e70e01860025a8b5d45991536980096a2d6f8da1501e60025a8b566454380ad80096a2d829664c8fa60025a8b60a6f96632180096a2d7c5be5247060025a8b5be5f96645580096a2d7f9be598b660025a8b5be5993a4558000025a8b60a5993250025a8b5be599153058008b5be524da1c00a60025a6f966444da061800969be525153686a6
  | 6, 2, 9 => 0x2708b5be454da15d80096a3f6f9664549360025a8b5ba454da1518008b5be5991531c0a60025a8b5be5b91536980096a2d829f1598b160025a5c566454da0e180096a2d6f99d3d0da60025a8b566444da0e18009e2227c5be5991560025a8b5be68cda1ed80096a2d809a2454da60025a8b60a598da1e580096a2d7e5be598da60025a8b5cd6f96645580096a2d6f9664f9156
  | 6, 2, 10 => 0x278945be599153698008b5be599153280460025a8b6166f91522580096a2d6f9663687060025a94dbe55d1536980096a2d6f966454c360025a8b5be5994127d8009d22d7f9b2598da60025a6f966454d606180096a2d6f9223684b60025a8b5be454c415180096a4e6f949454b660025a8b566368a10e1800969be525152d80a60025a8b5be5992436980096a2d6f90a368546
  | 6, 2, 11 => 0x25a8b5be5253e45580096a2d75149454da60025a8b60a6f96236980096a2d6f9664548c60025a8b5d96f96645580096a2d525150e02b60025c96a2d82966369800969be689153681860025a8b5be674f2369800969be525153680d60025a94dbe5991522580096a2d6f97e5251560025a8b5be648a81c180096a296f966454b660025a7ddbe598da0618008b5be599152040a6
  | 6, 2, 12 => 0x8b60a7c566029400969fe6f9663681860025a8b60a5988920180096a2d6f9664548260025a8b5f7598da0e180096a2d77d66454da60025a8b5be5993245580096a326f966454da60025a8b5be5991539d80096a2a7c5be5991560025a8b5be5991508d8008b5be599152dc0a60025a8b5be5990d36980096a2d6f96644cda60025a8b566454d60e1800969be52548454b66
  | 6, 2, 13 => 0x25a8b5be454da14580096a2d6f9664544460025a8b5ec6f96645580096a2d6f9583687060025a8b60a598f136980096a2d6f9153684060025a91dbe598ff2258000025a6f949454b650025a8b5be454d11518006f966454b60600a60025a8b5be5851536980096a2d599153682060025a8b60a6b1662d980096a2d689153683860022d785be5991502980096a2d6f966454886
  | 6, 2, 14 => 0x25a8b620829be36980096a2d6f9554548960025a8b5f1598380b98009c22d6f95b454b660025a8b5be524da1c180096a226f9493687060025a8b5be4548913980096a536e966454da60025a8b566454da0dd80096a2d6f9203685460025a6f949454fa2d980096a2d6f9662d82e60025a8b5be53d153698008b566368380b80a60025a8b5be5254127d80096a2d829663e0da6
  | 6, 2, 15 => 0x25a8b61782966369a6f96a2d6f992454da700000969d76f9494554009e2226f966454da60025a829be598e70618008b566454b60e00a60025a8b5be6711536980096a2d6f966454e66002708b5b756d1536980096a2d765be5251560025a8b60a6f9660ad800969be61d664548960025a6f966454e40618000025a8b60a7856650025a8b5fe598da0e180096a2d6f966454286
  | 6, 3, 0 => 0x25a8b5be598da18580096a2d6f966454c760025a93a2d829f159980096a346f9152d85460025a8b573598da1c180096a2d6f9494c91560025a8b6016f96636980096a2d829f15980a60025a851be525152d980096a2d6f949454e760000096a2d7c5664d540096a2d861443687060025a8b5b7599152d980099a5a8b605598da60025a8b5be598ee3698009d22d829fc598da6
  | 6, 3, 1 => 0x25a8b5d45994145580096a376f966454da60025a8b5ca6f96622580096a2d6f9664548160025a94dbe599153198009d22d6c966454b660025a8b602599152d980096a466f966444da60025a8b5be549152d980096a547c5ac5991560025a6f9815991506180096a2d7c5be1c05460025a6f96f454da061800951ac599153680a60025a93949454da0e18008b5be368701500a6
  | 6, 3, 2 => 0x25a8b5e66f9661c180096a2a6f966454da60025a8b581599150e180096a2d829be598d660025a6f95b525152d98009e2226f949454da69d25a8b60a7f166369c0096a2d6f166454da60025a8b5be5511536980096a2d6f966454bd60025a6f949454da13980096a2d785665111560025a8b5be6651536980096a0a6b1663681860025a6f966454da05d8008b5f16f9664540a6
  | 6, 3, 3 => 0x25a8b5e16f96645580096a2d829be688da60025a8b5be5d1663698000025a8b60a7c56650022d829663e8da0298009c1be56d153681860025a8b5be454da19d80096a2d6f949454c760025a8b5be599152dd800969be598da0b81860025a8b5be5611531d80096a2d6f9703687060022d6f95b454da00980096a2d6f966454b960025a8b5be6a515369800969be61d66454a86
  | 6, 3, 4 => 0x25a8b566368380b980096a2d6f970454e760025a8b5d4454da151800969f1599150e01860025a6dd66454da06180096a2d72dbe5991560025a8e1be5251536980096a2d454540e02b6002266f966454da02980096a2d829f1598fa60025a6f966454b6041800969be599152d818600166454da0e0180298008b5b2599153680160025a8b6076f96636980096a2d59915368296
  | 6, 3, 5 => 0x25a8b566454b60e1800969d76f9664541860025a8b5be5991509d8008b60a6f9662d80a60025a91dbe598da1dd80096a466f9a2454da60025a8b5be454da1658008b5f16f9494540a60025a8b5be525152058009c22d56d153683860027496a2d8296622580096a476f9493687060025a8b621829f159980096a2d6f93e45454600000969be5251530140096a267c5be599156
  | 6, 3, 6 => 0x25a8b5e16f9494558000025a8b60a7c54950025a8b5be5049f15180096a2d79dbe5991560025a8b5c86f966369800969be54915368b660025a6f949454b60e180096a2d6f996605666002746c966454da06180096a02599153681860025a8b5dd6f96645580096a466f966454bf60025a6f952454da061800969be61566454da60025a891be5251536980096a546f949368706
  | 6, 3, 7 => 0x25a9622d829f159980096a2d549153683860025a86df16f96645580096a2d524da0e02e60025d8b5be454da14980096a2d829815994460025a8b5d96f91515180096a2d6f9664bd1560025a8b5be5991522d80096a546b166454da60025a8b5d7599150e1800969be525152d81860025a93a0a6f94936980096a2d70966454da60025a8b5be36870151800969be5991539c116
  | 6, 3, 8 => 0x25a8b60a785662d980096a2d6f9324545460025a6f949454da31d80096a326f9153685460025a8b5be454e715180096a2d7c5be5991560025a8b5be5991538d800969be525152d89f6002786f966454da06d80096a2d829f15995b60022d6f992454a802980096a2d6f9664d4b660025a8b5be589152258008b5be599153680a60025a8b60e6f91536980096a2d6f9a33d0896
  | 6, 3, 9 => 0x25a8b5be59915195800969cf6f9664541860025a8b60a7d5f159980096a2d6f996598b660025a8b61e6f96645580096a2d6f9153685360025a8b5be3d0da0fd8009722d599153683560025a8b60a6f981599800969be599492d87060025a8b5be5990c22580096a2d5991532c3860025a8b5be6216645580096a2d525152d83860025a8b5be5993145580096a2d6f99b598da6
  | 6, 3, 10 => 0x25a8b60a599442d980096a2d7cd66454da60025a8b6298296636980096966454da0e01860025a951ac5251536980096a2d6f9665011560020a6f9663681802980096a2d6f94e45489698a5a8b5be599152d9c0096a2d829663683e60025a8b60a598fa36980096a546b158454da60025a6f9662247006180096a2d6f94d3687060025a8b60a7c56607980096a2d6f9664c1156
  | 6, 3, 11 => 0x25a8b5f16f958455a6f96a2d6f98a454da70025a8b5cf599150e18008b5be525153680a60025a8b5f47c566455800969be59915300186002226f949454da02980096a2d859be3687060025a6f966454e50618009e2226f9153685460025a8b5ba5891536980096a0a7c5be5981860022d6f958454da02980096a546f949454c760025a8b60a5991509180096a266f966454da6
  | 6, 3, 12 => 0x25a8b5be5991122580096a2d59915368a260025a785be5251536980096a2d829b5598da60025a8b60a6f9662d98008b60a598da0e00a60025a8b5be454c715180096a2d6f9885251560025a8b5be66d49369800969be5c1152d81860025a8b5f16f94945580096a227c5be5251560025a8b566224700e180096a536f966368706002708b60a6f95b36980096a2d74966454b66
  | 6, 3, 13 => 0x25a8b5e36f96645580096a2d829493e8da60025a8b60a7c566061800969be599353681860025a8b6187c54445580096a2d599153003860025a6f949509152d980096a496f966454da60022d86144454da02980096a2d829f15983860025a8b60a6dd66369800969c46f949454da60027096a2d6f98f45580096a2d6f9664ccb660025a6f98d525152d980096a2d7c5664b5156
  | 6, 3, 14 => 0x25a52515368b60e180096a2d6f9924549760025a899be5251536980096a0a711663681860022d7c5be4545402980096a2d6f9664f09f60025a86dbe5991536980096a516f949454da60026b8b5be6890536980096a466f966454b660025a525153683806180096a2d6f9152045460025a8b60a75dbe59980096a2d829f1598b660025a965be5251536980096a2d87e0a7c5666
  | 6, 3, 15 => 0x25a9620a6f94936980096a2d6f9152e45460025a8b618454da17980096a2d6f966454da6002748b60a6c96636980096a2d6f9553687060025a6f949454b62b580096a2d82a02598da60025a6f996598da06180096a2d829f15989f6002708b5be63d5b45580096a2d71d153684d60025a8b5ff6f96636980096a2d829be548da60025a8b5be36870139800969be67549454b66
  | 6, 4, 0 => 0x25a8b9be5991536980096a2d6f966430d160025a8b5e16f91515180096a0a599443681860000096a2d829f115140096a2d7c5664549560025a8b5be6016645580096a2d829be524b660025a8b60a7c5d759980096a2d7d9be598da60025a8b5ba5991136980096a2d6f992454a860025a939be454da171800969be61d663687060025a931be5251536980096a2d59935368386
  | 6, 4, 1 => 0x25a829be598da06180096a26861be454da60025a8b60a6056636980096a2d368540e02e60025a8b5f16bd6645580096a2d7c5be5c11560025a8b5e86f96645580096a536b166454da60025a91a025991536980096a2d6f9a24548960025a8b60a64d6636980096a2d659663683860025a6f9152d8540618008b5be5c1153680a60025a8b5f76f9662258008b5e66f9664540a6
  | 6, 4, 2 => 0x25a6f949454b61c18000025a6f949454935002476f949454da02980096a2d6e966454d660025a8b5be5251536980096a226f949454da60025a8b5be649153458000025a8b5f15981e50025a8b60a73dbe59980096a2d7f9be5988960025a8b5152d8540e180096a2d6f966454a960025a8b5be5611536980096a2d6f966414cf60025a8b5be599150b1800969f1599152bc186
  | 6, 4, 3 => 0x25a8b5be641152d9a7496a2d82966454b670025a8b60a6f96630180096a547c5be5251560025a8b6185111536980096a546b1153685460025a6f949454b62bd800951be525153680a60025a8b60a598da0e180096a2d6f97d5991560025a829f1598da06180096a2d6f94b454da60025a91df16f94945580096970454da0e01860025a8b5be5991535d80096a356f9663686a6
  | 6, 4, 4 => 0x2618b5be5991532980096a57829be598da60025a8b5be58d1536980096a2d6fd66454da60025a8b5f16f95945580096a0a6f949368b660025a8b5f16f9151518009d25a8b5fe598da60025a8b5be6411527d80096a46599153683860025a829be524da0618008b5be454da1500a60025a6f98f5991506180096a2d5cd66454da60025a939be5251522580096a2d7e966454da6
  | 6, 4, 5 => 0x2688b5be5990536980096a2d6e166454da6001be59949454b602980096a2d828fa3685460025a8b60a524da0e1a5a8b62280966454da70025a8b58f599150e180096a2d6f9664ecb660025a8b5d15991536980096a2d829d7598da60025a8b5f1599352bda6f969be52515368b670025a8b5be454da14180096a2d6f9925191560025a8fdbe549152d980096a2d6f9663682f6
  | 6, 4, 6 => 0x26e96a2d8296636980096a2d6f9152d85c6001be599152241802980096a4e6f949454c460025a8a1be5991536980096a2d6f99e454da60025a8b60a6b166225800969be5991533c1860025a8b5c66f91536980096a2d6f9664a51560025a7c9be5991506180096a266f9153685460025a8b5be5c11536980096915368540e01860026b8b5be599052d980096a2d799be599156
  | 6, 4, 7 => 0x25a6f9664549306180096a2d5991533c3860026b969be525152d980096a2d6f9623687060025a8b5663e8da0798009da5a8b60a7c56660025a6f96c454da0618008b6166f9153680a60025a8b60a7c5661c180096a2d829be2d8546002666f966454ca0618009c22d6f95b4548960025a8b5be5991522980096a2d6f9662242e60025a8b5be454da155a5a6f98759915368427
  | 6, 4, 8 => 0x25a951be5251536980096a2d73d664548060025a6f9494751536980096a2d6f9664548460025a8b5be5991518980096a2d6dd664548960025a8b60a7c5662bd80096a537c5be5991560025a829be5c0da06180096a2d82966508da60026b8b6025990536980096a2d859f16f91560022d599152243802980094dbe599153680a60025a91dbe52515369800969be64115368186
  | 6, 4, 9 => 0x25a8b5be454da1518009ce5a8b60a598da6002658b5be599152cd8000025a6f949454c450025a8b5be598b6079800969be599150901860025a8b590454da0e180096a2d5991524c3860025a8b5be6351529980096a587d5be598da6002668b566454ca0e180096a2d751be5994160025a8b566454b80e180096a2d799be5251560025a8fd66454b60e18000025a8b605598da5
  | 6, 4, 10 => 0x25a8b5be5990a2d980096a2d6f9661c02b60025a8b5ba599152d98008b5be454da1380a60026b6f966414da06180096a477c5be598ff6002748b5b25991522580096a2d6f98a454a860025a6f949454da06d80096a2d809664548960025a8b5be5491522580096a46829be598da60025a915be5251536980096a2d6f959454da6002476f9663fcda02980096a2d6f966440da6
  | 6, 4, 11 => 0x25a8b6086e96636980096a2d7c5be5551560025a6f9153685c061800969be525152d89360025a8b60a6f98f599800969be52515368116001be61d66454da02980096a2d82949508da60025a935be5251536980096a2d599150e02460025a8b5f16f91513980096dbe599153681660025a8b5be5e915369800969be598e71c01860022d6f955454da02980096a2d6f992575156
  | 6, 4, 12 => 0x25a6f96645489061800969be5991b3681860025a8b5be5351536980096a2d85944454da60025a8b5cc6f96645580096a0a6f8da1501860026b8b566414da0e18008b60a598da0280860025a6f966525152d980096a2d6f951454da60025a6f915368b61718009d25a6f949454b660025a7c5be61d664558009e2226f962454da60025a8b5be5a51536980096a2d82966368316
  | 6, 4, 13 => 0x22d829be598890298008b5ca6f9663680a60025a8b60a6f96633d80096a2d829d95991560025a6f949454f42d980096a2d859be454da6002708b5be56d1534580096a2d828da1503860026b96a2d829f1599800969d76f9665251560025a6f966454da0d180096a2d6f9a24f91560025a8b5be59906369800969be599153681460025a8b5153685c0e180096a2d6f966454a36
  | 6, 4, 14 => 0x25a6e966454da06180096a2d7c5661c06860025a8b5be688da1c180099a2d829be598ca60025a8b60a5f16636980096a2d829664c91560025a8fe0a6f9662d980096a2d6f966454c960025a8b5b75991534580096a2d885be51cda60025a8b5f1729be599800969be598da0781860025a8b5be598d61c180096a2d599152243860025a94a2d8296636980096a536f966454da6
  | 6, 4, 15 => 0x25a91dbe598ff369800969be525152d88960025a8b5d459941369800969be525153c8b660025a52515368380cd80096a2d598da0e01e60025a6f966454c4061800969be525152241860025a8b6055990a36980096a2d7ddd96f96660025a8b60a598da20180096a2d829be640da60025a8b60a6f96624d8008b5c1599153680860025a6f966428da0618009e2226f966444da6
  | 6, 5, 0 => 0x27496a2d829f159980096a2d599153103860025a8b549454890e180096a2d829be5982460025a94dbe5251536980096a2d799be4545460025a8b5be555153698008b5be598b61c00a60025a8b566428da0e18009d22d829663680a60025a8b5be454da13980096a2d6f9664d48960025a6f985454da32980096a2d769be5991560025a8b5be5991509580096a2d809663689f6
  | 6, 5, 1 => 0x25a8b566454da0e980096a2d829f15982460025a6f9665251530180096a4e6f9493687060025a905be5251536980096a2d6f9153685860025a8b60a598da0218009e2226f966454d660025a8b5be6596622580096a2d6f966454d960025a8b544454da071800969be64987454a860025a8b5664791536980096a186f949454b660025a8b5cf59915091800969be61d66454da6
  | 6, 5, 2 => 0x25a83dbe599152d9800969be525152d8a860025a8b5660e02e0ad8009ae466f966414da60022d6f9a33d0da02980096a2d6f9664fc9f60025a8b6126f91536980096a2d829f1598f460025a8b56647cda0b9800969be69d66454da60025a8b5be5991536180096a476f9493fcda60025a8b60a5994422580096a2d6f994598da60025a6f966454d106180096a2d829be3685c6
  | 6, 5, 3 => 0x25a8b60a7c56652580096a2d599153443860025a6f9875251536980096a2d6f9815987060025a8b5be5b51536980096a2d75166414da60025a8b60a6f96622580096a2d729be598da60025a8b5be61d152a180096a2d7c5be68cf460025a6f970454890618008b5be589153680a60025a8edbe5251536980096a336f966454da60025a6f966471153698008b60a7c5664540a6
  | 6, 5, 4 => 0x25a919be5991522580096a2d829f1598896001be598da1c01802980096a2d6f966460da60025a8b60a7856645580096a53799be5991560025a8b5f16f96643180096a2d829663683360025a8b5fe6b16636980096a2d859e66f91560025a8b5be454ec1218009be2d6f948454da60025a8b5d4599152d98008b5be5990c3680a60025a6f970454da04d80096a2d7c5be589156
  | 6, 5, 5 => 0x22d598da1c038029800969be525152d85460027496a2d829663698008b5be599150ac0a60025a8b5be5991532180096a2d829ba598da60025a8b566454af0918009c22d6f95b3687060025a8b5f15993545580096a396f949454da60025a8b5be598da131800969f16f9661c0186002668b5be6411532980096a2d829d96b16669865a8b5be52515369c0096a2d6f994524da6
  | 6, 5, 6 => 0x25a8b5f1598700e180096a2d6dd663687060025a8b5be595153698009ae2d6f966414cf60025a8b5be5991534980096a2d7e1be598da60025a8b6025993e45580096a2d829be598c460025a8b60a6f94922580096a2d6f9664548f60025a899be5990c36980096a2d6f985454da60025a8b5ca6f9493698006f966454e70600a60025a8b5be598b61c180096a2d8620a7c5666
  | 6, 5, 7 => 0x25a8b5d76f9661c180096a2d739be5991560025a8b5e96f9664558000025a6f952454b650025a8b5be6311536980096a2d6f9664544960025a8b5be598ed1c180096a2d829663682460025a8b5f16f96644580096a2d6f966448da60025a8b60b829be59980096a2d7c566454b160025a8b5be454a3151800969be454891501860025a8b5be65d153698008b5be599113680a6
  | 6, 5, 8 => 0x25a8b602598da1c180096a2d6f966454dd60025a8b515224540e180096a2d6f9663d4da60025a8b60a7c5662a180096966454380ac1860025a8b5be5e5151f980096a536f9153685460025a899be64915369800969be61d15368a860025a8b5be548da1c18009aa2d6f966414da60025a8b5be6116645580096a2d77d66454b660025a8b5be5991519180096a2d59900368386
  | 6, 5, 9 => 0x22d6f966454d602980096a2d6f966454c260025a951f76b166369800969be5b9153681860025a8b5be5891536980096a226f962454da60025a8b5be524b61c180096a2d6f96648d156002568b60a6f9663698009d25a8b60a524da60025a8b60a7c56645580096a2d6f9a33d0da60025a6f9664f9150618009d22d6c9663687060025a71166454da055800969d459915368186
  | 6, 5, 10 => 0x25a8b5664f9150e18008b5f76f9663680a60025a8b5ae598da1c180096a2d6f9153684f60025a8b5be688f436980096a2d829be598d4600278889be599152d980096a2d6f966430da60026f8b5be56d1536980096a2d6f966454a060025a8b5f16f96643d80096a2d835be598fc60025a8b60a6f96634580096a2d85142454da600000969be5251531d40099a5a6f987599156
  | 6, 5, 11 => 0x25a8b5be5d8da19980096a2d805b7598da60025a8b5be5993d27d80096a2d6f94e454da60025a8b60c6f96645580096a2d7c5be6891560025a6f9663687006180096a2b829be598da60025a8b5f77c5be5998009ba2d6c966454da60025a6f9665049f0618008b5be689153680a60025a8b60a7c5d459980096a2d6f9664542a60025a91dbe3fcda15180096a2d6f990454896
  | 6, 5, 12 => 0x25a8b60a7c54945580096a386f966454b660025a8b5be598da1bd80096a2d881be454da60025a8b5be599152f98008b5fe6f9663680a60026396a2d6f992455a7496a2d829f5598da70025a8b60a7c56615180096a266f9a3454da60025a8b60a6f95a369800969be61d15368546002668b5be5993d455800969be6b149454b660025a8b5cf6f9661c1800969d96f966454186
  | 6, 5, 13 => 0x26b8b5be599052258000025a785be5251550025a6f966454e72d980096a2d6f9662a8706002748b5fc5991536980096a2d7edf1599156002668b5be5990a32980096a2d6f9152a04260025a6f9664c915061800969be5991539c1860025a8b566368700e180096a2d7f9f16f96660025a94e166f91536980096a2d6f9663684160025a8b5be599150ad80096a2d5994127c386
  | 6, 5, 14 => 0x25a8b566454e70e18008b5be5991a3680660025a6f949368700618009ce2d6c966454da60024e6f949454da02980096a2d6f9152245c60025a8b5f1599150ad80096a2d6f966368a16002708b6156f91536980096a2d6f97f5991560025a6f9715991536980096a366f9494548960025a8b5be5991136980096a2d6f9663007060025a8b5be5250c36980096a2d76566454386
  | 6, 5, 15 => 0x25a6f966454e606180096a2d829be2245460025a8b5fd6f96636980096a2d729be3685460026b96a2d8096636980096a4e7c5be5251560025a6f949368b61c180096a2d6f966504fc60025a8cdbe454da15180096a2d6f966424da60025a8b60a7c566519800969be599494549360025a8b5664c9150e180096a2d7b9be5991560025a6f949454da2cd80096a2d6f990454a86
  | 6, 6, 0 => 0x9825a8b5be599152d9c0096a2d6f949444da60025a8b60a598380ad80096a2d6f966454d660025a8b5ea6f9664558008b5be605664540a60025a6f966454c7061a5a8b5be649152a08970025a91dbe58915369800969be5251539c1860025a8b549368700e180096a2d6f9494542b60025a8b5be5990f36980096a2d598b60e02e60000096949454b60e1400969be525153fcb66
  | 6, 6, 1 => 0x96a2d829815994008b60a6b1663680a60025a8b5f1599151a180096a2d6f9662241e60025a8b5be6891536980096a2d7f966510da60025a8b5be64115345800969be5253c454da60025a8b5f76f96636980096a2d829be5993e60025a951be589153698009e222599153683860025a8b5be599153a980096a2d829d4598da60022d6f94a454da02980096a2d875f16f9156
  | 6, 6, 2 => 0x25a8b5be5a91536980096a2d6e9664548960025a8b60a7ad66369800969be599152d88160025a8b5be599152fd8008bdbe525153680a60025a91dbe554ff36980096a506f949454da60022d6f9663682e0298007c5be599150600a60025a8b5be2d8701518009d25a8b60a3685460025a8b60a7c5ac59980099a2d6f9664548e60025a6f9664548106180096a2d5991531c386
  | 6, 6, 3 => 0x25a8b566454810e180096a2d6f949454d660025a8b5be5991538180096a2d6f9664951560022d6f966454b602980096a2d7c5662bc706002708b5f16f95b455800969be5c0da1c01860025a8b5fe6f96636980096a2d7c5be5982e60025a8b5be599261f180096a466f9664f91560025a8b5be454da1fd80096a2d6f9664288960025a8b5be5992845580096a546b166454b66
  | 6, 6, 4 => 0x25a6f970454e706180096a30599153683360025a8b5be5991539180096a2d6f966420da60027496a2d598da07980096a2d7c5b75991560025a8b5f76f94936980096a2d819be598da60025a91dbe5991136980096a2d84d66454da60025a8b60a765be59980096a2d6f96642cda60025a785be599150618008b5f1599150e00a60022d6dd66454da0298000025a829f1598185
  | 6, 6, 5 => 0x25a8b5e1599150e18009c2266f95b454da60025a8b602598f436980096a2d829663e8b660025a8b6006f96636980096a2d829f1598ff60025a8b60a7c51515180096a2d829be5993260025a909be5991536980096a2d829be598e760025a919be598da1c18008b5d76f9664540a60025a939be5251536980096a2d82966518da60025a598da0e02e06180096a2d6f9663bc706
  | 6, 6, 6 => 0x26f969be525152d9800969be66966454b660025a8b6027c56645580096a2d6f98f5987060025a8b5be430da151800969be52515328b660025a8b5f16f95245580096a2d7f9be524da60025a899be599152d980096966454b60e01860000096a0a6f9492d94008b602599153680a60025a8b60a6f96136980096a2d6f967454da60025a8b5d66f9664558008b5be549153680a6
  | 6, 6, 7 => 0x25a8b5be598ba1c18009e2446f966454da60025a8b61352515369800969c2599153681860025a6f8da1c054061800969be59949454c460025a8b5be5250b36980096a2d6f9815991560025a8b61d6f91536980096a2d6f96f454da60025a8b5be454da0758008b5be525152d80a60025e8b5be598da1b180096a266dd66454da60000096a2d829d75994009d22d7c5b2599156
  | 6, 6, 8 => 0x25a8b4da1c0540e180096a2d6f966450da60025a6f966454e306180096a2d6f9151502b696a2d889be5993e455c0096a2d829be598c76001be599153681802980096a2d6f9a85991560025a8b60a6b16636980096a2d6f9664544760025a6b166454da02d80096a2d7c5664541e60025a785be525152d980096a2d6f94a454da60027888a0a6f96636980096a2d6f966454db6
  | 6, 6, 9 => 0x96a2d6f9113685460025a6f949511152d980096a296f949454da60026996a2d829663698009c22d6f95b454da60022d6f9662247002980096a2d6f96633c7060025a8bdbe525153698008b5cf6f9664540a60025a90dbe5251536980096a2d6f9663682e60025a6f91539c54061800969f16f966454186
  | 7, 0, 0 => 0x25a6f966454da0600a70025f96a2d6f966454da70025a8b6226f9663687070025a8b5be525153685470025a8b5be599153e8b670027896a2d829be598da70000096a2d7c5664543860000096a2d6dd66454da60025a8b5f16f966454ff70025a8b5be599153685770025a8b5f16f9663687070000096a2d6f966454b66000008b566454da0e00a60025a8b5be59946454da70022d6f966454ff3680a70026696a2d6f966454897
  | 7, 0, 1 => 0x25a8b60a6f966368b170025a8b5be6c9664548970026696a2d6f966428da7000009d22d6c966454da60025a8b5be599264548970000096a2d80966454da60027096a2d6f95b454da70000096a2d6f952454da60025a8b5be599153686370025a8b5be454da2245479ae5a8b5be599153687080025a8b5be68d663687070000096a2d75dbe5991560025a8b5be599152248570025a8b6166f966454da70025a939be59915368187
  | 7, 0, 2 => 0x2788b6226f966454da70025a8d62d6f9663687070025a8b5be599153684e70026996a2d6f966454da70025a8fe2d6f9664548970025a8b5be454ec3685470025a8b5be5993e454da70025a8b5be599154148970025a8b566454da0e02b70025a8b6186f9153685470025a8b5be59941454a870025a8b5be6b166454da70000096a2d6f949454b660025a93a2d599153683870025a8b566454da0e00a70025a8b5be59915368527
  | 7, 0, 3 => 0x96a2d599153683860025a8b5be6c166454da70025a8b5be5995d454da70025a8b5be599153fcda7000008b60a6f9663680a60025a8b5be6b149454da70000096a2d6f9662247060025a8b5be599413689f70025a8b5be454da2a05470000096a2d73dbe5991560022d6f966454da0280770027496a2d6c966454da70025a6f966454fa3681870025a8b5be59955454da700000969be599153681860025a8b5be5995b454b67
  | 7, 0, 4 => 0x25a8b5be5991539cda70025a8b5be59915368a570025a91e2d6f9663687070025a8b5f16f966454ca70025a8b5be599153681c70000096a2d6f966454c060025a8b5be59915368ac70025a8b566454fa3683870026496a2d6f966454da70000096a2d829f16f96660025a8e22d6f966454da70025a8b5d96f966454da70022d6f966454da3280a70025a6f966454da0601270022d705be599153680a796a2d6f99259915368428
  | 7, 0, 5 => 0x25a8b5be599152d81870025a8b5be525153fcda70025a93a2d829be598da70025a8b60a6f9663680a70000096a2d6f9664d4da60025a8b5be59939454da70025a8b5be599153f8da70025a8b5be599152d83870027096a2d6f96636870700000969be52515368b660025a8b6246f966454da70025a9522d6f9663687070025a8b5be454da1504b700000969be525153681860025a8b5be598da0e02e70025a8b5be59932454da7
  | 7, 0, 6 => 0x96a2d6f9152d85460025a8b5f16f9925991570000096a2d82966510da60025a8b56656d153683870025a8b5be59915368c770022d6f992599153680a70025a8b5be599152d89f70025a8b5be5992a454da70025a8b5be6ad66454da70025a951be6b166454da70025a8b5f16f9665111570000096a2d6f996598da60025a8b5be599053689f70022d6f966511153680a70025a6f96656d153681870000096a2d52515368386
  | 7, 0, 7 => 0x25a9522d6f966454c770025a8b5c16f966454da70025a91dbe599153fcda70025a8b5be59915368ae70022d7c5be599153680a70027896a2d6f9664548970000096a2d7c566454af60000096a2d829be598da60025a9522d6b166454da70027996a2d6f966454da70025a8b5be5991536881700000969be5c11536818696a2d88a0a6f966454da80025a8b5be599153680770025a8b5be599153685e70025a8b5be5e566454da7
  | 7, 0, 8 => 0x25a8b5be454da1505270025a8b6116f966454da70025a8b5e16f966454da70022d6f9a3599153680a70000096a466f966454da60000096a2d829f1598da60025a8b5be68d663d0da70025a8b621829be598da70025a8b6227c5be5991570025a8b5be59927454da70025a6f966454da0e01870025a8b5f16f966454fc70022d889be599153680a70026f96a2d6f966454da70025a8b60a6f9663e8da70025a8b5be59915368ca7
  | 7, 0, 9 => 0x25a8b6266f966454da70025a9462d6f966454da70025a8b566454da0e01870000096a2d829be524da60025a9662d6f966454da70000096a2d6f98f5991560025a6f966454da27c1870027896a2d6e966454da70026696a2d6f9663687070025a8b5be599413687070025a8b5f16f9a35991570025a8b5be6b1153685470025a6f966454da2d81870025a8b5c46f966454da70025a8b5be63566454b670025a8b5be59962454da7
  | 7, 0, 10 => 0x25a8b5be599153dcda70025a8b566454da27c3870025a8b5ca6f966454da70025a9322d6f966454da70025a8b5be5d966454da70025a9622d829be598da70025a8b5d56f966454da70025b96a2d6f966454da70025a8b5be599152d8ad700000969be454da1501860026f96a2d6f949454da70025a8b5be66966454da70025a8b566454da2d83870025a8b5be59944454da70025a8b5be454da1504e70025a8b5be52515368ca7
  | 7, 0, 11 => 0x25a8b5f16f966454da70025a8b5be68566454da70025a8b60a6f9663681e70025a8b60a7d5be598da7000008b5be599152240a60000096a2d6f966454cf60025a8b5be6c9663687070000096a2d454da1503860025a8b5be454ff3685470025a8b5be6a966454da70025a8b60a6f96656cda70025a8b5be5993e4550570025a8b5be5992c454da70025a8b5be599153689d70025a8b5be64966454da70025a8b60a6f966454897
  | 7, 0, 12 => 0x25a8b5be64949454da70025a8b5f46f966454da70025a8b5be599153687c70025a8b5be599152d87070025a8fe2d6f9663687070000096a2d6f990454da60027496a2d82966454da70000096a2d6f966454936002478b5be599153680a70025a8b6226f966454da70025a8b5be5995f454da70000099a2d6f966454ca60025a8b5be599053687070025a8b5be52544454da70000096a3f6f966454b660025a8b5be599153f0da7
  | 7, 0, 13 => 0x25a8b6186f944454da70027096a2d7c5be5991570000096a2d6f9664542460025a93a2d6f9664548970025a8b60a6f966368387002708b5be599153680a70025a8b5be599152240a70025a8b5be5992d454da70025a9522d7c5be5991570025a8b5be599152d8af70025a8b5be68d66454da7002548b5be599153680a70025a8b5be59915408da70025a8b5c76f966454da70025a91e2d7c5be5991570025a8b5be63d6656d157
  | 7, 0, 14 => 0x25a8b5be599153e4da70025a8b5f1795be5991570000096a2d6f9153685c60025a8b60d7c5be5991570025a8b60a6f9663689f70025a8b6226f949454da70025a8b5b26b166454da70027596a2d7c5be5991570025a8b5be68d153d0da7000009ae2d6f966414da60025a8b60a6f966368b670025a8b5fc6f966454da70026696a2d6f966454ca70025a8b5f16f949454da70025a8b60a6f9663681870025a8b5be68966454da7
  | 7, 0, 15 => 0x25a8b5be599153685f70025e96a2d6f9663687070000096a2d6f9664548960026396a2d6f966454da70025a6f966454da1c01870025a93a2d6f966454c470025a8b566454da0e03170025a8b5be454da3285470000096a2d829be3685460025a8b5be599153689570027096a266f966454da70025a8b5be59915430da70027b96a2d6f966454da70025a8b5be68d49454da70025a8d62d6f966454da70025a6f966454da060167
  | 7, 1, 0 => 0x25a9522d6f966454da70025a8b5be5991d454da70025a8b5be599153687e70026696a2d6f9925991570000096a2d6f9663681e60025a8b566454da1c038796a2d6f966454ff3687080025a91e2d6f966454da70026b96a2d6f966454b670026896a2d6f966454da70025a6f966454da2bc1870026b96a2d6f966414da70025a939be59949454da70025a8b5be599153e88970025a8b5be64915368a870025a8b5be6bd66454da7
  | 7, 1, 1 => 0x26696a2d7c5be5991570025a9162d6f966454da70027896a2d6f9663687070025a8b5be599153680070025a8b5f16f9665051570000096a2d6f966454c46002668b5be599153680a70000096a2d6f9494548960027096a2d6f966454da70025a8b5be511153685470022d6f966505153680a70000096a2d6f966428da60000096a2d6e966454da60025a8b566454da2bc3870025a8b5be6c566454da70025a8b5be59915444da7
  | 7, 1, 2 => 0x25a8b5be599152d89370025a8b5be59915368117002708b5be5995b454da70025a8b5be5995b4548970025a9362d6f966454da70025a8b5e56f966454da70025a91e2d6f949454da70025a8b5be5ed66454da70025a8b60d6f966454da796a2d889be599153681880025a8b5be62966454da70025a8b5be599153683570025a8b5be599153681b70025a8b5be6491536854796a2d6f966454da2a08980027596a2d6f966454da7
  | 7, 1, 3 => 0x22d6f966455053680a70025a8b5be599053d0da70025a8b5f16f9b25991570025a8b6226f9153685470000096a2d6f966454d160027096a2d6f949454da70026b969be599153681870022d6f9b2599153680a70025a8b5f16f9153685470025a8b5f76f966454da70027296a2d6f966454da70027496a2d6f966454b670025a9522d6f949454da70025a8b5be59935368af70025a8b5be599153689b70025a9522d6f958454da7
  | 7, 1, 4 => 0x25a8fe2d7c5be5991570022d6f966454da0280670027696a2d829be598da70025a8fa2d6f966454da70025a8b60a6f9663687070023f8b5be599153680a70025a8b5f16f9664550570026b96a2d599153683870025a8b5e66f966454da70025a8b5be59952454da70025a8b5be599153d0b670025a8b5be599153680170025a8b5be68d153685470025a8b5fe6f966454da70025a8b5c76f9153685470025a8b5be62949454da7
  | 7, 1, 5 => 0x274969be599153681870025a9562d7c5be5991570025a8b5be59915410da70025a8b5be599153681370025a8b5be599152d88970000096a2d7c5be5987060025a8b566454da0e03370026696a2d6f966454da70025a8b5be599152241870025a8b5be59941454da7000008b5be598da1c00a60025a8b5be59915368a770027096a2d861be454da70025a8b5be599152243870025a8b60a6f966368af70025a8b5be59949454b67
  | 7, 1, 6 => 0x25a93a2d6f9663687070025a6f966454f43681870025a8b5be59926454da70025a9062d6f966454da70025a8b5be598da1c00a70025a6f99261d66454da70025a8b5be66166454da70027496a2d599153683870000096a2d6f9152245460025a8b5be599153688570025a8b6186f966454b670025a8b5b259944454da70025a94e2d6f966454da70025a8b5be599153a0da70025a8b5be5991527c8970025a8b5be598da1c06c7
  | 7, 1, 7 => 0x25a9522d6f9153685470025a8b5be59915414da70025a8b5be599152d8a870000096a2d6f9664f91560025a6f966525153681870000096a2d75166454da60025a8b5be599153682e70000096a2d599150e02b60025a91e2d6f9663fcda70025a91e2d6f9153685470026696a2d6f949454da70025a8b5be59915438da70027c96a2d6f966454da70025a8b60a6b166454da70025a8b5be6c966454da70025a8b5be52541454da7
  | 7, 1, 8 => 0x96a2d6f9665049f60025a8b5cf6f9664548970025a8c22d599153683870025a8b566525153683870025a6f966454da2241870027096a2d6f9153685470025a8b5be599153680670025a8b5be61d66454da70025a8b5f76f9ac598da70025a8fe2d6f966454da70025a8f22d6f966454da70025d96a2d6f966454da70025a8ee2d6f966454da70026b96a2d829be598da70025a8b566454f43683870025a6f96652515368b67
  | 7, 1, 9 => 0x96a2d6f966454e760025a8b5be599152d85470025a8b5be52515414da70027896a2d7c5be5991570025a8b5be599153684870025a8e62d6f966454da70000096a2d765be5991560025a8b566454da224387002788b5be599153680a70025a8b5be598fa3687070025a861be599153681870025a9562d6f966454da70025a8b5be598da1c06870000096a2d6f9663687060025a8b5be6c949454da70025a8b5be59947454da7
  | 7, 1, 10 => 0x26b96a2d6f966454cf70025e96a2d6f966454da70000096a2d6f9493687060026696a2d6f9665051570025a8b5be599153687970025a8b572599153683870025a6f966454da2a0187000000025a6f949454b650025a8b5be599153687b70027496a2d829be598da70025a8b5be59932454fa70025a6f970599153681870025a8b618599153683870025a9222d6f966454da70000096a2d6f9664c91560025a8fe2d6f949454da7
  | 7, 1, 11 => 0x26a96a2d6f966454da70025c96a2d6f966454da70025a8b60a7c5be5991570025a8b5be599152bc8970025a8b5be505153685470025a8b5be599153689e70000096a2d6f966454c760022d829be599153680a70025a91e2d6f955454da70025a8b5be5995b3687070025a8b60a6f9663d0da70025a8b5be599152247070025a8b566454da2a03870022d6f966469153680a70025a8b5e66f9b2599157000009e2226f966454da6
  | 7, 1, 12 => 0x26c96a2d6f966454da70025a8b5be599153e0da70025a8b566454da1503870025a8b5be59935454da70025a8b5be599153c4da70025a8b5be6b166454b670027896a2d6f966454da70027896a226f966454da70025a8b60a6f966368897000008b5f16f9664540a60025a8b5be599152248070000096a2d6f9664548160025a6f966454da1501870025a8b56647d153683870025a8b60a6f966524da70026696a2d6f915368547
  | 7, 1, 13 => 0x24e8b5be599153680a70000096a2d598da0e02e60025a8b5be599153687570025a8b5be59915368b170025a8b6176f966454da70025a8b5be598da1c03870025a8b5be65966454da700000969be599152d81860025a8da2d6f9664548970000096a2d785be5991560026596a2d6f966454da70025a8b5be6c9153685470025a8b618829be598da70025a8b5d4599153689f7000000025a8b60a7c56650025a8b5be59915368427
  | 7, 1, 14 => 0x96a2d599152d83860025a8b5be599153fcb670025a8fe2d6f9153685470027896a2d6f949454da70025a8b5be599153681570025a93a2d7c5be5991570025d96a2d6f9153685470025a8b5be598da2d87070025a8b60a59944454da70025a8b5f16f9664540a70025a8b5be64166454da70025a8b5be599153689c70025a8b5be599053fcda70025a8b5be455053685470025a8b5be59915368b370025a8b5be598da1c0187
  | 7, 1, 15 => 0x25a94dbe6c966454da7000008b5be599153680a60025a8b5be454da1504870025a8b6166f9b2454da70025a8b5be5993c454da70000096a546b166454da60025a6f9ac599153681870000096a2d6f8da1c054696a2d6f992599153688980025a8b60a6f966454da70025a8b5be59915368a670025a8b5be5991539c1870025a8b5be5991a454da70025a8b5be598da27c7070025a8b60a6f966368a870026b96a2d6f966454897
  | 7, 2, 0 => 0x27896a546f966454da70025a8b60a6f9663685470022d6f966454da0280570025a8b5be599153686c70025a8b5f16f966454fa70025a8b5be599153689a70025a8b5ac599153683870027896a476f966454da70022f8b5be599153680a70025a9422d6f966454da70025a8b5be599153685c70000096a2d7c5be5991560022d6f966454fa3680a70025a8d22d6f966454da70025a8b6156f966454da70025a8b60a7c566454da7
  | 7, 2, 1 => 0x25a6f966454e73681870025a8b5be59943454da70025a8b5be599153682b7000008b5be525153680a60025a93a2d6f966454da70025a8b5be599153683c70025a8b5be599153680a70000096a266f966454da60000096966454da0e01860025a8b5be599153680470025a6f966454ff3681870025a8b5fb6f966454da70000096a2d829663e8da60027496a2d6f9664548970025a8b60a6f949454da70025a8b5be52515368a67
  | 7, 2, 2 => 0x25a8b5be598f03687070025a8b5e16f966454b6796a2d6f966455053687080025a8b5f16f96656d1570025a8b5be599494548970025a8b5be599153289f70025a8b5be59948454da70022d6f96656d153680a70025a8b5be605665111570025a8b5be59915328b670025a8b5be599153d08970000096a2d829be598b660025a8b566454ff3683870027096a2d6f966430da70025a8b5be525153685c70000096a2d7c5be525156
  | 7, 2, 3 => 0x25a8b6216f966454da70025a8b5be59944454b670025a8b6296f966454da70025a8b60a6f9ac598da70025a8be2d6f966454da70025a8b5be59915368d670025a8b5be599153683e70025a90e2d6f966454da70025a8b5be599153e8da70000096a2d6f992454a860025a8b5be599153686870000096a2d6f966454da60025a93a2d6f949454da70025a8b5be525153680a70027096a2d6f992454da70027896a2d6f915368547
  | 7, 2, 4 => 0x25a8b5be649664549f70000096a2d6f958454da60025a6f966454da3281870025a8b5be6d566454da70022d6f966454da0e00a70025a8b6146f966454da70000096a0a6f9663681860025a8b5be599153ccda70025a8b5be599152d89d70026b8b5be59915414da70025a8b5be64966454b670025a8b5be598da2bc7070025a8b5be52548454da70025a8b5be599153681270025a8b6186f9664548970025a8b5be59915368057
  | 7, 2, 5 => 0x25a8b5f16f966454b670025a8b61f7c5be5991570000096a2d829663683860025a8b60a6f9663fcda70025a8b60a6f9153685470025a93e2d6f966454da70025a8b5be599152a08970025a8b5be525153e8da70025a8b5f16f9664541870022d6f966454da2d80a70000096a2d6f949454da60000096a226f949454da60027096a2d6f9a3454da70022d6f966454da0600a70025a8b5f16f9664543870025a8b5be6dd66454da7
  | 7, 2, 6 => 0x25a8d22d6f9153685470025a8b5be68d66454b670025a8b5f175dbe5991570025a8b6146f949454da796a2d6f966454da27c9a8000008b5be454da1500a6002748b5be6c966454da70025a8b6026f966454da70025a8b5f16f9664549f70025a8b5be5995b454da70025a8b6226f966454b670000096a2d86144454da60025a711be599153681870022d6f966454da27c0a70025a9622d6f966454da70025a8b566454da328387
  | 7, 2, 7 => 0x96a2d6f970454da60000096a2d799be5991560025a8b566511153683870025a8b5be59915428da70025a8b5be599152245470026b96a2d6f9663687070025a8b5be60566454da70025a6f992599153681870025a8b5be64d66454da70025b969be599153681870025a8b5be599153681e70025a92e2d6f966454da70025a8b5f56f966454da70025a6f966511153681870000096a2d7c5be4545460025a8b5be599153f4da7
  | 7, 2, 8 => 0x96a546f949454da60025a8b5f1599153683870025a6f9a3599153681870025a8b5be59915368b670025a8b61f6f966454da70000096a476f949454da60025a8b5be599153681070025a8b5be599153681870025a889be599153681870025a8b5be59922454da70025a8b5be599153683870025a7c5be599153681870025a8b592599153683870025a93a2d6f9153685470025a8b5be454da1500a70025a8b5be56d49454da7
  | 7, 2, 9 => 0x27096a2d6f966454b670025a8b5be525153681870025a8b5be454fa3685470025a9522d6f966454b670025a8b5be525153683870025a8b5a3599153683870025a8b5be59915368b270000096a2d6f9153685460025a8b5d76f966454da70025a8b5be65966510da70025a91e2d6f966454b670027496a2d6f9663687070025f96a2d6f9664548970025a8b622599153683870025a8b5be599153689f70025a8b60a6f966368ca7
  | 7, 2, 10 => 0x25a8b5be59942454da70025a8b60a6f992598da70022d6f966454da2bc0a70025a8b5be63566454da700000969be599152241860025a8b5be599493687070025a8b5f16f9664547070025a8b5be525153689f70025a8b60a6f966510da700000969be59949454b660022d6f966454da1c00a70025a8b5be598f43687070026e96a2d6f966454da70027096a2d6dd66454da70025a8b5be52515368b670025a8b5be6b166454897
  | 7, 2, 11 => 0x25a8b5be59915368ad70027396a2d6f966454da70027896a2d6f962454da70025a8b5be56d153685470025a8b5be67566454da70000096a2d599152243860025a8b5be599153fc8970000096a536f966454da60025a91dbe599153681870000096a2d859be454da60025a8b5be598da2247070025a8b5be5993f454da70025a8b5cf6f966454da70025a8b5fe6f9b2598da70025a8b5f16f966454af70025a8b5be68915414da7
  | 7, 2, 12 => 0x25a91e2d6f966454c070000096a476f9663fcda60025a8b5be52542454da70025a8b5be64115368ca700270969be599153681870025a91e2d599153683870025a8b622829be598da70025a9122d6f966454da70025a8b5be599153680b70025a8b6186f9663687070025a8b5be5c1153681870025a8b5be599153680270025a8b5be59915368c070025a951be599153681870025a8b60a7c5be598da70025a6f96647515368187
  | 7, 2, 13 => 0x969be61d66454da60025a8b5be598da2a07070025a8b5be67549454da70025a6f966454da0601170026696a2d6f966454b670000096a2d6f955454da60027096a2d599153683870025a8b5be59941454b670025a91a2d6f966454da70025a8b5be599153681670000096a2d6f9153684e60022d6f966454da0280870025a8b5be599153c0da70025a8b5be599153683170025a9522d599153683870025a8b60a6f9a3598da7
  | 7, 2, 14 => 0x25a8b5be454da1501870025a8b5be59915368af70025a94a2d6f966454da70025a8b5be489153685470025a8b5be454da1503870027896a2d6f966444da70026b96a2d7c5be5991570025a8b566454da0e03570022d6f966454df3680a70027696a2d6f966454da70025a8b5be599153687070025a8b60a7f1be598da70025a8b5be599414549f70026b8b5be599153680a70025a8b5be598da1c06670025a8b5be598da1c06a7
  | 7, 2, 15 => 0x27896a2d6f966454d670025a8b5be598da1c05470025a8b5be599153288970022d6f966454da0280970025a8b5f159915368af70025a8b5be599153688070000096a2d829be5988960000096a2d729be598da60025a8b5be454da27c5470025a8b5be599152248170025a8b5be6c966454b670025a8b5be5f166454da70025a8b5be6d166454da70025a8b5be454da2d85470025a8b5be5e5664548970026196a2d6f966454da7
  | 7, 3, 0 => 0x9d25a8b60a598da60025a8b5be599153680870025a9522d829be598da70025a6f966454da0601370025a8b5be5993d454da70027496a2d7c5be5991570025a8da2d6f966454da70025a8b5be52515368af700266969be599153681870025a8fe2d6f966454b670025a6f96650515368187002748b5be599153680a70025a91e2d829be598da70025a8b5be599153687770025a8b5be59915414b670025a8b5be52515368707
  | 7, 3, 1 => 0x25a8b5be599153680e70025a8b5be5991537cda70025a8b5f16f966454f470027196a2d6f966454da70025a8b5be59915328a870026b96a2d6f966454da70025a8fe2d6f952454da70022d6f966454f43680a70025a8b5be599444548970025a8b60259915414da70026696a2d599153683870025a8b5f16f9664542470025a8b5be63d66454da70000096a2d6f9662d87060025a8b566505153683870027096a2d829be598da7
  | 7, 3, 2 => 0x25a8b5be6b1663687070025a8b5b2599153683870022d6f966454da2240a70000096a2d829f15991560025a8b5be599153683370025a6f966455053681870025a8b5be59915368cf70000096a2d6f9a33d0da60025a8b5f16f9665251570025a8b5be598da1c06370025a8b5be599153684d70022d6f966525153680a70025a8b566454e83683870025a6f9b2599153681870025a8b5be649664548970025a8b60d829be598da7
  | 7, 3, 3 => 0x25a8b5be599152247c70025a8b566455053683870025a8b5be599153689370025a8b5be599153680370025a8b6256f966454da70025a8b6226f966454897002668b5be59915368ca70025a8b566454da0e02e70000096a2d6f966430da60026b96a2d6f949454da70025a8b5d96f9ac5991570025a8fdbe59915368b670025a8b5be599153680970025a8b5f16f9664548970025a8fdbe599153681870000096a2d6f962454da6
  | 7, 3, 4 => 0x25a8b60a6f966504da70025a8b5be598ff3687070025a8b5be454da1c05470000096a2d6f9664542b60022d6f968599153680a70025a8b5be599153682470025a8b5be64966454a870025a8b5be68d664548970025a8b6187c5be5991570025a8b5be599153688e70025a8fe2d599153683870025a8b5be59937454da70027496a2d6f966454da700000969be598da1c01860025a8b5be6e966454da70022d861be599153680a7
  | 7, 3, 5 => 0x25a8f62d6f966454da70025a8b5be59949454da70025a889be59949454da70027496a2d6f949454da70025a8b5be59958454da70025a8b5be67d66454da70025a8b5be454da2bc5470025a8b5f16f966454a870000096a2d6f966444da60025a8b5be599153d0da70027896a2d6f966454b670025a8b5be599153683f70022d6f966454da2a00a70026696a2d829be598da700000969be5991539c1860000096a2d598da1c0386
  | 7, 3, 6 => 0x25a8b5f16f9664545470025a91e2d6f9664548970000096a2d7ddbe598da60022d6f966454da1500a70025a8b5be5995e454da70025a8b5be525153d0da70000096a2d6f966454d660025a8b5be599152d8b370025a8b60a6f9b2598da70025a8b61859944454da70025a8b5be599153688970025a8b60a599153e8da70025a8b5be599153c8da70026596a2d6f966454b670025a8b5be68166454da70025a8c22d6f966454da7
  | 7, 3, 7 => 0x25a8b5be5993c454b670027096a2d6f9664548970025a8b5be5991540cda70025c96a2d5991536838700278969be599153681870025a8b5be5c966454da70025a8b5be599153b0da70025a9522d6f9664548970025a8b60a6f966454b670025a92a2d6f966454da70025a8fe2d829be598da70025a8b5be599152d8a670025a8b5be599152247e70000096a2d6f9a2454da60025a8b6186f966454da70025a8b60a6f966414da7
  | 7, 3, 8 => 0x27896a2d599153683870025a8b5f16f9665191570025a8b5be59915368a870027796a2d6f966454da70025a8b5be598da328707000008b5be599152d80a60025a8b5be5a166454da70025a8b5be5c166454da70025a8b5be59915368c470025a8b60a6f96651cda70025a8b5be525153688970026b96a2d6f9153685470025a8b5be525153c8da70025a919be59915414da70025a8b5be599153689770000096a2d7f9be598da6
  | 7, 3, 9 => 0x25a8b5be599152d80a70025a8b5be599153684b70025a951be59949454da70027a96a2d6f966454da70025a8b5d46f966454da70025a8b5be599150e02b70025a8b5be63966454da70025a6f966454da0601570025a8b5be5991f454da70025a91dbe59949454da70000096a4e6f949454da60025a8b5be59915368d370025a8b6186f949454da70025a8b5be599153686670025a8b5be599153686a70025a8b5be454da1504d7
  | 7, 3, 10 => 0x25a8b5be599153680d70025a8b5ca6f9663687070025a8b5be5d9663687070025a8b5eb6f966454da70025a8b5be599153685470027496a2d6f9153685470025a8b5f16f9ac5991570025a8b60f6f966454da70025a8b5be52515368a870025a8b5be599443687070000096a2d6f9815991560025a829be599153681870025a8b5be60d66454da70022d6f9ac599153680a70025a8b5be59915368d170025a93a2d6f966454b67
  | 7, 3, 11 => 0x27096a2d6f966454d170025a8b5be454f43685470025a8b5be59941454897000009c22d6f95b454da60000096a2d6f9663682e600000969f16f96645418696a2d889be59915414da80025a8b60a59915368387000006f966454da0600a60000096a2d829ac598da60025a8b5be64966368707
  | 8, 0, 0 => 0x9c25a8b5be59915369e5a9522d6f966454da796a478b5be59915369c0096a2d6f96645489696a2d6f9a359915369e5a8b6226f966454da796a2d7c5be59915369e5a8b5be64966454da796a2d6f96651115369e5a8b5be59915368ca70025a8b60a6f96636980096a2d5991536838696a2d6f966454ff369c00969be5991536818696a2d6f9ac59915369c0096a2d6f966454b66
  | 8, 0, 1 => 0x96a2d6f96656d15369c0096a2d6f949454da696a2d6f966454fa369c0096a2d6f966454da696a4e8b5be59915369e5a8b5be599153680a70025a8b5f16f9664558008b5be599153680a696a2d829be59915369e7896a2d6f966454da70025a8b5be598da1c1a5a8fe2d6f966454da796a2d6f96645505369e5a8b5be6c966454da799a5a8b5be59915369e5a8b5be59941454da7
  | 8, 0, 2 => 0x25a8b5be5991536854796a2d6f966454da2a1e5a8b6186f966454da796a2d6f966454da225e5a8b5be59949454da796a2d6f966454f4369e7496a2d6f966454da79ae5a8b5be59915369e5a8b5be59915368af796a2d6f966454da1c1c0096a2d6f91536854696a2d6f966454da27de5a8b5be59915368b6796a2d6f966454da061e5a8b5be59915368387
  | 9, 0, 0 => 0x96a2d6f966454da6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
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
  | 0, 0 => 0x1fe1fe1c0001e1c1de19f00019839b995a000067c6466a500001e3e21e600001fe01e01e3000001ffe001f000000001ffff
  | 0, 1 => 0xffe00001ffff0ffe000001e60003e0000001e30ffe00001ffff0ffe00000001f0001fffffffff0001ffffe00000001fe001ffe0
  | 0, 2 => 0xffe00001fe1c0ffe000000000000000001ffe00ff800001ff5e0fc000001fe1c000000001e19f0e3800001995a01c60000066a5
  | 0, 3 => 0xfffe01fe60005fffe003e20000f03ffe01e01e3f03e0001e00030ffffffffffff0fffffffe00000ffffe01fffff0ffe00001ffff
  | 0, 4 => 0xf1c601c6466a5fffe01c64001ff1c667c6466a5f1c601c640005f00001c640000fffe003e21e60fffe1e3e21e60fffe01ffe001f
  | 0, 5 => 0x1e1c1de19f000001c1c001f0e380039b995a0e399839b995a0e380039a001a00000039a0000fffe01fe60005fffe01c65ffff
  | 0, 6 => 0xfffe01ffe0000fffe01fe0001cfffe000000000f001ffffe0000f00001ffe00000fc001fe1fe1c0fc001fe0001c000001c1de19f
  | 0, 7 => 0xf03e1e0020060fffe01ffffffff00001fffffe0ffffffffffffffffffe001ffe0ffffffffe01fffffe01ffffffffffe01ffe001f
  | 0, 8 => 0xf1c667c6400a5fffffe01ffffffffe66005fffff00667c6466a5f007fe01e01e3f0066600400a1fffe1e3e20060f03ffe01e01e3
  | 0, 9 => 0xf039fe01e0142f001fe01e00000001fe00001e00001e1c1c019f0001e001c01830e399839a015a00399839b995a00399801a0142
  | 0, 10 => 0xf03fffffffffff03e01fe1fe1cf03ffe01ffffff03ffe01e01e3f03ffe01e0000f03e000000000f001fe01e01e0f001fe01e0183
  | 0, 11 => 0xf1c6060600620ffffffffe01ff0fc1fffe001fcfffffe01fffffffc1fe01ffe1cf1fffe01e67e7fffffe01e1fe3fffffe01e01ff
  | 0, 12 => 0xfc001fe1fe1c0fc0003e01e000e381839a185a0e399839b995a0e38183821840f1c607c640625fffe063e20620f1c667c6466a5
  | 0, 13 => 0xfffe1e3e20000fffe003e01e00fffe183821840fffe000000000f001ffffe0000f0001e3e200000001fe001ffe000001e0001e60
  | 0, 14 => 0xfffe1e3e3fffff0001e3e3e19ffffffffffffffffffe1c1de19ffffe7ffe67ee5fffffe3fe1fe3fffe1e3e3fffffffe1e3e21e60
  | 0, 15 => 0x1c001fe1fe1c01c001c606604000061c1c609f000061c046085fffffe3fe1fe30fc1e03fc1f83fffe1fffe1e7f00001fc1c1e7f
  | 1, 0 => 0xf1c601c606604f1c661c046085f1c6000000000f00067c6466a0f1c067c646604f00067c646085f00067c64000000006600066a0
  | 1, 1 => 0xfffe67c6466bff1c7ffffffffff1c79839b995af1c67ffe67ee5f1c7ffc7e67e7f1c667c65fffff1c667c6466a5f1c667c640000
  | 1, 2 => 0xf1ffffc7e67e701f999c7a6746fffe67ffe66bf0e386639a66bafffe67c65fffffe3867c65995afffe67c647ee5f1fe67c6467e7
  | 1, 3 => 0x180019811a0000000000000000180018000000018000181000000000018018fffe7ffe67ee500007e0007ee00e3879f8678c5
  | 1, 4 => 0xe0000000000000000038000000000000019800f1c786079873a00399801b815affff81fff811f000181c1d811f0e398039b811a
  | 1, 5 => 0x1980019940000000000000000019800000000e0180399991afe066638598b90e381838398580e380039b981a0e00003819818
  | 1, 6 => 0x19839b995a00019839a00000000003800000000180018000000000000000000e01983819958000198019995af1c799c659945
  | 1, 7 => 0x19839a0000000180019811a00019839b810000019839b801801c79839a66a50e399839a184000399839a01420e399839a001a
  | 1, 8 => 0x19839b994000019839a00000e019839b991a0e019839b98180e019839a00000e0000381981800019839b980000019839b811a
  | 1, 9 => 0xe3980019811a0e398001800000e380000180180e3867c6466a50e380039a001a0e380000000000e019839b995800019839b995a
  | 1, 10 => 0xe399839b811a0e399839a00000e399838199580e3998019995a0e399800199400e3980399991a0e380038198180e38003800000
  | 1, 11 => 0xe39fffffffff0e39fe39bfffa0e399e3fb9f7a0e39fe39f99fb0e399839bffff0e399839b995a0e399839b99400e399839b9818
  | 1, 12 => 0xfff9839bffff0fff9839b995a0e399839bfffa0ff99839bff5e0e399839bf9df0fff9839b9f7a0e3f9839b99fb0fff9839b995f
  | 1, 13 => 0xe399e39b9f7affff9e3e39f600ff9983fb9f5afe3ffe39f99fbfe3ffe01e01e30e39fe39b99fa0e39f839f99dbffff99fff995f
  | 1, 14 => 0x181c19e11ef03e1fc03e07c000001c1de01f000001c01e01c0000000000000000001c000000000000001e000ffff9e3fb9f7a
  | 1, 15 => 0x1e1c1c000000000000000000001e1c01e19c0001e0019e19affffe03e3e1800001e0001e18000000000000000001e00000000
  | 2, 0 => 0x1e3e21e60000001c1c001f00000000000000001e1c1de1800001e1c1de01c0001e1c1d811a0fffe1c1c1e600001e1c1c001f
  | 2, 1 => 0x1e0019e19a0001e0001e180000181c19e11e000001c01e01c000001c000000000180019811a00018001800000000000018018
  | 2, 2 => 0x1ffc1fe1ff0001e1c1dffff0001e1c1de19f0001e1c1de1800001e1c1de01c0001e1c1d811a0001e1c1c00000001e1c01e19c
  | 2, 3 => 0xffffe1fffe19ffffe01ffe001f0fffe1c1dffff0ffe00001ffff0001e1c1dffff0001fffffffff0001ffc1dffff0001e7c7de7bf
  | 2, 4 => 0xe0001f81f81cf1c7e7c7de7bff1c667c6466a50001e7c1de7bff1c7e7c65e7a5f03fffc1fe1fff03ffe01e01e30001ffc1de1ff
  | 2, 5 => 0xe39f839b995a0001f839a00000001f8001f9c00e01e1f9df99f0001e1c1df99f0e3999f9bf95e0e399839b995a0e399839bf95a
  | 2, 6 => 0x1f9f9e000000019839a00000001f9c1df9df0001e1c1de19f0001f9c1de19f0e39f839bf9da0e399839b995a0001f839be180
  | 2, 7 => 0xe39e1c1de19f0e399839b995a0e380000000000001f9f9fe19f0001e1c1de19f00019839a00000e39f9f9f995a0e399839b995a
  | 2, 8 => 0x1c01fe1c0e0000381fe18f03e0001ffe03000000001fe00000000000000000000000000000e39f9f9ff9df0e39f839bf9da
  | 2, 9 => 0x1fe1801801c001fe066040fc001fe01e00003e01fe001e30fc001fe0001c000001fe1fe1c000001fe000000000000000000
  | 2, 10 => 0x1fe000000e0001fe1f81c000001fe1e01c000001fe00000000001fe1e0000e0001fe198180e0001fe00000000001fe19800
  | 2, 11 => 0xfc000001fe000fc001c01e01c0fc00038198180fc1fe01e01e30fc0000000000000001fe1fe1c0e0001fe1fe18000001fe1fe00
  | 2, 12 => 0xfc001fe1ffff0fc001fe1fe1c0fc001fe1fe000fc001fe1e01c0fc001fe198180fc001fe000000fc001c01fe1c0fc000381fe18
  | 2, 13 => 0xffe01fe1fe1c0fc001fe1fffc0fc001fe1ff9f0ff801fe1ff5e0fc601fe1febd0ffe01fe1fe7c0ffe01fe1fe1f0fc1fffffffff
  | 2, 14 => 0xf1c667c65fea5fffe1ffe3fe7cf0001ffe20000fffe1e3e3fe6000001e001fe60fffe01ffffe1ff00001ffe00000ffe01fe1ffff
  | 2, 15 => 0x19839bfe000e399839b995a00019839a0000000198001ff400fc181ff9ff1e0fc001fe1fe1cffc667fe5febdffc667c6466a5
  | 3, 0 => 0x199ffa000000019839a0000000001fe0000000019839a00000fc199fe1ff5c0fc001fe1fe1c0e399839bff5a0e399839b995a
  | 3, 1 => 0xff99839b995a0ff80000000000fc199ffbfe1c0fc001fe1fe1c0fc19839a00000e3999ffb995a0e3801fe000000e399839b995a
  | 3, 2 => 0xfc001fe1fe1c0001e1c1dff9f0001e1c1de19f0001e1c1de19f0001e0001ff800ff999ffbff5e0ff99839bff5a0ff801fe1fe1c
  | 3, 3 => 0xfc1e1ffdfe1c0fc001fe1fe1c0001e1ffde19f000001fe000000001e1c1de19f0001e1ffc0000000001fe000000fc1e1fe1ff9c
  | 3, 4 => 0x1f9ffe0000000001fe000000001f9c1dffdf0e39f839bffda0fc1e1ffdff9f0fc001fe1fe1c0fc1e1c1de19f0fc0000000000
  | 3, 5 => 0x1fe00199400001fe0001e600ffffe000001f0001fe000000000000000000000ff9f9fffffdf0ff801fe1fe1c0ff99839b995a
  | 3, 6 => 0x1fe0000000000000000001e0001e1800001980019940000001ffe001f00000000000000001fe001fe000001fe001e180
  | 3, 7 => 0x1fe001ffff0001fe001ffe00001fe001fe000001fe001e1800001fe00199400001fe00000000001e0001ff80000198001ff40
  | 3, 8 => 0xf03ffe01fffe3f03ffe01e01e30001fe01dffe30ffffe001ffff0ffe00001ffff0001fe001ffff0001fffffffff0001fe01fffe3
  | 3, 9 => 0xf1c7ffc65ffe5f1c667c6466a5f001ffc65ffe0f1c7ffc6466a5f001ffc640000fffffe3e3ffe0fffe1e3e21e60fffffe3e21e60
  | 3, 10 => 0x1fe39a000000019839a00000e01fe381fff80001fe019fffa0001fe001ffe00001fe019ffe00001fe001fff8ffffffc65ffff
  | 3, 11 => 0x1fe001ffe000019839a00000e39fe39bff5a0e01fe39bfe180e39fe39bf9da0001fe39be19a0e39fe39b995a0e399839b995a
  | 3, 12 => 0xe39e0019e19a0e399839b995a0e380000000000e01fe39bfff80001fe39bfffa0001fe019fffa0001fe39bffe00001fe019ffe0
  | 3, 13 => 0xe39fe39b995a0e39fe39a00000e39fe381fff80e39fe019fffa0e39fe001ffe00e399839bff5a0e3800381fe180e39f839bf9da
  | 3, 14 => 0x1ffc1de19f0001e1c1de19f0001ffc1c00000001ffc01fffc0001fe001ffe00ffffe39bffff0e39fe39bfffa0e39fe39bffe0
  | 3, 15 => 0x1f9c1df9df0001e1c1de19f000198019995a00000000000000001ffc1dffe00001fe001ffe00001ffc1dff9f0001ffc1df9df
  | 4, 0 => 0x1ffc1c00000001ffc01fffc0001fe019fffa0001fe019ffe00001fe001fff80001fe001ffe00001e1c1dff9f000001c01fe1c
  | 4, 1 => 0x1fffe00000000001fe000000e39fff9fffff0e39fe39bfffa0e399839b995a0001ffc1dffff0001ffc1dffe00001ffc1de19f
  | 4, 2 => 0xfc1fe001ffe00fc001fe1fe1c0fc00000000000001fffe1ffe00001fe001ffe0000001fe000000fc1fffe1fe1c0fc001fe1fe1c
  | 4, 3 => 0xff9ffffbfffe0ff9fe39bfffa0ff801fe1fe1c0ff99839b995a0001ffffa00000001fe39a0000000001fe000000fc1fffe1fffc
  | 4, 4 => 0xf00199ffa0000f00001fe00000f001e1c1c0000f0019839a0000f00000001fffff0000000000000fc1ffffdffff0fc001fe1fe1c
  | 4, 5 => 0xf001ffffffffff001ffffe01e3f001ffffe0000f001fffe00000f001ffc1c0000f001fe39a0000f001fe0000000f001e1ffc0000
  | 4, 6 => 0xf001ffffe0000f1c7ffffe66a5ffffffffe1e60f03fffffe01e3f001ffffe01e0f001ffffe0183f007ffffe00a1ffffffffe001f
  | 4, 7 => 0xfe39fffff995afe39ffffe0000fe399839b995afe38000000000f001fffff9940f001ffffe0000fe01fffff9818f001fffff811a
  | 4, 8 => 0xf001fffffe19ff001ffffe0000f001e1c1de19ff000000000000f001fffffe180f001ffffe0000f001fffffe01cf001ffffe0000
  | 4, 9 => 0xfff9fffffff5effc1ffffffe1cffc1ffffe0000ffc001fe1fe1cffc0000000000f001ffffffe00f001ffffe0000fe39ffffff9df
  | 4, 10 => 0xf001ffffe0000f000000000000fe39ffffffffaf001fffffffe0f001ffffe0000f001fe001ffe0f000000000000ffc1fffffff9f
  | 4, 11 => 0xfffe67c6466a5fffe1e3e21e60fffffe01e01e3fffe01ffe001ffffe00001fffffffe000000000ffc1ffffffffcf001fffffffff
  | 4, 12 => 0xfffe01c000000ffff9839b995affff9839a0000ffff980019940fffe003819818fffe003800000ffff80019811affff800180000
  | 4, 13 => 0xfffe01fe00000fffe00001fe00fffe000000000fffff9f9ff9dfffffe1c1de19fffffe1c1c0000ffffe0001e180fffe01c01e01c
  | 4, 14 => 0xfffffffe1fffcffffffc1dfffffffffe39bfffafffffe001ffe0fffffe0000000ffffe1ffdff9fffff99ffbff5efffe01fe1fe1c
  | 4, 15 => 0xfffffffffffe0ffffffffffe1cfffffffffe19ffffffffff995affffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaada8aa080000a0c88a0080000885888808000022820220000000a1200a00000000000000000000048800080000000000000
  | 0, 1 => 0x4940000014600494000001460001e0000001e3024a000000017024a0000000170000aada8aa080000aada8aa080000aa920aa00
  | 0, 2 => 0x6de0000155f706de0000155f704940000155e006d800001555606c0000015414024a000014197061800001115200c60000044a5
  | 0, 3 => 0x59200024200005920002420000302a000160003302a00016000306deaada9ffff06deaada9ffff06de0000155f706de0000155f7
  | 0, 4 => 0x61c60104444a5634a0104400176142238642205614201044000561000104400005db400242146059200a3620a005920006ca0008
  | 0, 5 => 0x224aa1c9ca01f224a0149c001f1e380069b115a1a288879a881a1a280069a001a18200069a0008796201246000567de0104555f7
  | 0, 6 => 0x7b6a016de001f7b6a016de001f7b6a0125600177920abffeaa087920016de00084b40abfe8aa1c4b40016c8001c224a0149d419f
  | 0, 7 => 0x90341400200607ffe016df55ff7db4016df55e87b6aabffeaa1f7b6aabb76aa177b6a016de001f7b6a016de001f7b6a016de001f
  | 0, 8 => 0xe1464504400a5a6de4400555f7a6de4400555f7a0066682422a1a0064400400a1a0064400400a1d9341424200609034140020060
  | 0, 9 => 0xb039540160142b02154016000080155400001e0224b4149c019f200b4001401831a391069a015a10399859a894a1039100120142
  | 0, 10 => 0xb03ffedbeabebb03ffedbeabebb03f5401601e3b03f5401601e3b03f5401601e3b03f5401601e3b0355401601e0b02b540160183
  | 0, 11 => 0xc184060600620fb7f556de01ffcb55556c801fcb6ff5401755f7b6e1540175414b0ff5401645e7b4bf5401615e3b27f5401601f7
  | 0, 12 => 0x4d80aafe8be084d800a3601e001e381879a185a1c309878a98481c30183021840e1c6070640625d9a4062620620c184268602620
  | 0, 13 => 0xddb41e3621e60ddb41e3621e60ddb41c3421c60ddb4142421460d920befeaaa08d9201e3620a008494be920be6084941e1201e60
  | 0, 14 => 0xdffe1e3635ff7db6a1e3634b97ddb4befeabe68ddb4b4ecab468ddb43eb623e60ddb41e3621e60ddb41e3621e60ddb41e3621e60
  | 0, 15 => 0x41c0abde8ee0c41c0238606604224a61c9c609f2042618046085fdbf5e3761fe36d8b4a3741f83fffe1f7fe1e7fa6de1f5bc1e7f
  | 1, 0 => 0xe1c66786466a5e1c66584464a5e1c64504444a5e1846786466a0e1c0678646604e142678646285e10067864220080846682066a0
  | 1, 1 => 0xe3ce6786466b7e1c6efdeceeade1c6cd5ccccade1c66f9646ea5e1c66786466a5e1c66786466a5e1c66786466a5e1c66786466a5
  | 1, 2 => 0xf1ff7787667e751f9338726746fbee67efe66bf9aac66eba66bae7de6786577f7e718678653352e5d66786476e5e1de6786467e7
  | 1, 3 => 0x20980499811a0209000110112000180498800800018000181000200804898018fdf67fb667ee584947e9207ee03c7279b0678c5
  | 1, 4 => 0xe0000201101008008878888080400881019800c38d864f9873a12399049b815a7b6b816df811f224b8149d811f1a298069b811a
  | 1, 5 => 0x411981019940041110001114000019810088000e0988799991aae06cc78d98b91e309878b98581e288879b981a0e00887899818
  | 1, 6 => 0x18219879a880818219879a880818219879a880818219069a800818211021200000e11987899958061998599995a6553991459945
  | 1, 7 => 0x1a299879b891a1a299069b811a18219879b89081a219879b881818e79879accad1c319879a984818399879a894a1a299879a881a
  | 1, 8 => 0x1c319879b99481c319879b99481e299879b991a1e219879b98181e219879b98181e219879b98181c219879b98081a299879b891a
  | 1, 9 => 0x1e399069b915a1e399069b915a1e399069b915a1e3932a3333521e391069b115a1e391021311521e319879b99581e399879b995a
  | 1, 10 => 0x1e399879b995a1e399879b995a1e399879b995a1e399879b995a1e399831399521e399879b995a1e399879b995a1e399879b995a
  | 1, 11 => 0x1e39bafbbbb5a1e39bafbbbb5a1e399a7bb9b5a1e399879b995a1e399879b995a1e399879b995a1e399879b995a1e399879b995a
  | 1, 12 => 0x1eff9879bddff1eff9879bddff1ebd9879bddfa1ef99879bdd5e1e7b9879bd9df1ebd9879b9d7a1e3f9879b99fb1e7b9879b995f
  | 1, 13 => 0x9ebd9e7bb9f7addb59e3639f605fb99a7fb9f5abe3fdc79f99fbbe3f5421711f39e3ddc79b99fa3e3bd879f99db7f7b997df995f
  | 1, 14 => 0x249a1c99e11e9274b5c8be07c224aa1c9de01f0240a1c89e01c02400100140140000a1c88a0080000a0801e000dfbd9e7fb9f7a
  | 1, 15 => 0x2001e1c9ca00820014101400000241e1c89e19c0209e0c99e19a5921e0a43e1800001e0801e18000014000141800001e0800a000
  | 2, 0 => 0x224b4b1354b97224b4149d419f224b4101541972001e1c9de1882241e1c9de01c2209e1c9da11a2495e1c9cb468224be1c9ca01f
  | 2, 1 => 0x224be1c9de19f224be1815e197224be1c9de19f224be1c9de19f224be1c9de19f224bc149dc19f224bc149dc19f224bc149dc19f
  | 2, 2 => 0x224be1c9de19f224be1c9de19f224be1c9de19f224be1c9de19f224be1c9de19f224be1c9de19f224be1c9de19f224be1c9de19f
  | 2, 3 => 0x7b6be1edfe19f7b6b416df419f26dfe1c9df5ff26df4101555f726dfe1c9df5ff224bebdbdeb9f224bebdbdeb9f224be3cbde39f
  | 2, 4 => 0xe40a9f89f81ce3cfe7cfde7bfe3cf6787567b7a2cfe7cbde7bfe1c7e7865e7a5b27ff5c9fe1ffb27f5501741f7a25ff5c9de1ff
  | 2, 5 => 0x1e39f8f9bb95a1821f8f9aa8080411f8901f9c02e4be9f9df99f264be9d9df99f1e79b9f9bf95e1e799979bd95e1e39b8f9bf95a
  | 2, 6 => 0x3821f9f9ea8083821d979e8808265bf9d9df9df265bf1c9df1df224bf9d9de99f1e39f8f9bf9da1e39d879bd9da1821f8f9be988
  | 2, 7 => 0x3e7bf1e9ff1df3e7bd979fd9df3e7b5121751d73a6bf9f9fe99f3a6bf1e9fe19f3a6bd979fc99f3e39f9f9fb95a3e39d979f995a
  | 2, 8 => 0x6c0abda9fe1c0e80aafa9fe1834aaaa937fe030480aa921fe0004800000154000000aa920aa003e7bf9f9ff9df3e7bf9f9ff9df
  | 2, 9 => 0x4b00abfe9aa1849c0abfe8ee0c4d80abfe8be08491eabfe8abeb4b40abfe8aa1c4900abfe8aa084900abfe8aa084900012400000
  | 2, 10 => 0x4d80abfe9fe084f40abfe9fa1c4b40abfe9ea1c4b40abfe9ea1c4900abfe9ea084f00abfe9ba184f00abfe9ba184d00abfe9ba08
  | 2, 11 => 0x4fc0abb61fe144fc0a1ec9f41c4fc0897c9dc1c4fc00124154144fc00124154144fc0abfe9fe1c4f80abfe9fe184d80abfe9fe08
  | 2, 12 => 0x4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c4fc0abfe9fe1c
  | 2, 13 => 0x4fdeabfe9ffff4fd4abfe9fffc4fcaabfe9ff9f4fd8abfe9ff5e4fc6abfe9febd4fd4abfe9fe7c4fcaabfe9fe1f4fc0abfe9fe1c
  | 2, 14 => 0xe5c6ef965fea5dff4bffebfe7cd920bffeaaa08ddb4beb63fe608494be921fe607feaabffffe1f7920abffeaa084fdeabfe9ffff
  | 2, 15 => 0x1ca1bafbbfe081e39bafbbbb5a1821bafbaaa080491ba921ff404fc9abff9ff1e4fc9abff9ff1eefc6effedfebdefc667a6576b5
  | 3, 0 => 0x5921bbffaaa085921bbffaaa085921bbffaaa085921997da88084fd1bbfe9ff5c4fd1bbfe9ff5c1eb9bafbbff5a1eb99879bdd5a
  | 3, 1 => 0x5ff9997dbdd5e5ff91125355565fe1bbffbfe1c5fe1bbffbfe1c5fe1997dbdc1c5f39bbffbbb5a5f39bbffbbb5a5f39997db995a
  | 3, 2 => 0x4fc1ebfe9ff9c26cbebdbdff9f26cbe1c9df59f224bebdbdeb9f0481ea921ff805ff9bbffbff5e5ff9bbffbff5e5ff9bbffbff5e
  | 3, 3 => 0x6fc1ebffdfe1c6fc1ebffdfe1c6b4bebffdeb9f6b4bebffdeb9f6b4be1edde19f6901ebffcaa086901ebffcaa084fc1ebfe9ff9c
  | 3, 4 => 0x7921fbffeaa087921fbffeaa0826dbfbdbdffdf1eb9fafbbffda6fcbebffdff9f6fcbebffdff9f6fcbe1eddf59f6fcb412555597
  | 3, 5 => 0x8411fe921bb408495fe920be60824bfe920aa178001fe920aa0080015400000007ffbfbfffffdf7ffbfbfffffdf7ffbd97dfdddf
  | 3, 6 => 0x8495fe921ffe08495fe921ffe08495f4801f5e08495dc101dde084955448955e884955400155e08481fe921fe008001fe921eb80
  | 3, 7 => 0x8495fe921ffe08495fe921ffe08495fe921ffe08495fe921ffe08495fe921ffe08495fe921ffe08495fe921ffe08495fe921ffe0
  | 3, 8 => 0xb4bffe937ffe3b4bf5401755e3a49ffe935ffe386dffe921fff786df5400155f786dffe921fff78495feda9ffe88495fe921ffe0
  | 3, 9 => 0xe5d7ff965ffe5e5d77786577e5e595ff965ffe0e1c7ff964eea5e101ff964aa00ddb5feb63ffe0ddb55e3635fe0ddb5feb62be60
  | 3, 10 => 0x9821fefbaaa089821dc79a88088e95fefa9fff8869dfedb9fffa869dfe931fff28495fedb9ffe88695feda9fff8e7dfff965fff7
  | 3, 11 => 0x9cb5feb33ffe09cb5dc79bdde89eb9fefbbff5a9ea1fefbbfe189e39fefbbfbda9a29fefbbeb9a9e39fefbbbb5a9e39dc79b995a
  | 3, 12 => 0x9ebdf4e9bf5fa9ebddc79bddfa9ebd5421355f29eb5fefbbfff89ebdfefbbfffa9ebdfefbbfffa9cb5fefbbffe89cb5fefbbffe8
  | 3, 13 => 0x9ebdfefbbfffa9ebdfefbbfffa9ebdfefbbfffa9ebdfefbbfffa9ebdfeb33fff29ebdfefbbfffa9ebdfefbbfffa9ebdfcf9bfdfa
  | 3, 14 => 0xa24bffdbdeb9fa24bf5c9de19fa001ffdbcaa0886d5ffda9fffc86d5ff921fff49efffefbbffff9ebdfefbbfffa9ebdfefbbfffa
  | 3, 15 => 0xa6dffdd9dfdffa6dff5c9df5ffa6dfdd59dddffa6df5501555f7a495ffdbdffe8a495ff935ffe0a6cbffdbdff9fa65bffdbdfbdf
  | 4, 0 => 0xa6dfffdbdffffa6dfffdbdffffa6dfffdbdffffa6dfffdbdffffa6dfffdbdffffa6dfff935fff7a6dfffdbdffffa6dfffdbdffff
  | 4, 1 => 0xc901fffe8aa08c901fffe8aa08befffffbfffffbefffffbfffffbeffdd79fddffa6dfffdbdffffa6dfffdbdffffa6dfffdbdffff
  | 4, 2 => 0xcfd5ffb61fff4cfd5fffe9fffccfd55524155f4cd95fffe9ffe8cd95ffb61ffe0cd95fffe9ffe8cfc1fffe9fe1ccfc1fffe9fe1c
  | 4, 3 => 0xdffdffffbfffedffdffffbfffedffdffffbfffedffddd7dbddfed921ffffaaa08d921ffffaaa08d921ffffaaa08cfd5fffe9fffc
  | 4, 4 => 0xf921ffffeaa08f921ffffeaa08f921f5edea008f921dd7de8808f921552560000f921552560000efdfffffdffffefdfffffdffff
  | 4, 5 => 0xf921ffffeaa08f921ffffeaa08f921ffffeaa08f921ffffeaa08f921ffffeaa08f921ffffeaa08f921ffb76aa00f921ffffeaa08
  | 4, 6 => 0xfb29fffffab1af9e7ffffeeeadfdb5ffffebe68f93fffffeabebf935ffffeabe8f92bffffeab8bf927ffffeaaa9fb6bffffeaa1f
  | 4, 7 => 0xff39fffffbb5aff39fffffbb5aff39dd7df995aff39552571152fd31fffffbb48fd31fffffbb48ff21fffffba18fb29fffffab1a
  | 4, 8 => 0xfb6bfffffeb9ffb6bfffffeb9ffb6bf5edfe19ffb6b552574197f921fffffeb88f921fffffeb88fb61fffffea1cfb61fffffea1c
  | 4, 9 => 0xfff9fffffff5effe1ffffffe1cffe1ffffffe1cffe1ffffffe1cffe1552575414fda1ffffffe08fda1ffffffe08ff7bffffffbdf
  | 4, 10 => 0xfffffffffffffffff5525755f7ffbdffffffffafdb5fffffffe8fdb5fffffffe8fdb5ffb77ffe0fdb55525755e0ffebfffffff9f
  | 4, 11 => 0xffff77a7777f7ffff5f3775ff7ffff5525755f7ffff556df55ffffff5525755f7ffff5525755f7fff5ffffffffcfffffffffffff
  | 4, 12 => 0xfffff5edff5ffffffdd7dfddffffffdd7dfddffffffdd357ddf7ffffdd7dfddffffffdd7dfddffffffd56dfd5ffffffd56dfd5ff
  | 4, 13 => 0xfffffffffffffffffffb77fff7ffffffb77fff7fffffdfdffdfffffff5edff5fffffff5edff5fffffff5a57f5f7fffff5edff5ff
  | 4, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffffb77fff7ffffffb77fff7fffffffffffffffffffffffffffffffffffffff
  | 4, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 637 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 637 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 624 = true)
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
private theorem wjoin_576_637 : ∀ i, 576 ≤ i → i < 637 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_637 : ∀ i, 384 ≤ i → i < 637 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_637
private theorem wjoin_0_637 : ∀ i, 0 ≤ i → i < 637 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_637
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 637 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_637 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 637 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 1 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 22 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 54 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 54 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 54 → Z 4 i = true := z4_m0_0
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
private theorem z5_c14 : span (Z 5) 9 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 457 → Z 5 i = true := span_ok z5_c14
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 457 → Z 5 i = true := range_split z5_m0_6 z5_b14
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 457 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 457 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 457 → Z 5 i = true := z5_m3_0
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
private theorem z6_c52 : span (Z 6) 29 1664 = true := by decide +kernel
private theorem z6_b52 : ∀ i, 1664 ≤ i → i < 1693 → Z 6 i = true := span_ok z6_c52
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1693 → Z 6 i = true := range_split z6_m1_12 z6_b52
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1693 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1693 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1693 → Z 6 i = true := z6_m5_0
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
private theorem z7_c29 : span (Z 7) 27 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 955 → Z 7 i = true := span_ok z7_c29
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 955 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 955 → Z 7 i = true := range_split z7_m1_6 z7_m0_14
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 955 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 955 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 955 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462379429462016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462379429462016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462379429462016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113599__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (23 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (23 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113599__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446462379429462016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446462379429462016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113599__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113599__k11

theorem PEqualNP.Outside.V_meta_113599__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170578646622756034011099463417856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113599__k11.Seven.upper, PEqualNP.Outside.V_meta_113599__k11.Seven.lower⟩
