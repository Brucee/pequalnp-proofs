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

namespace PEqualNP.Outside.V_meta_113727__k11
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
def goal_63 : Nat := 0xfffffaeaffc0c000fffffaeaffc0c000fffffaeaffc0c000fffffaeaffc0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (3, 35), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 25), (9, 41), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 33), (32, 48), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (36, 44), (36, 52), (40, 41), (40, 44), (40, 56), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [1, 3, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 34, 34, 34, 36, 36, 36, 36, 40, 40, 40, 42, 42, 42]
def r2sG : List Nat := [33, 35, 37, 14, 22, 38, 15, 23, 39, 24, 25, 41, 14, 26, 15, 27, 43, 14, 28, 44, 15, 29, 45, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 33, 48, 35, 38, 50, 37, 38, 44, 52, 41, 44, 56, 43, 46, 58]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [39612704362022, 46261211631128, 46261279463472, 7877291939366, 39638608648236, 7753022450702, 23120029229345, 7778893305878, 46209873352718, 14474159722028, 46360582559782, 7786961833494, 39763515027504, 23270352497712, 23120029554710, 39612837142822, 46210259954721, 7787481933334, 14324069836302, 14474360008748, 7752771442190, 14474159396396, 14448876138529, 20938572703256, 46235508420652, 39664142587416, 23270739682840, 23146286558232, 46334225552940, 46261312433185, 7778404806678, 14448388351532, 23120415432982, 46334292662316, 14474226505260, 12184942153240]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 29
  | 5 => 366
  | 6 => 1566
  | 7 => 953
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x59878d1e4465483144623dc102a8df5b
  | 4, 0 => 0xcab51267c9f39083c57a5302c38127bebe4ee594baf339cfb51f3a1bb4a86493b198559aaf28b75caa5a7560a8b5e2449a0367ff80d616777d5d5fb37d19d0b26d9756c56b7cbbe15cdbfb1d584a099954ac5450499cdba1380c7e2926ed3d792055c66d20050a72169224920f86cc30059a1559
  | 5, 0 => 0x272a00ac26a1ee7d25def3af25d5e9dc258aab002535c53a251467f824dddaa524953c192425393c240c91f9225551f4210111c1209b2a7720563ca51fcacef91f44884e1f139f521ea1ff331c6693cf1c2b873e1b9f0f701b1b13771abf5c0e17c41038157b2601157428a515233b6c14a410e913b2ffdd13a00de4137abb8d12b6d5f2122592ff11f0e3c010401190101031950f24a69d0e7371270e1cd7ad0d9792070ce5ed8c0cad10e70c3140e90bc05a880bb96cbc0b4f8bc00a498ed10a43165408d188ad08ad806d08236d6007d6e6c00786cdbc07397fd806d68662057b4cd5052b0b760524cb04046d0e160352f1cd030086590208b0e300da57b7
  | 5, 1 => 0x5242bf00515079bc50c16c7350b110a55054c5a8502000b14f29cdb14ebdd1934eae58304dd499e84d981e1b4d8c37334d0801414c8d8e094c3240504bf479434bba490d4a879aa74a2ce1d749d4175a48ea7d8247c0ce91477bc488476a833646c025d146699a4d4592853545350fb44439c56643e64bbd4309762042bb2212409a266f406d94f93fc14ad73e400e993dfc4e3a3dfc3fd83d4d62083c82e6233b213ec63b0adc883ad480ea3a0cad8339b94ba139a528a1395df7be34f5ce2434399e6a33c66ce5337118dc32b06adb313c7fb73027b3392dd593d52d4171812cab45012ca5448f2b90a10b2a194e1029f455c928b23c9027fcff4527d74021
  | 5, 2 => 0x79951a1b79352c3f78cf7e5c78a79130780cde3776f086da7659f05b762a9d0e7616fb6075f85c1c75539b007521470474897ef374451508737b9eb4730c56d672e16e397139ceda700d18096fa1dcb86eb65eed6e7a439b6d865c0c6d2389436d0e64c96b3a3e316b0f1fe86a2f47956a26cc4769316163675b08bf65ac7131655e0b5665286d336527f66e64f1cc7364e30fa164aceefc63ab71dd62d47351627928c362531cc86113493960baecce5fd9e9c25f9c4c185f6df6575f23f1d95e56b7345e1deb845dd1ed2e5d78d50d5bc96f4e5b72803a5a1181c759cffc5859ba5ad9598eb69357bccbeb56b8c27b56553c02562439865526ebc8539b2a71
  | 5, 3 => 0xab94a49dab732be0ab3f1031aa87f783a905a175a8d6cd90a84ebb61a84ab352a7071711a6a7fa2ba5c530bfa5639beba5125c69a42e0c89a3f32028a3c14915a38cbafea2786c58a23b4022a1e3558da1a8a972a13f8eb4a0328c8e9fe39cdc9e9994889e504b659e0856559dd854229da1a9639b7e180d9a87582a9851efdd97a3035c974c77d8967562c09557bd309534132094e7814192b94ea0907487ff904416dc903116d28edef54f8ebb3a258e5f406b8de3a0ef89abd03687d90bee85b2fb558420a6e9837e3e9280b6abd57fba8d6d7f612b437e036f157de6a4d37d6c22747cbce4097c2195a57bd1ac707b25e1e77ade9a227a4e45bc79bbc1d9
  | 5, 4 => 0xd30ffcb0d2b93243d1d77a46d16a135cd0c543c7cfe833cbcfc4220acf6d6f8ecf4eb536cf2cc568cebb7106ceb4ce25cdfde975cadbe3caca475fb6ca3d1a8bca1212f6ca0d7c29c9f8a85ac97f4158c8166731c73f5219c6e87316c69d9356c6327cf1c50eb80fc3a228f6c3819160c340f02dc3158424c1e26c29c17de911c0df054cbf72262fbf5d2126befa2eecbe9b1117be3e95c8bcc6d318bc4f8156bc4f72f4bb8392bdba7bf324b9b8f2fbb94c7197b7fcd292b7d063b9b67db366b63a779bb544887ab34ff0b9b3344079b3013090b2af63bfb252ddccb2498f8bb0b68054b07f29a3af500badaf47845faf286d44aeff21aaada80679abcce891
  | 5, 5 => 0xfec094d7fdcadb2ffcbe428afc778228fae45a91f99131bdf8f2e134f873226af81bcc1cf7e84d37f6433f11f63b8c60f5a671b1f59ca541f53e6d23f4594b37f4523229f409ff9ff2f2f485f2f2dc26f29c61d0f0d06367ebb50a35eb3d12f2eaed6be6e8612ce3e727e803e20aad7fe1fbc7ade1528627df9eb779ddfb9bfedbf6edecdacd6e9edac6da95d9b34793d83aa827d7f20831d7d1066ad79a24cfd78f07aed769ce4bd694317bd67ffbbfd67740b5d66446ce
  | 6, 0 => 0xa3b9de90a1f104709ef464309db0d9209d94d8e095cae8a094735c209447f5109308a850903f87a08fec1b208df58de08d010fd08ad806d088fc13e0885999c087600ac0871fc6c084de90c0846951a0808e29207ae8484073d06f206fc084b06b19df906ac1f1606a0f18c04d91b3504acf97404828fb1046f8cc1045a31c50431f85c0425e619041fddb2041ed5b4040f9ee503ab7a99038203d603521989033d4fa7032c26c102fc949b02e750dd028e06ff0268e32c025e5084025da04a0243a4f001d1a7a201cfc98501b052b501741f6c015e878b01050fb400e6083400d2cec20084736000472e260044de7a003333de002290b3001a779b00094a57
  | 6, 1 => 0x13a1ad8d133c75d612ef76b61299b3c4128f886a128f11a5126d6a0c1252992811912a05116e9b1b116c9fbe11647fb010db8f9d10c2d2d710b445041094c6c3108d6dfb10583fa81045747f1031b8821030e2240fb6d44e0f812a900f7157fb0f40c0270f3e842d0f1d4f220eb3078d0e7a64700e6fec5d0e62efad0e38b01a0e35ce700e2208050e189a420e080aeb0dff27980de3c6b80dd920b80d8980780d73b5410d6a67000d5989820d3b0df90ceed2df0ce858740ce0e7820cb26ec30c948dea0c8aade10c4cfba40c2ff2a20bed97cd0be3ffc30bdbd5160b9658c30b8506bb0b3908650b3716a10b334bd70b1d022d0b0e6bfb0ad103d70a642bcd
  | 6, 2 => 0x1e5f21ae1e19118e1dd579531dccb8361dcb34721dc13c901db5417c1d6436e31d5b138f1d5416331d41fc761d33b1711d2ffa051d1fde3d1d0450ab1c83fe771c7200081c1b380d1c1389a81bc500281b34538a1ade1e521ab036231a7543dd1a6b01df1a69057c1995accb1993ecc71980755219801457197916fb1939724f1903006a18f7901a18cdf4fa18a8ff3f18a57000184038d517b577ad17b01df217a4fc3a178de77e178dd16617442904172c9edc16c82cb916b44192169a44a516764e001642b0ca1631d049160ce56915c7d8c51584d33a156585c31501900414d9ca7014ba439b14b67c2e147ca2171478c2a5146d490c143d2eea13ef796e
  | 6, 3 => 0x27f4bb4c27b20afd26c3e2b626b7adad26afaf83269c477626828970264d853d262c23dc25be15cd25826ef3257fed712535c53a2532ea6b250324b124dddaa524a018cd247d35e9243361de23cad6bb23c3623923b8b18123b3cb3f23844d1823708f74236fe34123657fba235f7753233463e32305ffcf22ff1e5d22e474b7228e6aa22288623b227d76022226ea7e22094a8b21f09a2a215bed4a214fd56620f75b5a20ee334f209e212c20836f58207d6396206782c9203a2c2b2038b5822012dee1200c28942001fb171ffca32d1fddb2491fc70c141fc1d7dc1fa9db7a1f84781b1f1d5d6b1f1467ed1f01a0ae1ef4fbe41ead63031eac8e6b1e61c7a2
  | 6, 4 => 0x32b211fe321213ce31fe0d0531f93b9e31edca9031e189b73198182a315a4b083146f457310c0fd730fbee6230cf848730cbe07c3093d183308c36d73058c065303e0e912f7c77152f3f17542f08af502ef354fa2ed712c62e6976b92e672da42e5ce8c32e4a73772e30d4252e1e3c662df5eb342dd3b0c72d85d3ab2d1d0b902d15b2c82cf851bb2cd656902cc8467a2c9338ff2c6fcbe02c4ad57d2c3046c52be61b3c2bce28e12bc607db2ba593ef2b74ada12b2d316e2b0586a02ae09e972a5e4fbe2a561c562a25a1182a12a1d929e98c4a29d6dfe12993631c2988b0dc29427218293ab3902938c7a728c57cdb28b2c6c828a4c6e328752437286fd645
  | 6, 5 => 0x3f6dc2573f4d2ac13f2cff073e3495853e2197f13e1787fc3d9db2e13d5d806d3d40ee4f3d36f8e03d26d8da3d192f863d0964093ce31c9c3c9b23ae3c998df33c56390a3c4ba5913c22555c3c144d0b3beae5fe3b599c493af3b2e73ae911df3ae7d0a73ae393553ad0183e3a9a58ff3a3ec4f939f1ce6839efcfc439d715a539adcc95395e69353918baac38ca7f2e3882791f381b167137866f1137334e0e372ec033372947ae36fb740936f346ac36a75b3735bd60913571c985355a3f8f354c7f0a353ea5f834c87da2347569f2346c4504344a042034477e9434439272343038db33c80da233b140363334e2be33292e0733201ef3331d4d4f331a168c
  | 6, 6 => 0x4bc75c214b31b3d74aef72714ae52d904ade30344ad9fac64ad038224a9b0fa04a5bf5944a3793cc4a0e187849d8cf4949d4a19249aa6efd497a6ab64939fe0a4919086e490a157348ee458948dc2ce34864be7f483b77cc482bb89b481a67fe47fcf26e47e41fba47a13865479e02204768e364476781d1475281cd4721432846e95f6c46c276fb46c0106846ade5e5469df156469a77254656d1594572d42b455ed0b1455665ca45492157450ccd3d45071e4344876eed447fdc73445e8f474426e43d44011c5c43f7ab1843ecfe7f43c6392d41a9141c4169d568415e26f64158260c411f39114114ea4140fae40140e4399240bba6ab406f51403f8917d6
  | 6, 7 => 0x5514cbcb550abdec54daf3df54d31b0054b5fefb549a0f155485cacc546fa0ed546e32485448f6175415a57f53d9e845539b2a715346aa805326827b52f0d9d752e5fe1d52e012ef52d83cd952cab72252ca738252c2bfe95295d8ff5219c4bf5205b3f851fb89b951e7ed3f51d9883e51c85018518c985251042cd050f3d63550f19bae50d2440450c3a06450bd7cb650a658f45054c5a8502fe9644fe0b0b34fa863c04fa25b594f9c67dc4f921ee24f9097724f845e224f73099e4f6cd6a04f5a5bb44f4d4ca74f2ad7144e36b7ce4e2f67324def34be4d9404604d793c804d6d785c4d5425494d4ed8184d14fd424d0801414ce105324c0777b84bf13adc
  | 6, 8 => 0x62c92c5362ab79106269df1162697a5461acde47618f6310615ffae861313ef860e511ce6023d3335ff46bb55fce5da45fc9a70c5fb4ab965f83559f5f686caa5f4cbe1b5f3efd5b5e1deb845de3b7625dd646e05dc0b3195d9d2f0e5d794da95d06d9565c6940c95c3c62325c2a66c35c22b63d5c1c8a2d5bf149865b4ba1255b0f21b05ae49c8c5abdb0d15a9fccc9598f40cb598eb6935979cd845948ee2a592bda1e591381dd5890fe3358732acb585a52f157d2d9175799dad3577015745766447b5754e18156bf0661569dbf2156934c7f5672e7af562439865605320655e6ae0255d024dc55b48776559bd297559744bc557ba2615545d1d35519233e
  | 6, 9 => 0x6d327b946d07e3fc6cba84516c6352d66c138ede6bf6acb06bec80e66be2a0816bdd55766ba5b0ff6b31090a6b00f3086addc8c76a937e0a6a7784b66a77798b6a5b304c69e439ed69af61e969ad9a01695fe4d2692ce4c468f336c768d60ea46814ae6b681424566806c501679aee0e674c24b8673af5f1671e27a766efc2f466d0fe6c66b38cce664c1a9c6632b3ca662d86e86628f90d65a6801c65a14d3b6581a1616564cbee6563edc96551e3f56518378f650d81cb64dfbe9564cf1649648dba396486675a646e4d73646c648764678459643bdc2a6435bcad6403955063a95cdc63a192d263767e4c6371a439635c27d36354f8426343286f62d75178
  | 6, 10 => 0x7aad83837a9f17437a70a1137a3223ef7a2ddffc7a0d9b9679fd4a7279baccb27995a4537950fec67926355a791436eb7909532c78eaae9c78c8c111788e6d497854bdc0782529a177cd9d5377c33c6177b8fdbf775fc391773177ad7730f7cf76dc09b276bfe6e57617859875f1962675e3984675d6bc96752b5266750cfe99750a9f4874d3254174add00a749da263746e26a77458339a7348c70c733b9f8972e4e7ad7261234f722597be7206a3bd71a325ef715b5fcd71546271714e82a67098afc67094df4c707ed3ad707d2cc3701b844b6fde726c6fc4e85e6fbd6a8e6f8047b06f6cfdc96f0617e26ed282656ea524106e75901b6e67fb316e063fe5
  | 6, 11 => 0x84a4c8ce84a4658f84941dc1848e1e57847c4d188427d92283da7b5d83d798bb83cd53da83cd507783661999834b4d2e83441bde833ea17782f6ba2d82f63ec282e5648582b5cbb582b1dc9882b13dda82aa407e8256b78f81f8d22381f7e2f181e036f781da28c281b0b02f81831c858115ff0681029ce380d625bd809fa5f5808bda1d8082700e804b21bb802683fb7fd69ac67fb6138e7f960c2f7f9580077f8ce1837f5baad87f33bddd7f26fb997f1c00e17eff31c87e8958137e7c96a27de4a6ad7dc4c1257dc42c327d7629697d36d36a7d24f7ed7cef36237c7b64437c696c817c1be95c7bd502e87b77141a7b0a09c87af77c187ae098ff7add20e7
  | 6, 12 => 0x8de8cc398dd142508db529bc8d7d9de38d67aa9a8d52b23b8d38df1c8cde14a48c7da8028c6e553a8c6bdf208c66b7398c22ca0a8bcca44d8bb440378b477cc38b2a03508af03ffe8acaaaa68a90f35789e2b31789b7e9ab899b077d899ad29d8950959a8921a23c88d3531a88a54dd588659a438847cad2882df5cc87b277288799548b878245b787613c02875c9fc48751f4ce874118d1871a62ca8719c60586ee53f286de55ca86b25e3c86b17880863c4b93862f5c95862636f0861b183485f987dc85e4d3c685d58be585c92b7c85b2fb5585ae79a885add12885a6dfa285a0a7a98589e3818587a68e8558477d853821a1851c617a84f622e584bd1475
  | 6, 13 => 0x9642163b9629fe669621824895f5585f95f2c4f695e9fbce95e0d62995c8481a9569885d956870619562b9fe9545b3bd9533171e952d84f8949861fc945f04c8945ed843944c28d993957d8f938889679387f313932c3d9a930afb6392e3794a92c0c2d992c0287b92bcdcb392b15966926bdd13925fdf949249296d924602ac923b4d439211fbaf91d02bb9916aa19a915b51159142a9d2913376dd90f5097d90f4a3c290dff35d90a217fc9093fc129067e28e905f544090583bbe90571a8c90539ba690057e1c8fcf141a8fc3e4568fbce6fa8f867e048f646af98f5b1dec8f5a75df8f4780bc8f2c0d788ef934e88ee7445a8ebfe1518e8408d48e03bf88
  | 6, 14 => 0xa05598a7a04e9b4b9f90bdbe9f8abb5c9f7e838f9f5d440c9f550afc9f1ada149f15bd259f0723329eb7a3689eb3a6449eaceaa39e9994889e8973859e7a808a9e687bc49dfae9869de4668c9ddbf9879d7d37fe9d704a089d6fc8f59d5ddd8e9d0005a59ccb56669cbc28c69c64f7779c4fe18a9c3e1d799bbafde49bb415229b81f9059b0f680f9b0babae9b0878569ae784289ae3e8cc9a91fdfd9a77895a9a11fa2699974f5499903105997fdf299941429c993d5a91992f0a0498594b849838bfd698258e3e97eb23e597cf08c697a3bd989797246597707cc7974f65e9970ee74596f89760969b27b3969ade5896855558967d50c8965708ef964765fe
  | 6, 15 => 0xa9f38682a9ec1411a97f509da9688a41a9526ca4a93f0c6fa93b8917a90b9588a8f5715da8d97d79a8c6bb9ea8860ce2a81e522aa791a954a7876473a7402b2ea7352ac6a72b1c00a71550b8a70a29ada7071711a6fe2c77a6f23cd6a6d91a4fa6b33699a6b04f5ba69dbdd1a659fc6ba64154b5a6402e78a622ed8ca60e9a5ba5f1f7dda59e82b9a5894032a582e753a52d92a2a51cb025a51ae2c5a46cdf88a4620c65a3d3b762a3a4d841a3a2a797a35f9fd5a3501cc8a34e9104a34c049aa2fca24aa2f7c798a2845312a2822732a25f8e54a22be5fda188d53da14033bda138dcc6a137312ea0c89a53a0be871da0b35caaa0a730b5a060c86ba055e729
  | 6, 16 => 0xb298777bb272409bb26b278db1d4294db1acf4cfb18b9d34b184f7d2b1761377b16fdd3fb13bb3ffb1072594b0934c7db0819fafb0651da6b060196ab04949e8b043c4f8b03a8612b02599dbb01037e0aff139ebafb2ac05af855c3aaf847677af455a95af399e33aeffabe2aee7049fae9a16dbae761a3eae208999add15b64ad84b975ad5e3b4dad468816ad438979acf762b0acf202e9aca9b182ac87f557ac6601b3ac4a9aa3ac44923cac3dd80eac27b00eac0ec2d1abcfc589aba6a522ab759d1dab6263abab40d826ab326613ab3257b1ab31f666ab23bad7ab0c0567aad92bafaabbbd70aa9e0b5faa8b4e93aa1edc76aa1b1186aa00af17a9f65c2c
  | 6, 17 => 0xbd1e8435bd1b794ebce777c6bcc585a9bc987d89bbf3e96cbb9e01f2bb9df1ffbb1e73e5bb1d02e4bb0ab1c1bae1668cbae11e44bac24f0cba98ebccba8ecdccba806fdfba44c94eba3f65f1b9f80dc2b9e5d7d3b9cd3d68b9cb3344b9586fefb8f060e6b8d98466b8c2e8eab8b6a6f7b8b0067bb8a0601eb84ea269b8391510b81be427b80a1764b7ed4b8fb7d870d8b7bdb280b7a9b469b78887c6b7836db8b74203acb6915068b677fa86b6149ba4b6043ba0b5ac9716b587f407b552fd2eb53e01f7b532593cb51e363cb518aa42b51561aeb5058be7b4f3c0b6b4cb32d2b4bd2932b4124c57b38e569bb319ff4bb310aa4eb3060b73b2e55436b2d771eb
  | 6, 18 => 0xc8d6b27ec861adecc8404328c83b68bac7fde1eac7f3b449c7f0881dc7af3e81c7491233c71c2625c719b06ec709aed7c6afe9e5c6a3b830c69b0de9c652b378c61e8356c606effbc59c8622c5938cacc54edd83c52444d2c4f8b4ddc4bce472c4ae5d00c4573584c444b9b7c42541b4c3eeda54c3d57869c39d1bfac396b020c386462ec33b7b66c2e24138c2db43dcc2d4eaadc2a39d95c290f99bc25d03a1c243841ec20b2c20c19ddbe4c183ea12c14dc08dc12c5f25c107291bc054e321c013db1cc009e08fc003e921bfd040cabef7e71bbe934fb4be8283bbbe4b8b82be4b7f02be3199f3be1a6529bde7287ebddaf57fbd515fedbd50df20bd336f56
  | 6, 19 => 0xd1c2bfe3d19883dbd192e946d17c0583d179b597d1678902d159b388d1348cf6d123383dd102c2cfd0fec72ed0ef8261d0747275d069b8bfd046bf35d0169b68d00f825acff6bfd3cf6faa1dcf42962bcf412155cf2cc568cf257720cf14380cceb4ce25ce7d85b8ce496112ce2d2e4bce0245aecdfd96b0cdbf8c0bcd9594b8cd5739facd380d04cd28d144cce1b1b3cc5fb16fcc3a7a0ecbd0e412cbcd9f62cb72cf32cb6d6a53cb6c4364cb54035dcb386321cb31c3ebcb1c18f4cb112c55caf4afa6cac03323cabd5f0aca9bbd7dca8ab1a8ca30b0e2ca118b63c9dda500c9ab2405c937efe0c9068fe8c8ff8727c8ff4eb1c8f46d55c8e55ee7c8d6c0e0
  | 6, 20 => 0xdc404a56dc331ca6dc078996dbe51880dbd7834adbd5f4c0db8c67d2db8b834bdb3caf0cdb15c103dae18d5ddacda37adaa2021eda80909dda5e0d86da45ffc3da447ca2da3cd856d9b34793d9984439d986f86ed8f6c28dd8af0c8ed87739cbd866a9d9d801cf71d7ecf578d7d1066ad7b1e63cd7b0afd5d7a547b1d794942dd7806947d775e161d75ce420d75cce08d6f7dcf9d6e942bbd6c33523d694bbb3d634f047d61aff2cd61a96fad5ff7197d5c70b38d5b2fa9ed5620d4dd4cd5e99d459d9bfd3edf5f9d3ca4879d3813285d3011eefd2ed4bbbd2ce36d3d2b9bc7bd2a19f05d29ce071d25e850cd25e0e47d2534c70d234dbe3d227e44cd1d895e8
  | 6, 21 => 0xe6f1d9b2e6cb31f4e6b34bcce6ae5d5de6a3e1f4e692b722e6921d42e689cb6ce66d6b0ae66b4418e5dda909e5c3ac6fe5c296c6e59f57d4e598f35be597b23ee546899ce542f610e507d126e4b7ebd3e4aa6efee47faa4ae46f8a9ce46f7484e412e6d6e360b4e7e33301d0e32e73f5e3120e08e2a6c823e29091b2e25fbd7fe2575edde21c3aa4e1dc4a37e1bf96cce196d77be1933521e12b4448e11ef245e1091038e047c9dbe025fc97e0015e6edfd44a7cdf5a87b6df580298df5374bddf147c1edf0a453fdf009a85decbc8ebde7c5fa5de2b48bdde15b8ecde0a3a45ddb835e9dd859ac0dd7a362cdd2e1100dca9a128dc8c2deedc711ea0dc523903
  | 6, 22 => 0xf0e5c91bf0c0b67ef07894a5f0411a71f02f1c02f0223d49f0026914efeea7d8efcc3f19efb579d5ef924ed6ef5806eaef0e13f6eed23d48eed05fdfeec703b6eeb67926ee856471ee5cba10ee484ac1ee174f11ee086729edf3e471edf31a1bedef1a14ed7399e7ed28660eecf0a546ece57c22ece3ed54ec97431cec661b39ec48cb62ebedbbdfeba47f2aeb955f74eb735b7feb70c905eb6d7619eb5a66e5ead0603ceaca97baeaa23a4dea9b73f1ea87845bea715d8cea46da05ea18acbfe9ffccc4e9eff5dce99a4874e98017e0e957ad7ee945fffbe928b7ace908ee1ce907c449e900ec01e8f85e2ae8e2d05ee8ac5fd4e7b66dc3e73ffacae724024a
  | 6, 23 => 0xfb83545afb7326b3fb6dc29bfb6b10b0fb3bb51ffb2c1695fb2b683efb0411dcfaf3526afad88e56fac1ce00fa80feb0fa76577afa407ab6fa2bfcc5f9c3f837f9ba6bfdf997eb12f9276cabf923d1ecf8f2e134f8ce71c0f81bcc1cf813c818f7e8d76ff719df12f70d7b72f6f17fddf6d32e34f69eef82f66a53faf6561caff61a6ac5f5bf0662f5a82f9ff582fd0ff573c287f5392904f5013eedf50128d5f48d1ed8f486283cf4170662f3dafe7ff3a89d57f38dfe05f38566fef37dea94f3521ca4f2ef1263f2ecd598f2e9132ef2e0340cf29c61d0f29c2aebf296c63cf1d70920f1ba14d8f1a0e09df1963a35f185ee43f1569b54f1385405f118a607
  | 6, 24 => 0xfffbb9aaffef6679ffe9bb3bffbed04cffacf1c7ff995fd2ff6cf4caff63f199ff62afe9fee8feb7fed977edfed81b5dfe7c009ffe3526a8fe1b79eefe182bdcfe08e54afdc28486fd6d7347fcf7cf8afccb5bb4fcc980e7fc7258b5fc606629fc24eccafc23a1b0fc20ba72fc194883fbf151fefb872f22
  | 7, 0 => 0x106456271032ba230f1d4f220f13f97e0efed3900ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ad3837a0ab417a50a4423ee0a3b9de90a3766280a2d9449092efea2090f95ba08ad806d089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b8800065beee505fd5b9805c16e280580a2f70521868c050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f52740298d1d7027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x21929846216e0155216351582151742e20e67c2620c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f656e7a1e268b4a1dc4750a1d96888e1d2c03951cbeb3591ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a9ea57e1a8c5d501a6b01df1a3cac251995accb18fbccf418723762184038d51824b7dc16be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea145da40e143d2eea13d3d5aa13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3
  | 7, 2 => 0x304e092f303e0e91303dcaf1302f7f702ff722cb2ff1a1b42f7ab1342f3f17542e672da42e5ce8c32dd41b8d2dd3b0c72da2f9af2d85d3ab2d6758192d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e29a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a86726e9630d269d98d625f1c52f25d677f72597ea112527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c76841233e2fb2228477082264100421fac65c21bd913e
  | 7, 3 => 0x405b27603faa0f863f904bf93f594dd23f3fdaf63f1629953f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3c4ae11c3beae5fe3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b39a906a338ed936338a530ae3882791f3800e7bd37f376e33747a33c3728610b3726a6e336b9e36f3635668a35ee7aef35a0434c35847f2a3542839334ee3c5034c92e3433efb1fa33cfe40333c0338b33ab47e9337bd49d332af0ac33201ef3331a168c32f0feb832e91e73328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065
  | 7, 4 => 0x505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e0075444def34be4dbd02604cf333df4ce293504c7f67984c2c42b44c0b7e384c06b8254bb7b2f94baae61a4b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6496505ac4926913c4919086e490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b00846e95f6c46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed045071e4345061d5f445a49b8443626984426e43d4421c37643839dd5437ad2c4435117054318d0d442d74538425fb3334203767241f7bc0441d1bbf641b38e97416bc30e4114ea4140cf7f4240cad1fc
  | 7, 5 => 0x6104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f4cbe1b5ee98ae25ecc520e5ea5d7675e6e6bde5e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a96e8a95a2630c359e8706d598f40cb598009fc58f343c758c48c98584e7c465800af935795b1c456e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d53a382e352d1c64d5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc5063bd81
  | 7, 6 => 0x73c9d6b4734110bf733b9f897333f1ae7306f3a572e8feaf7220167d720dae277202970771c04099717442d67147ddb0709395f4704d82d86fde726c6fbc80dc6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d508f746d2c97716bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed567e78b16672bcafc66846b486645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65a14d3b6551e3f565440bea6513560f64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab791062a9da60624424396222d9da61e3275261ae995461959945613ba461
  | 7, 7 => 0x84b43a9184a986b684941f588438049883cd53da83b40fc9831a15d582f63ec282859975823479d081e036f781c9af7b81a360e58115ff0680a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b885a3e7b3afd9f7b301d977ae1cc027acd31b57a6335f07a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7783810287825282078247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f9976e6d0367634d98b75e3984675a50a60758f91987562ec51753e177d751d4ba0
  | 7, 8 => 0x96d76d9f96a2744c95fd810195e9fbce95267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df0192b159669274261d926bdd13922d4f2d9224dfdb907c9566904ea41b901a8c90900c538b8f8d75078f8d1c798f4780bc8ee8e5178eb607618e2d73338dc45a808dad65468d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8bbdd7668b9539878b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd588a158da884a1a7e87d0b47b87a82f6b871e73af871cce66871a62ca86e89b8e868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b0
  | 7, 9 => 0xa77d2f0ea72ba4caa727e641a6b33699a659fc6ba5bbe715a582e753a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba4656b12a45ad57fa34c9010a33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a7a04e9b4b9fa82ea49f7e838f9f58456f9f47bbb29f15bd259e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d2d330c9cd679fa9cc9eb919cb62c479c296cd39c172ec79b4019af9afd85b69acb4d9c9ab8b7ce9a26709e9a14481b99eeea2499cf20bc99a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff498a7e0039847b04f983672d69831b2f1978f8c239716e5d696dc2e25
  | 7, 10 => 0xbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b0067bb7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658b69ef75fb665dce9b645ef01b6245d62b6149ba4b5ac9716b5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb32ec8b4b20d9da0b1ce9eb1b1928328b151fdb6b0d55eebb030705fb01eb719b01037e0afa94676af969bdaaf455a95aec04cbbae9f33ceae7dab5fadeb8e97adbee75dad8192d2acfc9db3acfa5fb3abd1ce00abadfb45ab759d1dab280454ab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3
  | 7, 11 => 0xcc576b08cc35c40ccbc63ce5cba5222acb9fab22cb54035dcb157577cafd6bbdcaf3b50fcaae8294ca9bbd7dca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5906acac551dce4c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc05c9a54c0162ac8c003e921bfd79ce2bf8b44f0bf70b8b3bf569422bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571d
  | 7, 12 => 0xdcaa4c93dc657821dc2d1153dc07c560dbf59c9cdbacb6aadbab524fdb8b834bdb44c7a0db399693dab80af6da86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed866a9d9d801bec7d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d5917888d541c232d52d5ae1d5277cc3d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d29ce071d1fce127d1f178f1d14559c6d04b8feed00f825acfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd9594b8cd5739facd44cd80cd28d144
  | 7, 13 => 0xefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7ebedbbdfeafad8feeae4bbcbeaddbe6fea3a2400ea18acbfea0da6b3e9bd5441e97a4e34e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de334c597e27d7739e26bf825e194e30de1933521e17d8ef4e16a1d4de15485dbe1470e65e1077c27e0cf511de08f6067e0655558e0301383e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27
  | 7, 14 => 0xfffbb9aaffe9bb3bffd2a1d6ffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfd53b015fcf7cf8afc3620f5fc20ba72fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf80d7f7af7d55f41f78bea83f76d0a1af6a2d07af672b767f65560c0f62e76c6f5013eedf50128d5f4b826c9f48b452bf2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9f0026914efea776eefe7f471
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0x5555ffffffff0000555555555555000055550000ffff00005555000055550000555500000000000050500000505000003333333333330000333300003333
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa00000000
  | 0, 4 => 0x33003300330033000f0f0f000f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xaa00aa00aa00aa005555550055555500550055555555550055005500ff00ff0055005500550055003333330033333300330033333333330033003300ff00ff
  | 0, 6 => 0xff00f000ff00f000ff000000ff000000f0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa
  | 0, 7 => 0xffffff00ffffff00ffffff0000000000ffff0000ffff0000ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00000000
  | 0, 8 => 0xa0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a055505550555055505055555050555550505050555555555050505050f0f0f0f05050505050505050303030303030303
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa
  | 0, 10 => 0xf3f0f3f3f3f3f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f
  | 0, 11 => 0x151515153f3f3f3f151515151515151511115555111155551111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 12 => 0x333033303330333033003300ff00ff003300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa2222222222222222
  | 0, 13 => 0x33333333ffffffff33333333cccccccc333333333f3f3f3f33333333333333333333333330303030333333330000000033333030333330303333000033330000
  | 0, 14 => 0x3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc33333f3f33333f3f
  | 0, 15 => 0x554455445544554455005500ff00ff00550055005500550050505050f0f0f0f0505050505050505044444444cccccccc44444444444444443f3f3f3f3f3f3f3f
  | 1, 0 => 0x5555555544444444555555550000000055555500555555005555505055555050555544445555444455550000ffff000055550000555500005550555055505550
  | 1, 1 => 0x5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555550505050
  | 1, 2 => 0x555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 3 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577
  | 1, 4 => 0xa000a000a000a00099999999999999998888aaaa8888aaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 5 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 6 => 0xaaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aa00aa00
  | 1, 7 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 1, 8 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555
  | 1, 9 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8
  | 1, 10 => 0xaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 11 => 0xaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaa
  | 1, 12 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaa
  | 1, 13 => 0xc4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 1, 14 => 0xcc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0
  | 1, 15 => 0xcccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc0c0c0ccc0c0c0cc88cc88cc88cc88
  | 2, 0 => 0xccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0c0c0cccc8888cccc8888cccc8888cccc0000
  | 2, 1 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000
  | 2, 2 => 0xcccfcccfcccfcccfccccffffccccffffcccccfcfcccccfcfccccccccffffffffcccccccccfcfcfcfcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 3 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcccfcccfcccfcccececececececececdcdcdcdcdcdcdcdccffccffccffccffccffccff00ff00ff
  | 2, 4 => 0xe0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0dddddddddddddddddddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0
  | 2, 5 => 0xececececcccccccceaeaeaeaeaeaeaeaeaeaeaeac8c8c8c8eaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaa
  | 2, 6 => 0xeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 2, 7 => 0xeeeeeaeaeeeeeaeaeeeeeaeaccccc0c0eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000
  | 2, 8 => 0xf000f000ff00ff00f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 9 => 0xf0e0f0e0f0e0f0e0f0e0f0e0c0c0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0f0c0f0c0c0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00f
  | 2, 10 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000
  | 2, 11 => 0xf0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0c0c0c0c0c0
  | 2, 12 => 0xf0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 2, 13 => 0xf5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f0f0f3f3f0f0f2f2f2f2f2f2f2f2f0fff0fff0fff0fff0f3f0f3f0f3f0f3
  | 2, 14 => 0xfaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5
  | 2, 15 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaeafaeaf0c0f0c0faeafaeaeaeaeaeafaeafaeac0c0c0c0faaafaaafaaafaaafaaafaaafa00fa00
  | 3, 0 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf0faf0faf0faf0
  | 3, 1 => 0xfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf0f0fafaf0f0
  | 3, 2 => 0xfcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfccccccccccc
  | 3, 3 => 0xff00000000000000fefefefefefefefefefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0
  | 3, 4 => 0xff00fa00ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 3, 5 => 0xff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00
  | 3, 6 => 0xff0fff0fff00ff00ff0f0f0fff0f0f0fff00ffffff00ffffff00ff0fff00ff0fff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00
  | 3, 7 => 0xff88ff88ff00ff00ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0f
  | 3, 8 => 0xffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88
  | 3, 9 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaafaaaff00f000
  | 3, 10 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc0c0c0c0c0ffc0ff00ffc0ff00ffc0c0c0ffc0c0c0
  | 3, 11 => 0xffccffccffccffccffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffcceeccffcccccc
  | 3, 12 => 0xfff0faf0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeffeeccccccccffeeaaaaffeeaaaa
  | 3, 13 => 0xfffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 3, 14 => 0xffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 3, 15 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 4, 0 => 0xffff8888ffff0000ffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5050ffff5050ffff3333ffff3333
  | 4, 1 => 0xffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888
  | 4, 2 => 0xffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaa
  | 4, 3 => 0xffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0c0c0c0c0ffffc000ffffc000ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00
  | 4, 4 => 0xffffeaeaffffeaeaffffeaeaffff0000ffffeaeac0c0c0c0ffffccccffffccccffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000
  | 4, 5 => 0xfffff0f000000000fffff0c0fffff0c0fffff0c0ffffc0c0fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffccccffffeeeecccccccc
  | 4, 6 => 0xfffffaaafffffaaafffffaaaffff0000fffff0f0fffff0f0fffff0f0ffffc0c0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0ff00f000fffff0f0f0f0f0f0
  | 4, 7 => 0xffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafafffff0f0fffffafaf0f0f0f0fffffafa00000000fffffaeafffffaea
  | 4, 8 => 0xffffffccffffffccffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffffff00ffffffaaff00ff00ffffff00ffffff00ffffff00ffff0000
  | 4, 9 => 0xffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00005555ffffffff00000000fffffff0fffffff0
  | 4, 10 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff50505050
  | 4, 11 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000
  | 4, 12 => 0xffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 4, 13 => 0xffffffffffffaaaaffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff55ff55ffffffffff00ff00
  | 4, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x9a2363a4e33895b239a21552ce687e57a3
  | 4, 0, 0 => 0x9b6688b0e93454009b6428e9124002668b0e93450009721577d64400233835b23a5249855b23a47b5002497e5b25e900097a157756440026d8ea286c9000895f96c95a4002497e5a64b10009262c740d1492619805b23a54008bdf96c92c400268855dc5910008e6156c8e94
  | 4, 0, 1 => 0x9a1f95d4e9499e497e5c93a540092615698e94002497e5c83a52497e5b24b07b50026d895b25910008be156c8e94002688d9644490009a1f952cbb4002498d9b23a50009261569ce940025a899b2591000926156c94b4
  | 5, 0, 0 => 0x926197e5b23a47b69261e7e5b2574d1600249855b2591125002497e5b25913e500249855b259063596a497e5b25192e6002497e5b252cbb5002498d5f96c92c500249855a759112500249855644482c5002497e5b2448ac500249855b259103500249855e76c9125002497e5b24489c5001f96ad64448d1500266905c7591125
  | 5, 0, 1 => 0x26d8fe0e59112500249855b2590f2500249855b25905b50022f855b2591125002498ee156c8e950026d835b24484f5002497e5a63ecd150025a7e5b25912a5002497e5b2560d15002497e5b2624e95002498ea287e5b25002497e5b2344575002587e5d4590d15002497e5ed5dd1250024990a15591125002498d9b2591125
  | 5, 0, 2 => 0x2497e548448d15002497e5b2590a65002497e5c8591125002497e5b25752e5002497e5ce631425002497e5793a43950026d6c964448175002497e5b25692c5002496c9793a4225002156c91213c0b500249855b2575125001f96c94b3440b500249855b23a44f59b661865b259112600249855ed51912500249825b2631125
  | 5, 0, 3 => 0x2497e5ce6306c5002497e5c1631125002497e5b25e4785002687e5755911250024985564448de500249855b24484f599e497e5c9591126002497e5b252cd15002497e5c96c8e95926156c9645088b6002498558c4483950022f7e5b23a4bb5002496c964448b7500249855a6591125002497e5b25d4e95002497e5b25909e5
  | 5, 0, 4 => 0x9b649865b2518e96002498adb23a4d1500249855644487e5002497e5a63a4bb59a2497e5c9591126002497e5a63e4d159b668855b259112692615739644488b6002497e5a64b8e959b668865b2590e96926197e5b2534e9600266855b25911259a25a7e5d4590d16002497e5ce5912c500249855b25c5125002497e564344745
  | 5, 0, 5 => 0x1f9698e93440b50024990a3a7e512500249855b2590f35002496c96444895500249855b25912f500249855b2591265001f96c98c5080b5002497e5c9698e959a2497e5573a4d160024982dce591125002497e5b25dce95002497e5b25d8e959b668865645191269b649865b258d126002497e5b2538d1500249855b25907a5
  | 5, 0, 6 => 0x2498556450839500249855b261d1259262d7e5b252cd16001f96c9644b00b5002497e5123445850026d8ea0d6c91259a2497e57759112600249865f96c94b5002497e5ce5fd125001f97398c4480b5002497e5ce630e9500249855b2634e9592615815b25911269a2498b1f93a4d1692619815b2590e9600249855b2518e95
  | 5, 0, 7 => 0x249899b2590e950024968964448d15002669061959112500249855b25910b5002497e5a63a4d1500268925f95e4e95002496c96434471500249855e66c9125002497e5b25f112500249855b2670e95002497e5b25912d5926156c9643a48b6002497e5b26314250025a7e5dd590d1500249591120e4155002497e5a93a4d15
  | 5, 0, 8 => 0x1b259112344235926156c9644488b6002498ea156c9125002687e5d2590d1500249886156c96459a2497e5464b8e969b6687e5463a4d169ba49855b25911260024990da3591125002497e5b25912c500249591123443d500249855641b0395002667e5463a4d15002497e5ce631125002498c2156c912592619815b2591126
  | 5, 0, 9 => 0x2497e5b2508425926156c9644489d600249855dc6c964500249855b24487c50025a875b2590d159b649865b2591116002497e5b25905f500249899b25911259b6498ddb2591126002496c952448d1500249855d76c964500239855b2591125001f96c9643446e5002497e5ce630f25926197e5b23a41260020d7e5b2568e95
  | 5, 0, 10 => 0x249865f9698e950026d84db25911250026d8c2216c8d150026d835644483959262c7e5b24b8e96002497e5ce448425002496c98c4481550024986dd4590d1500249855b26314259b65c865b2591126002497e5b263526596a498d5f96c92e69a249906155911269ba49865b25911269261e7e5b25e4e96926387e5b2535126
  | 5, 0, 11 => 0x249855b25912c594649855b25911269a24990e1559112600249855b2448e1500249855b26306c50025a7e5b25692e5001f96c96444890500249855ce631125002497e5b24b04f500215591120e40b5925f96c8e934484600249855643a439500263855b256912500266905e6448d1500249855b2591045002498ce196c8e95
  | 5, 0, 12 => 0x24985564448395925f96bd63448d16002497e58c4482c59b6497e5b25e4e9600255855b259112500249855b259078500249895f96c964597a4989df96c964600249855b2590e45002687e5dc590bb500268855aa59112500249855dd59112592619805b2591126002497e4e93443c5925f96c94b3448b60025c855b2591125
  | 5, 0, 13 => 0x249855b25fd125002156c98c4480b500249855b2630e95001f951ce93440b5002496c964508155002497e5b25ed4b500257855ce591125002397e5b23a4d15002497e5b26305b50024981db2591425001f96c9793a40b500249855b253512599e497e5a63a4d160026d8fe195911259a2497e5785911260026890219591125
  | 5, 0, 14 => 0x2498fe15591125925f96c98c5088b6002498551213c395002497e54b3443959a249865f9518e96002497e5b23a4455002496c9641b0155002497e5b2530d15002497e5b25e4e950024973964448155002496c94b34422500249855ce591425002497e5a5534d15926017e5b23a4d169a2497e5a63a4d16002687e5aa52cd15
  | 5, 0, 15 => 0x925f97398c4488b6001f26c964448d1500249905e675cd1500249905c6591125002497e5643dcd1500249855ce5906c500249855c1591125002497e5b23b8d1500249855b2631125002497e5b26352c5925f9698e93448b6002498d6156c8e95002497e5473a4d15002497e5b25192c500249855d86c96459a2497e5b25912c6
  | 5, 1, 0 => 0x249855b2590fb50026d871b2590d15002498a5b2591005002497e5dd574d1500239865f96c8e95925f96c91231c7b6925f96c9793a4456926197e5b2574e96001f9591123443a500249855b2630f25001f96c964424d15002497e5b26712c5925f96bd64444d16925f96c9644b08b60025e855b259108500249855b25913c5
  | 5, 1, 1 => 0x249905d0590d15001b2591120540b500249855b2448425002156c9645080b5002496c9643a415500249855b25911f5002498d5b2611125002497e5b26312f5002497e5b263126500249891b25913a500249855b2591355002497e5b25f4e9500249855b2568e95926156c9644487b60026d8fe30448d1500249855bf591125
  | 5, 1, 2 => 0x925f96c8e92ec7b6002497e58c508395002156c9641b00b500249698e934422500215739644480b500249855ce590e95002497e5cf5cce9500233835b2591125002496c98c508225002497e5b23447750026d835b25906c50020d6c964448005002498ddf96c8e95001f96c964448c050025e7e5dd590bb50026d8a20d6c9645
  | 5, 1, 3 => 0x2497e5a83a4d15002496c9644b02259262e7e5b23a4d169b64989db2590e96002498b1a03a4d159a2498ddf95911260025a7e5d3590d15002497e5b252c8b5002497398c448225002496c964448155002498edb254d12500249855b2591425002497e5b25c5425926337e5b24b8e96925f96c9644b9216925f96c964448c06
  | 5, 1, 4 => 0x926387e5b259112600249855ca5911259b6688b164448d160025c7e5df590bb500249855b247c4f500249855b25906c5002668b164448d15926277e5b2518e9600249855ce591125002497e5a6344785002498a2156c9645002496c912344545002497e5644b03959b64a865b25911269b6498b1b23a4d1600268925f952cd15
  | 5, 1, 5 => 0x26d90a0d59112500249855ce4484f5002497e5ce634e95925f96c9793a48b6001f96c912344515002497e5644489950026d835b2591125926317e5b23a4d16002496c91213c15500249855b25084f596a4989df96c9646002156c9643a40b5002496c9643fcd150026d835b2590e959b64989db2591126002497e564448b25
  | 5, 1, 6 => 0x926156c96444805600249855df590f65001f96c95b448d15926156c98c4488b6002497e5a63a48b5002497e5d0518d15002156c9644480b500259879b2590d1500249855b2590e95002497e5b26312c500249879d1590d1500249855b21b04f50026d90a1959112500249865f96a0e95
  | 6, 0, 0 => 0x2497e5ce5911224580095df96c9642ec6c60024977d643d8d1089800925f96c982591126002497e5b257543345800926196c9642d86c6002497e5ce63112345a497e5a6591123448b7001f9591123443902d80092635855b25911269a249865f96c964449c00926196c9641b0226002497e56451d12345800925f96c9644a4e9600249855b25911202d800925f96c964448c66
  | 6, 0, 1 => 0x925f96c964448d11fdc00925f96c9642446c600249865f95906c0e5800925f96c9645088b6946497e5b259112345c00925f96c98c3a4bb6002497e5b2448e13458009a2407e564448d16002497e5de6c964345800926217e5b23444f6002497e5b25913f40d800925f96c98c3446c6002498c2197e5b2449800925f96c964448c36002638bdf96c912345800926096c964448bb6
  | 6, 0, 2 => 0x2497e5d76c8d113d800925b25910334422600249915f96c964345800925f96c964390d16002497e5b248112345800925b2590e9088196002497e5b25913f4498009a1f96a964448d16002497e5b253d12345800925f977564448d16002497e5b2448cd13d800925f96c97f448bb6002497e5ed5e5464498007e5b2631122ec0b6002497e5b25912c345800925f977da5590d16
  | 6, 0, 3 => 0x2497e5b2590d11e1800926156c964448cd600249855b2591123d98007e5b2535123440b6001f96c9643a4da02d8009b63f7e564448d160026d8fdf15911234580092635791b2448d1600249886197e5b2591800925f96c94d3a4d16926156c964448d122dc00925f96c964448bd6002497e5b25911237580000249855b2591125002497e5b2641643458006c964448220640b6
  | 6, 0, 4 => 0x2498d5f96c92e3a5800925f9771b23444f6002497e56440cd10e5800925f96c95d420d1600249839f96c9641b1800925f96c9644e9126002496c96434463089800925b2448bb13c226926197e5b25911222dc009263a865f96c9126002497e5b25911204da6d969f96c9643a4d179260d7e5b25911222dc00925f973964508bb6002498ea0d7e5b2449a667e5b2591123448b7
  | 6, 0, 5 => 0x925f96c96448d12345c008e6197e5b25911269ca497e5af59112345e68926187e5b2591127002497e5b259112179800925f96c95e448d16002497e564448df0bd800925b2635122a8226925f96c97959112115e49865f96c964575127002667e5d76c964345800925f9739644488b6002498d5a654512345a49879f96c95a3a4d17002497e5b259139449800925b259112344226
  | 6, 0, 6 => 0x2497e564448d10e58007e5cf591122c00b600249859f96c964449800925f95a4e9344396002497e5b247c8b13d800925f9590d118c396002497e5cf590e92c1800925f9448bb13c3969b6687e5b259112335c00926417d964448d16002497e5b25908b1b1800925f977d4d3d8d1600249865f975db25918009261d6c9643a4d16002497e5e56c91234580092641591123443f6
  | 6, 0, 7 => 0x249815f96c9643a5800925b2590eb3442260024985564448bb0e5800926357e5b23a4bb6926197e5b259112275c00926197e5dc6c9646002497e5b2590e9305800926056c964448816002497e5c46c964449a6d926196c964448147926357e5b253512345c00925f9635122a83960025e7e5db6c9643458009263f7e564448bb6002497e5b259129449800925f96c96446cd16
  | 6, 0, 8 => 0x925f96c964448d126dc00925f96c9794484f6925f96c964448d110dc00925f9739642ec6c60026d839f16c964449800925f970564448bb6002497e5b25911d345800925f96e9b2590d16002497e5b25f564449800925f96d164448d16002497f9b2448d1131800925f96c964448476002057e5b25911202d800926156c964569126002497e5b2631122eda497e5b259112344837
  | 6, 0, 9 => 0x2497e5b25913c2ed8009b5f16c9644488b6002497e5ce59112329800925b23a4d113c226002517e5b259112219800925b259112088196002497e5b2591122ad800925f959112344376002497b546448d1089a6892641865f9591127002498d6196c951449a4980df96c964448d17002497e5b2591122958009260b6c964448d160026d926196c91213d800925b261564448226
  | 6, 0, 10 => 0x2497e5b24484f051800925f9591120e4196001f96c964448d802da6d969f96c964448d17002497e5d1590e9345800979f96c964420bb6002497e5b2590ca1b1800925f961564448396001f96c964448da02da61925f96c979591127002497e5b253512345800925f96c9643a4da600249865b2591123358006c9123444f0880b6002496c95d448d108980094df96c964448bb6
  | 6, 0, 11 => 0x249855b2591120e58007e5b2591123100b6002498fdf9590e9345800925f96c8e9344416001f96c9643a48b02d800925f96c96b448d16002497e5b2630f22ed800965f96c9643a4d16001f9448d113c3902d800925f957512344396002497e5b2590e9311a68925f96c963448d17002497e5d4590e6345a6d9a1f66c964448d17926357e5df6c8e9345c00925f93a4d113c396
  | 6, 0, 12 => 0x2497e5cf591122c1a497e5b2590f33448b700249825b259112345800925f96c564448d1600249855b259112089800926196c9643a4b660021a7e5b25911202d800925f96c964448876002196c9644482202d800925f96c9913a4d16002497e5b23447818d8009261d6c964448d16002497e5b2590c71b1800926196c9643a42260023f7e564448d102d800926377e5b2591126
  | 6, 0, 13 => 0x2497e5b2590e9245800926197e5643a4396002497e5b25fd123458007e5b2631123440b6002497e5cf5cd6444980098e197e5b2569126002497e5b258912345800925f96c98c3a4d1600249855b2591122d9800925f96c9644d0d16002196c964448b602d8008d5f96c8e93440b6002497e5b25692e3a5a68925f96c95f3a4d17002577e5b2590e92eda497e5b259112368057
  | 6, 0, 14 => 0x24969964448d1089800925f96c964448e3600249815f96c964449a68925f9799b2448d17002497e5b2590d10a5800926157e564448396002497e5bf591122ed8009a1f96a9123444f6002497e5b2590fb2ed800925f973db2631126001f96c9644489102d800865f9591120e40b6002497e5dd448d113da497e5b2518e93448b7002497e5b259112305800926156c964448a46
  | 6, 0, 15 => 0x2497e5b259102345800925f96c9644d4bb6002497e5b23447813d800925f96c96444888600249865d56c964449a51926197e5b2591127002497e5b2568e92ed8007e5b259112368066002497e5b259112331a68925f96c96442cd17002497e5b2591122f1a497e5b2634e93448b700000926156c91213d6497e5b2591122ec7b7002497e5b259112351800002497e5b252cd15
  | 6, 1, 0 => 0x249841f96c9644498009260e7e5b2590e96002497e5b2591123698009263d7e5b23a4d16001f96c966448d1021800925f96c9644b8a46002497f9f96c8e93458009a2197e5aa591126002497e5b2448d1159800925b2448d113c22600249865f977564449a497e5b2591123442e7002497e5ce59142345800925f96c98d42cd16002497e5b2590e5181800925b259112218226
  | 6, 1, 1 => 0x2497e5123444f0e5a498b9f96c964448d17002497e5df6c95d345800926197e5b2590786002497e5b2448bb10980092641681644488b6002497e564448860e58007e5b2591422ec0b6002498b1a059112345800925f96c964448d86002497e5d159112345800925f96c88b1b04f6002497e5b25911f2ed800839f96c9644480b6002497e5b267564449800925f96c964448e06
  | 6, 1, 2 => 0x2498d5f96c8e93458009261a7e5b259112600249865b259112089a497e5e66c9123448b700249855b2591424498009260d6c964448226002497e5b2590d11a58009263f7e564448d16001f96c9644488b02da5c926197e5b2591127002497e5a859112345800999b259112344226002597e5b259112345800925f96c964448c46002497e5b2590e922d800925f96c91b3444f6
  | 6, 1, 3 => 0x249835f9591120e5800925f96ed64344656002497e5e675db2345800999f959112344396002497e5b2474d113d800925f96c98c448d169b6498b1b259112345c007e5b2590fb3440b6002497e5c66c964449800925f96c9453a4d16925f96c96442cd122dc00925f96c97e448d16002577e5b2591122ed8009261559112344396002497e5b2590d1191800926196c964448b66
  | 6, 1, 4 => 0x1f973964448bb02d800925fd7e5b2448d16002496c91213c22065800925f9739643a4bb6001f96c95a3a4d102d800926137e5b2591126002495911222c39089800926156c98c448bb600249865c36c964449800925f96c979518e96002497e5ce590d11b1800925f977d643d88b6002497e5c159112345800925f96c964448916002498c2217e5b2345800926197e564448396
  | 6, 1, 5 => 0x9a1f96c98a59112345c007e5b25911f3440b6002497e5b2590e9329a49839f96c9644481670025e7e5b259108345800925f95a512344346002498d5f56c912345800925f971db25906c6001f96c9642ec6c02d8007e9b2591123440a6002497e5b2590ef22d8007e5b2448da13c0b6002497e5b25913c3458009a1f9591123443b6926307e5b2448d122dc007e5b2591122ec866
  | 6, 1, 6 => 0x249855b2591122c1a5e9261e7e5b2590d1700249865f96c94d449a49885f96c9643448b7002497e5b2591422ed800925f96c98c3c8d169a2497e5da59112345c00925f9715b259112600249839f96c964449800925f9751643d8d160026f835f96c964449800925f96c95d448c46002497e5b259112185800926156c9644486c6001f96c964448ca02d800925f96c96440c8b6
  | 6, 1, 7 => 0x26d7c5b2590d11b18007c5b259112344006925f96c96e59112345c007e5b25911231c0b6002497e5b2590d1045800925f96c9644488b6925f96c964484e9345c00925f96c9643a4c76002497e5b25908b18d8009b668865b2591126925f96c8e93448b1edc00925f95911234466600249891643f8d10e5800925f96c9644ec6c6002497e5cf448b013d800925f96c96450c9f6
  | 6, 1, 8 => 0x2497e5b2568e93458009b6496c9644481469b649865b26bd64449e68925f96c979591127002496c9643ccd10898009263c7e5b23a4d169b6497e5b25912e3a5e497e5d76c9643448b7002497e5bf591123458007e5b259108344046002497e5b2590fb345800925f96c9643a4626002497e5b25912e1b1800926057e5b24484f69a2497e57959146449e497e5b2591123348b7
  | 6, 1, 9 => 0x2497e5b2590bb1b1800925f86c964448d16002496c9463a4d1089800925f96c9123684f60024988e196c964449800925f96c9643446b6002497e5b263564509a497e5dc6c9643448b79a2497e564448d1195c00925f96c9644d4d160025e7e5b257508345800926157e5b2631126002497e5ce591122eda49865f9751b2590e97002497e5ce591122bda6d9a249865b2591127
  | 6, 1, 10 => 0x2497e5b25911f345800925f97b5464488b60025e926156c964449800925b2591163441b6002497e5b263143449a68925f96c964444d17002498d5f9698e9345800925f96c98e3a4d16002497e5b247cbb13d800925f96dd64448d16002497e5643ccd10e5800925f9741b2590d16002497e5b2448e013d80098df96c95a42cd16002497e5b2631122a58009262f7e5b23a4d16
  | 6, 1, 11 => 0x249865b24484f089800925f972964448bb6002498fdf9448d113d8007e5b24488b13c0b6002497e5b25751222da497e5b2535123446c79a2497e5e959112345c00925f9518e9344396002497e5b2448c413d800925f96c912344426002497e5b23a48b13da6d926196c964448e97001f96c964508d102d800925f96c964448ca6002497e5b25e4e9345800925b2634e9344226
  | 6, 1, 12 => 0x2497e5b25911c345800926327e5b2448d16925f96c9795911222dc00925f96c91f3a4d16925f96c96448512345c00925f96c964448c76002497e5b259112121800925f96c9123b0d16002497e5cf5911232980095df96c9122ec4f6002497e5b2590a4169800925f9634e934439600000925f96c98c509400926196c9122d84f6002497e5ed518fb345a498c5f96c964448d17
  | 6, 1, 13 => 0x2497e5df5910d34580095e156c964448bb60026d7c5b2591122ed800926197e5a8591126002497e5b25b564449800002497e5a63a4d15002497e5b25911334580097a497e5b25912e6002497e5b24489113d800926197e51213c3969b649865b25911222dc007e5b25912e3a40b6002497e5b2590d11c1800865b25911202c0a6002497e5ce63564449800925f96c964448cb6
  | 6, 1, 14 => 0x249905a0590d11b18009a249855b2591126002607e5b25911234580092635865f96c8e9696a49865f96c9643a5c00925e66c912344226002497e5b2590d10cd800925f9739643a4d16002497e5b259112309a6d925f96c9644b912700249855b263112345800925b2670e934422600249891d56c964345800925f96c964448626002497ddb2591123458009263f865f9591126
  | 6, 1, 15 => 0x2587e5b2590e9345800979f96c9083444f6002497e5b2518d11e18007e5b2590d11b00b6002496c96442cd1089800925f9590ed34439600249905c768164449800959f96c964448bb600249865f96c98c4498007e5b2591432900b60025e7e5b2590d11bd800925b2590fe34410600249866056c964449800925f96c959448d1600249855b2591122458007e5ce591123440b6
  | 6, 2, 0 => 0x24981db2591122ed800925f96c98d344786002637e5b262912345800925f979912344396002497e5b2590d11b58007e5c76c9644480b600000925f97398c449400925f9699644488b6001f96c91f3444f02d800925f96c9643442a6002497e59c3a4d10e5800925f971db2590e96001f96c9643a4bb02d800925f96c964448306002497e5b261964449a49865f9751b2591127
  | 6, 2, 1 => 0x25e865f96c964421800926156c96454512600249590d11b039089800925f96c91222c4f6002497e5b259142345800002497e5b25912c5001f96c964448d1009800951f96c964448d16002498c1b2448d108980096df96c964448d16002497e56442cd10e5800925f96c9422ec4f600249855b2591123a5a497e5be591123447d7925f96c964448d1215c009260e7e5b24484f6
  | 6, 2, 2 => 0x2497e5b25912e3a5800926196c9644480a600249855b25911222d800925f9591122447e60026d7c5b2590e9345800925f96c974591126002497e5b23ecd113da497e5b2481123448b7002498c1f9448d10e5800925b2591122ec156962497e5b2590e9345c00925f96c9883a4d16001f96c9644ed1202da497e5dd591123448b700249855b2591422ed800925f96c9644ece96
  | 6, 2, 3 => 0x2497e5b2590f9345800925f973964448d1600249865b259137449800926287e5b2590d1600249855ed6c964449800925f9739122ec4f6002637e5b2448d1149800926196c964448966925f96f1b259112345c007e5b25912e4480b6002497e5b2670d11e1800926216c964344226002497e5b259112111800925f977d64344756002667e5b25911222d800925f96c9642447a6
  | 6, 2, 4 => 0x2497e5b2590d11b18009263c7e5b25511269a2627e5b259112345c00925f96dd123444f600249851f96c9644498009264168164448bb6002498f2197e5b23a5800925f96c96450ca4600249885f9590d10e5800926197e5b2590fb6002687e5dc6a964345800925f96c8bb1b04f696a49865f96c964449c00925f96c96448d126002496c964448cd089800925f96c91f344496
  | 6, 2, 5 => 0x2497e5b259138449800926197e5b2568e96002497e5b25911223d800925f96c9123284f6002497e5c76c9644498007e5b2591122ec0b6002587e5b259112345800925f96c91f3444f6002496c951448d1039800925f96c98d2a86c6926197e5b2591121edc00925f96c9643a4bb60024975db2590d10898009261573964448bb6002497e5b2591120618007e5b2591122ec056
  | 6, 2, 6 => 0x2497e5b258112345800925f95911234428600249855b259112401a497e5b2631122ec8b7002497e5b259112229800925dc6c964344226002497e5d7590d10e5800925f972964448d16002497e5b2590bf1b1800925f96c964430d16002497e5b262564449800925f96c964440d1600249855b2591122a9800926247e5b2534d16002497e564448cd0e5800926156c9642ec6c6
  | 6, 2, 7 => 0x2497e5b259112055800925f97716434439600249855f96c964509800926037e5b259112600249591122ec39089a497e5b2591122ec057925f96c964448d10b5c00925f96c91c3444f6002497e5b25913b449800926197e5b25911f6002498ee156c964449800925f977d643d8bb692619815b259112051c00926246c9643f88b6001f96c964448d702d800925f96c91231c4f6
  | 6, 2, 8 => 0x2498a6156c96444980095e0d7e5b259112697a498d5f96c8e9345c0092615739b2591126002497e5b25906c065800925f96c9644b912600249855b25911213d800925f96c96a3446c6002497e5ed518d11b1800925f96c96452cd16925f96c94d448d122de6d9a1f96c964448ca7002497e5e06c964449800925f96c9855906c60026d7c5b259112345800925f96c9733a4d16
  | 6, 2, 9 => 0x24981db259112345800926156c96454d126002496c8e934422075800925b2591122c4226002498c1f96c902345a68925f96c964448da79a25a7e5b2590e9345c007e5b2590e93440b6002496c97959112089800925f9591122ec2c60024168164448d102d8009263554512344396002497e5b2591032ed8007e5b23446c13c0b6002497e5b2574d11b180092641681643a4d16
  | 6, 2, 10 => 0x249871f96c964345800925f96c9463a48b6926347e5b257512345c00925f96c964448c9600249855f96c9641b1800865f96c9641b00b60026d92619591120e58007e5b256912344036002497e5b262ce9345800925f95e564448396002497e5b2508d113d800925f96c164448d16002497e5b2591122ed800926157e5ce591126002497e5b2590f322d800925f96c9642ec636
  | 6, 2, 11 => 0x9a2497e57359112345c00925f96c98d3a48b69a2498d5f96c8e9345c00925f96c964448d76002496c964448b6051800925b25911234415600164448d10e42202d8007e5aa5911234401600249855b259142345800925f974d643a4d1600249590e934439089800925b259112088146925f96c9643a4d1015c007e5df590f63440b6002497e5ee6c96444980098db256912344226
  | 6, 2, 12 => 0x2497e5b2591120b9800926156c9a0591126002497e5b2591153458008bdf96c964448bb600249891b2590d11c9a497e5b259112344927002497e56444839051800925f9699643446c6002637e55a448d10e5800926197e5b2591426002497e5b24b8e913d800925f96c975591126002497e5b23a4d1129a49865f96c964448537002498fe307e512345a5a925f96c9463a4d17
  | 6, 2, 13 => 0x2497e5b250ca413d800925f96e5b2590d16002497e5b2590861b18009a1aa591123442260024977564448d1089800925f9725b2591126925f96c964448da22de5a925f9751b2590d17001f96c96440cd102d800925f96c9643c8bb6002497e5ce448d113d800925f96c9642ec5b600268925f9518e93458009b649839b259112600249865e46c964449a68926137e5b2591127
  | 6, 2, 14 => 0x24d7e5b2448d1135800925f971db24484f600249855ce591123458007e5b2448bb13c0b6002497e5b2575122eda497e5b25c1123447b7002497e5b259132449800925f96c9644488e600249905a059112345800925f96c8e92ec4f6002496c964448db2ed8009263f885f9590d16002497e5b23446c13d800925b259112370196002497e5ed519122eda497e5bd6c964448d17
  | 6, 2, 15 => 0x925f96c9644b8e9179c007e5b2635122a80b600249855b2590d11b180092628835f96c9646925f96c96448912345c00925f9799b24488b69a25a7e5b259112345e498fdf9591123448b7001f96c964448d102d800925f96c98d3a4aa6002496c96434478089a68925f96c9643a4ca7925f96c964448c422dc00925f96c99c3a48b6001f96c9643446302d800925f96c9643a4d16
  | 6, 3, 0 => 0x2667e5b2590d11b1800925f9591122f4396002497e564448dd0e5a49865b2591122d88b70000092615591120e56498d5f96c8e93448b7001f96c964448d902d800925f96c983591126001f96c9a159112345800926156c964448fe6002497e5b265564345800926156c9643a4bb600249865f973964449800925f96c94b448d16002498a2197e5b25918009b5b259112344246
  | 6, 3, 1 => 0x2667e5c76c964449800925f96c964448896002498c20e7e5b2449800925f96c8e9344406925f96c98c448d122dc00925f9590d11e039600249865f96c9641b1800925f96c9643c0d160024c7e564448d10e1a69925f96c964448d1700249835f96c9641b1a49865f96c96453512795df96c964448bb22dc00855b2591122ec0b6001f96c9663a4d102d800925f96c96442c8b6
  | 6, 3, 2 => 0x2497e5b2664e93458009b5f16c9123444f67e5b2591122ec8b219c00926307e5b24488b6002497e5d35911234580092564448d10e4226925f96c964448d1015c00925f96c9573a4d16002497e5b2660e9345800925f96c964448d36002498d5f96c90b345800925f977d643d8d16002497e5b24ed1213d800925b25908b1b022600249865f96c91f13d8009a1f96bd64448d16
  | 6, 3, 3 => 0x2497e5ed518e9345800925f969964448bb6001f96c9855911202d800925f977dad590d16002496c98c448bb089800926277e5b2590e9600249855b259112055800925f96c985590e96002496c96444891209800925f96c964508a36002497e5b2590ef345800925f96c92e4484f6002497e56422c6c0e5800926247d1b2590d16002497e5b2518fb345a68925f96c9643ecd17
  | 6, 3, 4 => 0x925f96c964448d1261c00925f9591123442c69b649879b2590e9345c007e5b23a4d113c0b6002497e5b2574e9345800925f96c964478d16002497e5b2448911f18007e5b2591120640b69b649865b259146449c00925f96c96440cd169b6617e5b259112345c00925f96c96450cc46002498adb2591123458007e5ed519123440b6002497e5b2590e906580092621839f96c9646
  | 6, 3, 5 => 0x2497e5b263512275800926027e5b2591126002497e564448d1081a497e5b259112344167925f96c964508bb22dc00925f9631122ec39600249885f96c96422da68925f86c964448d170026d865f16c964449800925b2591122ac2260026d835f96c9644498007e5b2575123440b6002497e5b25a112345a68925f959146448ca79260e7e5b25911222dc00925b259112294226
  | 6, 3, 6 => 0x2498d5b2448d1155800925f96c96e591126001b2591123682202d800925f97b512344596002497e5b259112345800925f96c9693a4d16002497e5b23a4e2345800925f96e1123444a6002497e564448de2ed800925b253512344226002497e5b2591213a5800925f96c964344636002497e5b2448bb13d8009262c7e5b23a4d16926197e5df6c9643a5c00925f96c8e922c7b6
  | 6, 3, 7 => 0x9a2497e56455d12345c00926427e564448d1600249855f96c9643a5800925f96c977591126002497e5b25910b31d800926156c964448bb6002497e5b2598e9345800865f96c9643a40b6002497e5cf59112269800925f96c964448d9600249855b2591122bd8009256444839088196002497e5b25c5122ed800925f96c976591126002497e5d66c964345800925f96c98d448aa6
  | 6, 3, 8 => 0x2497e5b2448d103da498d5f96c95d448d17002497e5cf69164449800925f96c8e9344636002497e5c969964449800925f96c98c591426001f9591123683902d800999f96c964448bb6002497e5b2591122fd800855f96c9644480b6002497e54d448d10e580097a207e5b2590d16925f96c9643ecd122dc00925f975db25908b69261e7e5b2518e9345c00925f96c9644ace96
  | 6, 3, 9 => 0x2497e5b2628e9345a49879f9751b2590d179b6687e5b2591122edc00925f96c98d448c76002497e5b25f54d449800925f9699643a4d16002497e5dc6c96422da497e5ce591122ec8b7002497e5b2590eb345a497e5b2568e93448b792a49865f96c964449e68926327e5b2448d1700249865f36c964449800925cf591122c0226002667e5b259112325800926246c9644ecfe6
  | 6, 3, 10 => 0x249905a0448d113d800925f96c9803a4d160024989df96c964449800926156c9645191260026d835b259112345800926056c964448146002497e5b261564449800926056c964448226002497e5b2590f2345800925f96c9643445b6002497e5b25690b345800925f96c964448ce6925f96c96449112345c00926006c964344686001f969964448d102da497e5be6c964448bb7
  | 6, 3, 11 => 0x1f96c9123444f02d800925f96c95d448d16002498d5b25451222d8007e5b2591122180b6002497e5b23a4d113d800925f976564448d16002496c964448db345a497e5b2591123288b7002497e5b259112065a689262c7e564448d17002497e5b25a912345800925f96c9643a4866002496c964448bc089800002497e5b25e4e95925f96c96447cd122dc00925f97b546448d16
  | 6, 3, 12 => 0x249855b2590e9345800925f96c98d525126002497e5b2590d10c9800949f96c964448bb600249891b2590fe2ed800925f96c9642ec7a600268925f977164345800925f978964448d1600249815f9591120e5800925f96c9644488d6002497e5b2591122f9800925f96c8e93440e6002497e5ce63164449800925f9591122ec7e69b649879b259112345c00926156c98d591126
  | 6, 3, 13 => 0x20d7e5b25911202d800925f96c9493a4d160025a7e5b259108345800926197e5b2590e96002497e5df3d8d113d8009261573db259112600249835f96c9643a580092641865a0591126002667e5b2590e9345800855b2591123440b6986497e5b2590e9345c00926197e5b21b04f6925f96c964448c722dc00925b259112368226002497e5b25912144980099a4168164448d16
  | 6, 3, 14 => 0x2497e5a659103345800925f959112368396002497e5a959112345800925f96c9643c4d1600000926156c98c449400925b259112310226002497e5b25912e3cd800925f96c9644ad12600249855f96c964449800925b2590e922c22600249855f16c964449800865f96c9644480b6942497e5b259112345c00925123444f0e4226002497e5b23a4d1149800925f96c9644485d6
  | 6, 3, 15 => 0x2637e5b25691222d800925f96c9464b8e969a2497e5b25912e3a5c00926356c8e934422696a49879f96c964345c00925f96c9644488c6002497e5b25912c3a5a49866056c9644488b700249855b267164449800925f9799b23e4d16925f96f9b2590e9345c00979f96c964500d169b6687e5b2590e9345c009263f59112344226001b25911222c2202d800925f96c997448d16
  | 6, 4, 0 => 0x2497e5a6591123458007e5644488b0e40b600268925f95e564449800925f96c9644bcbb6002497e5b2591262ed800926197e5df590f669a249905f959112329c00925b263112344226002497e564448c40e5800925f9590f6344276002497e5e66c8d11b1800925f9590e922c3969b649906196c964449e63925f96c9123447b7002497e5a0518e934580095db2591122ec226
  | 6, 4, 1 => 0x2497e5b26116444980092619591122d8396002497e5b263142449800926357e4e9344396002497e5b2590f32ed800925f96f9644487d6002497e5b23a4d1135800925f96c964554d16002497e5b26352e3a5800925b259112244226002498656444839089800925f9799c76c9126926197e5b259112015c00925f96c91e3444f6002497e5b240cd113d800979f977564420d16
  | 6, 4, 2 => 0x2497e5b25910e3458007e5b259112368bb6002497e564448910e5800925f96c9123444f6002497e5b2518e92eda6d925f96c9463a4d1793e497e5b259112345e68925f96c9643a4bb7002497e5b259112219800925f96c8d118c4f6925f96c964508d122dc00925f9631123443969a249851f96c964449c00925f96c964414d160024b926196c96444980095df9591122ec396
  | 6, 4, 3 => 0x2497e5b24811222d800926156c9122ec4f6002497e5b2634e92ed800926197e5b25910360025e6c964420d10898009a1f96a9644488b600249849f96c964449800999f959146448d16926057e5b2591122edc00925f9775644488b6002498c1f96c8d11b1800925f9699123a4d16925f96c964448d1251c00925f959112378d169a2497e5c76c964449c00891b2590fe3440b6
  | 6, 4, 4 => 0x249865f96c96418da6d9a1f959146448d179b6497e5b258d12345e68975f96c964448d17002496c964508bb089800925f96c99c4b8e96002667e5b259112345800925f96c96422c786925f96c9644b8e922dc009260e6c96444822600249855b259112345800925f9749b2590d1600249879b2590e7345a498b9f96c94d448d170024b6c964448d1085800925f96c971448d16
  | 6, 4, 5 => 0x925f973964448d122dc00925f96c9643e8d1600249839f9591120e5800925fb7e564448d16002497e5b261d122ed800925f96c9644a8e96002497e5b2448d1141800926357e5b2344786002496c9644488b08980092624855b25911260024986db2590e9345800926197e5b2591126002497e5bc6c9644498009260d7e5b25911260025e7e564420d10e5800925f96c95c3a4d16
  | 6, 4, 6 => 0x263926156c964449800835f96c964569126002496c9643ecd1089800925f96c9854484f6002497e5ed69912345800925f96c9644b1126002637e5b25691231da497e5be6c964448d17002497e564508bb0e5800925f96c9643441c6002497e5b25911a34580092642865f95911269b6687e5b259112345c0092641855b25911260024990a0d7e5644498007e5b2591123580b6
  | 6, 4, 7 => 0x2687e5aa59112329a497e5cf6f964448d170025a925f96c9644b9a49865f96c9643a41479a2497e564519122edc00925f9799b2448bb6002497e5b24484f065a497e5c76c9644488b7002497e5b2590cd1b1800925f95911222c396002497e5b2670e92ed8009b6307c5b2448d16001f96c9643ccd102da497e5b2590e92ec8b7002497e5b2534f6345a49865f96c964448127
  | 6, 4, 8 => 0x2496c9642ec6c0898009b619835b259112600249891b2590fe345800925f96c9643447a695e517e5b259112345c00925f975dc76c9646926057e5b2590e9345c00925f9591123447e6001f96cd64448d1025800925ce591122ec226002497e5643ecd10e5800925f96c96442cbb6001f96c9463a4d102d800925b2568e9344226002497e5b2448be13da49815b259112344817
  | 6, 4, 9 => 0x945f96c964448d1219c00926157e5b24484f6002197e5b24484f02d800926197e5b2575126002496c964448ca089800925f96c8e934459600249919f959112345800926307e5b2448bb6002496c96447cd1089800926197e5b23a44f6002497e5cf6c98d3a58009b6217c5b2590d16925f96c9644ed1222dc00925f9568e934439600249865f97b5464498007e5b2634e93440b6
  | 6, 4, 10 => 0x2497e56447cd10e5800926356c9513446c6002497e5b259112315800925f96c9644481a6925f96c9644b91222dc00926067e5b25911260026d7c5b259112335800925f96c98d49d1269a1f96c964569122edc00925f96c964448d06002497e546448d1095800925f96c94d4488b6002497e5642ec6c0e5800926187e5b25911269ca6d926196c964449c00925f959118448d16
  | 6, 4, 11 => 0x2497e5b259126345800925f959119344316002497e5b259078189800925f96c9644a9126002497e5a6448d113d800925f96c964448d6600249905e668112345800925f96c964448cf60024990e156c964449800925f96c98f590d16002496c964448c70898009261b6c964448d16002497e564448ca0e5800925b2448ec344226002497e5b2590d11d9800925f96c9644b8a06
  | 6, 4, 12 => 0x2497e564448c70e5800925f96c9795906c600257926156c964449800925f96c9643ccd16925f96c964448d121dc00925f96c96434467600249855b2591434498007e5e66c9123440b69a2497e564518e9345c00925f96c9613a4d16002497e5e66c8e9345800926217e5b2590bb600249855b2591122a58007e5b2670e93440b6002497e5b259142291800925f96c9644bcd16
  | 6, 4, 13 => 0x926197e5b259112051c00926447e5a45911269a2497e5b2590e9345c00925f96c9123444b6002497e5b2448e211980099a417e564448d16001f96c96442cd102d800925f96c9122184f6002497e5b2634f32a9800925b259d123441d6002497e5b2568d11e1a497e5b2591122ec8b70024983df96c9644498009b649865b25906c600268925f953512345800926196c964448006
  | 6, 4, 14 => 0x2497e5b2634e9345a6d9a2417e564448d17002498c1f96c8e9345a498d5f9751b23a4d17002496c964448bb209800002496c964448155002577e5b2631122eda49815f96c964448d1700000926156c964509400926196c964448196002497e5d76c9642ed80092633865b259112600249865f9699644498006c9643446c0880b6002497e5b66c912345800925f96c9463a4d16
  | 6, 4, 15 => 0x249855b26a964449a497e5b259112344887925f96c95d448d11b1c00999f96c9123444f6002497e5b263112245a497e5b259112344807002497e5b2678e9345800926227e5b2590d16002497e564448b00ad800926197e5b2591056002497e5b264912345800925f96c9641b0146925f96c964448d1211c0098df96c95a3446c6002307e5b2448d102d800926156c9123444f6
  | 6, 5, 0 => 0x2497e5b2668e9345800925f9751463a4d16002496c91222c4f089a68925f9751643a4d17002497e5b258d123458009b5f66c964448d160025e7e5b259108311800925b259142344226002497e5b259112321800926197e5b24484f6925f96c964448bb275c00925f9771b2590bb6002688f9f9591123458009260d7e5b24484f6002497e5b2448bb1f18007e5643446c0e40b6
  | 6, 5, 1 => 0x266865f96c964449800925f96c9704487b69a249905f9591122edc00926356c951448bb6925f96c964448d1171c00885f96c9643440b698649865f96c964449c00925f959142344396002497e5b257ce934580092619855b2591126002497e5e651912345800925f9591123443c6002498fe0e7e56444980092615835b2591126002497e5b261d12345800926156c964449086
  | 6, 5, 2 => 0x2497e5b2631422eda68925f959146448d1700000926156c9641b1400925f9799b2448d16002497e5b2590e93358009263f7e5644488b6002497e5b2670e9345800925b25912e3a4226925f96c9643a4d122dc009a1f96a9643446c6002496d564448d107d80000249855ce591125002497e5dd590d11b1800925f96c964448d56002497e51222c4f0e5800925f96c9643b4d16
  | 6, 5, 3 => 0x2497e5b2448d10998007e5d76c9643440b6002497e5b266ce9345a49865f96f9b25911279b6497e5b25e564449c00925ce59112344226002497e5e16c964345800925f96c96442cd169b668865f96c964449c007e5b2590ea3440b600249879b2590fe345800926357e5b23a48b6926057e5b259112065c00925f96c96445cd16001f96c964448cd02d8009264175da0590d16
  | 6, 5, 4 => 0x25a7e5b2590e8345800925f96c96c344636002497e5b2591283a5800925b247cd113c226002496c9643a4bb089800925f96c964448176925f977d643d8d122dc00925b259112088186002496c9643446c089a5a926357e5b23a4d1700249902196c964449800925b259143290226002497e5b2590d11cd800926246c8fe3444f6002497e5b26311222d800925f95912e3a4396
  | 6, 5, 5 => 0x2497e5643a4bb0e5800925f96c9122a8416925f96c9643bcd122dc0098df96c95a448bb6002497e5dc6c94b345800925f9590d11b039600249845f96c964449800925f96c96450cf36002497e56450ca40e58007e5dc6c9643440b69b6497e5b259111345c00926307e5b2448d16926357e5d46c912345e68925f9519123a4d170024971db2591120898006c964448bb0880b6
  | 6, 5, 6 => 0x2356c951448d102d800925f96c98c2ec6c6002496c9644ed12089a497e5b2591033448b79ba497e5b259112345c00925f975146448d169a249905f9590e9345c00926356c9513a4d169a2497e5d459112345c00925f97398c448bb6002497e5c7591120e58007e564448bb0e40b60025e7e5b25910822d800925f947cd113c39600249892196c9643f98009a1f976d64448d16
  | 6, 5, 7 => 0x25c7e5b2591122ed800925f96c9644b0bb69b65c7e5b259112345c0097a497e5dd590d1600249885f96c964345800925f96c98d50ce96002497e5b25912e1e1800925f96c96444816600249855b25911228da51925f96c964448bb7002497e5b2448e12eda5e926197e5b2590e9700249865b260564449800925f96c98c448aa6001f96c964450d101d800925f96c965448d16
  | 6, 5, 8 => 0x1f96c9795911202d800925f96c96450d0160026d926196c9643a5a67925f969964448d17002687e5aa591122ed800925b25906c088196002497e5b25e5643a5800925b25912e448226002497e5dd591122ed800925f96c9a63a4d16925f96c964448d122dc00925f95913b448396002498e9f96c912345800925f96c8e93447b6925f96c964448c7239c00925f96c8f33444f6
  | 6, 5, 9 => 0x2497e5b26311231d800925f975db2590d16002497e5b2590fb22d8008e5f96c964448d16002497e5ce591122c18007e5b2590da1b00b60026d7c564448d10e5a49855b2591122ec8b7002497e5b2590ea3458009b649855b2591126002497e5b2590e42ed800925f96c94d3446c6925f96c96f59112345c009b6196c9644480b60025a7e5b2568e9345800925f96c964448cd6
  | 6, 5, 10 => 0x2497e5b2568e922d800926337e5b23a4d16002498d5f96c8fb345800926177e5b259112696a498d5f96c912345c0095df96c96444891600249891f96c95d345800925f96c9aa52cd16002497e5b25c8e9345800926047e5b259112600249865f96c9643cd800955f96c964448bb6002496c964448d1209800925f95912e448396002497e5b2590bb1e18006c9643a4d10880b6
  | 6, 5, 11 => 0x9a249855f96c964449c00926356c95140cd16001f959147448d102d8007e5643a4d10e40b6001f96c9644481402d800926197e5b2518e96002497e5dc6c964345800925f96c964494796002497e5b2448d11f1a68926197e5b2590e97002497e5b259128449800925f96c9643a4146002496c964448bb08980098df96c95a3a4d16002497e5ce6c98c449800925f96c96b3446c6
  | 6, 5, 12 => 0x2497e5b259107345800925f97a164448d16002497e5b263554449800925f9591122ec396925f96c9855911222dc000026d835b259112500249865f96c98d3a58007e5b25911224486600249855b268d64449a497e5b25911234493792619815f96c964449c00926156c98c591126002497e5e669912345800925f96c964528d1600249855b2591122d5800925f973d642c06c6
  | 6, 5, 13 => 0x2497e5dd590e9345a497e5b2575123448b79a2497e5a659112345c00925f96c96438c6c600249855df6c964449800926057e5b25906c69a249905f959112345c00926356c951448d16002497f164448d10d9a497e5b25911222c197925f96c964448d125dc00925f96c964508c46002497e5b25911f22d8007e5b2591123443e6002687e5cc59112345a51925f96c9643a4d17
  | 6, 5, 14 => 0x2497e5b25e56444980097a497e5b2534d16002497e5b2591422458009260b6c964448bb600000855b25911202d400939f96c9643446a600000926156c9643a5400925f96c90b3444f6002497e5b263142345800925ff7e5b2590d16002497e5b2448d11398007e5dd591123440b6002577e5b2591422eda49805f96c964448d17002687e5aa590e9345800925f96c9123441e6
  | 6, 5, 15 => 0x2497e5b23a4d1075800925f96c964448b169b649865b2591123d9e497e5c76c9644482e700249865f96c99c3a5a5c925f96c9643a4d17002497e5b2590da1b1800999f9799b2448d16926197e5b2590e922dc00969f96c95a448d16002497e5b2591123498007e5b2590d11e00b69a2497e5b25910e345c00925b23446c13c2260026d926196c9644498009b649835b2591126
  | 6, 6, 0 => 0x2497e4d11b04f0e5800926197e5b25910b6002497e5b25911134580095a49865b2591126002497e5b2590e91798006c964448d10880b6002497e5b2448d10d5a68926197e564519127002497e5b2590fc345800925f96c96444845600249865f9799b2449a49855f96c9644488b7002496c9643a4d1089800925a0591123440c6002497e5b2535122eda497e5b25b564448d17
  | 6, 6, 1 => 0x2497e5643a4d10e580095df973964448bb6002497e5b259112051800925f9591123440d6002497e5b264ce9345800972497e5df590d16002498fdf9590d11b180098df96c95a448d16001f96c96422c6c02d800926356c985545126002497e5b2590c41b1800925f96c979448e9692619815b259112345c009262a7e5b2591016
  | 7, 0, 0 => 0x2498d5b259112344227002496c964448d10880b700251925f96c964448d17925f96c964448d12908b8002497e5b2591122ecaf7002497e5f16c9643446c7002497e5b2545123444f7002497e5b259112344527925f96c964448d12d88b8002497e5cf6c9643446c7000007e564448d10e40b6002497e5b259149448d17001f96c964448fe3440b700268926197e5b2591127925f96c964448d122c22800257925f96c9644488b7
  | 7, 0, 1 => 0x2497e564448d10e40b7002497e5b2591123444d7002497e5b26a9644488b7000009a1f96a964448d16002497e5b2591254488b700000925f977564448d1600263925f96c95a448d17002497e5df6c94d448d17002497e5b25911234460700249865f96c964448e97002497e5b2448d122c4f7002497e5a059146448d1797a497e5b2591123446c8002497e5b2671643446c7002497e5b25911222c867002497e5eb6c964448d17
  | 7, 0, 2 => 0x2497e5b2591123444c70025c925f96c964448d1700249865f96c9644488b7002497e5b259146448bb79b6497e5b259146448d18002497e5b2448e23444f7002497e5b259141448d1700000925f96c964344786002497e5b2591124208b7002497e5b25912e3a4d17002497e564448d10e42f7002497e5ed6c9123444f70000000249855b2591125002497e5b268164448d17002498d5f95911234439700249865f96c964545127
  | 7, 0, 3 => 0x2497e5b2591123f8d17002497e5b2590e9344bb700000925f96c96422c6c600249865f97b5b25911279a2497e5b2591123446c8002497e5b259143344a47925f96f9b2591123448b8002497e5b2448d12a84f7001f96c964448d102c08700268925f96a964448d17002496c964448f6344227002497e5b263564448bb7002497e5b259156448d1700000925b2591123442260026d7e5f16c964448d1700249801f96c9643446c7
  | 7, 0, 4 => 0x2497e5b259112370d17002497e5b259112344a7700249891f96c9643446c7002497e5cf6c964448bb7002497e5b259112344257002497e5b259112344ad7002497e564448f634439700255925f96c964448d1700249821f96c964448d17002497e5c76c964448d17001f96c964448d12ec0b7002496c964448d10881b7001f96cdb2591123440b700000925f959112344396002497e5b269564448d17002497e5b25915c448d17
  | 7, 0, 5 => 0x925f96c94d448d16001f96c964519123440b7002496c9645691234422700000925b259112088196002497e5b2591463a4d17002497e5b25913b448d17002497e5b2591123f4d1700263925f96c9643446c7002497e5b267164448bb7002497e5f36c964448d1700249865f96c964448aa700249905f96c9643446c7002497e5b2448d113c49700000925f96c98c448bb6002497e5f16c964448bb7002497e5b259133448d17
  | 7, 0, 6 => 0x2497e5cf6c9643a4d17002497e5b259112344087002497e5b259112344597002497e5b25c164448d1700249865f96c9644484f7002497e5cf6c98d591127925f96c964448d12c08b8002497e56456912344397002497e5b259112344ba7001f96c98d591123440b7002497e5b25912e448d17002497e5b267d64448d17002497e5b2635643a4d1700249905b268164448d17000007e5b2591123680b6925f96c964448d122c6c8
  | 7, 0, 7 => 0x2497e5b2591123680b70025e926247e5b2590d1700262925f96c964448d17002497e5df6c9643d8d17002497e5f16c9643a4d17002497e5b259112344bb7002497e5b36c964448d1700249891b2591123f8d17002497e5b259112344af7001f973db2591123440b70026d925f96c9644488b7925f96c964448d122c7d800000925f973d64448b0600249905f968164448d170026f925f96c964448d17002497e5b259112344817
  | 7, 0, 8 => 0x2497e5b2681123444f7002496c964448d12d8227002497e5b56c964448d17926057e5b2591123448b8002497e5b259161448d17002497e5b2448d113c4d700000926057e5b2591126002497e5e66c964448d17002497e5cb6c964448d17001f96c99c591123440b700249891f96c964448bb7002497e5b2671643a4d17002497e5b259127448d17002496c964448d10e4227002497e5d46c9643a4d17001f97c5b2591123440b7
  | 7, 0, 9 => 0x925b2448d113c22697a497e5b2591123448b8002497e5b265164448d17002497e564448d12d8397002497e5b259146448d17002497e5b2448d113c4c7002497e5f56c964448d17002498f9f96c964448d17002497e564448d10e422700263925f96c964448bb700249921f96c964448d17002496c964448d129022700257925f96c9643446c7002497e5b2591433446c700249905f96c964448bb79b649905f96c964448d18
  | 7, 0, 10 => 0x2497e5b2448fe3444f7002497e5b267964448d17002497e5b259130448d17002497e5b259112344a27002497e5b263564448d1700249865f96c9a0591127002497e5df6c9644488b7002497e5b2591123ccd17002497e564448d1290397002497e5bb6c964448d17002498c1f96c964448d17002497e5b25b164448d1700000925f96c964448da6002667e5b268164448d17002497e5c26c964448d170024b925f96c964448d17
  | 7, 0, 11 => 0x2497e5b2635123a4d1700000926357e5b23a4d160025a925f96c9643a4d17002497e5b2591123e0d17002497e5cf6c964448d179a2497e5b259151448d18002497e5b266964448d1700000926196c964448226000009263f7e564448d16000007e5b25911222c0b6002497e5b2519123a4d1700000925f96c964448c46002497e5b26a9643446c700000925f96c9643a48b69a2497e5b2591123a4d1800000925f9448d113c396
  | 7, 0, 12 => 0x925f96c96444891600000926197e56444839600249865f96c964448fe700249905f96c9643a4d17002497e5d46c964448d17002497e5b25911234479700249865f96c9643446c700000925f96c98c448d1600268925f977d64448d17002247e5b2591123440b7002497e5f16c964448d17002497e5b25915f448d1700249891f96c9643a4d170000095df96c964448bb6002497e5b2591083446c700000926196c964448b66
  | 7, 0, 13 => 0x2497e5b266d64448d17002497e5ed6c946448d179a2497e5ed6c964448d18002497e5b2591122eca97002498d5f96c9644488b7002637e5b2591123440b7002497e5b25911222c0b7002497e5b259131448d170025e925f96c96450cd1700263925f96c9643a4d1700249855f96c964448bb7002497e5b267164448d17002417e5b2591123440b7002497e5b259112404d17002497e5b86c964448d179a2497e5b2591123448b8
  | 7, 0, 14 => 0x9b268925f96c964448d1800000925f96c964508bb6002497e5b25911242cd1700271925f96c964448d1700249801f96c964448d17925f96c964545123448b8002496c964448d1088217000009260e7e5b2591126002497e5b2591123d4d17002497e5b2590e9344a07002497e5b2671123a4d17925f96c964448e93448b800000979f96c964420d16002497e5db6c964448d1700257925f96c964448bb7002497e5b259143448bb7
  | 7, 0, 15 => 0x2496c964448d12c02270025e925f96c964420d17002498d5b259151448d17002497e5b2591123d88b7002497e5b263512344aa79ca6d925f96c964448d18002497e5b269164448d17002497e5b26a964448bb7002497e5b2591123445a70024e925f96c9643446c700000925f96c9644488b600253925f96c964448d17002496c964448d11b0227002497e564448d10e4347002497e5b2448d12ec4f7002497e5b2591123449a7
  | 7, 1, 0 => 0x925f96c95a3a4d16002497e5b269964448d17002497e5b25911243cd1700249905f96c964448d1700249865f96c964448bb7002497e5b259116448d17002497e5b2591123447b70026f926197e5b2591127002497e5b259112420bb7925f97b5b2591123448b8002497e564448d11b0397002497e5b26356450d12700249891f96c964448d1700000925f96c9643ecd160025a925f96c964448d1700249855b259112344bb7
  | 7, 1, 1 => 0x2497e5b259112344247002497e5b2635123444f7925f96c964448d12a88b80026a925f96c964448d1700000925f96c9642ec6c600249885f96c964448d170026d925f96c9643446c7002497e5b259112344007002577e5b2591123440b700263925f96c964448d17002497e5b2519123444f7001f96c96450d123440b700000925f973964448bb600257925f96c9643a4d17002497e5b2591433a4d17002497e564448d12c0397
  | 7, 1, 2 => 0x249879f96c9643a4d1795e497e5b25911234405800249865f96c964519127002497e5b259112344a07002497e5b259112344197002637e5b25915a448d17002497e5b25915a4488b700000925f96c964448ca6002498cdf96c964448d17986497e5b259146448d18002497e5cc6c964448d1700000925f96c96447cd16002497e5b25c964448d17002497e5e36c964448d17002497e5b261564448d17002497e5b259112344387
  | 7, 1, 3 => 0x2497e5b2671123444f7002497e5dc6c964448d17925f96c964448d122c4f8002497e5b86c9123444f7001f96c964449083440b7002497e5b2591083a4d17002497e5e66c9a0448d17002497e5f16c9123444f700000925f96c964448c7600249865f96c98d5911270025e925b259112344227001f96c9aa591123440b7002497e5cf6c9123444f7002497e5d76c964448d17002497e5b26a9643a4d1700265925f96c964448d17
  | 7, 1, 4 => 0x7e5b2590d11b00b600249865f97c5b2591127002497e5b259112344a97002497e5b25911222c397002497e5b2591122eca379a2497e5b268164448d1800249865f973db2591127001f96c964448d102c07700249855f96c964448d17002497e5df6c9643446c7002197e5b2591123440b70025e925f959112344397002497e5cd6c964448d17002497e5b259154448d17002497e5b25911234401700249865f96c9643a4d17
  | 7, 1, 5 => 0x946497e5b2591123448b800249901f96c964448d17002497e5b25911237cd17002497e5b2591122908b70026d925f96c964448bb7002497e5b2590d11b06a700268925b259112344227002497e5b259112418d17002497e5b2591123441d7002497e5b2591122d88b700249865f96c99c59112700249865f96c964449017002497e564448d10e436700257925f96c964448d17002497e5b25911222c227002497e5b259143448d17
  | 7, 1, 6 => 0x249891f96c9123444f7002497e5b259112434d1700272925f96c964448d17002497e5b26a964448d17002498d5f96c9643446c7002496c964448e9344227002497e5b259125448d1700249879f96c964448d17002497e5b2590d11b00b7002497e5b264d64448d1700268925f95911234439700000925f96c91222c4f69a2497e5b2591123f8d18002497e5b259112344867002497e5b2590e934478700000925f96c964508d16
  | 7, 1, 7 => 0x2497e5d76c9a0590d1700249865f96c964448d1700249835f96c964448d170024d925f96c964448d1700249831f96c964448d170025e925f977db2590d17002497e564448e934439700249905f96c9123444f7002497e5b259112420d1700000925f96c9644b8e96002496c96454512344227002497e5b263164448bb7002497e5b259112344317002497e5b2591122ecb57925f96c9a0591123448b800249891f96c9643f8d17
  | 7, 1, 8 => 0x2497e5b2590d11b065700000925f96c9643446c6002497e5b25914d448d1700000925f96c96450ca4600249892197e5b2591127002497e5be6c9644488b7002497f1f959112344397002497e5645451234439700000925f973964448d16002497e5df6c964448bb7002497e5b2635643ccd17002496c964448d122c22700263925f96c9123444f7002497e5b25911234407700249865f96c9a4591127002497e5b260564448d17
  | 7, 1, 9 => 0x263926197e5b2591127002497e5b259112344467002497e5b2590e9398d1700249829f96c964448d1700000925f971db2591126000007e5b2591122ec0b600249906197e5b2591127002497e564448d122c3970026d7e5b2591123440b7925f96c964448fe3448b8002497e5b2590f63446c7002497b5b25911234422700000925f96c91f3444f600000925f96c9643a4bb600249911f96c964448d170026d925f96c9643a4d17
  | 7, 1, 10 => 0x2497e5b25911222c6c7002497e564448d12a8397001f96c964451123440b7000009b5f16c964448d160025e925f96c964448c47002498d5f96c964448bb7002497e5b2591122ec0b70024e925f96c964448d1700000925f96c9644ed126002497e5b259112344757002497e56959112344397002496c964448d12a8227002497e5b259112344787002496c96759112344227002497e5ed59112344397002498a9f96c964448d17
  | 7, 1, 11 => 0x2496c964448d113c22700249865f96c964551127000007e5b2590e93440b6002497e56446512344397925f96c970591123448b89a2497e5b259146448d1800257925f96c9123444f70025d925f96c964448d170024c925f96c964448d17002497e5b2591122c08b7002497e5b250d123444f7002497e5b259112344a37001f977db2591123440b7002497e5b25915a3446c700000925f96c9644b9126002497e5df6c9643a4d17
  | 7, 1, 12 => 0x926357e5df6c964448d1800257926197e5b2591127002497e5b2591123d0d17002497e564448d113c39700249865f96c96450d127002497e5b259136448d17002497e5b2591123d8bb7002497e5b259112398d179b6497e5b2591123d8d18925f96c964448d12ec8b800000925f96c964448bb60026d925f96c964448d170026d925f16c964448d179a2497e5b263564448d18002497e5b25911222c7d7925f96c964448d122c818
  | 7, 1, 13 => 0x2497e5b2590d11b0227002357e5b2591123440b79a2497e5b25915f448d18002497e5b2591123446f7002497e5b259112344b37002497e5ec6c964448d17002498d5f96c9643a4d17002497e5b2590e93440b7002497e5b2590d11b0397002497e5b264564448d1700249815f96c9644488b700256925f96c964448d17002497e5b26a9123444f7002497e5b2591123444170025f925f96c964448d17926197e5b259112344148
  | 7, 1, 14 => 0x2497e5b259112344a8700249865f96c9aa591127002497e5b259114448d17002497e5b2590d12906c70025e925f96c9644488b7925f96c964519123448b8002498c1f97c5b2448d1700249865f96c9123444f7925f973db2591123442b8002497e5b2591123441f70024d925f96c9123444f7002497e5b2590d12d86c7002497e5b263164448d17002497e5b259112344a17002497e5b2449083444f7002497e5b259112344b57
  | 7, 1, 15 => 0x2497f9f96c964448d17002497e5ea6c964448d1700249885f97c5b2590d17002497e5b2590f63a4d17000007e5b2591123440b6002497e5b2448d113c467002498660d7e5b259112700000925f96c9643a4d16002497e5b25913d448d1700249865f96c964449087000009264168164448d16002496c9a059112344227002497e5b25915a448bb700000925f96c8d11b04f6925f96c98d591123448b8002497e5df6c964448d17
  | 7, 2, 0 => 0x2497e5b2590e93a0d1700268925f96c9644488b700249912197e5b2591127925f96c964448d122c798002498d5f96c96440cd17001f96c964448d102c06700000926197e5b25906c6925f97c5b2591123448b8002497e5b2591123446a7002497e5b2591123449f7002497e5a059112344397001fa7e5b2591123440b7925f973db2591123448b8002498f5f96c964448d17002497e5b259112344557001f96c964448f63440b7
  | 7, 2, 1 => 0x263925f96c96442cd17002497e5b2591122ec227002496c964448dc344227002497e5b259145448d17002497e5b2591123442f7002498aa197e5b2591127002497e5b2591122ec397002498d5f96c964448d17002497e5b2591123443b7002497e5b2591123440b70000092564448d10e4226002497e5b259112344057002496c964448fe344227002497e5da6c964448d17925f96c99c591123448b800000925f977d643d8d16
  | 7, 2, 2 => 0x925f96c9122ec4f60026d925f96c9123444f7002497e5b2590e53446c7002498d5f96c9123a4d17002497e5b2591514488b7002497e5b2591122eca47002497e5b259150448d179a263925f96c964448d18001f96c964569123440b700000925f96c96440cd16002497e5b25e564519127002497e5b25915a3a4d17002497e5b2591122ecb67002497e5b2591123a48b79a249905f96c964448d18002497e564448fe344397
  | 7, 2, 3 => 0x2497e5b259112344067002497e5f06c964448d17002497e5f66c964448d1700000926156c964448bb6002497e9f96c964448d17002497e5b259112344cd7002497e5b2591123443f70024987df96c964448d17002497e5b2591123d8d1700000925f96c98d448aa600268925f96c964448ca7002497e5b25911234465700000925f96c964448d16002498d5f96c951448d1700000925f96c96434463600263925f96c98d448d17
  | 7, 2, 4 => 0x2497e5ed6c9643ecd17002496c964448d12ec227002498d5f97b5b2448d17002497e5b26b564448d17001f96c964448d10e40b7002497e5e96c964448d17002497e5b2591123a0d17926417e5b2591123448b80025e7e5b259112420d17002497e5b2590e9344397925f96c964448d122c7b8002497e5b2590d12c06c70026d926197e5b2591127002497e5b2591123441b7002497e5ed6c9644488b7926247e5b2591123448b8
  | 7, 2, 5 => 0x2496d5b259112344227001f96c964448d12900b70024991df96c964448d17002497e564448d12ec39700000925f96c985591126002497e5b2590e9344a47002497e5df6c9123444f7002498f1f96c964448d17002497e5b2591122a88b7002497e5b259142448bb7001f96c964448d12d80b7002497e5b2590e9344b67001f96c964448d10880b798e497e5b2591123448b8002497e5b26b964448d17002497e5b2590e9344227
  | 7, 2, 6 => 0x249865f977db25911270024b925b259112344227002497e5b259112344277002498bdf96c964448d17002497e5d56c964448d17002496c96451912344227002497e5b2591123ecd17002497f9f96c9123444f7000007e5b2448d113c0b600000925f96c95d448d16002687e5b26a964448d1700000925f96c8e93444f6002497e5dd6c964448d17002497e5b25915a448d1700000925f96c96444819600000925f97b546448d16
  | 7, 2, 7 => 0x2497e5b2448d113c0b79ca68925f96c964448d18002497e5b2591122ec6c700000926157e5b259112600000865f96c9644480b6002497e5645191234439700000926197e5b2590e96002497e5b259112428d17002497e5b25911222c4f70026d926196c964448d170025e925f96c9643446c7002497e5b25e564448d17002497e5b2569123a4d17002496c98d59112344227002498d5f969964448d17002497e5b263964448d17
  | 7, 2, 8 => 0x2496c99c59112344227002497e5b259112344b67002497e5ef6c964448d1700000925f969964448d169a249865f96c964448d1895e497e5b2591123448b8002497e5b259112344147002497e5b259112344227002497c5b259112344227925f96c96450d123448b8002497e5b2591122ecb07002497e5b25911f448d17002497e5b2591123443970024973db259112344227002497e58d59112344397002498d5f96c9123444f7
  | 7, 2, 9 => 0x925f977db2591123446c8002497e5b2448f63444f7002497e59c59112344397002497e5b25911f3444f7002497e5b259112344b4700000925f96c9123444f6002497e5c36c964448d17925f96c964448d122c86800000925f96c96444886600268925f96c9643446c700251925f96c9644488b7002497e5f159112344397002498d6197e5b2591127002497e5b259112344a4700249865f96c9644480b7002497e5cf59112344397
  | 7, 2, 10 => 0x2497e5b2591513446c7002497e5b2590e9344b07926197e5b2591123448b8002497e5b2591120881970025e925f96c964448bb700000926197e5b2591126000009260d7e5b2591126925f96c964449083448b8001f96c964448d11b00b700000999f96c964448d16002497e5b2590e93446c700261925f96c964448d1700000926156c964448d16002497e5b2681644488b7925f96c9aa591123448b8925f96c964495123448b8
  | 7, 2, 11 => 0x2497e5b2569123444f7002497e5b265964448d1700000925f95911222c396002497e5b2591123f88b700249891b259112344227002497e5b2590d122c6c7002497e5b259142448d17002497e5be6c964448d17002497e5dc6c9aa590d17002497e5cf6c964448b070026d9a1f96c964448d17002497e5b259144448d17001f96c964448d12c00b700249865f96c964448f67002497e5b262164448d1700000925b25911222c226
  | 7, 2, 12 => 0x9b668925f96c964448d18002497e5b25912e448e979b6497e5b26bd64448d18002498f2197e5b2591127002497e5b263112344bb700263925b25911234422700249891f95911234439700249881f96c964448d17002497e5b2591123440c7002497e5ed6c9643446c7002497e5b259112344037002497e5b259112344b8700249905b259112344227002496c96445912344227002497e5b259112344ae700266925f96c964448d17
  | 7, 2, 13 => 0x2497e5b2590d11b0637002497e5b2590d11b06870025e925f96c9643a4d17002497e5b2590d12a86c7002496c964448d108819700263925f9591123443970024988df96c964448d17002497e5b25911234421700249865f96c964569127001f96c964448d102c097002497e5b259112394d17002497e5b25911234434700249905f959112344397002497e5b2591122ec91700268925f96c964448bb700000926246c9643f8d16
  | 7, 2, 14 => 0x2497e5b25c1644488b7002497e5b259151448bb700252925f96c964448d17002497e5b2448d113c227002497e5b259112344b07002498fdf96c964448d17002497e5b247d123444f7002497e5b2448d113c397002497e5b2591123a4bb79b6497e5b2591123a4d18002497e564448d10e4387001f96c964448da3440b70026b925f96c964448d17002497e5b2591123446c7002497e5b259143448a470025e7e5b2591123440b7
  | 7, 2, 15 => 0x2498fdf97c564448d170026d925f96c964448cd700249865f96c964448397002497e5b2590d11b04f797a498d5f96c964448d18002497e5b2591122ec8b79b6497e5b2591123448b8001f96c964448d102c0a7002497e5cf59112344b07002497e5b2591123447d700000925f96c9643ccd16002497e5b2448d12904f7002497e5b25911222c817002497e5b25cd64448d17002497e5b26b164448d17002497e5b2448d12d84f7
  | 7, 3, 0 => 0x249865f96c964448a4700000925f96c98d3a4d16002496c964448d10881d7002497e5b259140448d1700249815f96c964448d17002497e5ed6c964448bb700257925b25911234422700249865f96c964448b67002496c96450d12344227002687e5b2591123440b700249891f977db2590d17002497e5b25911234472700000925f96c9463a4d1600249865f96c96444814700249865f96c96444822700268925f96c9643a4d17
  | 7, 3, 1 => 0x9a2498d5f96c964448d18002497e5b259112344107002497e5b2591513a4d179a2497e5b2591123440b8002497e5b259112368d1700264925f96c964448d17002497e5b2591122ecaa70025e925f96c964448d17001f96c964448e93440b7002497e5b2591464488b7002497e5dd59112420d1700257925f95911234439700000926197e5b24484f6002497e5b262d64448d17002497e56450d12344397002497e5b259112344097
  | 7, 3, 2 => 0x925f9799b2448d16001f96c964448d122c0b7002497e5b25911234436700249839f97c5b2591127002496c96444908344227002497e5b259112344c4700000925f96c99c3a4d16002497e5b2590e93448b7002497e5b2590e939cd17002497e5b2590d11b0607002497e5b2591123444a7001f96c964545123440b7002497e564448df344397002496c9aa59112344227002497e5b2635644488b7925f977db2591123448b8
  | 7, 3, 3 => 0x2497e5b259112344967002497e5b259112344047002497e5f46c964448d17002497e5f16c9644488b7002497e5ed6c9643a4d17002577e5b259112344bb7002497e564448d10e431700000925f96c96442cd16002497e5c76c9a059112700249865b259112344b67002497e5b2591123440a7002497e5cf6c9644488b700268925f959146448d1700249865b259112344227002497e5b2681643446c7002497e5aa59112344397
  | 7, 3, 4 => 0x925f96c964448d122c0b89a2497e5f66c964448d1800000926307e5b2448d16002497e5b263564448aa7002497e5b2671644488b7002497e5b25911234491700249865f959112344397002497e5b259137448d1700268925f96c964448d1700000925b2590d11b0226002497e5ce6c964448bb7002497e5b26bd64448d17002497e5b2591122ec4f7001f97b5b2591123440b7002497e5b25911222c797002497e56444908344397
  | 7, 3, 5 => 0x2497e5b259151448d17002497e5b259157448d17002497e5b266164448d17002497e5b2448d12c04f7002497e5b2591123a4d17002497e5b259112344407001f96c964448d12a80b7002497e5b2590e9344aa700000925f9590d11b039600268925f973d64448d17002497e5b2590fe3446c7002497e5b2448d11b04f7001f96c966591123440b7002497e5b2591123442b7926357e5b2591123448b80025e925f96c95d448d17
  | 7, 3, 6 => 0x925f96c964448f63448b800000925f96c964448cd6002497e5b2590e93444f700249865f96c964448b079a2497e5b25915a448d18002497e5ed59146448d17002497e5b2591123448b7002497e5df591123d8d17002497e5b25913b448fe7002497e5b25911239cd1700249865f96c9644486c7002497e5b259142344bb700000926217e5b2590d16002497e5b266564448d17002497f1f96c964448d1700249839f96c964448d17
  | 7, 3, 7 => 0x2497e5b261564545127002497e5b25911240cd1700000925b2591122ec2260024c925f9591123443970026d925b259112344227002497e5b25a564448d17002497e5b259112388d1700249905f96c9644488b7002498b1f96c964448d17002497e5b25911222c7b7002497e5ed6c964448d1700249891f96c9644488b700000925f975db2590d16002497e5b268164448bb7001f96c964448d113c0b7002497e5b25915d448d17
  | 7, 3, 8 => 0x2497e5b2591123f8bb7002497e5b259112344687002497e5b2448d113c4a70026d925f95911234439700263926357e5b2448d17002497e5b259112344aa70026c925f96c964448d17002497e5b2590d12ec6c7002497e5b259964448d17002497e5b259d64448d17002497e5b259112344b970025e925f96c9123444f7002497e5b2591123449d700000925f9771b2590d1600263925f96c9644488b7002497e5ce59112344bb7
  | 7, 3, 9 => 0x1f96c9a0591123440b7002497e5b259112344c77002497e5b2681643a4d17002497e5b25911234449700270925f96c964448d17002497e5c06c964448d17002497e5b262964448d17002496c964448d10881f70025e926197e5b2591127002497e5b259119448d1700268926417e564448d1700000926356c951448d16925f96c964569123448b8002497e5b259112344ca7002497e5b25911234463700000925f9591122ec396
  | 7, 3, 10 => 0x2497e5df59112344397000006c964448d10880b6002497e5b2635643446c700000925b2590e9344226002497e5b2591123440e7002497e5bb6c9643446c7002497e5b25b1643446c7002497e5ce6c964448d17002497e5b2591123444f700268925f96c9123444f7000009b649865b2591126002497e5e46c964448d17002497e5b2591463446c700000925f96c9795911260024977db259112344227002497e5b260164448d17
  | 7, 3, 11 => 0x925f9590e934439600000925f96c964448146002497e5b2590fe3a4d1700263925f96c964448c77002497e5b2448e93444f7925f96c96450d123445a8002497e5b2591434488b70000098df96c95a448d16925f96c964448d122c398
  | 8, 0, 0 => 0x95e497e5b259112345e497e5b259143448d1798e497e5b259112345e49905f96c964448d17926247e5b259112345c00925f96c9644488b6925f96c99c59112345e497e5f16c964448d17925f973db259112345e497e5b263564448d17925f96c96451912345e497e5b259112344bb7002497e564448d10e5a497e5b2591123f8d17002496c964448d1089a497e5b268164448d17
  | 8, 0, 1 => 0x925f96c964448d1089e497e5b259112344397925f96c96456912345e497e5b2591123d8d17002497e5b259112345a498d5f96c964448d17925f96c964448d102dc007e5b2591123440b6002497e5b2590e9345a497e5df6c964448d17002497e5b2591122eda6d925f96c964448d17002497e5b2590d11b1a49865f96c964448d17925f96c96444908345e497e5b26a964448d17
  | 8, 0, 2 => 0x925f96c964448d113de497e5b259112344aa7925f97b5b259112345e497e5b2591123448b7925f96c96454512345e497e5b2591123a4d179a2497e5b259112345e5e925f96c964448d17925f96c964448d12c1e497e5b2591123446c700249865f96c964449800925f96c9123444f6925f96c964448d1291e497e5b259112344b67
  | 9, 0, 0 => 0x925f96c964448d16
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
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
  | 0, 0 => 0x7e007c7e800071c671cdc7000038e638c8e00007e07fe0e05000007fe07f80c0007fffffffff0001fffe0007fc00000007fffff
  | 0, 1 => 0xfc3e07fe07f80ff0f800001fe0303fffffe0007fc0ff80000001ff0001fffffffffc0007fff80000000000001fff8000007e007e01fc
  | 0, 2 => 0xfffffffffffffffff8e398e3238fffe0001fffffffff80000e3238fffe00000000000f000000e00381fc7f81ff838147f180007e0e05
  | 0, 3 => 0xfc000001fff8000f07e007e01fc03c00001f807f380e01f801f1fae038000007c7e800071c671cdc700000001c7371c0000000000000
  | 0, 4 => 0x3c7f81e000017f0f81ff81fe03003e07fe00000fffffffffffffffffffffe000003fff80007ffffffffe0000000003f0000007ffe00
  | 0, 5 => 0x1c71800071ffff8e398e323803fe38e638c8e00ffffff8001ff03fe38e60000e07f1fe07fe0e0503c7f81ff838140f1ffff8001ff
  | 0, 6 => 0x3c1fffe0007f00007fff80000003c1f801f807f00f07e000001fce03807e007c7e800e01f801f1fa003807e00007e800071c671cdc7
  | 0, 7 => 0xfffffffffffffffff8000000000fc01fffffff803fffffff81ffff03fffffffffffc0ff80007ffe0003fffffe0007fc0ff8000000000
  | 0, 8 => 0x719c7371c00001c601cc03fffe38e600c8e3fff80398e3238fc3e38e638c8e3f0f81ff81fe03fc3e00e600c8007018007800e01
  | 0, 9 => 0xfc3e07fe07f80ff0f81f801f002fc3e000000000000001ff800000fc3807e007f80bf00000001fe00e03807e007c00800071c601cdc7
  | 0, 10 => 0xfffffffffff81ffffffff81fe07fffe07fffffffc0f001fffe01fcfffe07fe3ff8eff0ffffffffffffc3ff801f807f3f0ffffffffe07
  | 0, 11 => 0xfffffffffff81ffff8e398e3200fffe380638c8e07f18e398e32381fc7f81ff838147f18e018e0200fffffffe07ffffff07e0001fffc
  | 0, 12 => 0x1fc1f801f8381070000007ffe001c000001f838000f07e067e0c0503c1f801f8001000071c671cc070001c019c7371c0007006700c05
  | 0, 13 => 0x1fc7fffffffffc7f181f801f1fa1fc7fffffff81c7f1fe07fe0e051fc7f801f800107f1800000000003c1f81ff800100007e07800000
  | 0, 14 => 0xe3f9ffe1ffc01bffffe3ffe3e051ffffffff83ffc70e01f87e0ffa1ffffffff8381fffffe07ffffffe039f81e07c7ebffffe07fffe07
  | 0, 15 => 0xfc3800e038c8e3f0000007ffe00fc00000038c8000f07e007e01fc03c038003800e380e01f801f1fae03800e000c0e3ffffffffffe07
  | 1, 0 => 0xfffe00e000c0e3fff8000000000fc0038e638c8000f00e398e0038e03838e600c0e00007fff800000000038e6000003ff00e000e3238
  | 1, 1 => 0xfffff8fff8f8f7fff8fff8ffe3bfffffffe38cffffff8e39fffffffffe38e638c8e3fff8e39800000fffe000038c803fff8e000e0038
  | 1, 2 => 0xfffe3ffe38c8effff8e39ffffff000038e7c7371ffff8e39fe3e3dfffe38e63ff8effff8e398e33ffffffffffffffffffff1c671cdc7
  | 1, 3 => 0xfffff8fff8f8f780e703e703c3dfffe3ffe3ff8ec0f00fc60fcc3bfffe38fe38f8e7fffffff8e33fffc01c71838cf1fffffe3f8e323d
  | 1, 4 => 0x1c000007f18fc18fc3c200000701c7371c00001c001c1c20000000000000000001c00000000000000007000000000000001c0
  | 1, 5 => 0x1c701c7071bf0ff039f033c40001c001c7371c00070007001c4000000000000000007000000000
  | 1, 6 => 0xffffc71838c8e000071c600000000000000000000000700071cdc400000701c737080ff8e39f1cc3800000001c7371c000000071cc00
  | 1, 7 => 0x1c019c0301400001c601cc030001c71800071c000000071cdc70000000000000000071c671cc000001c719c0071000071c601c1c2
  | 1, 8 => 0x1c001c00710000700000000000000001c0000000001c001c1c200000700000000000000001c000000000000007000000e398e3238
  | 1, 9 => 0x1c719c0071000071c601c1c20001c718000000000700071cdc400000701c73708000000071cc000000000000000000071c071c1c6
  | 1, 10 => 0x1ff19ff37fc00071fe71fdff0001ff1fff3f1c00071fff1ffc70001ffffc737fc00071c67fffff0001c719c7371c00071c671cc00
  | 1, 11 => 0x3ffffffc737fc0ffffff8001ff0001ffffc7371fffff1c67ffffffffe0001fffffc0007fffffffff0001ffffc7371c00071c67fffc7
  | 1, 12 => 0x1fc7ff1fff3f1c7f1fe07fe0e050001ff1fc7371ff0ff1fff1ffc7fc3e07fe07f80c00071fff1cdc7
  | 1, 13 => 0xe03800e000c7e07018007800ff9003807e00007e80f000007e01fce038000007c7e800001f801f1fa000000000007e00000000000000
  | 1, 14 => 0xe3c7f81e07c017800000001f000e00000000000000000000000000000007000707e800000000001f8000007000007e0000000001c1f8
  | 1, 15 => 0x1fc607e1f8381400001f80000000000000000000380001c001f1fae000000007c7e380000000001f8000000000007e380001c001f1c2
  | 2, 0 => 0xe00007e007c7e380001f801f000000007e00707e800001f80001f8000007e00007e000000000001f8000007e007070800001f8000000
  | 2, 1 => 0xe03807e000000380e000001f1f8e038000007c00380e01c001c1fae03800000007e380e01c001c1c2e039f81ff8381780e0000000000
  | 2, 2 => 0xe03e07fe07c7effff81f87ffffffc3e07e007ffef80e7fffffffffe03807fe07ffef80e01f801f1fae03807e007c00380e01f80001f8
  | 2, 3 => 0xfc3e07fe07ffeff0f81f801f1fae03807fe07c7ebf0e01f801fffae03807f807f7eff0f81f981f3fae3fffffe07c7ff8ffffff8001ff
  | 2, 4 => 0x1c001c007f000000000001f8fffe3fe63fcfebfff8e398e3238fffe3fe638c8e3fff8e398ff238fffe38e638cfe00f00e000e01f8
  | 2, 5 => 0xe03807e007c7e800071c671cdff000007000707e800000000001f80001c719c7371c00000000000000001c719c7371c00071c671cdc7
  | 2, 6 => 0x1c7f800000380e01f871fdfae03807e007c7eb80e01f801f1fae001c719c7f71c00071c671cdc7e0000001c7f00380e71f871f1fe
  | 2, 7 => 0x1c7f9c737fc00001f80001f8e039c7f807c7eb80e01f801f1fa0001c7f9c7371c00001f80000000001c719c7371c0000000000000
  | 2, 8 => 0x1fff80000000007e0000000000000000000000000000000e039c7f9c7f7ff80e01f801f1fae039c719c7371f80e0000000000
  | 2, 9 => 0x1c001f807f000000000001f800000001f807e000000000001f8000000000007e000000000001f80001c001f8071000f81fffe0003
  | 2, 10 => 0x1f801f800000007e000001f8000000000007e00007e007001c40001f800000003f0ffe0001fe030001f8000000000000000000000
  | 2, 11 => 0x3c00001f800000f070007001fc03c000000007e00f070007001c403c007fe07f80c0f000000000000001f801f807e000000000001f8
  | 2, 12 => 0xfffff801fffffc0f07fffffffff03c1f81ff83ff40f07e007e01fc03c1f801f800000f07e000001f803c1f8000000000f000007e01f8
  | 2, 13 => 0xfffe38e638c8e3ffffe398e3238fffe38e7f8c8e07f1fe07fe0ffd03c1f81ff807f00f07e067e0dfd03fffffff807fc0f1fe07fe01fd
  | 2, 14 => 0x1f8000000071c671cdc70000000000000000071c671cdc700000001ff30000f07fc07fc1fe03c1f801f807f3ffffe39fe33fc
  | 2, 15 => 0x3c1f801f807f00f07e007e01fc0001c719ff37fc00000007e01f80001c719c737fc00000000001f80001c719ff371c00000007fcc00
  | 3, 0 => 0x3c1f801f807f00007fc671cdff0001ff19c7371c0007e000000000001c719c7371c00000000000000001ff180000000f07e007fcdfc
  | 3, 1 => 0xe03807e007c7eb80000007ff00003c1ff19ff37fc0f07e007e01fc03c1c719c7371c0f000000000000001ff19ff371c0f07fc67e01fc
  | 3, 2 => 0x3c1f801f807f380e7ff801f1fae03807e007c7e80007ff8000000e3c1f801ffc7f00f07e007e01fce03807e1ffc7eb80e01f801f1fa
  | 3, 3 => 0x38fe7ffe7ffdff0001fff9c7371f8fe7ff87ff1fee3f9f801f807f38fe01f801f1fae3f800000000000f07ff87e01fc
  | 3, 4 => 0x1f8000000000007e0000e000000007c000000000071cc00000000000000000ff80000001ff0001fffffffffc0000000000000
  | 3, 5 => 0xfc000000000003f0000007e0000fc00000007c003f00000071cc00fc01fffe0007fff000000000000e0000001ffc00000000007fcc00
  | 3, 6 => 0xfc3e0001fff803f0f81ff81fe03fffe0001fffffff0f80007ffe03fc01fffffffffff0000007ffe00fc000001f80003f00000001f000
  | 3, 7 => 0xfc000001fff803fff8e39fffe38fffe38e638c8e3fff8e398e3238ffc7f81ffff817ff1fe07fe0e051fc7f81ff83817f0f81fffffe03
  | 3, 8 => 0x1c719c7371c00000000000000001c719c7371c00000000000000001c718000003f0070007fffc4fc000001fff803f0001c07fffc2
  | 3, 9 => 0xfc01c719ffff1ff0000007ffe00fc01c719c7371ff000000000000fc01c719fff803f0000007ffe000001c719ff371c00000007e0000
  | 3, 10 => 0xe03807e007c7eb80e01f801f1fa000007e0000003f0000007ffff8fc000001fff803f0000000001f8fc000001fff80000000000001f8
  | 3, 11 => 0xfc3807e1ffffebf0e01f801f1fafc380001fff803f0e01f801f1fafc380000000003f0001f87ffe00fc000001fff80380e01f801f1fa
  | 3, 12 => 0x3c1f801f807f00f07e007e01fc03c1f801f807f00007e00000000fc39c7f9fffffff0e00007ffe00fc3807e007c7e800071fe71cdc7
  | 3, 13 => 0xffc1ff19fffffc0007fc671cdc7ffc1f801fffff3ff000007ffe00ffc1f801f807f3ff00000000000fc01f801fff803f0000007ffe00
  | 3, 14 => 0x7e000000000000000000000001f80000000000001f80000000001c71800000000000007fffff00000000000003ffe7ff87ffffe
  | 3, 15 => 0x1fc7f81ff83817f0fffff81fe03fc3e07fe07f80c0ffffff8001ff03fffffe0007fc0007fffffffff0001fffe0000000007e00000000
  | 4, 0 => 0x1fffe000003ffffffffffffffffffffe38c8e3fffffff800000fffe38e638c8e3fff800000000003c1fffe3800e07f1fffffe0e05
  | 4, 1 => 0x7e007070800071c671cdc7000000000000000007ffff1cc000001fffe0000000007ffff001c40001fffe0000000007fff81c1c2
  | 4, 2 => 0x1ffffc007100007fff81c1c20001fffe00000000071c671cdc700000001c730000007fc671cdc70001f801c0071000071fe71cdc7
  | 4, 3 => 0xe001fffe07c0000007fff8001f80001fffe00000000000000001f80001fffe0000000007fffffffff0001ffffc7371c0007ffff1cc00
  | 4, 4 => 0x1ffffc737fc0007fff800000000000000007e380e7fff81f1fae039fffe00000380e01f801f1fae03807e007c7eb80e0000000000
  | 4, 5 => 0x3c000000000000007ffffe01f80001fffe0007e00007ffffe00000001fffe00000380e7ffff1fdffe039fffe07c7eb80e01f801f1fa
  | 4, 6 => 0x1ffffff371c0007fff80000003c1fffff807f00f07fff8001f803c1fffe0000000f07e007e01fc03c00001f800000f07e007e01fc
  | 4, 7 => 0xfc000001fff803f000000000000e3f9ffffffc7f80f07fffffcdff03c1fffff807f00f07e007e01fc03c000000000000007fffffcdff
  | 4, 8 => 0xfc39ffffffffebf0e00007ffe00fc3807e007c7ebf007fffffffc7fc01fffffff803f0000007ffe00fc01fffffff803f007fff800000
  | 4, 9 => 0xfffe00e000c0e3ffffe07fe0e05fffe07fe07f80ffffffff8001fffffe0001fffffffff80000e3238fffe0000000003ff07ffffffffc
  | 4, 10 => 0xffffc719c7371fffff1c6000000fffe0001c73003fff8000000000ffffc001c00713fff81c001c1c2fffe38e638c8e3fff8e000e0038
  | 4, 11 => 0xffffc7f9c7f7fffff81f801f1fafffe07e0000003fff800001f000fffe0000000003fff80000001f8fffe0000000003fff8000000000
  | 4, 12 => 0xfffe0001f80003fff8000000000ffffffe1ffc7fbfffffc67fcdfffffff801f807f3ffffe00000000fffe0001f80003fff8000000000
  | 4, 13 => 0xffffffffc7371ffffffff8e3238fffffffe000003ffffe007ffffcfffe07e1ffffebffff1c67fffc7fffe38e7fff8e3fff80007ffe00
  | 4, 14 => 0x3ffffffffffe00fffffffff807f3fffffff81f1fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b604bc36000030c230c4c00000186218c8600002402a406000000024a02980000012481250d8000049200002400000000125048
  | 0, 1 => 0x240a024a06b80c902800001080300da49200006dc03680000001270000db6adbdb6000036daa4a6900000924adbd92000036483650d8
  | 0, 2 => 0x4990db6afbdbe126406188e3238499000006941a126400000a10284990000020008126400000a10280d42900bb038143508000480805
  | 0, 3 => 0x6d0000016d612127436487e51fc49d000016945b182612d813f1fa609800004d45a8912b0c271cdc7244a000145251c9128000410907
  | 0, 4 => 0x247201400001490b8125010803002e049400000db76b6daffffff6ddadb6bb6beddb7680005b596f6dda000124249db402492fffe48
  | 0, 5 => 0x4b451000061d2ed0a290a103802b438e618c8e00ad1a690000b002b428a40000c03d1c8054808050247b01e901814091da4d000095
  | 0, 6 => 0x2f56db40006d00895b6d0000904bd169216947f00b45a480001b460b84da04d47e802e13f812f1fa00b84da00006c8912d1445149c7
  | 0, 7 => 0x6fff6db56d67fdbffc9254909276f256db56d63609bfdb6d0109b702fffffedbdffc0bfedb7b6f76f02ff6db40006dc0bfc925000127
  | 0, 8 => 0x244a061947351c9028186018c0392b428e60088c366d00318a3228902418e618c86240900b380a600902400c60088005018007800e01
  | 0, 9 => 0xb42e06de06b80ed0b81b501a803b42e049404200e40901b780a600b42806ca06b80ad00009281ae00a02806c0068008912d1c6018d87
  | 0, 10 => 0xb66fb6de96b81ed9bc9b781ae07fdfe06df6ffdbf67d01b7daf76cfdbe06de2ef8aed0bb7ffb7fedbb42eddb4dd636ed0ba5b7a5ae03
  | 0, 11 => 0x9b24b2ceb298026c90c318c22005b9430063848a06c10e198e32181b04b00eb018006c10c018c0200b6ff6ffe06bededb45ada81afb4
  | 0, 12 => 0x1f41b00bb038107402492fefe481d00900bb038003d0ec066c0c050b41b001b00010912e186618c07244b8019c5351c110e006600c05
  | 0, 13 => 0x1f47fb7ffbfb747d1dadd5af8dd1f47b25fb2b8147d1ec07ec0e051f47b015b020147d1c8054808051b45b01fb018104816c07a40600
  | 0, 14 => 0xab69b6c1b6801a7d9ec37ec2e051ffffdbfb03edc76e376aec0fb21f6fb49fb0381dff7ec07ff5f6f729db01edd5da8fd3ec07ed0e07
  | 0, 15 => 0xd9b018e238c8e36402492bef648d900104238c8212e43e483e50f84b9038203840e302c12f812f0f8c0b008e008c0e2fdbedb7edae07
  | 1, 0 => 0xdbb428e428c0e36ed0821080020db2438e638c8636ed0e398e3238d2b438e618c8e24893efba4a690922438e61088436e40e188e3238
  | 1, 1 => 0xdbb4b8eeb8d8e36ed0ebb8eb638dbb479e638cae36ed0e399e7278dbb438e638c8e36ed0e398c2230dbb430c638c8a36ed0e290e1038
  | 1, 2 => 0xdbbe3cf638c8effff8e39df7b7fb66e38e755ad5f7fd8e39ce3a3dffbe38e63ce8ef6ff8e398e333fdbb4fbeefbdbe36ed38e338c4e0
  | 1, 3 => 0xdff7b8ffb8f8f713ce23e623c3dffbe3efe3ef8edbe68f8e0f9c3bdfb638fe38f8e76ffdf7d8e33bfd94b555238ce3f6fdce3d8e323d
  | 1, 4 => 0x8001c10100ec31dc19dc3c2244a470147271c80211c011c1c22008040004040800011c00080802000020047010000010401041c0
  | 1, 5 => 0x2400000104200000020822084002049c701c7071a4197071f063c4244bc101c5271c01070407041c4004100010004100007040200080
  | 1, 6 => 0x4991c718aa52a000071c62084800001041000000091070c271cdc42408c709c737089ad2aab71cc70244a8209c7351c900208271cc40
  | 1, 7 => 0x244b841984341c912c186418d07244b451104261c912c104514947244b041104241c90071c671ccc00041c719c3171080271c631c5c2
  | 1, 8 => 0x244bc511c5271c912f144610987244b8411c5251c912d1c451c9c7244b471106261c912c18451c947244b451145271c912c71cc73b1f
  | 1, 9 => 0x244bc719c7371c912f1c671cdc7244bc71986361c912f1c671cdc7244bc719c7371c912e18671cd47244b861986341c912f1c471c9c7
  | 1, 10 => 0x244bdf39df777c912f3de73fddf244bd71bd73f1c912f1d6f1efc7244bcf39c7375c912f1c673ddcf244bc719c7371c912f1c671cdc7
  | 1, 11 => 0x26ffefbdc737dc9bfdb6d4109b7266fefbdc7375db76f1c67bddef6ddb04116d65bc912f7def7ffdf244bdf7bd7bf5c912f5d6f7ffcf
  | 1, 12 => 0x492000024100000001250483f4ff71ff73f1cfd3ed07ed0f07364ff71fd73f1ed1bf1f7f1efc7b46f06df06bc1ed1bf1f7f1efc7
  | 1, 13 => 0xc0b049e049c7e1525924f925ff940b84da04947e927412485a51fc609849204d47e902412d812f1f8409049204947e10240000000120
  | 1, 14 => 0xe24722544fc137800009013f048e0000000040002000009000a00060984f204f47e982613481351fa40904f204b47e182412c813d1f8
  | 1, 15 => 0x8d624fe122a25600813f800a0908020048000000382613d813f1fae0904b604fc7e382412481351f8c0904b604bc7e380211d013f1ca
  | 2, 0 => 0xe0b04fe04fc7e380813f813f0d8e0b84fe04fc7eb82e13f813f1fac0b04fe04bc7e302c13681251f8a0284fe047874a80a13f801a192
  | 2, 1 => 0xe0b84fe00686cb82e13f813f1fae0b806c04fc5ab82e13e813d1fae0b84da04d47eb82e11e011c1e2e0b8948a941c8b82e0120010122
  | 2, 2 => 0xe0be4ff44fc7efb7e93f85bf9ffe4ba4fe04fe7ef82e37fab7f7fae0b84fea4fdfeb82e13f813f1fae0b84fe04fc7eb82e13f813f1fa
  | 2, 3 => 0xf4be4ffe4fffefd2f93fd13f9fbf0bc4ffe4fdfebd2e13fa93fffae4ba4ff84ff7efc2f13f993f3fae2ff6ff44fc7ff8bfdb6d0101b7
  | 2, 4 => 0x40d1c921c947f103452485251fcfbbc7fe67fcfebeef0f398f333adbb47fe63acae3eed0eb99ff278dbb479e679cfe12e41e481e51f8
  | 2, 5 => 0xe0f94fe14fc7f9936f3ce73ddff64db4f314f67fd936d34c5359ff64dbc719c7379d936c104410927244bcf39c7375d912f1c673ddcf
  | 2, 6 => 0x8021cff882924392e33fa73fdfae4b84fe14fe7eb82e33fa33f5fae44bc759cff73e912f1d671edc7e4008249cff12383e73f873f1fe
  | 2, 7 => 0xe4fbcff9cff7ff93ed3fc53f9ffe0b9cff8cfd7eb82e53fc13f1faa46bcff9c7b75e91ad3fc41a997a46bc799c7371e91ac124410907
  | 2, 8 => 0x4900924bfbd92124024007e5048490000012000000002400240000e4fbcff9cff7ff93ed3fc53f9ffe4fbc799c7379f93ec124410927
  | 2, 9 => 0x49d1d921f947f127452485a51fc4990d921f947e126436487e51f8499049216947e102436483651f84941d101f9473124ba5257e504b
  | 2, 10 => 0x4b01f921f943610a47e483651f8429169204947e00907e487441d40241f921900650982fe482508930201f9209002400804800000000
  | 2, 11 => 0x4bd1b001f945b12f47a487a51fc4bd169216947f12f478407841e44bd1224b229c912f448004801244b91f921f947e12e45a485a51f8
  | 2, 12 => 0x6fdbf921fd67fd2f47edafef7fc4bd1f92bf95ff12f47e487e51fc4bd1f921f947f12f47e487e51fc4bd1f921b006d12f47e487e51fc
  | 2, 13 => 0xdbf538e738ccf36ed7e79ae32b8dbb4b8e7f9c9e17f5fe4ffe5ffd5bd5f93ff95ff13f4fe4e7e5dfd4bfffdb5f947fd2f5fe4d7e51fd
  | 2, 14 => 0x6d4b9411fd653db52f1c679cdc76d4b041124241c912f5c675cdc76d009209ff7121af67fc87fd1fe6bd9fd21fd47fb6fd7e79fe73fc
  | 2, 15 => 0x6fd1f921fd67f12f47eca7ed5fc6ddbdf39ff77fdb76f74c7f59ff6ddbcf39ef77fdb76d34c5b59ff6d4bd719ff773db52e5867fdd4f
  | 3, 0 => 0x4bd1fd31f947f19b6ffce77ddff264bff39d7375c992ff4c650997264be719c7371c992c9044109070201ff38921241bf47eca7fddfc
  | 3, 1 => 0xe0b8dfe0dfc7eba4024907ff0486fdbff39ff77fdbf6ff4c7f59ff6fdbe719e7379dbf6c9044909276f4bff39ff777d2f47fce7ed5fc
  | 3, 2 => 0xcbf1fda1f947f38ae7ff837f1fae2b96fe04fc7ea0887ff824a090ebd1fb61ffc7f32f47ed87ef1fce9b8dfe1ffc7eba6e13f85bf1fa
  | 3, 3 => 0x90000000000003bfefffe7ffdffa66bfff9d7b75fafe7ff87ff1feebf9fda1fd47fbafe5bf85bf1feebf9248124049b2fc7ff87ef1fc
  | 3, 4 => 0xfd00924bfff9236402492fef648f000924adfd922d002492f5ee40b400924b96b802436a492a4a7279000db6adbdb624002492a4a600
  | 3, 5 => 0xfd00924bb6b803f4024007f5848fd0002416fe123f40208279cc40fd004921242243f400000490800f900924bffd923f402492fffe48
  | 3, 6 => 0xfd2e96dffff92ed0ba5b7a5ae03fdda924bfffdbff42a492fffe4bfd00db6bfffb63f402492fffe48fd00924bfff923f402492fffe48
  | 3, 7 => 0xfd08964bfffd2bfed2ebbfffe78ffb438e73ce8e36ed2ebbaeb638ff47b25ffff937fd1ec07ed0e059f47b25fb2b817f4ba5b7fffe4b
  | 3, 8 => 0xb44bd75bd7bf1ed12e596e5af07b44bc719c7371ed12c1044109079001d75a929a03f5074d2ffffccfd41924bfffd33f4235d2ffffca
  | 3, 9 => 0xfd4bd75bffff3ff52e596ffff4ffd4bc719e7371ff52c104490907fd01d75bfffb23f406596fffe48fd4bd75bffff3ff52e596ffff4f
  | 3, 10 => 0xf0b8dfeadfdfebc2e13f813f1fa9020dfea929a43f6436dafffff8fd90924bfffda3f6412485b59f8fd00db6bfffb6342436dab6f7f8
  | 3, 11 => 0xfdb8dfebffffebf6e37fafffffafdb896cbfffdabf6e13f85bf9fafdb8048124248bf4837fafffed8fd2096cbfff923d2e37faf7fffa
  | 3, 12 => 0xffd1fb6bfffff36f47edafef7fcdbd1f921f947f24807edaa4a690fdfbdffbfffffff7ee5b6ffff6ffdfb4ff16fe7fed1af7fef5efd7
  | 3, 13 => 0xffdbff7bfffffed92ffdef5efd7ffd1fb6bfffff3ff46c92ffff6cffd1f921fd67f3ff44800490924ff01fb6bfffb63fc06c92fffe48
  | 3, 14 => 0x9225fffe929a424896db7a4a6009225fdb49002424895bfd00a0909225e79c821202489492512504892252494000003ffe7ffafffffe
  | 3, 15 => 0x9f67b49fb03816d8bffffa5ae93b62f26de06b80e4bfffffa4a7b792ff6db40006de4897fffb6f6d89225fffe929a424897fffa4a690
  | 4, 0 => 0xb22dfffe969e4b6ed7fffbef6f8dbb5fffebadae36ed7fffaca6b0dbb53cf638c8e36ed4925080020dbb5fffebadae27d9ffffecae95
  | 4, 1 => 0xb66f6ff547a75ed9bf9e771cdc7b66f249504241ed897ffff5eed0b625ffff96ba424997ffff4e7d49265ffff929e52c8b7fffb5e7d2
  | 4, 2 => 0xb66fffffd7bf5ed9bfffff5efd7b66fffff96be5ed9bfdf7f5efc7b66fb6dfd7bd1ed9bffef75cdd7b66ffdb5d5275ed9bfbff71edd7
  | 4, 3 => 0xf225fffedfdb634ad7fffb6f7f8d2b5fffe929ec34ad5b6d1251f8d225fffedbdb62d9bfffff7ffdfb66fffffd7bf5ed9bfffff5efd7
  | 4, 4 => 0xf6ffffffdfffffdbfffffe5afb7f6ff6db54d67ffcaf7fffb7f7faf2bdfffe969ecbcaf7fffb7f7faf2bd6ff44fc7ebcaf4925010122
  | 4, 5 => 0xdbf524952004936ed7ffffef7f8dbb5fffffbdfe36c97ffffef6d8db25ffffb29a43dbffffff7fffff6ffffffdfffffdbfdbfd53f9ff
  | 4, 6 => 0xff6fffffffff7ffdbffffedaf97dbf5fffffbdff36fd7ffffef7fcdbf5ffffb29ed36fd7ffffef7fcdbf5b6dffbddb36fd7f6d7e51fc
  | 4, 7 => 0xff25b6dffff923fc94925490800fbfdffffffdffbffffffffffffffffffffffffffffffff6d7f59ffffff249524249ffffffffffffff
  | 4, 8 => 0xffbdffffffffebfef6db7ffff6affbd6ff56fe7ebfdbffffffffdfff6fffffffff7ffdbedb7ffff4fff25fffffffb63fc97fffedae90
  | 4, 9 => 0xffff2cf52ce4fffffed27ed0f27ffff26df26bc9ffffdb6d4909b7ffff24956d65bffffc9254b192fffff249524249fffd7ffffffffc
  | 4, 10 => 0xffffe79de7379fffff9e7698da7ffffa69de7359ffffe9a7698d27ffffe595e5279ffffd9e559c9e7ffff3cf73cecfffffcf2d4f193f
  | 4, 11 => 0xffffeffdeff7fffffdbfd5bf9ffffff6ff526a6dffffc9b55bf96fffff26d526a49ffffdb6d5b59ffffff6db52426dffffc9255b596f
  | 4, 12 => 0xffffb6dffffdbffffedb7edaf27fffffff5ffe7fffffffef7fddfffffffdb5fd67fffffff6d6d09b7ffffb495fd65bffffed256d0927
  | 4, 13 => 0xfffffffff7bfdffffffffefbfbfffffffffb6bedffffffffffffffffffffffffffffffffdf7ffffefffffbefffffdfffffedb7ffff6f
  | 4, 14 => 0x3ffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 627 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 627 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 624 = true)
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
private theorem wjoin_576_627 : ∀ i, 576 ≤ i → i < 627 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_627 : ∀ i, 384 ≤ i → i < 627 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_627
private theorem wjoin_0_627 : ∀ i, 0 ≤ i → i < 627 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_627
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 627 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_627 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 627 then wireAt i else 0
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
private theorem z3_c0 : span (Z 3) 4 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 29 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := z4_b0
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
private theorem z5_c11 : span (Z 5) 14 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 366 → Z 5 i = true := span_ok z5_c11
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 366 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 366 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 366 → Z 5 i = true := range_split z5_m2_0 z5_m1_2
private theorem z5 : ∀ i, 0 ≤ i → i < 366 → Z 5 i = true := z5_m3_0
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
private theorem z6_c48 : span (Z 6) 30 1536 = true := by decide +kernel
private theorem z6_b48 : ∀ i, 1536 ≤ i → i < 1566 → Z 6 i = true := span_ok z6_c48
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1566 → Z 6 i = true := range_split z6_m3_2 z6_b48
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1566 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1566 → Z 6 i = true := z6_m5_0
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
private theorem z7_c29 : span (Z 7) 25 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 953 → Z 7 i = true := span_ok z7_c29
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 953 → Z 7 i = true := range_split z7_b28 z7_b29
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 953 → Z 7 i = true := range_split z7_m1_6 z7_m0_14
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 953 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 953 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 953 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 14 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446738485952954368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738485952954368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446738485952954368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113727__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113727__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446738485952954368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446738485952954368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113727__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113727__k11

theorem PEqualNP.Outside.V_meta_113727__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282263845022567847380772935788658688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113727__k11.Seven.upper, PEqualNP.Outside.V_meta_113727__k11.Seven.lower⟩
