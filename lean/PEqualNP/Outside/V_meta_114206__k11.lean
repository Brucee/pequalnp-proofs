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

namespace PEqualNP.Outside.V_meta_114206__k11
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
def goal_63 : Nat := 0xfffefc00f0000000fffefc00f0000000fffefc00f0000000fffefc00f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48]
def r2sG : List Nat := [42, 43, 28, 44, 29, 45, 30, 46, 31, 47, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 42, 44, 56, 43, 45, 57, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [16592116263964, 29863161113144, 25495380703284, 52953309325880, 43087802675508, 42945767152682, 29803233815090, 52892909973816, 25456524667953, 45286792376888, 16609329622044, 52944753404978, 43057501973036, 45196397064497, 29855126403114, 52876033013810, 45286792768049, 43087802677300, 25456928698673, 45256761485866, 25354000676892, 52841438387244, 16669224737834, 42946186981932, 42997306694698, 29803435142172, 45145209779244, 42997172149298, 43087566746164, 52875798649905, 45196749845548, 45248289452332, 42997608688178, 52953309391404, 42945767087148, 29786406922780, 29893227322420, 45196195404842, 29803469156636, 45286792246328, 25465315932204, 29786289485852, 25353883494940, 16669157235756, 25353882710300, 16669224282668, 16699523477810, 45196749839402, 16592267653404, 43057854296618, 16669576671530, 42997306891306, 29863162158129, 52875797213490, 29786406401052, 25405540282652, 25405540153372, 45179568142380, 43057856131370, 25465316842545, 42997306891308, 43087803460145]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 72
  | 5 => 825
  | 6 => 3119
  | 7 => 1273
  | 8 => 50
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde4d55d3abd2531e667f63a024c93715
  | 4, 0 => 0xd59bdb7dd463afead313a2b0d0a6173eca14b017c6b93670c2c1cb8ac1d72103bde4957eb6c7fc75b109f493a9372058a811c17ca42dbeb59dc201659990e4f698754b53942191ca931419609219177e90ff267d8e962f628b9da18d8b2079748b14191a8535ddfa7c240b3d7be3025476680c89691b157e660ef0205f607e185d417a725805087944717a8d43108dd9418f7b5c39f912cd363d2fdd35a8fdd4323e19162b0c46942357a742219ba6e32148b53d2133399d1c9aa01e1ac77c4d1a1d35691a0c118a191e085017d3d72216412675154c87941352874112ab4d3f0d67ebc70c8451bd0a4d8cd709e709b108a31c75051796ea04c81d3d01710c38
  | 4, 1 => 0xfffdfde0fd85bb7ff9073f76f861117ff00fc1f6e573883fe10e0ca4daf49990
  | 5, 0 => 0x12b12e651290c80712728c0711d88eef111598ea10f3fc271024f6df0fa089200f9ddb330f94f09c0f5d7f4e0e9a018f0e7033040e6354770e0a0d340e00de190d7994b90d786e810d55bf600d18fcef0d00cf020c8464d00c41bba00c3c73940bf6c5410bd2c00d0b38a1950b103a630aae905009c1d96309b67918097ee2d2096031fa08cbfff108ae1b67087ade9e08401f1207ecb56207bfb571074a5dc005fc4c9005b3ab81058532c205613f3d053d2c090524cb04051c7e70051b3b9a04f100b904b2f78004ab29a6040709860394f2be03008659028b3e760279d3400208b0e301e499aa01e1c87001a1f4ad00fa242900e4ab6100c84cf900062ca0
  | 5, 1 => 0x28f612b928ee7b1f2885c46c27d74021272facc22726855e271bee8126b8429426a674c62633a8f12619956425f3519924e9caca249fc65623e8bc792399901d22f86517226510382249b8ef22300c6521bcd8302197843121394d8b2137e34e2131c518210111c12079b38520659e8b1feecef81fe366c21fcacef91fc611111f44884e1f139f521ec14fbc1e7445c31da9239d1d9d52d31ce696471c7a88bb1c08678a1be6ae0b1bd94e001ac697e619b35f5b199fa446190dc03c18ffdec018e5a2e0187fa48817fb9c7517838c76170a0ac61594b19315605b0f155103bc153dc6ed14a2360b14115d5413e5f7731365a38d133dc5de12e99af012c7a715
  | 5, 2 => 0x3b61f98a3b0dd6cf3a4e56f63a2027e43a03495439bec35c399e08ee38b6735538b0b1f23812148f38112dff37be943e37bc8253371fb426370a04d036ea4bfb36c78377367e77bb36477bfd36266be535f28d7a356a6c8b355a192b3510362e34e88b9f33e0375533cf03513398e6dd330f32033233dcfb31fd5f3831d7d84f31a8401e31633d463090e46930893d74305fe34830403dac30380ba02f7414a32ef969f82ef8c5682ee0a88a2ecf63bc2ea7bbca2e66796f2e2c2d2f2e2185952d8daae52c4a96b32c1f189e2bf2e2f22bd4da7d2bc5c36d2b24bc362b0c46942a9c3a642a81371f2a487b222a31fc6c29ed774029d68fcd299ea47b292b8464
  | 5, 3 => 0x4e6bf8a04e6939164e586e1d4e1f5bf64e02ee864db949854d8fa97d4d8d39984d5f60bf4d433f184d355ac14d0db1244d08f6644cf743834ce1b44e4cb458034bf9d5084bae89bc4b3a25aa4a08f62f49c53f0449498d3a48ef562748ea7d8248b973d2487b7286485283d046c1f8bd4605b6ab45e8f54c4528c97c450f90164500298e44bc619b4494be4b446608a3440f988c43f98936437bbddc42fb2a18427d32fc418de9ad418d525941038e4440ce293e40a1cd49407a37fd40349954402825cb3fa0bea43f355b513ee73ade3ebfb3ec3e6dec593e400e993e047a223dc192583d7a3f0c3d6a6bde3d01f8523c753dcd3c1768da3b8d83ac3b8062a6
  | 5, 4 => 0x61ee1a1c61a6487f616c76ce6142b7a66114a09a610a388660f9659360f74dbc60c5fe905fd9e9c25fa724605f72cc6e5f5305875f32447a5f1c0a235f004ae75efbbd0c5e56b7345df5900d5dbc62575d73e8be5d59feab5bc5851a5b65b4a25b08cf2b5a9ae77c59f2b0ab59ed0d5f593d4fef583611bf580721cd57bccbeb5720ec7356b9d8165674fa39564e8453563c6562561eef82556250b7550433e454ad283953ef496953eda0a653bf852253b4286f53918e965301252e529b85a552948f7d52916eea528dc3d6525991385246449051cb3ed5515079bc50c09e044ffaa5d14fd929374f4650ee4f3dd50d4f3426e84f29cdb14ea6947b4e8b0870
  | 5, 5 => 0x71f8975971a3b81271505e7271473fc3711f735f7113d22470b1541c709e1e5c70944ed7703c6d3c6ffe47006f5365486eb65c456e413e606e2e71636e1ce8a16dcaa7f56d9ece5a6d96330a6d7e051d6d0704126cdb7b806ca8f4ea6c8076c76c4f99c96bc0d9026b90dca76b88765f6b3911dd6afc89946ad1bc256a8aa13a6a33295f69f4ffed69a305e5699db0656967a8676948228f6938480a6924fe89691c1fde68c4fe6068b1366b689f6b9267ab9d396759cc9a673abf3066a68d276693c7af65d6d85565be805664fa5b0864efdd2b64ce836264cdea6564b01975641af261634ce8bd634ce55b632e04bf631fc7ad62f7095b62531cc862148b6c
  | 5, 6 => 0x89a28584897a5fba8887fafe87f8907287b40b388771df2186bbf40086773dbc84a7c0ec8433e20683d90c0083ac1cfc83116341828aadaa8258c9e98148853381219f4680f3cf487ff1a2367fb8e6397fae0fa07f27a3ff7e69f25c7e0ad04d7de9109c7dde0ecd7d73d5f97ca017d97c0be5d07bba89477b63b36a7b1469487aed95b07ab2faf67a9b47ef7a7976237a6c78ce7a38f7547a30957679fc2d8b79851466792247a079018fa878ba1c0d7817950f77663c7276f7dc9176c936b97677a89c7659f05b7655963e763dce3375b7b0da75b57942759b69b87563a9aa7477ff1074748e8f742922e8740661d773421ce3732e648072ee3781720f3c24
  | 5, 7 => 0x9f3bae959f35874d9eba50649dbf90149d61bcf59cfd0beb9beedff59ba5fba59a41556198d540949830080b977b42cf9749b81f97187f0d96e51dea96628e7696428cf4963c1b0195cc75b9957715d09522a5899491b84093fb258a93ee813f93ed48359342618f93234ca192dad6f592a4fd33926e8126922099b191191e7c9116d83c90b81ec09027b53a8f7130598f4fbb098efaff9c8ebc0df18ea5b2728ea2524a8e68c7998e211d098db1588c8da7bc408d50f7368d278fcb8d1aa4e28c62fa368c5d79288c5ab7128c4b3e8e8c292ea28bdbbc518bc907fb8bc685098b9f027f8b9da18d8b6f9f568b4acd698ac582358a88da6589f85e3089dd356c
  | 5, 8 => 0xb2cc4cb8b1ee1a17b1db2da2b1b985c9b1b316dab126b247b0b68054b06c6923b02905adb014c7abafc8cc53af500badaf47845faf2d9232aec43fd4ae8ccbf3ae3a993dada67cd6ada63f4cad4dbcb2ac6e4249ac39adb3ab9f27d7ab732be0ab4452beaaff18c3aad3709daa8b3ab4aa50216baa282148aa01cf2ea9fc7b6da950119ba94bc335a92e2e09a905a175a8b4e8dba84ec9d6a84ab352a8181e94a786b207a6e34191a6c0aaada6346ba2a5fb8da1a5824b32a56e2a74a4920949a3e77c7aa3bdbd7ca3abb2cfa2ff006ca2ddebdaa2d8b814a2166d55a1ee0909a08fcb82a081e702a04ee86ca03ef7a4a016d5889fe266209fabde4e9f82ff0f
  | 5, 9 => 0xcb543784cb24d6decb14ac2ecb139bd1caa4edf7ca629aacca04b47cc914f99ac911fcc0c8842f0ac81a16b0c70a1da4c6f40e4ec6df7d7cc6b06b3dc69b54b9c67642f4c511d17fc50eb80fc4379ff6c426c75cc3814693c34ff552c3158424c2ccab34c2b4ead5c23a0370c230f8aac222749dc1f66f41c17f70fcc0e94c73c06ac664beed1e80be9aeb72be7a3714be4ba3d2bdf53876bda7ed90bcaaaa18bc7edb99bc5fef02bc506f0ebc4f8156bac3ddaeb9dafd35b98dc9abb94056acb91ce3c2b891f115b7980d46b74f7e6bb6bba3bbb5b62cdab53e2539b530e343b51db8cdb4daf91db491b55ab4228b56b3efc6e3b3a222c5b33e9c49b2e453d5
  | 5, 10 => 0xde0fb36eddbdf00ddd7cf6f2dd022f57dcdf3606dc37d507dc12d51cdbd61434dba31ef8dab9d744da96f27eda7d7d43da7963a6da4abf7cda1b718bd9e27d9fd9c91491d8df7234d7b6e361d769ce4bd75bc975d74422e5d71f5d30d6f7f741d6aead87d69e646ed689eafdd636ef3ad62cc4b1d53b8ca7d5295150d474616ad43a4b93d4362b4dd42239d5d3e12938d3597bb3d3246a6ad30a948bd2f2563fd2f01a65d2e70a3fd277eb41d26f1170d1f3d832d1608d6fd104fe28d0778746cfdc3966cfcaa0f8cfa812e9cf5c8faacf00c298ce92b2b7ce6eca84cdfde975cda09f43ccdea41fccd6a789cc9b4939cc7d35cecbc8e274cb6eb3fecb5e28e4
  | 5, 11 => 0xf23f14b1f0ca8ed4f0b3f430f090b822f0788a35eec5f9a1eeb32ad4ee3d849bee2d3de3ed99876eed707b55ed21eaf8ed0a3583ecaf5344ec73e1afec680462ebe79a4eebdc2862ebbbd72deba46b7ceb91cfd7eb8abd9deada51aaea41cf5bea091c98e974fbfce91531f6e8d5a3d8e7fa00c7e7e2eedbe7e0d7f5e7cc3933e7c0a798e727e803e6e99307e66e4a5fe62889d7e5f18e73e5eadad4e5e9e77ee5989a28e562733ee4b11821e4688272e44e68fae36d0c05e342cf07e3423af8e2fe87c1e2eb70bee2a1a978e28dca8be1cb2229e1b0140be1528627e136f020e1206d49e0d618e9e0bdeafcdf6ce084df6027b9dec9fa36dec94a38de871f75
  | 5, 12 => 0xffcf52b0ffcecc4affa2e015ff8d3644ff6e2c71ff29ee45ff04ddfefeb922d9fe36a4d3fdfea291fd9b3447fd2b1a8efcbe6121fcbe428afcabbe9ffc3ce9dafb8dfc69fb86fe45fafece87faf3f117faee8b84fadf5574fa2f5ab5fa1e4af8f9c3bbd1f9a592c1f99fe916f95efb65f8c019d4f84e56f1f7ca67bbf786d86cf77620def774aac7f74cd125f7138c4cf628e998f627c288f6264f23f61af79cf6070a90f5ca9389f5c1952df5bf96f5f5700248f49e3d2af46bb75af407a750f3e68579f3d8b4e3f336f254f331a59df2f2f485f2f2dc26f2e7a792f28d2ffcf24cc350
  | 6, 0 => 0x5a0c981058532c2058487900578b83004ffdd2b04d5ab2904c8704804b2f78004acf97404a2b7d3045f910d045dd3cc045a31c50431f85c0425e619041dc44c0407dda403f7a40b03e63308036685c00328857a031c72af0316e7ed0311ced8030a2a270300d05102d424a802cf3d8b02a19a7b0282d72b0276de4e02763e780270f0a70268e32c023a8346021bc785020c9175020885bc01ded85801d1a7a201cfc98501cb6eda01b052b5019954f701915bcb0171f7ca015e878b015474d600fa242900f588b400f0f7d200d2cec200cd251700bc27a900a0b0a5008c58570080785a006d9dd200668cc10066046f005fda4900454ffe00405c1f00094a57
  | 6, 1 => 0xaae90500aaa7d3a0a9ed4870a5bd7e10a450ed20a2712650a0fa16309f3b14209e90e4e09cd92da09b87a7709b4d99809643866096031fa0951204c094240a009371a260935e1c208e9114208e7082508df58de08da930f08cea77508cb3e0408b91fc508ad08fc088fc13e087600ac0854beec083138e1082e28310809d43707fb97b207e8fdfb07c4075807958bad076544d307441a2a073d06f2072c6d1f070a282406fc084b06fbdb8d06dcd7ee06d8340c06c73e9906c64c0806c3c1e406aa83e806aa428206a973f706a0f18c069cd6c30689f033068614a106823bcd067f16bf065d3d590631dff90618e711060dde4505f6320805d132ca05c572d8
  | 6, 2 => 0xf7157fb0f6bb7840f5d7f4e0f3882430f25242b0f1d4f220f0ea32e0eecf1720edf44480ebb29ca0eb48efd0e7aff9d0e7799c10e7613eb0e72c4850e62efad0e38b01a0e1623980dff27980dd920b80dceafd00dbe9d660dbc86a40d9470d50d92f77c0d8c2bd40d8afd610d8980780d7fe8c10d28bfdc0cfb57fe0ce0e7820ce094770ccfd1460cb592470cb26ec30c99dd980c94b58c0c8ad0540c80e6530c7471170c6a680a0c4274e00c36effe0be45d6c0be3ffc30be385490bcb394a0bc915af0bbfb28e0ba466aa0b9658c30b8e07950b845d9d0b61740f0b5d6d780b4418b50b41d7910b3e9b630b0df22c0af843b20ac28c8d0ab969410ab7ecaf
  | 6, 3 => 0x14800fa2147ca2171440bb0014390a691438b5ce1412610513ef796e13d56c2a13d3d5aa13adc2ab13a1254c13a0d2411388ab8e137b0452135ab4b51357029e135011bc133ebc011333d470132182851318f457130c0ab713093d981306b435130097a71300680312ba71a612ab092012a2e18d128cfb87128c7367128804cf128709ad125b452f125b39d1125720661252992812419605123d7664123aa32011f10a2211e323be11c8e3bc11bb5fe5119940c811912a05117c6c9f11647fb0115b6587113b5a98113b3a13112cf0ca1112772f10e4d0ef10c1541c10b4450410b0d6d4108d6dfb105be58b10583fa8102c0afa10283d0b0fbf0cae0f7c57bd
  | 6, 4 => 0x1a6b01df1a2642291a00182819ffae0b19dd435619db805519d30e4c1997327319801457195fc4ba195d11de195bbb35195ba19d1939724f190f85b21903006a18f7901a18dca3b618c5e19418ac0f7318a57000188fc63d180af29317febdff17dfbd5317ae2d6217a4fc3a17a28fcb177036be1766b2a617616bc01756038a17442904173cd59b173201d6172fbdb5172e3579172cb58917138a0116f2b71316dd984f16c22c9d16b599cd169a44a51696c490168abb4f16764e001642b0ca1602441e15ffde3c15ec7f3215e7266115c958d315ad42331574f57b155679d6153f610f15231f5a150fef9b14d9ca7014b67c2e149c53541492531c148964fb
  | 6, 5 => 0x1ffca32d1ff5872e1fea49071fe8adaf1fc37ff61face0891fa9db7a1f89f2331f87832b1f1208151ef4fbe41ee2fa5f1eb8c9421ea40c521e99e3811e94d6421e3fc1051e30b3241e19118e1ddd8be21dc1d8e61dbe9c651d9d3f6a1d9b67cf1d7f3d131d793c9f1d7528f31d7236241d6ac6a41d5eb4c31d5d0b811d5b138f1d5569e41d514bd91d3209da1d30ceaf1d2a2b4e1d28f5721d0570951d046a521cd4faed1cc7c1721cabdc391c6863f71c67ad571c6133741c2f2ca31c1389a81bf18f371b722db31b5cfaba1b58dff11b4e31bb1b4b35f61b26b1ec1b17d4d31afc76ca1ae79fb71ade1e521ac90d1a1ab036231aa6ae2c1a9021cf1a7543dd
  | 6, 6 => 0x25826ef325627910254a0c6d254a09ad250324b124f23b8224e79d8d24ca8ed424ac95762455efeb24031dce23fc915423efc80723971d062391042423844d182377e3f22375690e2367f2b123657fba234777452335a38b2332c8b523235b0323068a0122ff1e5d22ed074d22a98a4322a1a2a3229cf3d02253b8b0224712a0223c258a223bf1ef221dc49d220ed72c2209bb6722094a8b220256a921ecbeb221cd989a21a7a706219710852189302c218821f8217c9061215bed4a215217a72150b51521394d8b20f75b5a20f4f61620ee334f20cce04720b5102e209e212c2092e604209296132080b2b82079e931205f44ae202873352012dee1200ac889
  | 6, 7 => 0x2ac2e44e2ab420572aa7d91c2a81371f2a75b3bc2a6f37b72a5da1ce2a4af4762a25a1182a24ac592a2216da2a10d2a929e98c4a29b6c26d29b13d062986c81e29789fa1294ee5ba294708c52944d2ec293c18d0293ab39029392be42901c84528f4befc28f2acd728e6eb3828c9e6ca287ec9fd28752437286fd6452860e3f2282edca6282c4c2527bc7131279d17c2279cba0a278c8ba32771742227651b7527591c232748a4792741ae0e271c0af92710a2c327032040270041c426fe5a3b26d994be26d00eb326bd07f926b7adad26b4c9c926a25b94266c06c0265163c9264d853d262c23dc262ab560262903e825f3783c25cfdd7625a9f5f825939c47
  | 6, 8 => 0x30843acc3082e2d3306914e6305a5ddd3058c065301b9f58300c49f42fc59a5b2fbb95322f8549e32f7be6bf2f5d496e2f53ef9a2f3a0f482f3723002f177e112ec5bb312eb244ac2ea8b13b2e82d8542e81f2c72e63948d2e5ce8c32e492a822e1f77a52e1bcde82e15aeb62de2dd802dd3b0c72dd2c71e2db3d2c92daa50022da054c32d6cede02d4998e92d15b2c82d152e5e2d06d4eb2cd8b91f2cd4fb9f2cce854d2ccb393b2ca2a8022c6fcbe02c6383062c5a454d2c4ad57d2c49028d2c224c902c1706cb2c07d9562bdc6d1a2bce28e12ba593ef2b8e800e2b75363f2b720eeb2b6789152b1a8a432b0586a02b0443192affde8e2afed15f2afeb9f8
  | 6, 9 => 0x355a3f8f35561907354ed709353bf206351d1849350e620b350a92f034ecdbd434ce342b34b3e7ec349cce1f346b247434659ec23460a2d13459a9a434477e94344749bd343038db33c3db0a33bb875633a554dc339d1d0a33743428336f43a13360491b3350df703334e2be332e550833201ef33302167e32f5c88c32f27d4932c875f332931cd832905c9632889f603274c3ff32631be5323f48cf323545cd321213ce3211731231d106d031cb3db931c97665318bd5ab317fab9231783077316f0b9b315242993146f45731445117313fc2b431249821310fd6f0310e7a5a30fbee6230cbe07c30b7acfb30ad986530a9c140309c702a309be8d93098a7a1
  | 6, 10 => 0x3a69de393a3ec4f93a3e870d3a36f7703a317ef33a0d2d5f39f7657e39efcfc439ee10d439d94ba639d5d0ac39c3d61839b2701b399f79f53983696c39761b0f39506fb638ca476838b5821738b0b1f238a73e9e388b2fbb3882791f387ed2f3381cc452381b167138178753380134f0379a7ffa3784bb973763829b3750150f37355ab437334e0e372ec033372947ae3700066336f346ac36ed345c36ea4bfb36d030ee36ba5fa236b918a336b3d5e136a75b37369cb653369a03a83697cfcc368fd9eb3687f2d8367ff6ad3649c6393635d497363250b4363015513626a5f9360cbe4335bdf35535bd609135adb6fc35a90238358715d03575707e35702e74
  | 6, 11 => 0x3f6dc2573f6d5bb43f4d2ac13f2cff073f1598ec3ecf576d3eb96c723ea899d23e65f05e3e652c663e5889e93e56970f3e4a32683e3740d13e34a48a3e3495853e2da6843e19c86e3e1787fc3daeb6053d9d43143d712e043d6a6bde3d5e68a43d5525143d4d81703d45870e3d1347d43d0964093d03a79b3d0139a53cf2d1dd3ce827fd3ce7afbc3ce31c9c3cd498913ca6a8643ca52f1e3c9b23ae3c998df33c88317d3c87552c3c81d5f63c765bdc3c4d96c33c4bc4c33c370faf3c35f8723c26dcbf3c075b133c02974f3bc31e663b9222443b7827413b6006593b53c7a33b22284e3b1828e53ae911df3ad63a713ad5297c3acd9a9a3aa243643a8e6cb1
  | 6, 12 => 0x44d3bb3144d1da6344bc1bd744b490f244b1259d44a77b0d44a5e0ed44a1bba44492024544809a33447fdc7344704972446f20c744536b174452def5444ca6ac4419554743f18ef843d99d0543d7c9c943ce69ec43bb798643a44fc64398e7904397fdec43861a9e4381c45f435bf6eb42e0304d42d9a89642d9345042cb120c42c0ba9a42b5e2d442266d55422531a04215fb90420f55f04209a8fe41d0b38c41a1460f419aab8e4195fe3641676f02415e26f64152d3a1411f391140fa61ed40e4399240dc38dd40d68f3240bcd0e140bc2a0240af2504407b7be840313f6d40061a4f3ff1b3ea3fc95b313fbde8583fa6ae2d3f8917d63f84fd0d3f79ded0
  | 6, 13 => 0x4a5bf5944a4957e74a423f4b4a2df0884a1d127b4a1021ad4a08eec849aa6efd4990c31e490a157348fa5ec348f4880a48dc2ce348c1a7a948bff60548aa915d48a89de648a25ae84893251e4866a60f484a1fff4827a5e44825f4c748092e6f47fb653f47faf9c947f4547f47d517cd47d3f31247abf32c476781d1475281cd4737352d4736f6234732a8f04730cd2d4705726646f4629b46edc15146e95f6c46d93eaa46d0a41746c276fb46ade5e546a71765469a77254684d0d5466e751a46687ce346680f0b466710ac4661748a4633b86d46301548462eaf254618114d45ecefed45d1d18145c0774645aafb88454225cc45306892452dd6fb45097642
  | 6, 14 => 0x4ef65b8d4ed554144e99cc414e9551954e93893b4e8103dc4e6a95af4e6253334e51bb324e376b654e24dc4f4def34be4de972574dd467a74dd43a164dcc8d254dbec2084daffe394da585d64d9404604d6835ec4d5425494d4ed8184d4e38404d2a04e34d20dc184d0522bd4ce105324cd5c9f14ccff76b4cc978274cbbd8de4c90df3d4c73d2254c5b9c684c55b9164c41a5474c29d75c4c1ffceb4c18075c4c011aee4be88e4d4bd88e9d4bd252364bc1fa4c4bb48a4d4b89474d4b86fea84b6f44bd4b6c7b0d4b61e6314b43fc064b3cfb964b367c5a4b35336e4b31b3d74b213aa84b1234654b0e66dc4affe19c4ae52d904aba525d4aadded44a5c6c2d
  | 6, 15 => 0x54469905542fa9575415a57f53ef551e53dd3fc553d9e84553c5a94f53c4437a53b4286f53b3228f538b609b5346aa80530a89f452f41fe152e5fe1d52d83cd952aeeac652a7fbef529fba64529f7bf55295d8ff5290449e5247eb045246e07f524235765229070d52112e425205b3f851fdb54b51fc5f2e51d9883e51c8501851b63498518c98525166948f51585e4451554ac751042cd050ef708950cf3ef750c3a06450b7110a50ae1bbf50a658f45096d8165076c93b5055be17505096e1502fe964501ff7e950163172501455e64fde317c4fa8ae874fa863c04f8a5b4b4f75011f4f6cd6a04f4337e44f2ad7144f2193664f05ade74efc39e04efb02ca
  | 6, 16 => 0x592e03445918e547590cf89558df139658ddcaff58c3bd3f5890fe335888a78f587dceb9587a953e586058f4583ed111583611bf57fc83d057d2d91757c55f415799dad357981f0957936a2d578abe42577fa7ce577cfc8c575865e75741b54c5722f9d85709be0056d28a0656cf1f1956b8adc256a15ecf56934c7f567fb81b5672e7af5667706d566162e9563d902e561c13c3560edccf55fa041655dec67755d8b48355d3cf2355d024dc55b4877655a79284557ba261556ff688554adbb15545d1d3553db374550abdec54dbb4e454d9b58154d6aa0e54d5521f54d31b0054ba759954b5fefb54aa3e2f5485cacc546fa0ed5463d1d9544b0b975448f617
  | 6, 17 => 0x5f2bd2ae5f23304a5f17fec25eca6a855ec9a9675eaeb2225ea0632f5e4e28745e492b205e1ea9b05df0df425de3bd895dc0b3195da282505d82a6ba5d73e8be5d6be4985d69a1635d5062b35d19db805d17aff05c923a985c8091a95c712aef5c6f92b05c6c3a955c52ff2c5c22b63d5c087e485be575da5be437305ba1659f5b8cab0a5b69ef135b4466685b419de15b2f8bbf5b2aafd55b1c856a5b04dd045af58b015af182335aef6b4d5abdb0d15a9fccc95a82c9205a746bfa5a73293c5a67f1405a5c69185a4a35135a3b32325a3ab9d05a38db5f5a2630c35a0242a659eca27259d5a08d59c835d1599f16e6598353bf597fed6659667bf95956c09e
  | 6, 18 => 0x64ec3b3a64d3f8ef64cf1649649a9597648dba39645d5c89645c31c964506ced644cb14364466479643bdc2a642fc3ac642c7e8c6403955063ea524263e127f563d9222c63cc1f806371a4396354f8426343286f633f0da6630ff41c630b7bff62fb132762d7517862d04245627534ba626a2d946269df1161dad3216191bb0f615ffae861481bb0614757af613bd13b61313ef8612fbfda61104d2d60e511ce60e2802c60d64a6260cede4560ccd6ee609703086058e4fa604a91e8602810976023d333601c48fc5ff654bb5ff46bb55ff120485ff1100a5fc9a70c5fb64aa45fb4ab965f98a71c5f935c4e5f8acd8e5f7c0a1b5f634dc05f4730dd5f32447a
  | 6, 19 => 0x6a5b304c6a4084ac6a399a7e6a2f0b336a221fa46a1aa1af69c853e6699eb8cf6981d8ec697a9e47696691be695fe4d269441dab693655e06934e27b69126860690ea3406903275168f336c768df16fb68d926e168d60ea468d3848068b085336899b2cf68719e196867f9236858d30f684a3f196846f5ca6814ae6b6814245668134ca46806c50167fde0c967bd829367ade17b67ab9d3967ab0e37679aee0e6796aba967257514671e27a7671a0cde66d0fe6c6659dae1664c1a9c6632b3ca662d86e86628f90d65e3d11a65c3b99765acf12965ab14d8659bc3546581a1616564cbee6560cf94655b56a86552e9ed654896c8652973c36518378f65116b22
  | 6, 20 => 0x6f0680f26efdca066ed333a06ec1a6df6eb65c456eb14b5a6eab58dc6ea7c7856ea524106e890a176e77ce5f6e75901b6e67fb316e6652de6e52949d6e3f9ba66e3bd3816e2099916e0726606dfd1edc6dede8cc6de9794b6de88ffb6ddd8f946ddd1ae26dc4ff846db550806db1567c6d2c67c36d1f1ce36d047c6a6cff0e086cd24f296cccf6586ccbf1b16cb426196cb350c06cae7c6e6c9a44756c9066906c138ede6c08eb346bdd55766b7f1e9c6b748c796b6be00d6b5cea496b564fc86b50fa1b6b4548f06b3c3e996b324e146b0ef0bb6b00f3086af046ca6aed17256ae2d1656ab92c606aa59c146a937e0a6a7a24be6a7784b66a77798b6a60d449
  | 6, 21 => 0x741e15ac740dc19e740a4e987404e46b73cd49ee73ae345873a11e3b7381cffb737d9e1e736e90817362fa8573524ab17329890e731c708e730b809972e4e7ad72e0884272dd5fa272d3e47e72b5b26072a458907284512b726fd7fa724e599e723eafe8722b2f18722597be7206a3bd71eaf3d271df85a371df159671d2e08071c4d2a971bb60ef71b01bae71819a92715b5fcd7157192270daecb170d54a9770caec6670a9c79f70a9658b7094e46870778bd670622a807050b220704b95256ff6330b6fde726c6fd5d1d16fbb97076faa3e596fa29ee66f9c06236f8047b06f8014116f7596346f7019226f4b82346f3d2f656f3925df6f222de16f182111
  | 6, 22 => 0x788e6d497875334a786edb9a78634ea7785bace4785b5d4c78592634784bbf617839d79f7829771a7819f55a7810c3237801950377e3398a77c9e2ae77c33c6177b9e19577b77db777a4ca37779aad7a776f804177663c7277313de87730f7cf771adf5077062fd076ed538b76e3448f76d552d276bfe6e5767f7a3976603bd67651b4b7764dc43d763d4b5e76301014760d33a87601fb9d75f2bfc275f1962675ebc90875e465cf75e3984675db4fb375becae675b1bfe57599d1ce759500ab758349f8757b05b3756cde63755bad64754016d975105a4374fd45bd74da179a74cc0a5b74c1102474b5ebe9748adc93747d759a74650d0a745158a17449d604
  | 6, 23 => 0x7df672ba7df2ebf87de9109c7de4a6ad7ddbc63f7dd29fff7dd0ce477d924e3a7d36d36a7d24f7ed7d0648477ca017d97c90bf477c8c76107c882c217c8092017c6ec5527c696c817c52b4d77c4849077beb928d7bccf8cc7b77141a7b679f847b4643357b4252257b370d257b299c897b12a20e7b10ef017aeebcf87ad66d417ace48c97a9705977a8400097a7ef0867a58f1187a3af9eb7a33a75f7a3223ef7a2ddffc7a1b73827a16977a79fd4a7279f7a0c779f27d9f79dcfad579d6689179cbbf4879baccb2797bc0af79715e36793c78257929938d792247a07920f92c79134aa07911b70378ef740f78eaae9c78c8c11178c23ed978a802487893c61a
  | 6, 24 => 0x83c2ec5183bd106a83b2c971839bcb6a836be24d83441bde833fd516833ea17783260511831ffd5a82e5648582c5118f82b5cbb582b13dda82832492826c12a68256b78f823ef06481f8d22381f7e2f181e036f781cdeb3081bb17368199b4cf818f83b58181a8c281796f1f813554648115ff0681029ce380fd598680dfe25880d625bd80a75fa4809ff516809fa5f5808bda1d8088678d8082700e804f83a1804b21bb803226f5802683fb7ffb1e057ff578267fb8e6397fb6138e7fb52d017faddf877f960c2f7f700da97f4ff6f17f38eaf07f3382b97f25be987f0241d77ef3c5187ed7a67c7e5c28fa7e4c1a387e40aaec7e3eb2f97e20f2177e1ecdbb
  | 6, 25 => 0x88657b89884b63138847cad288176d228809bff88808ea238804cf5a87dc393387d5f9cb87cc16fc87bb583487a21571878bda8b878245b78768b2ca87609559875f9e6c875f26c0875c9fc48718ab3586f4177c86ee53f286707ac78654e000864c5936863c4b9386397f63861b1834860c53f085ff8aa385f65a0885e4d3c685d23bc385c92b7c85c8eb1285b2a79685add12885a6dfa285972e5d8594e3ba8587a68e857c14ea855bc94d85266f5f8521f79c85164c9d84f91ec584ecab5284eb2ff984d4a58184bd39b484bd147584b6e1fc84b0e52884a4658f849ec1c9846abfbb84632c0e845e68fa8459391a8441b93e8431aa0583cd53da83c7ae40
  | 6, 26 => 0x8e24b6c48df89ed98de242328dd4abe98dd2bd148db529bc8db44ceb8d9c7ce88d827fa68d5331338d50bbf48d1d29358d17ddb38d15e5488ce7b9ed8cae379e8c85ebdc8c6e553a8c66b7398c60d3658c5ab7128c522fb68c22ca0a8c02e8408bf436388bf26c5a8be4bf308bce3e3c8bcb64678bc685098bbae0788b99b7e38b8e37e08b8670258b7d14a98b67f2148b4211188b0d9f6e8af03ffe8ae92c2b8acaaaa68ab85e608a897b4b8a71e7b58a480fa58a3e9f428a21185c89f5494289e6e95f89ddf94389dbd34189bee33989b7e9ab89b3d91889867d52896fe2f2896e2d32895a93f6892531f68921a23c88a54dd58884cad28872819588659a43
  | 6, 27 => 0x93a3241d93957d8f938889679387f31393566aa39347f3dc932fb4ad932a29bb930eec5892fd625092f8097f92f1fa1a92e3794a92c07c289279eafa926bdd1392509aa3924d9c75923b4d439206d98e9205d12a9205c94991e3f23191c60d9291c45f66919d30bc9193c3f3916aa19a9156398191544f28912be68e90ea187990df4fc790d264a190cabdac90abe62b90a79bbb90858279908033569075958f90539ba6904594939032fec59008da148fd048e28fb0175f8f67d0958f42f14c8f3df72d8f16fae28f124cd18f0b83e88ee7e1588ee7445a8ebfe1518ea7fd8e8e966e4e8e92e91f8e8b1bd58e57bab28e57380e8e4514178e35e5068e34f62e
  | 6, 28 => 0x98636bbf98594b84985169d598465a7d982b096e981a7fb19801f1b297fde86c97f85e2297eb23e597c45f3197aaa961979dde0e979933ce9796d86c9771d4e397707cc7975b2ed49758a7fa972b49bc9728d2d09716d45f970ee745970528f396a3b84f967d50c8967ac26c966acd0496615042965ead5e962ced2c961a90139606f86f9601fc7395fd810195f5585f95f2c4f695e8083995c4bcf295bfa05095a0ae659569885d95687061955d7b6d95367d1f9533171e952d84f8951c0ae79517053294e8850394c3dfb4949861fc9468609a94649efa945f04c8945ed8439455d8aa944c28d99432c4619429f4429426f27a93ee813f93e3dbb193ba6888
  | 6, 29 => 0x9e1259eb9df50a849dd25b2f9dc769e79dc023059daacdbc9d9930f19d6fc8f59d5987ce9d21a3719d098c519ce920829cd814c89cd7c86e9cad37d39ca69ca49c8f88b89c79a0d59c64f7779c4fe18a9c3e1d799c3a17bc9c334bb19bfdc6b89bf4a0bd9b9f5e699b8b010e9b8074129b718e509b5d5b049b5960639b3834b99b362e0c9b2987979b25ef859b1754209ac7bd519aafbc649aa936e49aa516239a9f74039a9475c89a7eb7879a79e1599a6f9d909a6137be9a5088a29a3e401a9a2f9ade9a2c86ee9a17e6249a17d27b99f75bf799f6e96299de00ca99b5081e9970388c996f2f4d993d5a91992b6b7b98f70a1f98cd275a98c2252c98a28ae5
  | 6, 30 => 0xa2959dd3a29498bda2878fd2a2875fbea2822732a25fbebfa25f8e54a258083ca237b7a3a210f606a20f3a61a20c5853a207fd50a2035ab6a1d009bca1c2be33a19e916aa137312ea1326563a122c067a1222738a10df591a109bfc6a107b81fa0fc95f1a0e6adc7a0d051c2a0c89a53a0c1d40aa07ed1f3a074ef02a05598a7a04686a9a03b1e73a00bcc689fff19ac9ffcced99fc4c4d59fa71d8b9fa1757f9f90bdbe9f8abb5c9f7bdf799f6cb7db9f5d440c9f5933989f4c8d889f28829d9f1ada149f1280a39f01764a9ee36dd59ee135369eccec0a9ec735319ebd627b9eb5cfe19eaceaa39e7a808a9e687bc49e57928f9e45bb0e9e21f99c9e169d24
  | 6, 31 => 0xa7b44508a7af5e17a7876473a76714d6a76625afa74832bda7402b2ea72b1c00a727e641a720c412a71550b8a6fe2c77a6d91a4fa6d8fdfaa6d4cbb2a6cf7934a6c6e40fa6a02efaa691ab5ca68fadf3a688a08aa6800c0ea67151a7a6672ce3a640d54ca6402e78a636f103a6326328a60e9a5ba5f45598a5eb7ddea5e78c65a5e73452a5e0f3d7a5ad76c3a5894032a5860be7a57cf24da55c5408a55a74b0a54cc840a52d92a2a4f5a555a4a491ffa4647e00a45b54b6a42185e1a41f11b2a4105ff6a405b46ea3a02f6ca38ae8eea35f9fd5a356deb1a3501cc8a34e9104a2f7c798a2f469a9a2ee30dca2ddebdaa2d337a6a2c534e3a2b8adaca2ade55a
  | 6, 32 => 0xad84b975ad7dd02fad6b137ead6a7af4ad5e3b4dad0a27c7ad0896e6acf202e9acdd2ed6accb79afacb904a5ac9ed1a0ac9c265eac905595ac8d206eac80b5c9ac7324b9ac532d11ac4a9aa3ac385c2cac2c922eac11f89babe6bf91abdafa57aba04590ab78ae7eab6263abab3a9b2aab326613ab22ff09ab0ef50faaf4a897aaf3f215aad92bafaad124e6aacf6b57aac188f8aabbbd70aa838ed9aa80c620aa5aa56eaa189828aa0c4fd3aa0b27dba9f8df53a9f65c2ca9f38682a9f059eba9d900c1a9c5e82fa9b0d389a959c7dea93f0c6fa927c778a8dcee9ba8b72938a8aa8a6da8a31ceaa868ac83a83fa4ada83e2e3ba83a0b21a811c9dea80bf0bc
  | 6, 33 => 0xb3057632b2f9fbd7b2e55436b2de02cab2d771ebb2c9f5a5b2bf1c7bb2ac420db2a22fb2b2727b01b24e74b2b2107fccb1e87fb1b1ce4744b1acf4cfb197cf92b193d19cb19242abb18b9d34b17d5d6cb11cdeb2b0fc481bb0d45681b0b208f8b0afbbb6b09e4e83b09444ecb08cf081b088d264b0819fafb075012cb04949e8b043c4f8b04049f7b03a8612b02db3c8b02599dbb01037e0b0101bebb008043bb0079166aff03073afe7dc87afdeaf70afcf1e47afbdf924afafc143af93cdaeaf5121a9af455a95af35fc04af2b97fcaf0635f6aecef14daebf4213ae71654cae5f5ab6ae57bd81ae4efe48ae1a46bfae1a0d34adeb0055add15b64ada1eb12
  | 6, 34 => 0xb9829e9cb9740067b96ed931b945e240b9457f69b90bc7f7b90ac49ab8dffdc6b8ad7f39b8749894b8509e1fb8391510b82bf855b81345dbb7efeb6fb7e9bb8ab7daa464b7cc6bbeb7bdb280b7a7018eb7a351a3b7761322b755253db750a1ebb74203acb709cdf7b6f90bc9b6efaea4b6d8cd6fb6d1d354b6d032a5b68a4ec4b65ace33b65a9a98b645556bb611a2a5b6043ba0b5ed0261b5b62cdab5a724e5b58fea87b58bc654b587f407b565177fb55163dcb5379186b510f3bdb5058be7b4fdb552b4de47eeb4d57476b4d3b8d7b4a9ac4fb47a33c7b444cce0b41f1d39b3ffa52cb3f2af44b3f01ba0b3dcbc96b3c594f3b3487eb5b32c20e1b329d16c
  | 6, 35 => 0xbebd1dabbe934fb4be521a44be4b7f02be43ef97be33f1f2be251f1ebe0a1de6bdffdcd5bdfb05edbdf53876bde7287ebde5c492bdd1f6bdbdb26f93bd9f050dbd94fb5cbd522f4bbd50df20bd336f56bd1e8435bcbad3a3bcb6816ebcb08486bca2df68bc8a20e5bc73d320bc582092bc51f8d3bc4af4cebc42098bbc3cdc1ebc254964bc20f088bc03baedbbbfd4c5bb9df1ffbb8a05debb82ed3dbb77577ebb678bc3bb5cf69abb343a5ebb1e73e5bb1d02e4bb0ab1c1bae9c2f0bacdffdbbab9bbc6ba9a9eb8ba847292ba76dc02ba670e71ba539e2fba43d7baba3e557cba24dd9db9f80dc2b9e99bd0b9e573e4b9d08c15b9cd3d68b9cb3344b9ae9075
  | 6, 36 => 0xc4f8b4ddc4ec75fcc4cc410ec4c7e97ac4bce472c48f42f4c4573584c444b9b7c438e28cc3ff6c19c3f44961c3eeda54c3d86648c3d6bdf5c3b16ac4c386462ec34afc7cc33d36f0c2f26ad5c2d4eaadc2bacc38c26fd132c2442120c242ba40c23c1fbfc20ef12ac2018629c1e9a112c1d53774c1c1360bc1a31eeac198cef4c1775144c155cd02c14dc08dc10baab8c108c83ec0fb0f87c0f4655ac0d93b04c0ca83e9c0c5b077c09bccf0c08895f2c06c5395c059da27c058edbcc0375004c013db1cc003e921c0036fafbffce274bfe29452bfcef5f8bfb1209cbfafc3edbf818b26bf3f03b7bf2582a5bf17dff2bf176e63bf176b9dbefa3302bebda37e
  | 6, 37 => 0xc92249cbc9189a62c8fd91fbc8f9af64c8f46d55c8e55ee7c8db2667c8d6c0e0c8c77534c8c0480dc8aaa2a0c8a45dbbc87833c0c8717483c861adecc8533540c85313d9c83b68bac83637e1c815de7cc813e1c4c800e6b7c7f3b449c7ea240ec7c2dff7c7af3e81c7a76919c78f3582c72f3afdc71c2625c719b06ec7130ef6c70a1da4c6feb5c6c6fddcc1c6e5a80bc6c34accc6c0ce4ac6bd50f6c6afe9e5c6936ca8c69134bfc6812420c67642f4c6669a1ec65e4a1bc63b577dc61cadcac607881ac60715a0c606effbc5f2776ac5eb77fec5e399fdc5de68a4c5cdcdd5c5a0bc33c59ec6ddc59c8622c58c0bb3c5769d1cc54edd83c51fb6b8c50c485d
  | 6, 38 => 0xcec98ebaceb416f0ceace33cce9bae59ce97dc3dce88e505ce5ac5afce496112ce0cb97dce05a239cdfd96b0cdddafbecdc5c0efcd7c4423cd391f2ccd19dcd5ccde465accd6a789ccc8eefcccc7afb3cc9b7c2ecc6a3d80cc5fb16fcc5a1f5acc390ac5cbf93cb1cbd0e412cbcd9f62cbc3ee2bcba52834cb7eb6f0cb7e139acb739444cb70d4e9cb6d6a53cb5c7530cb57fdbbcb54035dcb44a517cb357b69cb222afccaf4afa6caeed997cac03323caaf2155caae8294caa25201ca8ab1a8ca7fc677ca4e11cdca48095dca3d6618ca317b3bca2f7fcbca1b31f4ca0f04f8c9c153c6c9a144ebc99d5891c98809a0c9723bc0c94b17e5c94af8bac929786a
  | 6, 39 => 0xd46c1991d4686ee3d447011ad405557fd3e1cea3d3dd6a0ad3ca4879d3bb1c89d3a45890d3988779d3915d2ed38e3526d38df0dcd38a77c7d35fd4bed3218eabd312589bd3011eefd2e31300d2ce36d3d2a19f05d29fcfb9d275472ed25e850cd24421bfd2422f7ad20ede3fd20a5064d2098f46d1f6bef8d1d895e8d1d2ec3dd1a510eed1a500b4d19883dbd18fd6add18e0e53d17dc8abd17d91c3d1678902d15bca1bd131f07dd123383dd0f253e2d0e0f8b2d0aba9e6d0747275d069b8bfd0659a4cd058de99d01d21abd00ca78ecffa1ddccfd61482cf8a0909cf7e45bacf79dc92cf56a7e6cf503e2ecf468f73cf3efdf5cf3c2a5fcef4e31acedefd6a
  | 6, 40 => 0xd8d3c869d8d3399bd8c566e0d8b54c6dd8af0c8ed8997d34d88dc970d884ce16d86eafc5d854fe22d84fc498d84718c9d8220052d801cf71d7efd9ecd7ecf578d7e3297dd7beaccdd7b0afd5d7a547b1d7a4c347d7884408d778a424d7766248d775e161d75cce08d737eff4d72bda60d70c055fd70a1fe6d6f7dcf9d6e9da36d6e4235ad6ce6e7cd6c76f17d6aead87d6ae20bad69ec2abd68d4994d6871de9d65b7c15d63f1363d62dfe99d6169237d606eb1cd604e0bdd5ce376ed5c17eb9d5bfeeb8d5becfc7d59a6537d581b7a4d5801026d57fa780d5620d4dd5218509d51ab10bd4fd6b31d4ef34d5d4d3708ad4b4dbd7d497989bd48eede0d47b0a26
  | 6, 41 => 0xde7da463de711e67de4f2529de4c9931de2b63b7de279771de1bc406de15b8ecde0dba0fddf8d860ddb835e9ddb1643cdd7c1569dd793310dd780f48dd702f30dd5061ecdd2e1100dcec86b1dce4b188dce21ef4dce13289dcde9eaedcd025a5dcca7067dcc343c3dcac43bddc8c2deedc763bbfdc68c8a8dc4da938dc37d507dc331ca6dc078996dbd0fff0dbbfc9c3db8b834bdb7d5d7adb7cbf07db70220adb6c606cdb4f75d6db395629db23dd61db038538da86b7b4da85435ada7cb18ada7b5f73da6b1fe8da5e0d86da59f2bdda537008da499a3bda495288da45ffc3da35f109d9fc28ebd9c9a431d9b42b69d99b76ead960ce75d8da3da0d8d94f43
  | 6, 42 => 0xe33301d0e32e73f5e314ed81e3120e08e2f9b3a6e2ddd790e2a1a978e297b871e28233c5e27abc37e2732dc8e24d63abe21c3aa4e1fe0030e1cb2229e1c8b963e1c4ef9de1c42e7fe1bf96cce1a7fb85e1a55fc4e1933521e1913963e150b729e14a12a0e148ad8ce13d04bbe131b75ce11ef245e1091038e0fbb3c9e0d9bbdde0c609b9e0c0f6e3e0b4b003e0ad61b2e07e4a0ce05f02c2e0580566e04e7595e02db637e02d6a14e017178ce00a5c20dff76d0edff2b898dfef3839dfd113afdfb2d70adfaf0a59df869c66df7d60e7df65826edf63f66cdf580298df5374bddf332520df1d9ec4df0a453fdeea9f51dec2fc49de9709b7de91d331de83eaa5
  | 6, 43 => 0xe74fbb2ce745f29ae73ffacae731a210e731505ce71ebad3e6e4db97e6d7d177e6c6a498e6bd83fde6b9c008e68f825fe6742d63e66051dee65ca490e65b3ebbe62889d7e5fccad9e5f18e73e5f0f680e5e9e77ee5d8ff68e5d10f49e5c42ea4e5c296c6e5bf5f27e59f57d4e59f2db7e598f35be564be65e55cd9d3e55a14ece546899ce537a59ae5268ffae5233537e5212c0be5208276e51dcf7ce50bb6ebe50916fee507d126e4f43310e4d0671ae4bf5b63e488b07ee486fa67e47e39c5e46836a8e45f1a38e4568aa1e44ecd9ae44d6562e4273571e3dd2d51e3cd2715e3c75c06e3966cdae3922b46e3918820e3489015e3451700e3433d8ae33fb3c4
  | 6, 44 => 0xec7d7d2aec604ec8ec30daf8ec2b8227ec084871ec050bdeebf9f27aebedbbdfebe02e10ebdf7222ebc46f2cebb7a311eb735b7feb70c905eb6d7619eb60b92eeb49ab8eeaf95b5deaeca289eac8092dea94fe4aea87845bea74cc9cea58f01aea38f2e1ea18acbfea1491f6ea04092de9ffccc4e9f56816e9f4eed3e9eff5dce9e5e0c2e9d7ca11e9cf6fdfe9bf6018e9b237b0e99f107be986245fe982bcb2e958e648e957ad7ee93c3286e908ee1ce8fea440e8f85e2ae8ee5800e8e2d05ee85435f9e83f6d4fe83d2b9ce83b3bdfe833c792e81480a0e80f1eebe8067cc0e7f5d1c8e7cce9e4e7c7faafe7aa6fc9e79f1c2ee79aac61e77744a5e7519cd8
  | 6, 45 => 0xf13ae97bf1385405f1365899f118a607f11285def10f06fef0f7a3f4f0f24b23f0cc9062f0c3dec8f0bf849cf090b822f07cd72df0788a35f054d6b3f04cd8f9f026f925f019a1fbf002dfd9efeea7d8efe82c47efd04255efbb2d48efaeab31efa7f523ef9cf205ef990b2bef924ed6ef727ca4ef4ec4b0ef493bb6ef370ff6ef324156ef219f26ef102f1cef102adcef0e13f6eed42203eec1b166ee862914ee7f03c5ee67069fee65d977ee181b7aee086729edf6860bede5f620edd0674eedc88810edc18e4eedba354aedb37799ed9a5f50ed8f42c9ed7b0c26ed6d0efeed50203eed4fa638ed23bbe1ed1ce0b4ed074383ecf0a546ece3ed54ec993de7
  | 6, 46 => 0xf5d055faf5bdb49af5994102f566c459f55a79e4f5514b91f53c6b27f5120726f50dd10ff50128d5f500f331f4bea045f496cb4af4919c33f48d1ed8f486daccf481aff4f46bb75af4429f86f43b6ab1f42d0814f4289207f427506cf4170662f3fab505f3eaeba1f3e1d4aaf3c398d9f3bde4bff3b62625f3a17601f39aeafff382c502f37558aff3721f03f365d986f3521ca4f2ef1263f2ecd598f2e9132ef2e76ce5f2e0340cf2d60a2cf2bf0bd8f296c63cf28f741ef26d34e9f266f3d5f261284cf251f23cf2363757f219efbff20eb813f1d2a76df1d18543f1bc8af1f1ba14d8f19d3bb7f19d343af18fefa8f186c787f17885b4f16f0b5cf148371c
  | 6, 47 => 0xfc606629fc5b533efc545ee9fc332792fc1d72a4fc194883fc0b271dfbee2455fba6d4d6fb80e65efb6b10b0fb696c14fb6660b5fb57f77cfb57f2b4fb3d5542fb2b683efb266cfffb2394a8fac4307ffac1ce00fab7042cfa407ab6fa11661ef9ecece6f9c84bc8f9c3bbd1f9ba6bfdf979ff51f931db45f90cc2cef8ce71c0f8c33da4f88d4e8ff88a61d5f8422abcf821d21ff81669e9f813c818f7f7cad5f7de6ad3f7b07101f7a7a401f7936c79f786d86cf786a4aaf74b6dc7f720ee6af6cbef38f6b0f587f69be126f6846db8f6782336f66d5357f66ad2a2f664384ef66404b3f641f30df639a125f630161df628e998f61ff699f61a9dc8f60e5294
  | 6, 48 => 0xffe9b701ffe1985effdffc54ffcd5bcdff7b92f2ff694a6aff63f199ff62afe9ff549f7cff4d0ddbff446b4cff37c1faff36cfa0ff325239fee8feb7fed977edfed5638cfebcfa88fe9f2fb7fe94fe9dfe4d346afe4c734cfe40c84dfe3b6960fe2cbfc3fe1b79eefe0fd99afe08e54afdff2131fdd0f259fd706ae7fd581bfdfd54fe89fd538b24fd49d960fd37faa6fd2b1a8efd2716bcfd1cb711fd09dd3bfcf7cf8afcd77fedfcafc8d1fc9d3e49fc88f312fc7ca44efc6678f7
  | 7, 0 => 0xdf434990d8bff020cfc97570cb26ec30cb0c0710c6db15d0c6a680a0c5108db0c1f0e000bbdcae60b8506bb0b399cc60b2913090b1211600ab417a50a8102840a4423ee0a376628092efea2090f95ba08a9cc26089f33cb0889bb03086460ee07fa652907ca88f7073a15cb072cc772071954df06fc084b06edc883068b8800065f23a305fd5b980580a2f705146482050d062a04d5ab2904c8704804b5c5ac04971f27048961b6041f65f1040f9ee5032f5274030a85b50298d1d7027df79d024753ff0232bda8021bc785020c917501f2afb10143c5010142391700fce9f100f0f7d200d2cec200cd251700bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x1abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac251a03040f19ffae0b19a03eb419421b8b18fbccf418723762182129ae17b3255717a1d4e017035d2d16be2ba416a993be16a2991316997c461660a9ab162b89361606daaf15ec7f32157dfcbb151aebab14ba5037148099ea14791392145efc6a145da40e13d3d5aa13d2224a13b45aae139547c4137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111bc967a1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220efed3900eecf1720ee46b7e0edf44480ec8db060eaedc2b0e7799c10e6bec110e239eb2
  | 7, 2 => 0x255e3d8d2527789824fc49b024de895924ca8ed424b442f72484a3232458c7552452cdc424342e362427675d241d4e53241544ca240359d323c76841236ae55923625cbf233e2fb22335a38b23068a012286e1542284770822641004224712a02208833d21e1a5bf21bdd8fa21bd913e21929846216351582151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f2268931e99e3811e3fc1051e3e72911e30b3241e268b4a1dcb9ee81dc4750a1dc3efb01d96888e1d793c9f1cbeb3591ca116c71c4d369a1bf18f371babc2941b75ba961b27ec1c1afc76ca
  | 7, 3 => 0x31b123d5317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342e5ce8c32e33539c2dfc90ef2df856482dd3b0c72da2f9af2d15b2c82cec9af42c90bb082c7a8afd2c224c902be3a8ff2b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829c0cf4729a703d029999734299687c8294f236a293ab390293923462901c84528f9ea3a28e527a528d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a867271c0af92710a2c326e9630d26e78aef26c4925a269d98d6265444e0265163c925f1c52f25d677f725c8794d
  | 7, 4 => 0x3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53b2f7a493b2b78583ad5297c3aca590b3ab4eac63aa8c51f3a90ed8d3a8189a339e381c639084ce83907abd038f8099238ed936338a530ae3882791f3800e7bd37f376e33747a33c3741a9933728610b3726a6e336e93c0f3635668a3626a5f935ee7aef35a0434c35847f2a3542839335092c4e3499b06f33efb1fa33cfe40333c0338b33ab47e9337bd49d332af0ac33201ef3331203073302167e32fa1c9832dbd39832b9f64d328c7aad3237c454323545cd323001793222731331fb38f831c97665
  | 7, 5 => 0x4a1f669f4a13515249f6935349f314bd49d7509b49c20b6449aa6efd49a63be6499bdcec4964c3174926913c490ff18948f3301948a89de648a8625348509f2348476cbe47fb653f47cd49bb47b89e9c479702754769b0084729d1b847262b3a470a126f46e95f6c46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed04509764244a77b0d443626984421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e422a5d574203767241f7bc0441d1bbf641b38e9741a8a422416bc30e4131bcee40fa61ed40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43ef8d7bc
  | 7, 6 => 0x56e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d8554226c254ebfe0954d9b58154d31b0054ba75995474257c53d9c15753c9293d53a382e3532813f15283cb5c5208bc6f51faf40951f3fa1b51a0668951940cc751554ac75153fc53513ad29951362ac950ce331750c8629350b4682e509dca565096d816507949fc5076c93b506dc042505828d05040efe9500fc61b5004196a4fed32064f161cee4ea184244e2b8c134e0334ef4e0075444def34be4dbd02604cf333df4ce293504cd677234cbbd8de4c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4baf24c14b238a544b0e66dc4a5318cb4a3abaf4
  | 7, 7 => 0x62c48a1a62bc7e7262a9da60626c9aee6222d9da61e3275261ae9954619e91a5613ba461613b70c66104fc9760f571d260cdd88f608d6d446059882c6058469f603a407f600317915fa7d13f5f8f9c1d5f7664e15f634dc05ee98ae25ecc520e5ea5d7675e6e6bde5e4e28745e0f9ee25e099f4d5e07eeb55df407db5d1606c25cf912485c9d32895c74a7ca5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bf09d825bde174d5bb4500b5b419de15b1c856a5ad64fea5acdc93c5ac0007d5a9fccc95a2630c359fe078c59faba2859f055ac59cc82f1598009fc591f854a58f343c758c48c98587a953e5868a844584e7c465800af9357eef7d65795b1c4
  | 7, 8 => 0x71b8f59371819a92717442d67147ddb070caec667094e468709395f4704d82d870300dc970008ce66fde726c6f5bd5f76f2c12466f222de16f1dcb1d6efccbdb6e67fb316e1475e36dba8b396d508f746d2c97716d15c5bb6cd24f296c8f8fb06c83f5186c1b06786bdd55766bd916aa6b528ff76b51130e6b39c3ea6a7a24be6a154a566a108697698ccbd569312ed56903545568d3848068bfd6486899b2cf685cfb2868085fc3673363ea672bcafc6680b25b6645b3a5662d86e86628f90d65fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea6520e914651431fe6503916164de2bae648dba396424cfef6403955063e804d862ec02f9
  | 7, 9 => 0x7d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c6ec5527c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157baac2f97ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b92217925775678ed8fab78e5caf77893c61a7826769477c869c377bc7acf77a4d5ec7778a69a77663c727733446677255e1c77161f99769f30807634d98b762b060776257b457608388a75e3984675cfafc575a50a60758f9198755bad64753e177d751d4ba074cc0a5b74bf20bf74808b2273c9d6b47333f1ae732067517306f3a572b5b26072b011097220167d720dae277202970771dc8eb771c04099
  | 7, 10 => 0x8b5ee6068b5e8acf8af4ea418ad89c058a778e518a3e9f4289b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b871cce6686e89b8e86dc1fab868fea9e865812738654e00086304c04860c53f085a4aeb3856bdd2585678de285644ca08533794e851cbea085164c9d850f19b084b43a9184a986b683cd53da83b8e43983b40fc983af4c9683843cdf82af3023828aeb1582859975823ef06481e036f781c9af7b81a360e58199b4cf8191497781752d29812502fb8115ff0680a0c4e6804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567ec4ae837e6f39f97e584d187e26d7447e20f2177df672ba7dcd5ae6
  | 7, 11 => 0x98c33da398c0fff498995e8e988f986898758bd39847b04f983672d69796d86c978f8c23977fb57d9716e5d69711b12696dc2e2596d76d9f96d169f596a2744c961f70ec960124e295fd810195a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e99497c384945f04c893dd017f93d864889387f31393566aa39306df01926bdd139239bfcd922d4f2d9224dfdb9186531290ec1f3a90d6153c904ea41b901a8c909016d4c2900c538b8fb0175f8f8d1c798f68ffbf8ee8e5178e2d73338de180848dc45a808d69d10f8d5e72bd8d13ca228ca5c5cb8ca504ad8c60d3658c5ab7128c2ce74c8c2983ba8c283f288c1022408c0f4c408b953987
  | 7, 12 => 0xa49b422ba45ad57fa33b3f73a309b862a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e21acea1e0e7dda19e916aa1781f09a1537116a13c7f5ea138e8c2a137a000a0fedbeda08bd44aa05598a7a0479a879fb13b5a9fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e70e56c9e45bb0e9e1259eb9e0905099e0448249dcdfd5f9dcdace59dc9e95c9d6fc8f59d60278a9d5987ce9d3c54cf9cd7c86e9cd679fa9cc9eb919cb62c479ca69ca49c467e799c296cd39c172ec79bd87a229b13b0519afd85b69acb4d9c9ac7edde9ab8b7ce9a8677eb9a5088a29a2c86ee99eeea2499a208f7997ef51b9949cbf9993ea81599330d2b98eb3ddb
  | 7, 13 => 0xb43a8cbdb4368c92b41f1d39b3f83c3eb3df80e7b32ec8b4b2c3e744b20d9da0b1ce9eb1b193d19cb1928328b17d5d6cb1679528b151fdb6b13c39dcb0e3d783b0d55eebb01eb719b01037e0afa94676af969bdaaf5c2a1baf455a95af2e2725aed4c7cdaed44ea8aec04cbbae9f33ceae7dab5fae54938badbee75dad78ba00ad4d1a65acfc9db3acfa5fb3abd1ce00abadfb45ab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa0b27dba9f8df53a98c50e3a9578f43a9399454a9219e7ba8e724bba835d4b7a7e72ad3a77d2f0ea727e641a6efb4ada6e9585ba6abb062a68f712fa66b02e7a5e78c65a5bbe715a547fd17a52eefeda4ce7f55
  | 7, 14 => 0xc200fca8c1a31eeac18aba8dc1792907c167c752c13b59b7c11f18b5c0cd5560c0913df2c09048bdc0804dacc05c9a54c058edbcc0579f48c021465fc0162ac8c003e921bfbcc91cbf8b44f0beb4abd8be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bca33401bc4af4cebc434c84bc39383cbc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba26f742b9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8a9277db7f033fdb7d43899b7760c77b74b3e38b74203acb6c4d658b665dce9b65ace33b65a9a98b6245d62b5eea7e8b5ed0261b5caf07ab5ae747bb5183c56b511a1d5b499d122
  | 7, 15 => 0xce1679b9ce0cb97dcdffe65ccdf37e53cde7602fcdac5e9dcd974070cd10d5feccd6c929cc35c40ccba5222acb685021cb54035dcb44a517cb222afccb157577cafe545ccafd6bbdcaf3b50fcaeed997caae8294ca821623ca472c2aca3c7572ca317b3bca063748c927175ac9209733c9202378c880bef6c87e89e0c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6a6a991c6936ca8c60e06e4c5dfd410c5c1d921c5906acac5622e4dc55711b9c54ce7a6c54bd80dc5475b0fc53ce369c51fb6b8c51cb283c4cc410ec4421c25c40e18f6c3f5a761c3d6bdf5c3c4d2fec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1
  | 7, 16 => 0xdbacb6aadbab524fdb8b834bdb4f75d6db44c7a0db399693db395629dafbf2fedab80af6da86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d3399bd8d24cefd8b486f5d8af0c8ed7a4c347d74d68bcd70322bed6e9da36d6abde67d62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4c31f21d4a036c4d4823c91d3c8b82fd3915d2ed37a265ed3460116d29d4c98d295d5b1d2869fc0d1fce127d1f6bef8d1f178f1d1c02167d18fd6add14559c6d131f07dd0bfbff8d08c09adcffc5625cfcea77fcfab6502cf48df1fcf3c2a5fcf14380ccee2f620cec24d60ce5e7691
  | 7, 17 => 0xe8b9b88ae8937318e766eb92e71c54f6e6c6a498e6a496e0e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e5bd871fe5a9966ae4d2a62de4bbaa12e4716d0fe3b8f07de3b4f0e8e36a6108e34b1fe9e3451700e344a98ee334c597e30e0f1fe27d7739e26bf825e1c4ef9de1c42e7fe1933521e18661b7e16b1028e16a1d4de15485dbe148ad8ce1470e65e1077c27e0cf511de0655558e0301383df5c0072df5125cddf033558deee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd293507dd161bfbdcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbfc72ea
  | 7, 18 => 0xf4662174f43dba5df3880f14f365d986f2efe03bf2e9132ef2dc3b6df2bffb5af2bf0bd8f2b3260af2aa8548f26366b0f24db3b8f226975ef2184e9af1cbaba3f1ca359af1365899f101ad9ef0f7a3f4f0e60ae7f0cdc61bf050fcfcf019a1fbf002dfd9efee9e34efea776eefaeab31efa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedc85178edb739eced80b709ed750da2ed66da21ec993de7ec8750edec30daf8ec2f8c84ec2db48eebfb57f7ebedbbdfebdb381beb80e818eafad8feeae4bbcbeaddbe6feac18f0aea4becf7ea3a2400ea18acbfea1491f6e9e711a8e97bcb6ae942fe6fe909a3aee8f85e2ae8e3d4aa
  | 7, 19 => 0xffc22430ffbd0a64ff9b4bc7ff7b92f2ff694a6aff63f199fee5af36feae405dfea9ff6bfe40c84dfd980ea3fd54fe89fd53b015fd2be6b5fcf7cf8afce52379fcd77fedfc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa8d6fedfa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f874f9abf85def00f7f7cad5f7d55f41f7b07101f78bea83f76d0a1af7403d5df6fa4ecdf6d64198f6a2d07af6782336f672b767f62e76c6f5ef3d0af566c459f54dc236f50128d5f4b826c9f48b452b
  | 8, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffff000000000000ff00ff00
  | 0, 2 => 0xffff0000f0f00000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555555555550000555500005555
  | 0, 3 => 0xa000a000a000a00050005000500050000ffffffffffff0000ffffffff00000000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff00
  | 0, 4 => 0x55005500000000005500000055000000333333003333330033003300330033002200220022002200113333001133330011001100110011000f000f000f000f
  | 0, 5 => 0x55ffff0055ffff0055555500555555005500ff00ff00ff005500ff005500ff00550055ffffffff00550055555555550055005500ff00ff0055005500550055
  | 0, 6 => 0xee00ee00ee00ee00cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa0000000000aa000000aa0000
  | 0, 7 => 0xff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff0000000000ff000000ff000000fa00fa00fa00fa00f000f000f000f0
  | 0, 8 => 0x1010303010103030101010105050505010101010101010100ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff0fff0fff
  | 0, 9 => 0x303030333333333030303030f0f0f0f03030303030303030303030300000000020202020a0a0a0a02020202020202020101333301013333010103030f0f0f0f
  | 0, 10 => 0x505050555555555050505050f0f0f0f0505050505050505050505050000000005050000050500000333033303330333030333330303333303030303ffffffff
  | 0, 11 => 0xa0a00000a0a00000555055505550555050f050f050f050f0505ffff0505ffff050555550505555505050f0f0f0f0f0f05050f0f05050f0f05050505ffffffff
  | 0, 12 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c000000000aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a00000000
  | 0, 13 => 0xf0f00000f0f00000f0a0f0a0f0a0f0a0f050f050f050f050f000f000f000f000e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc
  | 0, 14 => 0xf0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f00
  | 0, 15 => 0x111100001111000011001100110011000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff
  | 1, 0 => 0x11113333111133331111333300000000111113131111131311111111ffffffff1111111155555555111111113333333311111111111111111111111100000000
  | 1, 1 => 0x1313131313131313115511551155115511331133113311331111ffff1111ffff111155551111555511113333ffffffff111133335555ffff1111333333333333
  | 1, 2 => 0x2222aaaa2222aaaa22222222aaaaaaaa2222222222222222222222220000000022220000222200001f1f3f3f1f1f3f3f1f1f1f1f1f1f1f1f1515151515151515
  | 1, 3 => 0x330033003300330032323232323232323232323230303030323230303232303030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa
  | 1, 4 => 0x33333300333333003333303033333030333300003333000033323332333233323330333033303330332233223322332233220000332200003311331133113311
  | 1, 5 => 0x3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300333333333030303033333333222222223333333300000000
  | 1, 6 => 0x3333cccc3333cccc333377773333777733333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f
  | 1, 7 => 0x3c3c3c3c3c3c3c3c3a3a3a3a3a3a3a3a373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff
  | 1, 8 => 0x5454545454545454545454545050505050505050505050504c4c4c4c4c4c4c4c4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3f3f00003f3f0000
  | 1, 9 => 0x555544445555444455550000ffff0000555500005555000055550000000000005550555055505550554455445544554455005500550055005500550000000000
  | 1, 10 => 0x55555555555555555555555555550000555555555500550055555555505050505555555544444444555555550000000055555500555555005555505055555050
  | 1, 11 => 0x55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff
  | 1, 12 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffffffffffff5555ffff5555ffff5555ffff000000005555aaaa5555aaaa5555777755557777
  | 1, 13 => 0x66666666666666665f5f5f5f5f5f5f5f5f5f00005f5f00005c5c5c5c5c5c5c5c5a5a5a5a5a5a5a5a575757575f5f5f5f575757575757575755ff55ff55ff55ff
  | 1, 14 => 0x88888888000000008888000088880000880088008800880080808080808080807f7f7f7f7f7f7f7f777777777777777777770000777700007272727272727272
  | 1, 15 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88aa88aa88aa88aa8888888888888888
  | 2, 0 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0
  | 2, 1 => 0xaaaa000088880000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00
  | 2, 2 => 0xaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000ffffffffaaaa0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa0000a0a00000
  | 2, 3 => 0xaaaa8888aaaa8888aaaa8888aaaa0000aaaa888888888888aaaa888800000000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222
  | 2, 4 => 0xaaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa000aaaaa000
  | 2, 5 => 0xaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00
  | 2, 6 => 0xaaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0a
  | 2, 7 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000
  | 2, 8 => 0xaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 2, 9 => 0xaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeee
  | 2, 10 => 0xaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffffaaaaffff00000000aaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeee
  | 2, 11 => 0xb3b3b3b3b3b3b3b3afafafafafafafafafaaafaaafaaafaaaeaeaeaeaeaeaeaeaeae0c0caeae0c0caaffaaffaaffaaffaafaaafaaafaaafaaaeeaaeeaaeeaaee
  | 2, 12 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbb3333bbbb3333bbaabbaabbaabbaababababababababa
  | 2, 13 => 0xcc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3
  | 2, 14 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 15 => 0xcccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00cccccc0000000000
  | 3, 0 => 0xcccccccc88888888cccccccc88880000cccccccc88008800cccccccc80808080cccccccc44444444cccccccc33333333cccccccc0c0c0c0ccccccccc00cc00cc
  | 3, 1 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000
  | 3, 2 => 0xcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000
  | 3, 3 => 0xccccfcfcccccfcfcccccccffccccccffccccccccffffffffccccccccffffccccccccccccffccffccccccccccfcfcfcfccccccccceeeeeeeeccccccccdddddddd
  | 3, 4 => 0xcceecceecceecceecceecceecccccccccceeccee00aa00aacceeccee00000000cceecccccceeccccccddccddccddccddccceccceccceccceccccffffccccffff
  | 3, 5 => 0xcfcfcfcf0f0f0f0fcececececececececececccccececccccdcdcdcdcdcdcdcdccffccffccffccffccfeccfeccfeccfeccfcccfcccfcccfccceecceeeeeeeeee
  | 3, 6 => 0xdddddddd00000000ddddccccddddccccdddd5555dddd5555dddd0000dddd0000dd55dd55dd55dd55dcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcf
  | 3, 7 => 0xe0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0ddddffffddddffffddddddddffffffffddddddddddddddddddddddddccccccccdddddddd55555555dddddddd11111111
  | 3, 8 => 0xeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaa
  | 3, 9 => 0xee00cc00ee00cc00eceeeceeeceeeceeececececececececececececccccccccececececa0a0a0a0ecececec00000000ececccccececcccceccceccceccceccc
  | 3, 10 => 0xeeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00
  | 3, 11 => 0xeeeeaaaa00000000eeee0000eeee0000eeee0000cccc0000eeee0000aaaa0000eeee000000000000eeeaeeeaeeeaeeeaeecceecceecceecceecccccceecccccc
  | 3, 12 => 0xeeeecccccccccccceeeeccccaaaa8888eeeeccccaaaa0000eeeecccc00000000eeeecc00eeeecc00eeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaa
  | 3, 13 => 0xeeeecccceeeecccceeeecccceeee0000eeeecccceecccccceeeecccceeaacc00eeeeccccee00cc00eeeeccccececcccceeeecccceaeac0c0eeeecccce0e0c0c0
  | 3, 14 => 0xeeeeecec00000000eeeeeccceeeeeccceeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeecceeeeeecceeeeeeccccffffffffeeeeccccffffcccceeeecccceeeeeeee
  | 3, 15 => 0xeeeeeecceeeeeecceeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeececeeeeececeeeeececeeeecccceeeeececececececeeeeececcccccccceeeeececaaaaa0a0
  | 4, 0 => 0xeeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 4, 1 => 0xf0000000f0000000eeeeffffeeeeffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecc
  | 4, 2 => 0xf0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f00ff00ff00ff00ff000f000f000f000f000f00000000000
  | 4, 3 => 0xf0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f03030f0f03030f0f00f0ff0f00f0ff0f00000f0f00000
  | 4, 4 => 0xf0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0
  | 4, 5 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0
  | 4, 6 => 0xf0faf0f0f0faf0f0f0f5f0f5f0f5f0f5f0f2f0f2f0f2f0f2f0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0fff0ff
  | 4, 7 => 0xf1f1f3f3f1f1f3f3f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fef0fef0fef0fef0fcfcfcf0fcfcfcf0fcf0fcf0fcf0fcf0faf0faf0faf0faf0faf0faf0f0f0f0
  | 4, 8 => 0xf3f3f3f3fffffffff3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f333333333f3f3f3f300000000f3f33333f3f33333f333f333f333f333f2f2f2f2f2f2f2f2
  | 4, 9 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f5f500000000f5f5f0f0f5f5f0f0f5f55555f5f55555f5f50000f5f50000f555f555f555f555
  | 4, 10 => 0xfaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5fffff5f5fffff5f5f5f5ffffffff
  | 4, 11 => 0xfafa0000aaaa0000fafa000000000000faf0faf0faf0faf0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000
  | 4, 12 => 0xfafaeaeafafaeaeafafac8c8fafac8c8fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000fafa0000f0f00000
  | 4, 13 => 0xfafafaaafafafaaafafafa00fafafa00fafaf8f8fafaf8f8fafaf8f8f0f0f0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaf0f000000000
  | 4, 14 => 0xfafafafafa00fa00fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0
  | 4, 15 => 0xfafafffffafafffffafafafafffffffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaa
  | 5, 0 => 0xfcecfcecfcecfcecfcccfcccfcccfcccfcccfcccf000f000fcccfcccccccccccfcccfccc00000000fcccccccfcccccccfc00fc00fc00fc00fc00fc00f000f000
  | 5, 1 => 0xfcfcccccfcfcccccfcfcccccf0f00000fcfcccccccccccccfcfccccc00000000fcfc0000fcfc0000fcfc0000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 5, 2 => 0xfcfcfcf0f0f0f0f0fcfcfcccfcfcfcccfcfcfcccf0f0f000fcfcfc00fcfcfc00fcfcfc00f0f0f000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcecec
  | 5, 3 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f00000fcfcfcfcf000f000fcfcfcfcececececfcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcfcf0fcfcfcf0
  | 5, 4 => 0xfcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcfcf0fcf0fcfcfcfcfcccfcccfcfcfcfcfc00fc00fcfcfcfcf8f8f8f8fcfcfcfcf0fcf0fcfcfcfcfcf0f0fcfc
  | 5, 5 => 0xfdfdfdfdfdfdfdfdfdfdfdfdf5f5f5f5fcfefcfefcfefcfefcfefcfef0faf0fafcfefcfef0f0f0f0fcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0
  | 5, 6 => 0xfefe0000fefe0000fefe0000fafa0000fefafefafefafefafeeefeeefeeefeeefeeefcccfeeefcccfeeeccccfeeeccccfeaafeaafeaafeaafeaafeaafaaafaaa
  | 5, 7 => 0xfefeccccfefeccccfefeccccfcfcccccfefeccccfafa0000fefecccceeeeccccfefeccccccccccccfefecccc00000000fefeaaaafefeaaaafefeaaaafafaaaaa
  | 5, 8 => 0xfefefcfceeeeccccfefefcfcccccccccfefefcfcaaaa0000fefefcfc00000000fefefafafefefafafefef0f0fefef0f0fefef0f0f0f0f0f0fefeeeeefefeeeee
  | 5, 9 => 0xfefefefeeeeeeeeefefefefeccccccccfefefefeaaaaaaaafefefefe00000000fefefcfcfefefcfcfefefcfcfcfcfcfcfefefcfcfafaf0f0fefefcfcf0f0f0f0
  | 5, 10 => 0xff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefefafafafafefefefef0f0f0f0
  | 5, 11 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fc00ff00f000ff00f000ff00f000ff00cc00ff00cc00
  | 5, 12 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000
  | 5, 13 => 0xff05ff05ff05ff05ff02ff02ff0aff0aff02ff02ff02ff02ff00ffffff00ffffff00ff00ffffffffff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00
  | 5, 14 => 0xff33ff3333333333ff333333ff333333ff330000ff330000ff22ff22ff22ff22ff11ff11ff11ff11ff0fff0fff0fff0fff0aff0aff0aff0aff0aff00ff0aff00
  | 5, 15 => 0xff55ff55ff55ff55ff55ff55ff00ff00ff55ff5555555555ff55ff5500000000ff55ff00ff55ff00ff555555ff555555ff550000ff550000ff33ff33ff33ff33
  | 6, 0 => 0xffaa0000ffaa0000ffaa0000ff000000ffaa0000aaaa0000ffaa000000000000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ffffff55ffffff55ff55ffffffff
  | 6, 1 => 0xffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000
  | 6, 2 => 0xffaaffaa00000000ffaaffa0ffaaffa0ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00ff000000ffaaff00aaaa0000ffaaff0000000000
  | 6, 3 => 0xffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaa
  | 6, 4 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffffffaaffffffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000
  | 6, 5 => 0xffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffccccccffccccccffccccccff000000ffccccccccccccccffcccccc00000000ffcccc00ff000000
  | 6, 6 => 0xffeeaaaaffeeaaaaffee0000ffee0000ffeaffeaffeaffeaffddffddffddffddffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 6, 7 => 0xffeefcecffeefcecffeeeeeeffeeeeeeffeeccccffeeccccffeeccccffccccccffeeccccffaa0000ffeecccceeeeccccffeeccccccccccccffeecccc00000000
  | 6, 8 => 0xffeeffeeeeeeeeeeffeeffeeccccccccffeeffeeaaaaaaaaffeeffee00000000ffeeffccffeeffccffeeffaaffeeffaaffeeff00ffeeff00ffeeff00ff00ff00
  | 6, 9 => 0xfff0f0f0ff000000fff0f0f0f0f0f0f0fff00000fff00000fff00000ff000000ffeeffeeffeeffeeffeeffeeffccffccffeeffeeffaaffaaffeeffeeff00ff00
  | 6, 10 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0f0f0fff0f0f0
  | 6, 11 => 0xfffafafafffafafafffafafaff000000fffaf0f0fffaf0f0fffaf0f0f0f0f0f0fffaaaaafffaaaaafffa0000fffa0000fffa0000ff000000fff5fff5fff5fff5
  | 6, 12 => 0xfffafffaaaaaaaaafffafffa00000000fffafff0fffafff0fffaffaafffaffaafffaffaaf0f00000fffaff00fffaff00fffaff00ff00ff00fffaff00fafa0000
  | 6, 13 => 0xfffcfcfcf0f0f0f0fffcccccfffcccccfffafffafffafffafffafffafff0fff0fffafffaffaaffaafffafffaff00ff00fffafffafafafafafffafffaf0f0f0f0
  | 6, 14 => 0xfffeccccfffeccccfffe0000fffe0000fffe0000fffa0000fffcfffcfffcfffcfffcfffcfff0fff0fffcfffcff00ff00fffcfcfcfffcfcfcfffcfcfcff000000
  | 6, 15 => 0xffff00000000ffffffff000000000000fffefffefffefffefffefffefffafffafffefffe00000000fffefcfcfffefcfcfffefcfcf0f0f0f0fffefcfc00000000
  | 7, 0 => 0xffff0000f0000000ffff0000cccc0000ffff0000cc000000ffff0000aaaa0000ffff0000aa000000ffff000055550000ffff000033330000ffff00000f0f0000
  | 7, 1 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000
  | 7, 2 => 0xffff555500000000ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffffffff0000ffff0f0fffff0000ffff00ff
  | 7, 3 => 0xffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555
  | 7, 4 => 0xffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffcc00cc00cc00ffffcc0000000000ffffc0c0ffffc0c0ffffaaaaffffaaaa
  | 7, 5 => 0xfffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000fffff00000000000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000
  | 7, 6 => 0xffffff0000000000fffffcfcfffffcfcfffffcfcfffff0f0fffffcfc00000000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0
  | 7, 7 => 0xffffffcc00000000ffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00fff0ff00ffffff00ff00ff00ffffff00f0f0f000
  | 7, 8 => 0xffffffff00ff00ffffffffff0000ffffffffffff000000ffffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0fffffff000000000ffffffccffffffcc
  | 7, 9 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 7, 10 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeeeccccffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 7, 11 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 7, 12 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe3ee1b10fc4dd6803e22e8b10f8fdee803
  | 4, 0, 0 => 0x3c4dd6e8a7d000e2edca7d43400388ba2d3a65000e22e8a667d4003b7ca22e50d000f1388ba2ca400388ba2ccaa5000f138fbba9f400388ba2994b5000e1edcaa54340038fde2e88b9000f138fb86cb4003c4e3ec80f9000e2edc8b9ef4003c4ba2c8065000dfae0aa5434
  | 4, 0, 1 => 0x38fb86994e5000eded5a7d4340037eba29e50d000eded58b9ef400388ba299831000e3f68ba29940037eb929f50d000dfae48b9e74003b7b569750d000e22e8a65434003c4e3ee8121000f678fba2c440037eb922e7bd000f138fab03e400388c8ee8a65000f138faac3e4
  | 4, 0, 2 => 0x388ba299449000e22e8b369940038fdeee8a7d000f1388ba2cb4003c4e3eee139000e1ee8a65434003c4e3ee8b21000e3ee1b32a94003c4e3f7ca01000e3ee1a652d4003b4ba28a50d000e3ee8b200b40038fc6ee8a65000edf068b9944003c4dda818b9000e3f66ba29f4
  | 4, 0, 3 => 0x388ba29935d000dfae49a9944003b7cae2e50d000f12dbade2e400388ba299441000dfb128b994400388ba143141000ed2e8ade2e4e3f7eba2cca7d400f138fc4e9f40038fdee818b93c4b56b7a062e500388a65430f9000f138fba2ac4003c4e3ee8aad000e22e1a65434
  | 4, 0, 4 => 0x3c4e3f79ba13c4dfb07ba29f50038bc422e651000ba29950c1b4dfb07ba2998b9400e22e8a65394f138fba2c835d400e2edc8b9ed4
  | 5, 0, 0 => 0x3c4ba22e79c195f137ec1ee88b9946003b7e3ee88b9ef50037eba2a68b94350038bb722e6512d5003c4e3ee8650eb5003c4e3ee8a7ddc5003c4e3ee8b2c7450038fb762e651435003c4e3f6fba1435003c4ea6e88b88c5003c4ee7078b9945f138fba261845946f137eba261845946f137eba2d58b9e76003c4e3ee8a55435
  | 5, 0, 1 => 0x3c4e3e9f50c3e5003c4e3e2e79c3e5003c4e3ee0aa5435f138fdfae8aa66a6003c4e93328b9435f138fba22e805b96003c4e3ee8a7e025003c4e3effba29f5f138fba2b7845946003c4e3ee8a7de05003c4ba29f50c195003e1dfae89a9945003c4e3ee8a7e6b5003c4e3ee8651035003c4e3ee89b1945e3f7eba2ccaa62e6
  | 5, 0, 2 => 0xf138fb56d3a062e6003c4e3ee8a1a755003c4e3f7aba22e5003c4ba1ef1d0195003c4e3f3dba0745f137ecf707ba22e6f138fdc2e88b9436003c4e3ee8b42a950037eb822e651435f13b7e3ee88b9ef6e3ee89c62e650d26003c4e3ee8a7d1f5003c4e3ee850c4e5003b7b562e650d75003c4e3ee88e4ad5f138fba299a01436
  | 5, 0, 3 => 0x3c4e3ee821c745003c4e3ee88b8475f137ec1ae88b9946003c4e3f39ba22e5003c4e3ee8afe115003c4e3def1d03e5003c4e3ee8ada9f5003d8dfae8aa5435f138fba22e50cbf6003c4e3ee8b429f5003c4e3ee8b469f5003c4e3ee88b9e950037eb922e50cad5e3f7ec8ee8a662e6003c4e3ee1aa60c50038bb727d8b9945
  | 5, 0, 4 => 0x3c4e3f23a7d085f138fba29f50ccd6003c4e3ee88fe2e5edf88ba22e65143600387b722e651435003c4e3ee88b8865f138fba22e6509d6003d3e3ee88b9e45003c4e3ee8aa46e5003bdc1ee88b9945003c4e3ee8ab62e5f13a9ba22e778ad6f138fc4e2e650d760038fba29f5300b5003c4e3f408b99450038bc8edc8b9945
  | 5, 0, 5 => 0x3c4e3e12651435003c4e3ee88b8fc5003c4e22e8aa5105003c4e3ee894a015f1388dfae8aa5436003c4e3ee8a7e005f138fb72d58b9ef6f138fba2a99d4d76003c4ba29f830195f138fba2bf8b8d76f138fdfb23ba29f60038fba26a6500b5003c4e3ee8794745003b7e3ee8a7d435f13ace3ee89f5946003c4e3ee88b8895
  | 5, 0, 6 => 0x3c4e3ee8a7d4c5003c4e2f138b99450037eba22a641435003c4e3ee88b9a35f138fcf6e88b8ad6003c4e3e395f83e50038bb722e651435003c4e22e89a9945003c4e3ee88304e5003c4ba22e651195003c4e3ef08b9945f138fba22e7bce86003c4e3ee8a7e725003c4e3e9f8303e5003c4e3ee88b8ef50037eb922e6512d5
  | 5, 0, 7 => 0x38fba2396500b5f138fc5ee8aa6116003c4e3ee48b9ef5003c4e3e2e50cbb50038fba29f35c0b50037e8b99450c3f5003c4e3ee8b329f5003c4e3ee88e5a75003c4e3ee8a7d365003c4e3e386503e5003b4e3ee8b4e2e5f138fba2a98b89e6003c4e3ee8a7c835003c4e3f3bba22e5003c4e3e2e6903e5003c4e3ee8ace2e5
  | 5, 0, 8 => 0xf138fba2bf8b8746003c4e3ee8a85435f138fba22e69cd76003c4e3ee8a7cdd5003c4e3ee8a7dde50038fba22e7c80b5003c4e3f5cba194500000e22e8a65434003c4e3ee8a7ce35003c4e3ee89a9945003c4e22e8aa4d750037eb927d8b9945f138fba22e831b86003c4e3f138b97e5003cfe3ee8a7d2d5003c4e82e8a7d125
  | 5, 0, 9 => 0xf138fba22e790d76f138fb7261845946003c4e3ee8b2e115f138fba2116509e6003c4e3ee19ad945e3ee8b72ccaa62e6003b7b562e50cad5003b4ba28b8b9435003c4e3ee8a7c2850037ec8ee48b9945003c48e5940f8195003c4e3eedaa62e5003c4e3ee8a4d435003c4e22e850c4d5003c4e3d941b43e5f138fba2a99d4746
  | 5, 0, 10 => 0xf138fb569fa01436003c4e3ee8b21435003c4e3e3d650395003c4e96e88b9de5e9b8fba2dc8ba0c6f13a2e3ee88ba0c6f138fba29f50ce86003c4e3ee88b8225003c4e3edbb4e2e5003c4e3ee8aa6405003c4e3f1489d9450038bc62dc8b9945003c4e3ee8a81435003c4e22e8a65435003b9e3f178b9945003b7c2ed58b9945
  | 5, 0, 11 => 0xf138fba2cb8b8d76f138fceae8b722e60038fba22e7c40b5003c4e22e8aa5395003c4ea2e88b9dc5003c4e3ee8b46805003c4e3f438b9cf5f138fba2d3a06186003c4e3ee88e5945f13a9ba22e778d76003c4e3ee88b9ec5003c4e3ee8a7d2550038bb722e831945003c4c4e2e650195f138fba29f50c816003c4e3ee8a7cd75
  | 5, 0, 12 => 0xf138fc8edcaa6116003c4ba2bf8b8195003c4e3ee8a22015003c4e3ee8af62e5003c4e3ee8a7d2450037eba22a5f9435003c4ba22e650e15f138fba22e7bcd260038bb719450c745003c4e3ee4a7d4350037eb922e651435003c4e3ef0650745003b7b562e6512a5003c4e3ee88b9ce5f138fba2d5afe2e6003c4e3ee88b9f25
  | 5, 0, 13 => 0x3c4e2f148b9945f137ec1ee8aa62e6003c4e3ee8a7e715f138fba22e650a16003c4e3ea99d43e50038f8b9a70f80b5003c4e3ebf8b83e5f138fc76e8a662e6003c4e3ee8a7d3c5003b7b562e6512d5003c4e3ee8ae29f5f138fba2a9986116f138fdfae8a7e0c6f138fba2d1a7cad6f138fba22e6509c6003c4ba2a99d4195
  | 5, 0, 14 => 0x3b7b567d8b9945003c4e3ee8a79435003b7e3f138b9945003c4e3ee88b9f15003c4e3ee8b269f5003c4e3f1dba29f5f138fdfae8b2a6a6003c4e3d9450c7c5003c4e3ee88d59450038fba29f8040b5003d6e3ee8aa5435003c4e3ee8a7d395f138fba2b7aa6116f138fcf6e88b8d76003c4e3ee88b88a5003b7e3f1d8b9945
  | 5, 0, 15 => 0xe3f7eba2718b97e6003c4e3ee88b9a55f138fba22e7bcc16003c4e3ee88b8a05003c4e3f1cb86a950038fba22e7f00b5f138fba22e650eb6f138fba29f830816003c4e3ee88b9f95003c4e3ee88b9ed5003d9f138fba2cb5003c4ba2a950c1b5f138fba2cb8b8746f138fb86a950cd76003c4e3e2e7cc3e5003c4e3f138b9ef5
  | 5, 1, 0 => 0xf138fba22e831b96f138fc1ae8aa62e6003c4ea736ba22e5003c4e3edaa7d435003e1dfae88b9ef5f138fba22e5f89e6003c4b5a2e651435003b7c8ed58b99450038b8b99450c425003c4ba22e69c195003c4ddae88b9945003d9e3ee8b36995f138fba29f448d76003c4ba22e50cb75f138fba22e50cec6003b4e3ee88ba0c5
  | 5, 1, 1 => 0x3c4e3e9f0f8325003c4e3ee88b86a5003c4e3ee8b05945003c4e3f65845945003c4e3ee8a7de55003c4e3ee88b9a65003c4ba22e790195003d7e3ee8a65435003d9e3ee1a65435003c4e3ee8a7c9550037eb922e831945002e48b99450c1d5003c4e3e2e69c3e5003d9e3ee8a65125003c4e3f62845945f138fba22e794d76
  | 5, 1, 2 => 0x38fba29f4b40b5002e88b99450c1c50038fba29950c025e3f17ba22e650d26003c4e3ee88b9fc5003c4e3edb8ba0c5f138fba26a650ad6f138fba22e650be6f138fba2d5b2e2e6f138fdfb618b99460037eb919450c745003c4e3ee8aca2e5003c4e3e2e7903e5003c4e3ee8a7e015f138fc1ee889d946003c48b99450c435
  | 5, 1, 3 => 0x3c4e3ee88b9fa5003c4e3ee8a7dd75003c4e3ee8a7d5650038bb72a98b9435003c4e3f138b9e75003c4e3ee88b9aa5f138fc62dcaa6116003c4e92e88ba015003c4e3ee8aea2e50038fba22e50cb25003c4ea62e7783e5003c4e3ee88b9e65003d9ba29950c195003b7b562e651435003c4ba2cb8b8195003c4e3f0bba29f5
  | 5, 1, 4 => 0x3c4e3ee8a5d435003b7b561f651435003c4ef2d58b9ef5f138fdfae8aa6756003c4e3ee1aa5125003c4ec2e8985945f138fba2d1a7cd76003c4e3ee8a7de25003c4e3ee8ab6395f138fba29f50cc16003c4ea2e88b9de5003d9e3e9950c3e5f138fba22e7bc926003c4e3ecb8b83e5003c4ba219651435003c4e22e8aa52d5
  | 5, 1, 5 => 0xf138fba22e7bcf26f138fba239650ad6003c4cf6e88b8195003c4e3ee8a7d2a50038fba29f9f40b5f138fcaee89f62e6f138bc1ee88b9946003c4e3ee8b2a2e5003c4e3ee894a0c5003c4e3f7da062e5003c4e3ee8a7dc75f138fba22e650f060038fba22e7bc0b5003c4e3ee8aa6605003e1dfae8a7d435003e1dfae88b9e75
  | 5, 1, 6 => 0x3c4e22e8b4ea95003c4e3ee8a7ccd5003c48b9ef0f8195003c4e3f3d8b83e5003c4e3ee81384b5f138fba2618457e6003c4e3ee88b9a85003c4e22e8aa67d5f13ace3ee8aa5436f138fc52e8a662e6f138fdfae89a9e76003c4e3ee8a7e4f5003c4e3f14aa6115003c4ea6e8ade2e5f138fba2b7a062e6003c4e3ee8aa66a5
  | 5, 1, 7 => 0x3c4e3f3aba22e5003c4e3e3c6503e5f138fc2ae8aa62e6003c4e2323ba2a95003c4e3ee8a75435003c4e3ee8af22e5003c4b86a950c195003afba2185f9435f137ec1ee88b97e6003c4e3da71d03e500388ba2a950c0b5003c4ba22e21c195003c4e3ee8a7d2d5003c4e3f77ba22e50038fc8ee8a7c0b5003c4e22e88b9ef5
  | 5, 1, 8 => 0x3c4ba22e7780f50038fba22e650dc5003c4ba22e794195003c4e3f73a01435003c4e3ee89d44d5003b7b562e83194500388ba2998b9435e3ee8aa62e4b4d260038bb7227651435f138fc42e8aa62e6003c4e3ee8b1a2e5003c4e3f38ba22e5003c4e3ee81d06a5003c4e3e2e21c3e5003c4ba29f448195003c4e3f14ba29f5
  | 5, 1, 9 => 0x2d58b99450c0d5003c4ef2d5a7d435003c4e3ee8b21ef50038cc5ee88b9945003c4e3ee8b4e9f5f13a3e3ee88ba0c6003c4e3e2e7943e5003c4e3ee87f0745003c4e3ee8a66755003c4e3ee8a7e7d5003c4e3ee88dd945003c4e3ee8aa6395003c4e3ee84484e5003c4e3ee88b9ef5f138bc1ae88b9946003c4e3e9f4483e5
  | 5, 1, 10 => 0x3c4ecae8981945003c4e3ee88ce0c5f138fba26a650d76003c4e22e8aa5435f138fba22e69ce86f138fba29f50cf26003c4e3ee8a7dd55003c4e3ee887def5003c4e3f23ba29f5003d9e3ee850c5050037eb92a98b94350038fba29f50c0b50038fba22e79c0b5003b7b559450c745003c4e22e8a6d4350037eb922e6510e5
  | 5, 1, 11 => 0x38fc5ee8a662e5f138fba29f804ad6003c4ba2d1a7c195f138fd8ee88b9946003c4e3d431383e5f138fba286986116003c4e3e392b43e50037eba299861435f137ed6ae88b99460038fba1ef1d00b5003c4ba1431381950037eb922a651435003c4e22e8a7d435003c4a7d430f8195003c4e3f57845ef5f138fe1ee8aa5436
  | 5, 1, 12 => 0x3c4e3ed1a7c3e5003c4e3e2e6ac375003c4e3ee8a7d43500388ba222629435003c4e3ee8a7c815f138fc46e8aa62e6003c4ef3068b9945003c4e3ee88b9e75f138fba22e650e7600000f138fba2c84003c4e3ee8aa65a500388ba299651435f138fb729fa014360038bb722e635435003c4e3ee8b1e2e5003c4e3ee8a220c5
  | 5, 1, 13 => 0x3c4e3ead8b83e5003d9e3ee8a64d75f138fce307ba22e6f138fc1ee8aa6116003c4ddae8aa62e5003c4e3f138b8ad5003c4e3ee88b95b5003c4e3f68ba2a950038bb722e651125f138fdfb3dba22e6f138fba239650d76003c4e3ee8b444e5f138fd66e88b9946f13a9ba22e7788160037eb922e6414350038bb722e5f9435
  | 5, 1, 14 => 0x3c4e3ee8a7e655003c4e22e8aa60c5003c4ed6e8a29435f138fdfae1aa5436f138fba29f6e5436f138fba29f50cc660037eb922e6513f5003c4e3ee87bc745003afe3ee8a7d435003c4e3ee8a7e0450038fba29f8300b5dfae48b99450cd760038aba2998b9435f12e8b56b78b9946e3f7eb727d845946003b4e3ee8a7d435
  | 5, 1, 15 => 0x3b7b56a98b9435003c4e3e2e68c3e5003c4e3f18ba29f5f138fdfb139a9946003d9e3ee89a1945003c4e3ee88b8495f138fdfb13aa62e6f138fba29f8048360038fdeee88b9945003e1dfb138b9945003c4e3f2ea7d435003c4e3ee88b9eb5003c4e3ee8afa2e5003c4e3f17ba29f5003c4e3f4bba29f5003c4e3ee89a97e5
  | 5, 2, 0 => 0x3c4e3ee8b21125003c4e3e3969c3e5003c4ba26a650195003c4e3ee8aa6645003c4e3ee8a7e0c5f137ecdae88b9946003c4e3ee1aa4d75003c4e3ee8aee2e5003d9e3ee8a65395e3f7ec4f108b9946f138fd82e88b9946003c4e3ee88b9f65eb38fb722e651436003c4e3ee88b8885003c4e3ee8a7dc55f137eba2d59a9946
  | 5, 2, 1 => 0x3c4e3ea150c3e50037eb922e5f9435003c4e3ee88e1945003c4e3e2e5b94350038fba22e8019d5003c4e3ee879c745003c4e3ee85a1435003c4e3ee8a7cd25003c4e3e6a6503e5003c4e3ee88b9a45f138fd7ae88b9946003c4e3ee150c4d50038f8e5940f80b5f0bb7e3ee8aa5436003c4e3ee88b9ad5003c4e3ee88e57e5
  | 5, 2, 2 => 0x38fc4e2e6500b5f138fba29f804d76f638fdfae8aa5436f138fdfae8b469f6003c4e3ee8b162e5003c4ba2a050c195003c4e92e88ba0c50037fba22e651435003c4e3ee856c745003c4e3ee8b2a6a50037eb922e651125f13b8e3ee8aa5436003c4e3ee8a7dbb5003c4e3e2e6502d5003c4e3ee1a65435e3f7eb822e651436
  | 5, 2, 3 => 0x388b8622651435003c4e3ee1aa5395003c4ba239650195f138fba2a98b8a26003c4e2ee88b9ed5003c4e3ee86506d50038f8b99450c4150038fba22e800a8500388ba2225f9435003c4ba29f35c195f138fdfb39ba22e60038fba22e609435003c4e3ee8aa5c65003c4e3ee8a7e615003c4edae8ade2e5f138fba22e7bcc96
  | 5, 2, 4 => 0x3c4e3e2e7383e5003c4e22e89ad945003b7cb2d58b94350038fba2a99d40b50038fba2bf8b80b5003c4e3e396503e5003c4e3ee835c4e5003c4e22e88b9ea5003c4e3ee8a7c615003c4e3f4ba062e5003c4e3ee8aa6035003c4e3ee88b9f85003c4e3e9f35c3e5003c4e3ee88b9fb5003c4e3f23a7e805f138fba22e7f0d76
  | 5, 2, 5 => 0xf138fe2f138b9946003c4ecae8861fc5003c4e3ee89d5cd5003c4e3ee88b9ea5003c4e3ee88b9f75003c4e3f138b9945003c4e3ee88a9ef5003c4e3f618b9945f138fba260845946003c4e3ea950c405002dc8b99450c1a5003c4e3ee89d5cc5003cee3ee88b9e45003c4e3ee8a167d5f138fcf6e8b722e6003c4e3ee89a9ef5
  | 5, 2, 6 => 0x3c4e3ee8afe2e5e3f7eba2cc8b9946003c4e3ee850cbf5003b7b562e651275f138fba29f4b4d76f138fba29f50cc960038fba22e7c00b50038fba22e651325f138fba22e650a46003c4e3ee8a6e755f138fc8ee8a66116003d8e3ee8a65435003b7b562e5ed435003c4e3ee86b4745003c4e3ee8b122e5f138fc76dcaa62e6
  | 5, 2, 7 => 0x388ba2a9a65435003c4e3e2e2803e5003c4e3f1bba2a95003b7b562e5f9435003c4e3ee889def5003c4e3ee8a7e755003c4e3ee8a7d0e5f138fdfb5cba19460038fe22e8a65435003d9e3ee8a652d5f67b7e3ee8aa5436003c4e3ee8aa67550038fba22e69c0b5003c4e3ee8a7c555003c4e3ee88ed435003c4e3ee88b8855
  | 5, 2, 8 => 0x3c4e3ee88b9f35f138fba29f50c836003c4ea32e8b9435f138fd6ae8845946003c4e3ee8a7c965f138fba29f9f4d76003d9e3ee8b32a95003c4e3ee894a025003c4e3ee89a9e75003c48b9a70f8195f138fba22e7bcd76003b7b562e6511250038fba22e7900b50038bb722e650d75003c4e3e2e6943e5003b0e3ee8a65435
  | 5, 2, 9 => 0x3d9e3ee8b4e9950038bb722e651115f138fba29f830ad6f138fba22e7bcee6f138fc8ee8a7cd76003c4e3e2e6983e5003c4e3ee88b9f05003d7e3edcaa5435003d9e3ee8a667d5003a9ba22e7780b5f12e8b56b7aa62e60038fd9ae88b97e5003d4e3ee88b9e45003c4ba29f804195003c4e3ee8aba9f5003c4e3ee8a7def5
  | 5, 2, 10 => 0x3c4e3ee8aa6365003c4ecae8861ef5003d9e3f23ba2995003c4ba19450c7a50038bb722e6513c5e3f7eba2dc8b9ef6003c4e3f49ba29f5003c4e3f3fba22e5003c4e3ee88b9a75003c4ba22e7f0195003c4e3ee88044e50038fba2cb8b80b5003c4e3ee8b222e5003c4e3e9f8043e5f1388ba2a950cd76003c4e3ee8b45045
  | 5, 2, 11 => 0x3c4e3e2e6a83e5f138fba2cca062e6003c4e3eed8b84d5003c4e3ee88b9e35003d9e22e8a65435003c4e3ee88b9e45003c4e3ee88b9ee5003c4e2ee88b9ef5003c4e3ee8a7c465003c4e3ee88b9a15003c4ba29f558195003c4e3f13650745003c4e3e2e7f03e50038fdeee8aa62e5003c4e3ee8a7c325003c4e3ee1aa52d5
  | 5, 2, 12 => 0x3c4e3ee8afc745003c4e3ee8a7d3f5003c4ea6e88b9de5003c4e3ee89004d5f138fba29f50cd76f138fba239650e86003c4e3e2e6510b5f138fba22e79cd76003c4e3ead8e43e5002e88b9ef0640b50038fcf6e88b80b5003c4e3ee8b21e45003c4e3ee8aa4565003dde3f108b9945f138fba2bf9861160037ec82e88b9945
  | 5, 2, 13 => 0xf137ec4f068b9946003c4ba22e5d5435003c4e3ee89f5cb50038fba22e21c0b5003d9e3ee8a65435003c4e3ee8b2e2e5003c4e3ee18b9ef5f138fba22e6509e6003c4e3ee1b4ea95e3f7eb72a98454360038f8b9ef0f80b5003c4e3ee8b2dbe5003c4e3ee1aa67d5f138fba28aa01436003c4e1ee8aa5435003d9e3ee8889ef5
  | 5, 2, 14 => 0x3d9e3ee8aa6715003c4e3ee8b21945003c4e3e9f4b43e5e3f7eba2dc8b9e76f138fba29f50ca56003b78b99450c445003dde3edc8b9ef5003c4e3ee8a7db950038fba29f4480b5003c4e3ee8aa63e5003c4e3f23b86a95f138fba29f50cee60037eb922e650d75003c4e3ee8a7d1e5003c4ba29f4b41950038fb86a950c0b5
  | 5, 2, 15 => 0x38bb722e50cad5003c4e2ee8a7d435003c4e3ee8b262e5003c4ba22e7bc195003c4e3f3dba22e5003c4e3eed8b9945003c4e3ee8a7c4b5003c4e22e1aa5435003c4e92e8a7d435003c4e3ee8b2e1850038fba22e7940b5003c4e22e8aa5125003c4e3ee84b44e5003c4e3f3cba22e5003c4e3ee86505a5f137eba2d58b9ef6
  | 5, 3, 0 => 0x2e8a7d430640b5003c4ef32b8b9435003c4e3ea98e43e5003c4e3ee8b369f5003c4e3ee88f1945003c4e3e2e7bc3e5003b7c1ee88b9945dfae8b56998b9436003b7e3ee8a5d435003c4e3ee869c745003c4e3ee1a6d4350038fba19450c775003c4e3e2e650e75f1307ba22e650cd6003c4e3ee8a7e5b5003c4ba29f9f4195
  | 5, 3, 1 => 0x38fa7d430f80b5003c4e3f6dba29f5003c4e3f7cba29f5003c4e3ee8790745f138fba29f830d76e3f7eb721d651436003c4e3ee1aa5435003c4e3ee89f44e5003c4ea6e88b9dd5f138fc1ee8a662e6003c4c8ee8a7c195003c4e3ee88b8875003c4e3e9f9f43e5f138fdfae8a7e016003c4e3ee8aa46b5003c4e3e376503e5
  | 5, 3, 2 => 0x3c4e3f13aa62e5003c4e3f07ba29f5003c4e3ee88b9e55003c4e22a950c3e50038fba223651435003d9e3ee8a660c5003c4e3f23ba04e50038bc5ee88b9945003c4e3ee89a8ad5003c4e3ee8aa64e50038fba1431380b5003c4e3f23a7c3e5003c4e3ee1a7d435003c4e3ee88b9e85003c4ba233830195003c4e3ee8a7d125
  | 5, 3, 3 => 0x3c4e3f139a9945003dde3edca7d4350038fba2d1a7c0b5003c4e3ee8ac29f5003b7b562e5e1435003c4ea6e8778745f138fdfb138b9e760037ec86e48b9945f138fba29f50cea6
  | 6, 0, 0 => 0x3c4e3ee898611651800f138fba22e6752d6003c4e3ee88b994449800e3e2e651430f80b6003c4e3f6dba22e651bc4e3ee88ba0c650917003c4e3ee88b9941ad800f138fba2a98452d6f138fba29b8b9432b5c00e3f23ba22e6740b6003c4e3ee88ba015b1bc4e3ee8aa62e4b4dd7003c4e3ee88b9940b1800f138f8e62e6503e6003c4e3ee89f57e401800f138fba22e651386
  | 6, 0, 1 => 0x3c4e3f2cba22e831800f138fba22e651356f138fba22e6513c365c00f138fc8e2e6503e6003c4e3ee18b99450dbc4e3ee88b9944b4cd7f138fe2ee88b97e50dc00f3f8fba22e4b4ad6003c4cce2e5b143065800f138fba24c8b9946003c4e3ee898a2e651800f138fba2a950c6f6003c4e3ee85d1431d1800f138fba2d5a7d436003c4e82e88b9122b5800f138fba27f8b9946
  | 6, 0, 2 => 0x3c4e3ee88b9de2b5800f138fba22e6516060038fba2a950c0b01dbc4e3f8bba22e651127003b7e3ee88b9944b5800f138fba29f831946003c4e3ee8a7e0150d800f138fa662e50c3e6003c4e3ee8a7d7e35d800f578fba22e801946f138fba2758b9942b5c00f138fba22e38cad6003c4e3ef3ba22e651800e3ee88b99447c0b6003c4e3ee8aa61c50dbc4e3ee88b994438ad7
  | 6, 0, 3 => 0x3c4e3ee88b994381800003c4ba29f50c195003c4e3ee893a2e651800f13b9b562e651436003c4e3ee88b912199bc4e3ee8aa62e50cad7003c4e3f07ba22e651800f137ec1ee88b9946003c4e3f5796e11651800f138fba22e7bd2d6f13b7e3ed58b99450dc00f4f8fba22e8057e6003c4e3f33b622e50dbc4e3ee88b99450cca7003c4e3ee88b8dd2b5bc4e3f7ec2ee88b9947
  | 6, 0, 4 => 0x3c4e3ee88b994571800f3f8fba2718b9946003c4e3ee88b94319d800f138fba1944fc746003c4e3ee8aa60c1d1bc4e3f7eba22e651567f138fba22e831943b9fc4e3ee88b99450c7f7f138fba22e65143321c00f138fba27d8599460038fba22e8317e02dbc4e3ee8b721e651437003c4e3ee887d7e50d800f138fc86e48b9946003c4e3ee8a3e2e35db8fdfb18ba2dc8b9947
  | 6, 0, 5 => 0x3c4e3f14ba22e7bd800f138fba194574746003c4e3ee89f62e2cd800f138fba21f651126003c4e3ee88b994561800f13888b99450c3e6003c4e3ee88b9f5651800f138fba22e2b4286003c4e3eefba22e651800f778fb722e651436003afe3ee88b97e50d800e3ee88b9432cca86003c4e3ee88b9c9449800f138fba2869f62e6f138fdfb138b99450dfc4e3f7eba22e75d947
  | 6, 0, 6 => 0x3c4e3ee8a7d7350d800f138fc522e651066f138fba22e7bd942b5c00f138fba22e6f5946003c4e3ee88b9944bd800f12e88b9ef448196003c4ba22e65143061bc7e3f7eba22e651437003c4e3ee89f57e1d1800f138fba22e4b4a86003c4e3ee8a122e50d800f138fcb2e850c746003c4e3ee88b9fc50dbc4e3ee88b9b95f9437f138fba29f8b9432b5c00f138fba22e50ca96
  | 6, 0, 7 => 0xf138fba1431397c4e3ee88b99450c5b7003c4e3ee89da2e651800f138fd5e115f94360038fba2868b94302d800f138fc5ee88b97e6f138fba2dcaa62e449c00f138fd2ee88b97e6e3f7eba2dc8ba0c651fc4e3f7eba22e789947003c4e3ee88b9dc651800f138fba2cb9ae2e6003c4e3ee89f594185800003c4e3e9f50c3e5003c4e3ee89962e5f9bc4e3ee88ba0c650a57
  | 6, 0, 8 => 0x3c4e3f58ba22e651800f138fdb757845946003c4ba22e65154065800f12e86512d1d0196003c4e3f23ba2868b9800f13b2ba218831946003c4e3ee89f62e675bc4e3ee8aa62e4b4d77003c4e3ee8a9a2e50d800e3ee88b9432cc0b6003c4e3f2e8b97e50dbc4e3ee88a99450cad7003c4e3ee8aa67d845bc4e3f7eba22e5f9127003c4e3ee88b95c199bc4e3ee8aa62e50cc97
  | 6, 0, 9 => 0x3c4e3ee88b9e25b1bc4e3ee88b98a50cad7003c4e3e2e7bd120f9800f12e88b99450c196003c4e3f3dc1ee88b9800f138fba22e845ef6003c4e3f23ba22e2cd800f12e88b994204196f138fba27d8b994335c00f138fba26b8b9946003c4e3ee8b4ea9845800e3ee85f9431d00b6003c4ebee88619450d800f138fba22e785946003c4e3f5784594449bc4e3ee89862e650d77
  | 6, 0, 10 => 0x3c4ef22e65143111800f138fba2a98b8556003c4e3ee88b994241800f138f8b994568326f138fdfae88b9c7651c00e3ee8651121d00b6003c4e26e89f62e651800edf8fba27d8b9946003c4e3ee8a322e50d800f138fba24f650556003c4e3e7d8f5940f9800f12e89f594400196003c4e3f23ba17e1d1800f138fba2708b9946003c4e3ee88ba0c5ed800f138fba22e781946
  | 6, 0, 11 => 0x3c4e3d944b4740f9800f138fba2408b8ad600000f138fba2d1a7d400f138fba22e7bcf66003bceded58b99450d800f138fba22e35cad6003c4e3ee89f62e7bd800f138fba22e8099460038fba22e6754302dbc4e3f7eba22e6512a7f138fba22e8057e20dc00f138bba22e831946003c4e3effba22e651800e3ee8aa61150c0b6003c4e3ee88b91221d800f138fd3ae8651436
  | 6, 0, 12 => 0xf138fba22e650ad251c00f138fba2a98b90e6f138fc8ee88b994335fc4e3ee88b99450cdb7003c4e3ee8a262e831800f138fba22e805876003c4ba22e50c66065800f138fba22e709946003c4e3ee85b5431d1800f138f8b99450c3e6003c4e3e2e650810f9800e3f238b9944200b6003c4ecae89862e651800f138fc8ee88b99d6003c4e3f23ba2a9845800f138fba29f5c9436
  | 6, 0, 13 => 0xf138fba2d59962e651c00f138fba22e6514f6003b7e3f23ba22e651800f138fba22e659436003c4e66e88b994335bc4e3f7eba22e79d0e7003c4e3ee88b99447d800f138fc8eff8b9946003c4e3ee88b9ef73d800f138fba22e651526003c4e3f18ba22e5f9bc4e3ee88b99435c617003c4e3ee8aa6758b9800f138fc22e88b9946003c4e3ee88b994409800f138f9f5944003e6
  | 6, 0, 14 => 0xf138fd46e88b99450dc00f138fba2a950c7d6003c4e3ee08b99450d800f138fba2915f9436003c4e3ee89f62e2a1800f138fba26a6510e6f138fba22e5f92d2b5c00f13b6e3ee8b4e2e6f138fdfae89aa2e651c00f138fba17b50c746003c4e3ee88b9c55f9800f138fba2a98b93a6003c4e3ee88ba0c6edbc4e3ee88b9942b43270038fba22e7bd4302d800f138fc1ae88b9946
  | 6, 0, 15 => 0x3c4e2ee8651431d1800f138fba22e650636f138fba22e65143359c00f138fc522e651086003c4ea78fba20c1d1800f138fba26b861946f138fba22e6514333dc00f138fc8ee88b9ef6f138fdfae88b9944b5fc4e3edcaa6818b9437f138fba27d8b9942f5c00f138fba2a950c076003c4e96e88b97350d800ba22e831940640b6003c4e3ee88ba0c635800f12e887d9450c196
  | 6, 1, 0 => 0x3c4ba27d65074065800f138fc12e88b9946003c4e3ee88ba0c5f9800f678fba222831946f138fba2a99f62e35dc00f138fb922e50cad6003c4e3ee88b9e5449800f138fdfae88b9ef6f138fba27d93d9435dc00f138fb962e6514360038fba22e8019402d800f138fba25c8b9946003c4e52e8651431bd800f138f8b9431983e6f138fba2658b99416dfc4e3ee88b99050cad7
  | 6, 1, 1 => 0xf1398e3ee88b99450dc00f134bba22e650196003c4e3e1f651430f9800f138fb7227651436f138fba22e650ad279fc4e3f7ec52e88b9947f138fba2d3aa62e35dc00f138fba22e490ad6003d8f138fba2a950d800f138fba2d08b9946003c4ef307ba22e651800f12e89962e6501960038fba22e50ca802d800f138fba2d18b9946f138fba22e651433a5c00f138fba25b650746
  | 6, 1, 2 => 0x3e1dfae88b99435d800f138fba2a91d0616f138fba22e650ee185c00f138fba211650556003cae3ee88b994349800f138fb862e831946f138fba227651432b5c00f138fba2a96fd436003c4e3f23ba22e2a1800f138fba2a98b9ef6003c4d5e1165143065800f138fba2858b9436003c4c5ee88b994065800f138f8b9944043e60038fba2728b99402d800e3e2e831940f80b6
  | 6, 1, 3 => 0x38fba22e6514c02d800f637eba22e651436003c4e3f0eba22e651800f138fba2868b9436003c4e3e7d650740f9800f138fba29b845436003c4e3ee8aa62a50d800f138fba29f50d2d6002e8651431d01902d800f138fba18d50c746003c4e3ee88b994499800f138fba22e804f86003dde3f18b722e651800f338fba22e6512d6003c4e3ee88b97a50d800f138fba22e79d2d6
  | 6, 1, 4 => 0x3c4e3ee85f9431d1b8fdfb54ba22e651437f138fba22e6513f2b5fc4e3ee8aa62e830ad7f138fc2ee8b56a98b9c00f138fc5e2e6503e6003c4e3ee88b97e349800f138fd2e2e6503e6003c4e3ee88b9432cd800f138fd1ee88b9946003d3e3ee88b97e4b5800f1323ba1941d0196003c4e3ee88b93c2b5bc4e3f4fba22e651437f138fc8ee8aa62e35dc00f138f9962e6503e6
  | 6, 1, 5 => 0x3c4e3f6dba1941d1bc4e3f71ba2d58b9437f138fcb2e88b9432b5c00f67c4e3ee8aa52d6003c4e3ef1ba22e651800f138fba1941d06b6f138fba22e831941fdfc4e3ee8aa62e4b47470038fdfae8a662e50d800f138fba2718b8ad6003c4e3ee88b9940ad800f138fba2498b99460038fba22e2b49502d800f13b6ba28b8b9436003c4e3ee89d611651800e3ee88b9945280b6
  | 6, 1, 6 => 0xf138fdfae89f62e651c00f138fba2a98454360038fba22e6513602dbc4e3ee8a7d9450cad7003c4e3ee88b943141800f138fe22e8aa5436003c4e3ee88b9432c5800f138fba22e6514e6003dde3edc8ba0c651800f138fba194448746f138fba27d8b97e2b5fc4e3ee89862e650747003c4e3f23ba228651800f138fba22e6ed7e6f138fba2e4aa62e50dc00e3d9450c740f80b6
  | 6, 1, 7 => 0x3c4e3ee78b99450d800f13b9e3f238b9946003c4e3ee8aa64650d800f12e88b99438ccd6003c4e3ee88b9941b9bc4e3ee88b99450ccd7003c4e3ee88b99434dbc4e3f7eba2d38b9947003e1dfae48b99450d800f1318ba22e650196003c4e3ee88b9392b5bc4e3ee88b9944b4e87003c4e3ee89497e50d800f138fc8d941d03e6003c4e3ee88b99d50d800f138fb859450c746
  | 6, 1, 8 => 0x3c4e3f07ba1941d18000038bb722e651435003c4e7ee88b994449800f1389ba22e651436003c4e3ee88b9d850d800edf8fba22e651436f138fba22e8057e35dc00e82e88b9944480b6f138fba22e6512d205fc4e3ee88b9cd50cd77003c4e3ee89422e651800f138fba26b651006f138fba27d8459435dc00f138fc7ee88b9946003c4e3f238b994421800f13b0e3ee8aa5436
  | 6, 1, 9 => 0x3c4e3ee89862e5f9bc4e3f23ba22e5f8ad7003c4e3ee88ba0c2f1800e3ee88b99438c0b6003c4e3ee891e2e50d800f138fc8e548b9946003c4e3f23b7a2e651bc4e3f23ba218845947003c4ba2a98b956065800f138fba286861436003c4ecee89862e651800f138fba29f845436003c4e3ee844874199800f138fc76e88b8ad6003c4e3ee88b19450d800f138fba2a98b8326
  | 6, 1, 10 => 0xf138fdfae8a362e50dc00f138fdb6e8855946003c4e3ee88b8e330d800e3ee88b9943740b60038fba22e7799402d800f12e88ba0c650196003c4e3ee86515c1d1800f12e88b97e35c196f138fdfb23ba22e651c00f138fba22e651336003c4e3f188b9940f9800f138fba214651436003c4e3ee88b9940dd800f138fba2d38b96c6003c4e3ee88b9a950d800f138fba22e7bd436
  | 6, 1, 11 => 0x3c4e3ee88b9944b9800e3ee88ba0c6740b6003c4ea78fba22e7bd800f4f8fba27d8b97e6003c4e3ee88b994519800f138fd5e86845436f13aee3ee89f611651c00f138fba22e801946f138fba29b8b94335dc00f138fba29f8057e6003c4e3ee8a7e7d50dbc4e3f7eba2998b9437f138fdfae88b9db651fc4e3f7eba2638b9947003c4e3ee88b994585800f778fb719450c746
  | 6, 1, 12 => 0xf138fba22e651432f5c00f138fba2a989d436003c4e3f43ba22e7bd800f138fba22e650d46003c4e3ee8afe2e651bc4e3ee88b994438d770038fba22e6502802d800f138fba22e50ca860038fba22e6514c015800f138fba22e6513e6003c4e3ee88b994391800f138fba2cfa6e2e6f138fbe6e88b99450dfc4e3edcb567d8b9947003c4e3ee89a62e651800f138fba22e650d06
  | 6, 1, 13 => 0xf1388dfae88b99450dc00f138fba22e5f8616f138fba22e5ed432b5fc4e3ee88b9cd50cee7003d9f138fba2a99f5800f138fba22e830f76003b7e3ee887d9450d800f138fba22e61d2d6003c4ef38fba22e7bd800f138fba2a99d5946003c4e3ee857074199800f138fba2728b9946003c4e3e2e831940f9800f138fb922e6512d6f138fba2758b99435dc00f138f8b97e35c3e6
  | 6, 1, 14 => 0x3c4e3e2e831ab0f9bc4e3ee89f62e650e87003c4e22e88b994441bc4e3ee88b9e26508b7f138bba22e651432b5c00f12e8651431d0196003d9f138fba22e7bdbc4e3ee8aa62e50cd77f13a9e3ee88ba0c2b5c00f138fba26b650746003d9f138fba2d3aa5800f138fc8ee8a7d436f138fba22e650c1265c00f138fba22e58c956003c4ba22e650d2065800f138bb722e651436
  | 6, 1, 15 => 0x3ddf138fc522e651800f138fba22e651576003c4ba22e6ed94065800003c4e3ee89a9945003c4e3ee88b99454dbc4e3ee88b99450ca37003c4e3ee88b94313d800f138fdfae8a7d436003c4e3ee88b994531800f138fbaa2e651436003c4e3ee8aa62e4fd800f4f8fc8ee88b97e60038fba2316514301d800f138fdfae88b9e76003c4e3ee88b994461800f138fba22a641436
  | 6, 2, 0 => 0x3c4e3ee88b8ad255800f138fba22e650836003cbe3ee88b97e50d800f138fba228651436003c4e3ee88b994529800f138fba0d72b4746003c4e3ee88ba08651800f138fba202650746f138fba2d59862e651c00e3ee8675431d00b6003d9e3ee8aa54302d800f138fba2b98b9946f138fba2d5aa62e4b5c00f138fbfee8650746f138fba27d8b994205fc4e3ee896e2e650ad7
  | 6, 2, 1 => 0xf138fdfae88b9ef449c00f13a9ba22e5cd126003c4ba1431d066065800f138f651431d03e6f138fba22e7bd9435dc00f138fba23a651436f138fba22e65143369c00f138fd5a11651436003c4e3ee88b8d7135bc4e3ee88b9d76508e7003c4e3ee8aa69f50d800f13bcb562e650d76003d9f138fc8ee8aa5bc4e3ee8a7e2e50cd77003c4e3e2e650d20f9bc4e3ee8b4e2e650817
  | 6, 2, 2 => 0x3c4e3ee86511f1d1800f138fba2a28b9436003c4e3ee88b84d129800f138f8b9bb6503e6003c4e3ee8aa60c6fd800f138f8b99450c3f60038fba22e650d702d800f138fba2cc8b9946f138fba2a959d4335dfc4e3ee88b98d50cad7f138fc8ee88b9943a1fc4ea37eba22e5f9437003c4e3ee88b9944d9bc4e3ee88b994294937003c4ea38fba22e805800f138fc96e88b9946
  | 6, 2, 3 => 0x3c4e3ee89e22e651800f138fba2868ba0c6003c4e3ee88ba012b5800f138fba22a6513f6003c4e82e88b994449800f138fd06e88b9946f138fba2a98b9433b9fc4e3f23ba22e650817003c4e72e88b994449800f12e89862e650196003c4e3ee8b4aa98b9bc4e3ee88b98750cb17003c4e3e2e2b43e0c9bc4e3ee88a99450cd77f138fba22e6511f381c00f12e8aa62e4b4196
  | 6, 2, 4 => 0x3c4e3ee49f62e651800f138fba239650326003c4e3f0aba22e651800f138fba2a96294360038fba2a98b91202d800f138f50c741983e6e3f7eba2dc8b994439c00f138fba2d3a062e6f138fba22e6294335dc00f3f8fba22e6512d6003d9e3ee8a662e50dbc4e3ee88b97e50cad7f138fba2a98614335dc00f138fba22e651166003c4e3ee8a662e35d800f138fba21d651436
  | 6, 2, 5 => 0xf138fba2a98b943295c00f138fba22e830f56003c4e3ee88b994441bc4e3f7ecaae88b9437003c4e3ee88317e1d1bc4e3ee88b99450cd57003c4e3ee88b9d1651bc4e3ee88b994448ad7003c4e3ef88b94327dbc4e3f6dba22e650ad7003c4e3ee89f62e61d800dfadcb562e651436003c4e3ee88b99438d800f67c4e22e8aa5436003c4e3ee88ba0c2cdbc4e3f7eba22e651437
  | 6, 2, 6 => 0x3c4e3ee88b994151800f13a0c1ee88b9946003c4e3ee88b97850d800f138fd9ee88b9946003c4e3ee88b94323d800f138fba29f5ad436f138fc5ee88ba11651f8fdfae8b72a98b9437003c4e3e618b9940f9bc4e3ee18b99450cad7003c4e3f338b96c35d800f138fba22e50cae6003c4e3ee88b994375800f138fba22e779946003bde3f23ba22e651800f138faa62e4b43e6
  | 6, 2, 7 => 0x38fba22e6512d349800f138f8b98050c3e60038fba22e61d4302dbc4e3ee88b994580ad7003c4e3ee88ba0c675800e3f7ec5ee88b9946003c4ecae8aa61850d800e3ee48b99450c0b6003c4e22e88b99435d800f138fba2a98460c6003c4e3ee8a7d8a50d800f138fc42e88b9946f138fc8ee88b994315c00f138fba22e769946003c4e3ee88b96c205800f122e650d70f8196
  | 6, 2, 8 => 0xf138fba22e5f943325c00f138fba28650c746003d9f138fba29b50d800f43c4e3ee8aa5436003c4e3f23b922e651800e3ee88b9944900b6f138fba22e83194335c00f138fba22e650286f138fc1ee88b9942b5c00f138fc8ae88b9946003dde3e2e65143109800f138fba2b4a1a2e6003c4e6ee88b994449bc4e3f7eba22e50c667003c4ba22e65061065bc4e3ee8b56a99f62e7
  | 6, 2, 9 => 0xf138fba22e5f92d35dc00f138fc2ee88b8ad60038fba22e4b4ad02d800e4ae88b99450c096f138fe0ae88b99450dc00e3ee86514c1d00b6003c4e3ee88b9a7651800003c4e3ee8a7cd75003c4e3ee89f6115f9bc4e3ee8b56d3aa62e7f138fba22e650d70c9c00e3ee88b99950c0b6003c4e3ee88b9e750d800f138fd5211651436003c4e3ee88b99443d800f138fc8ee88b9876
  | 6, 2, 10 => 0x3c4e3e2e650610f9800f138fba22e831ef6f138fba22e6414335dc00003c4e3ee88e5945f138fba2758b9941d1c00f138fba22e735126003d3e3ee88b97e50d800f13bec1ee88b9946f138fdfae887d9450dc00f138f8f59450c386f138fba22e65112325c00f138bba2a98b9436003c4e3ee891a2e449800f138fba1432cc746003dbe3ee8a662e50d800edf8fba22e831946
  | 6, 2, 11 => 0xf138fdfae88b9944a1c00f138fba22e650976003c4ea78fba29f50dbc4e3f23ba2d5aa62e7f13bce22e88b99450dc00f138fba2b18b9946003c4e3ee88b98350d800e3ee88b9944f00b6003c4e3ee88b97e155800f138fba22e75cad6003c4e3ee88b9904fd800f138fba2a996e2e6003c4e3ef1ba1941d1800f138fba22e558ad6003c4ba2a99f62e065800f3fc4e3ee88b9ef6
  | 6, 2, 12 => 0x3c4e3f23aa6818b9800e3ee89c62e6500b6f138fdfb4bba22e651c00f138f8b9940f8396003c4e3ee8b4e2e3e1800f13b6e3ee88ba0c6f138fdfae89962e651c00e3ee88ba0c5b00b6003c4e3ee8675431d1800f678fba29b889436003c4e3f09ba22e651800f138fba29f5f92d6003d9f138fba2a950d800f12e8b4ea98b8196003c4e3ee89f22e651800f138fba2a489d436
  | 6, 2, 13 => 0xf138fba22e651432e5fc4e3ee88b9b250cd77003c4e3ee88b9e22b5800f138fba22e830a86003c4e3ee8b36a98b9800f138fba29b8b9126003c4e3f23651081d1800f138fba22e830f260038fba22e65143035bc4e3ee88b99450ce87f138fba22e6512d349c00f138fba22e791946003c4ef38fba29f50d800f138fba1941d06e6f138fba2276514335dfc4e3f7ec5ee88b9947
  | 6, 2, 14 => 0x3d9f138fba29f50d800e3ee88b99b50c0b6003c4e3ee88b99435dbc4e3ee89ae2e650ad7003c4e3ee8a3e2e4b5800f138fba2758b97e600000dfae48b99450d400f138faa67d8b83e6003b7e3ee8651431d1bc4e3f7ecba2e651437003c4e3ee89a22e651800f138fba22e5f90e6003c4ea62e5cd430f9800f138fba21e651436002e8aa62e50c1902dbc4e5f8fba22e651437
  | 6, 2, 15 => 0x3e1dfae88b9432b5800f678fba2a98894360037eba22e65143001bc4e3ee892a2e651437003c4e3f4bba22e5b1800f138fba1ef50c746003c4ea6e88b97347d800f138fb4ea98b83e6003c4e3ee89022e651bc4e3f7eba22e5e5437003c4e3ee88b9431a1800f138fba22e689946003c4c8ee8aa62e065bc4e3ee88b99450c817003c5e3ee88b99450d800e3ee88b9944e40b6
  | 6, 3, 0 => 0x3c4e3ee88b9c72b5800e3ea98b9430f80b6003c4e3f6dba2a98b9bc4e3ee88b99450cac70038fc76e88b99402d800f13a8ba22e5cd436003c4e3ee8b722e7bdbc4e3ee88ba02650ad7f138fba2d59f611651c00f138fba22e6504a6f138fba22e5bd4335dc00f12e8831941d0196003c4e3ee89362e651bc4e3ee88b9944fcd77f138fba2a98ba0c35dc00f138fba2885f9436
  | 6, 3, 1 => 0xf138fba22e651022b5c00f138fba22e2b4a26003c4e3ee88b8d7199800f138fc8ea98b83e6003c4e3ee1aa62e50d800f138fba22e5f8966f138fba29f6514335dc00f138fba22e4a8ad6f138fba27d8b97e35dc00e3ee89f62e2b40b6003c4e3f16ba22e651800ef78fba22e651436f138fcb2e88b94335dc00f138fba2006507460038fba22e5f94300d800f138fba2a98b9126
  | 6, 3, 2 => 0x3c4ba27d84594065800f138fba226651436003c4ba23365143065bc4e3f7ec62e88b9947003c4e3ee86bd9450d800f138fba24f8b8ad6003c4e3ee89c9941d1800f138f831941d03e6003c4e3f3eba22e651800f138fba22e7bd7e6f138fba22e6511f2b5c00f12e891a2e50c196003c4ea6e88b9de651800f138fba1432a0746f138fba22e5f94320dc00f138fba26a651126
  | 6, 3, 3 => 0x3c4e838fba22e7bd800f138fc1ee8aa62e6003c4e3ee887d9435d800f138fba17e1d0616003c4e3ee88b9cb50d800f138fb922e651436003c4e22e88b9944e5bc4e3f4dba211651437003c4dfae48b99450dbc4ba22e6511235ccd7003c4e3f1d8b99441dbc4e3f7ec4e2e6510e7003c4ba22e8057e065bc4e3ee8b569b8b9437003c4e3ee8a7e2e449800f12e88b9cd50c196
  | 6, 3, 4 => 0x3c4e3ee892e2e651bc4e3f23ba22e5f8d77003d9e3ee8a659450d800e3f23ba22e2b40b6f137eba2d58b994439c00f138fba2cb8b9946003c4e3ee8aa61b50d800f138fba2a959d126003c4e3ee88b994491800f138fba22e334ad6003c4e3ee88b95f50d800f138fba22a5f9436003c4e3ee8a7e7d5f9bc4e3f7eba291651437003c4e3ee88b994469800f138fba22e61d436
  | 6, 3, 5 => 0x3c4ba22e65055065800f138f91a2e50c3e6003c4e3ee88a994449bc4e3ee88ba0c5f8ad7003dde3edcaa62e50d800f13a8ba22e5c9436f138fba27d8b994349c00f138fba22e4b4ad6003c4e3ee88b99437dbc4e3ee88b9c7650c17003c4e3ae88b99450d800f138fba194530746f138fba2d59d62e651c00f138fba22e50caa6003c4e3ee88b994445800f138fba22e665436
  | 6, 3, 6 => 0xf138fba2d5aa62e50dc00f138fba2a9861126f137eba2d5aa62e50dc00f12e8a6e2e50c196003c4e3e2e8057e0f9800f138f8b9cd50c3e6003c4e3ee891a2e409800f138fba28f9f62e6f138fdfae88ba0c651c00f138fd0ae88b9946003c4e3e7d845940f9800f138fba22e775946f138fba2a98b9431c5c00f138fd16e88b9946003d9e3ee88898a50d800f138fba275650ff6
  | 6, 3, 7 => 0x3c4e3ee8651361d1800f138fba2838b9436003c4e3f14ba22e2b5800f138fd26e88b97e6003c4e3ee88ba0c27d800f138fb862e629436003c4e3f23ba29f5f9800f138fba22e6513c6f13b1dfae88b99450dc00f138fd5e11650d76f138fe2ee88b994445c00f138fba22e629126003c4ba22e6814304dbc4e3f4bba22e6508170038fba29f5f94302d800f138fba0ad254746
  | 6, 3, 8 => 0x3c4e22e88899450d800f138fdb6e88459460038fba22e6509502dbc4e3ee8a1a2e50cad7003c4e3f538459450d800f138bba227651436003c4e978fba22e831800f138fc4e2e6512d6003c4ba22e448ad065800f138f8b9941543e6003c4e3ee88ba0c5b1800f7b8fc5ee88b99460038fba19435c7402d800f12e89d62e650196f138fc8edc8ba11651c00f12e88b994438196
  | 6, 3, 9 => 0x3c4e3ee88b99550d800f138fba2a99ae2e6003c4e3ee88b994079800f138f8b9a70f8326003c4e3e9b8b9430f9800f138fba2a58b9436f138fe2ee88b9944f1fc4e3ee88b99450cd97f138fba2d5a7e2e50dfc4e3ee88b97b50cd77003c4e3f23ba22e5f1800f138fc46e88b9946003c4e3ee89c62e651bc4e3f23ba22e650d27f138fba2618ba11651c00e3ee8a3e2e50c0b6
  | 6, 3, 10 => 0x3c4e3ee8a7e0c50d800f138fcca2e5ad436003c4ba22e5f956065800f138fba22e650646f138bba22e6514335dc00f3f8fba1944b4746003c4e3ee88b8f8205800f138fba22e651296003c4e3ee88b97e0c9bc4ea78fba22e830d77003c4e3ee88c19450d800f13a0ba194448746f138fba22e6512d305c00f138fc8ee8a3e2e6003bfe3ee88b99450d800f12e8aa62e50c196
  | 6, 3, 11 => 0x3c4e3ee8aa62e809800f138fba2a78b9436003c4e3edcaa61150d800f138f9d62e6503e60038f8b9940f83202d800f138fbfee8aa62e6003cff138fba29f50d800f138fba2396503e6003c4e3ee8650e31d1800f138f8b9944383e6003c4e3ee88b98c50d800f138fba22e651396f138fba22e650f2255c00f138fba22e66d436003c4e3ee88ba0c04dbc4e3f2cba2d59f62e7
  | 6, 3, 12 => 0x3c4e3ee88b99750d800f138fc06e88b9946003c4e3ee889d8d50d800f12e8a7e2e50c196f138fba22e675432b5c00e3ee88ba016500b6003c4e3ee8650dd1d1800f138fba1de650746f138fba2a9845432b5c00f138fba22e6513d6003c4e3f0dba22e651bc4e3ee896e2e650d77f138fba2dca662e50dc00f4f8fba22e8317e6003c4e3e2e448ad0f9bddf138fc1ee88b9947
  | 6, 3, 13 => 0x3bbdfae88b99450d800f138fba22e650996003c4e3ee8a1a7d845800f67c4e3ee8aa60c6003c4e3ee89f62e2b5800f138dba22e651436f138fba22e6514322dc00f12e88b9ef650196003e1dfae88b9944b5800f138fcf6e88b9946003c4e3ee88b990449800f138fba2488b9946003c4e3ea98b9430f9800f138fc76e88b9946003c4e3ef4ba22e2b5bc4e3ee8b56a9861437
  | 6, 3, 14 => 0x3c4e3ee8650740a1800f138fba2275f9436003c4e3ee88b9fe651800f138fba2d38b8ad6003c4e3ee88b9430d9800f138fba22e721436f138fba22e6354335dc00f138fba2a98b91f6003c4e3ee88b994231800f138fba22e650826edf8fba22e651432b5c00f138fba22e651346003c4ba1941d061065800f138fdf6e88b9946003c4ba2a959d43065800f13a9c9ee88b9436
  | 6, 3, 15 => 0x3c4e3ee8aa6754b5800f138fba227651126003d3e3ee88b9432cd800f138fa7e2e50c3e6f138fdfae8aa62e4b5c00f12e88b97350c0f6003c4e3ee88b986449800f138fba22e58912600000f138f8b9a70f9400f138f8b99450c3c6f138fba22e7bd432b5c00f138fba221651436f138fba22e831943a1c00f12e88a99450c196003c4ef2d58b9432b5800f5b8fba22e651436
  | 6, 4, 0 => 0x3c4e3ee899e2e651800f138fba22e50c4e6003d3e3ee85f9431d1800f138fba27d8b98b6f138fba22e5f94335dc00f138fc86e88b9946f138fba22e651612b5c00e3ee88b9432b40b6f138fba22e83194205c00f12e88b98a50c196003c4e3e2e7bd940f9800f13bcc2ed58b9946003cee3ee88b9944b5800f12e8aa61850c196f138fdfae89862e651c00e3ee88ba0c3e00b6
  | 6, 4, 1 => 0x38fc2ee88b99402d800f138fba22e650876f138fba22e6511235dfc4e3f6dba22e650d77003c4e3f23ba22e2b5bc4e3ee88ba00650ad7003c4e3ee88b97e4fdbc4e3f23ba22e650ba7003c4e3d941d0610f9800f23c4e3ee8aa5436003c4e3ee88b943095800f138faa56750c3e6003c4e3f14b562e651800f138fba22e650346003c4e3ee8b729f50d800f13b2e3ee88b9fc6
  | 6, 4, 2 => 0xf138fba22e65143345c00f138fba22e831716003c4ba22e6514306d800f138f8b9943e43e6f138fba22e65143239fc4e3ee18b99450cd77f1395e3ee88b99450dfc4e3ee89f62e650c17003c4ebae88619450d800f138fba26b845946003c4e3ee88ba0a651800f138f8a99450c3e6003c4e3ee890a2e50d800f138fc4ee88b9946003c4e3ee88b9432c1bc4e3ee8aa62e50ce97
  | 6, 4, 3 => 0x3cfe3f17ba22e651800e3ee88b9d76500b6f278fba22e651432a1c00e3ee88b9945580b6f13bbdfae88b99450dc00f138fb8e2e651436003c4e3e2e629430f9800f138fc72e18b9946003c4e3ee8a3a2e50d800f138fba29f5f9436f138fba2728b9942b5c00f138faa61850c3e600000f138fba29f8057c4eb6e8b722e651437f138fbfe2e65143325c00f138fb86a9651436
  | 6, 4, 4 => 0xf138fba22e6512a379c00f138fba29fa01436003c4e3ee88b97c50dbc4e3f7eba22e650617003dde3edc89d9450dbc4e3f07ba22e650d77f138fba22e65143349c00f138fba29f651126003c4e3ee8b469f8b9800f138f8b9940f8306003c4e838fba29f50d800f138fba2a9859436003e1f138fba22e7bd800f138fba2818ba0c6003c4e3ee8aa62e499800f138fcb2e88b9126
  | 6, 4, 5 => 0x3c4e3ee88ba0c61dbc4e3ee88b994530ad7003c4e22e88b9432b5800f138fba28f8b9436003e1dfae89f62e651800f138fb922e831946003c4e3ee88b994255800f138fd12e88b9946f138fba22e651182b5c00f138fba22e5f91e6003c4ba22e5f92d065800f122e50cad0f8196003c4e3ee8650d71d1800f138fba22e6515960038fba2a98b94c02d800f12e88b9940c8196
  | 6, 4, 6 => 0xf138fba22e651123b9c00f138fba22e795946003c4e3ee88b9b95f9800f3bc4e3ee88b9ef60038fba22e5f91202d800f13a9e3ee88ba026003c4e3ee88b994481800f138fc8ee8a1e2e6003c4ba22e64143065800f138fba22e6511c6003c4e3ee899a2e651800e3ee88b9e26500b6f138fc8ee88b994305c00f138fdfb138b9946f138fba22e5f9433b9c00f138fba22e6507f6
  | 6, 4, 7 => 0xf138fba2d5aa62e831c00f13bcb562e6512a6f138fba22e651362b5c00f138f8b97e4b43e6003c48b9945583e065800f138fba0d71d0666f138fba22e5f943295c00f138f8b9940f8326f138fdfae8aa67d8b9c00f138fba2bf9f62e6003c4e3f338b9d75b1800f4f8fba22e801946003c4e3ee895a2e651800f138fba22e2cc966003c4e3ee8aa5121d1800003c4e3ee88b9fc5
  | 6, 4, 8 => 0x38fba22e71d9402d800f138fc8ea98b9086003e1dfb23ba22e651800f138fba2a950cc16003c4ba22765143065800f138fba22e7bd0e6003c4e3ee88b99416dbc4e3ee8aa62e50ccd7003c4e3f338b9432f1800f138fcb6e88b9436f138fdfae8b4ea98b9c00f12e8aa63450c196003c4e3efbba22e651800f138fba22e805946e3f7eba2dc8b97e50dc00003b7b562e651435
  | 6, 4, 9 => 0x3d9e3ee8651431e1bc4e3ee8b567d8b97e7003c4e2ee88b98d50d800f13a4ba22e5f9436003c4e82e88b99438d800f138fb919450c7460038fba22e6512a02dbc4e3efaba22e651437003c4ecae88617e50d800edf8fba2a98b9436e3f7eba2dc8b994449c00f138faa63d50c3e6003c4e3e39651430f9bc4e3ee88b9944489a7003c4e3e2e641430f9bc4e3ee88b994448a57
  | 6, 4, 10 => 0x3c4e2ee88b97e50d800f138f89d9450c3e6003c4e3ee84b4ad1d1800f138fba22e6d5946003c4ba22e6513f065800f12e8aa62e830196f138fdfb23ba2a98b9c00f138fba22e7f59460038fba24f8b99402d800f138fba1b050c666003c4e3ee8a6e728b9800f138fba194490746003c4ecae886194449800f13a0ba22e779946f138fba26b8b99435dc00f138fba18750c746
  | 6, 4, 11 => 0x3c4e3ee8abe2e651800f138fba2a98ba0060038fba22e6512d011800f138fba22e4b44d6003c4e3ee88b9432b5bc4e3ee88ba02650d77003c4e3ee88b8ad205bc4e3ee88b99450cba7003c4e3ee88b99448dbc4e3ee88b9de650ad7003c4ef2d58b9944b5bafe3ee8b722e651437003c4e3f33ba22e7bd800f138fba22e830f86003c4e3ee88b9ef3f9800f138fba22e5ed126
  | 6, 4, 12 => 0x3c4e3f0bba22e651800e3ee88b9944b40b6f138fd7ee8b562e651c00f12e8a7d9450c196003c4e3ee88b9432adbc4e3e2e65143420c97003c4e3ee896e2e5f9800f12e88619450c0e6003c4e3ee89f5002b5800f138bba22e651126003c4ba27d8b97e065bc4e3ee88b99450cc77003c4e3effba22e5bd800f138fba28f9962e6003c4cb2e88b943065800e3ee88b9943340b6
  | 6, 4, 13 => 0xf138fba22e831bb35dc00f138fba26f8b9946f13b7e3ee8aa62e50dc00f13bce3f1d8b9946f138fba22e6511f35dc000038fba22e7bc0b5f138fc8eff8b99435dc00f138fba22e649436003c4e3ee88316c1d1800f138fba2a99ca2e6003c4e3e2e6513f0f9800f138faa62e8303e6003c4e3ee88b9df651800f13b7b562e651436003c4e3ee88b99436d800f138fba1944f0746
  | 6, 4, 14 => 0x3c4e3ee88b99433d800f138fba22e650846003c4e3f2c8b9430f9bc4e3f7eba27d845947002e88b97e50c1902d800f138fc4e2e651436003c4e3ee88b9d7651bc4e3ee88b9944b4f27003c4e3ee88b994559800f138cc8ee88b9946003c4e3ee8a662e4b5800f138fba22e650266003c4e3ee89c5941d1800e3ee88b99444c0b6003c4e3ee88b9312b5800f138fba22e62d436
  | 6, 4, 15 => 0x3c4e3ee88a59450d800f138fba22e635126003c4e3ee88b9ca50d800f138fba2a98b94c6003c4c8ee88b97e065800f138fba29f50cf76003c4e3ee88b9ba651800f138fa7d9450c3e60038fc52e88b99402d800f138fba22e7fd946003c4e3ee89b62e651800f138fba22e650d66003c4ba2a950c74065800f138f9f62e5f83e6f138fdfae88ba015f9fc4e3f7eba22e735437
  | 6, 5, 0 => 0x3c4e3ee88b99415d800f678fba2225f9436003c4e3f1eba22e651800f138fba21f50cad6003c4e3ee8ae6a98b9800f138fcce2e5b12d6003c4e3f29ba22e50d800f138fba19450c4e6003c4e3ee8a1e2e50dbc4ec38fdfae89f5947003c4eaae88b9de651800f13a9ba22e5ccd76f138fba22e65143305c00e3ee88b9945240b6003c4e3ee8651391d1800ba22e651120640b6
  | 6, 5, 1 => 0x3c4e3ee88b97e449800f678fba222651126003c4ba22e83994065800e3e2e5f9430f80b6003c4e3ee88b99409d800f138fdb6e88b97e6003c4e22e88b9944b5800f138fba2a9591436003c48b9944b43e065800f138f8b99450c3d6003c4e3ee88b9e2651bc4e3f18b722e845947003c4e3ee8651431c1800f778bb722e651436f138fba22e8317e35dc00e3ee88ba0c2b40b6
  | 6, 5, 2 => 0x38f8b9944483e02d800f138fba22e6b1946003c4e3ee88b994555800f138fc8e2e5f83e6003c4e3ee18b97e50d800f138fba2518b9946003d9e3ee18899450d800f138fba27d2b4746003c4e3ee8aa62e4d9800f138f8b9940f8316003c4e3f66ba22e651800f12e88b994544196f138fdfae8a6e2e50dc00f138faa5431d03e6003c4e3ee88b9940bd800f138fc76e8650746
  | 6, 5, 3 => 0x3c4e3ee89f62e135800f138fba29f8317e6003c4e3ee88b9ef02dbc4e3f62ba2618b994700000f138fba29f4b57c4e3ee88b994448877003c4e3ee89be1f651800f13bcb567d8b9946003c4e3f37ba22e651bc4e3ee88b943304667003e1f138fba29f50d800f138fba2658b8ad6003e1dfae88b99450d800e3ee8aa62e35c0b6003c4e3ee8b32a98b9800f5f8fba222651436
  | 6, 5, 4 => 0x3c4e3ee8a722e50d800f138fba22e71d946f138fbd6e88b99450dc00f138fba22e428ad6f138fba2408b9942b5c00f12e88b97b50c196003c4e3ee8b469f651800f138fd5e1150cad6f138fdfae89d62e651c00f138fb862e651126f138fba2868b94335dc00f138fc5ee88b8ad6003c4ecb8fba22e7bd800e3ee88ba0d6740b6f138fdfae88b994439c00f138fd2ee88b8ad6
  | 6, 5, 5 => 0x3c4e3ee8a3e2e831800f138fba272845946003c4e3ee88b994289bc4e3f7eba2a98b94370038fba1432b47402d800f138fba2bf8b9436003c4ea6e88ba0c065800f3f8fba2a98b92d6003c4e3ee88b9944a9800f138fc1ee88b97e6f138fba22e83194349c00e3ee89f62e6500b6003d1e3ee88b97e50d800f13a0ba2a98b9126003c4e3ee8b4e2e135800f778fb722e635436
  | 6, 5, 6 => 0x3c4e3ee88b8a8251800f778fb722e5f9436003c4e3ee8a667d8b9800f138fba24f8b9946003c4e3f23ba0ad1d1800e3ee88b9431340b6003c4ea78fba22e801800f138fba2a38b9436f138fba2a98b9122b5c00f138fba2c28b9946003bcb562e6514302d800f13b28619450c3e6003c4e3ee8aa67550d800f138fba2608b99460038fba2d38b99402d800f138fba2a98b8e36
  | 6, 5, 7 => 0x3c4e3ee8b4e998b9800f138fba29f50cb36f138fba22e6754335dc00f13a6e3ee88ba0c6003c4e3f23ba22e135800f67c4e3ee89ad946f138fba2a98454335dfc4e3ee89ae2e650747003c4e3e2e5ed430f9800f13bcc8ed58b9946003c4e3ee88ba0c47dbc4e3f7eba26a651437003c4e3ee8aa62e375bc4e3ee89f62e650f27003c4e3ee8aa62e779800f12e896e2e650196
  | 6, 5, 8 => 0xf138fc8e2e6510835dc00f12e88b99450c176003c4e3f339f62e5b1800e3f23ba22e6500b6f138fbdee88b99450dc00f138fba26a8b9946003c4e2e2e651430f9bc4e3f7eba29f8b9437003c4e3ee88b994335800f138fba2468b8d76003c4ea78f8ba0c0f9bc4e3edcb662e651437003c4e3f6cba22e651800f778fb722e651126003c4e3ee88b9e7439800f53c4e3ee88b9ef6
  | 6, 5, 9 => 0x38fba2998b94302dbc4e3ee88b98750cad7edf8fba22e6514335dc00f138fba2a98b8286003c4e3ee88b943145800f12e88b98d50c196f137eba2d58b994449c00f138fb9a2e651436f138fb922e651432b5fc4e3f6dba2d58b9947003c4e3ee88b9944b5800f138fba22e6511b6003c4e3f148ba11651800f138fba22e734d76003c4e3ee88b9dc5f9bc4e3f7eba22e7bd947
  | 6, 5, 10 => 0xf138fdfae88a99450dfc4e3ee88b9ef50cd77003c4e3ee8650951d1800f138fc8ee8a662e6003c4e3ee887d944a9800003c4e3ee88b9ef5f138fba22e651242b5c00e3ee88899450c026003c4e3ee88b99445d800f1388ba27d8b9946003c4e3f18ba22e2b5800f138cba22e651436f13ace3ee88b99450dc00f138f96e2e6503e6003c49f62e6503e065800f138fba21350cad6
  | 6, 5, 11 => 0x3d9ba22265143065800f138fba19450c9b6f138fba22e80994209c00f138fba27d6506c6003c4ea38fba22e831bc4e3f7eba25e8b9947f138fe2ee88b9944b5c00f138fba26b8b97e6f138fdfae88b994489fc4ebb8fba2a9845437f138fba2146514335dc00f138fba2778b9946003c4e3ee88b99444dbc4e3f23ba22e650f27003c4e3ee8a3d431d1800f138fba22e6513b6
  | 6, 5, 12 => 0x3c4e3ee8a6e2e35d800e3edc8b99450c016f138fdfae88b98a50dc00f138fba22e759946003c4e3f14ba22e651bc4e3f7eba2a986143700000f138fba29f9f5400f138fccee8a7d436003c4e3ee89062e50dbc4e3edcb56a98b9437003c4e3ee88b99f50d800e3f338b96c50c0b6003c4e3f5bba22e651800f138fba22e7817e6003c4e3ee88b9ef5b1800f12e88b97e50c196
  | 6, 5, 13 => 0x3c4e3ee88ba025f9800f138fba2a950c7b600388ba22e6514302d800f12e89fe2e650196003c4e3effba22e5f9bc4e3ee88ba00650d77003c4e3f33c8e2e5b1800f138fba22e651496003c4ba22e65112041800f12e88b994448196003c4e3ee8ac6a98b98008b99450c3e0640b6003c4db6e88b994065800f138fba22e4b4666003c4e3e2e635430f9800f138fba22e50c656
  | 6, 5, 14 => 0x3c4e3e2e5f9430f9800f678f8899450c3e6f138fba22e8316c2b5c00e3ee88b99d4480b6003c4e3ee8805941d1800f1388c8ee88b9946003c4e3ee89622e651bc4e3f72ba2998b9437003c4c8e2e6503e065bc4e3f81ba22e651437003c4b862e65143065800f138fba22e6d9946003c4e3ef9ba22e651800f138fba22e830ad6f138fba22e6513c2b5c00f138f650740f8326
  | 6, 5, 15 => 0x3c4e3e2e651120f9800f1307ba22e65019600000f138fc8ee8a7d400f138fba22e6502e6f138fba22e651432c5c00f138fdb62e6503e6003c4e3ee88b9940a5bc4e3ee89f62e6509e7003c4ea6e88b9432e1bc4e3ee88b99450cde7f138fba2718b9942b5c000038fba29f50c0b5f138fba2a98b9433a1fc4e3ee89ca2e650d77003c4e3ee887d944b5800f138fcaee88b9436
  | 6, 6, 0 => 0xe9b8fba2dc8b99450dfc4e3ee88b994530d77f138fba2dc9862e651c00f138fbd2e88b9946f138fdfae88b9940c9fc4e3ee88b9944e4ad7f13a2e3ee88b99450dfc4e3ee8b72a98b92d7003c4e3ee88ba0d675800f13b2e3ee89d5946003c4e3ee88b97f50dbc4e3f18ba22e6502a7f138fba2a98b943205fc4e3f7eba22e6511d7003c4e3ee8aa62e35d800f138fba22e5f91f6
  | 6, 6, 1 => 0x3c4e3f57845944b5800f13a9e3ee88b9de6f138fba27d8b99427dfc4e3efdba22e651437003c4e3ee8830f81d1800f138fc66e88b9946003c4e3ef6ba22e50d800f138fba27d8b9946003c4e3ee88b8d22b5800f138fba28696e2e6003ddb722e65143065800f138fba2a98b84a60038fba22e7bd1202d800003c4e22e8aa5435003c4e3f0fba22e651bc4e3f7eba22e5f92d7
  | 6, 6, 2 => 0xf138fba24f65143315c00f138fba22e50c4d6003c4e3ee88b9d2651800f138fba22e650da6003c4ef2d58b99450d800f138fc1e2e6503e6f138fc76e88b9942b5c00f138fba2d38b9946003c4e3ee88b9a750dbc4e3ee8b566b8b9947003c4e3ee8a7e2e35dbc4e3f7eba22e641437003c4e3ee850cad1d1800f12e88b994558126f138fba22e83194305c00f138fc76dc8b9946
  | 6, 6, 3 => 0x3c4e3ee89e227651800edf8fba22e5ed436003c4e3ee88b943311800e3ee88b9942040b6f138fd32e88b99450dfc4e3ee88b9944d8d77003c4e3ee88e62e651800f138fba2a959cd76003c4e3ee88ba227bd800f138fba2b58b9946003c8e3ee8651431c5bc4e3f8bba27d8b9947003c4e3f0bba1941d1800e3ee86512d1d00b6003c4e3ee88b9bb2b5800f138fba2d18b97e6
  | 6, 6, 4 => 0x3e1dfae88ba0c651800f138fba22e651506003c4e3f5aba22e651800f86e88b99450c1d6f138fdfae889d9450dc00f138fb92a98b94360038fba27d6510002dbc4e537eba22e651437003c4e3e2e651580f9800f138fba2a996e116003c4e3ee89f62e199800f138fba22a650d76003c4e3f69ba22e651800f13b2e3ee8a7d4360038fba22e6514302d800f138fba29f50c0b6
  | 6, 6, 5 => 0x3b7e3ee88b99449dbc4e82e88b994448d77003c4e3ee8aa61835d800f6b8fba2718b99460038fba22e6514b02d800f138fba2638b9946003c4e3ee88b9d5651800f12e89ae2e650196003c4e3ee8a362e50d800f138fba22e650536003c4e3ee875d941d1800f138fba22e50cc36003c4e3ee8651561d1800f138fc8ee88b9946003c4e3ee88b94329d800f138fba22e50c4c6
  | 6, 6, 6 => 0x3c4e3f6bba22e651800f138fba19450c736003c4e3ee859d43135800f138fba22e791436003c4e3ee89f61f651800f1f8f8b99450c3b6003d9e3ee8aa69950dbc4e3ee88b99450cf270038fba22e5f94c02dbcfe3ee88b9944b4d77003c4e3ee8b2ea98b9800f138fba22e628d76003c4e3ee8a662e50d800f138fba22e76d946003c4e3ee8aa62e491800f138f8b9944bc3e6
  | 6, 6, 7 => 0x3c4e3ee88b9122cd800f138fba22e819946003c4ba22e35cad065800f12e88ba02650196002e88b99d50c1902dbc4e3f7eba22e6513f7f138fdfae8aa62e831c00e3ee88b9431980b6003c4e3ee8869432b5800f138fba22e74d946003c4e3ee88b994261800f12ffba22e650196f138fe2f23ba22e651c00f138fba22e650d56003c4e3ee8a1a2e449800f138fba2618b8ad6
  | 6, 6, 8 => 0x3c4e3ee886143135bc4e3f7ecb2e88b9437003c4e3ee89ba2e651bc4e3ee8a7d7e50cad7003c48b99450c3e065800f138fba2a98b93c6003c4e3ee88ba07651800f138f9ae2e6503e6f138fba2dcaa67d8b9c00f138fba17e448746003c4e3f23ba22e199800f138fba22e651456003c4e3f338b96c50d800f13bcb561f651436f138fba22e7799435dc00f138fba1e2650746
  | 6, 6, 9 => 0xf138fba22e5f943335c00f138fba22e8300f6003c4e3eff8b9940f9800f12e88b99447c196003c4e3f579f611651800f12e88b994548196003e1dfae8651431d1800f138fb922a651436e3ee88b9944b4d7349fc4e3ee8b72d3aa62e7f138fdfae8a7d9450dc00e3ee887d9450c0b6f138fba22e650e80c9c00f1388ba22e651436f138fdfae89f62e5f9fc4e3f7eba22e79d947
  | 6, 6, 10 => 0xf138fba28f8b9432b5c00f138fba22e808f76003c4e3ee871d941d1bc4e3ee88b9942b495700000f138fba29f50d400f138fba22e6f1946003c4e3e2e35cad0f9800f138fba22e675126003c4e3f238b97e421800f138f8ba026503e60038f8b99d50c3e02dbc4e3f87ba22e651437003c4e3ee8aa6718b9800003c4e3ee88b9e75003c4e3f23ba21f651800f138fba2a9845126
  | 6, 6, 11 => 0x3c4e3f238b9d0651800f138fba2a98b9396003c4e3ee8b3a2e651800f138fba22e640d76003c4e3ee8a522e50d800e3ee89962e6500b6003c4e3ee8a661850d800f138fba29f5b1436003c4ea6e88b9de50d800f138fba1944a8746003c4e3ee88b8ad185800e3ee89f5941d00b6003c4e3ee88b9ef0f9bc4e3ee88b994448cd7003c4e3f3dc8ee88b9800edf8fba22e5f9436
  | 6, 6, 12 => 0x3c4e3ee893d941d1800f12e88ba0c5f81960038fba22e6714302d800f138fd22e88b9946f138fdfb23ba22e5f9c00f13adba22e6514360038fd5e116514302dbc4e3ee88b99450ca67003c4e3ee88b9ef065800f138fba22e6505960038fc5ee88b99402d800e3f4bba22e6500b6003c4e3ee88b9d8449bb9e3f7eb722e651437003b7e3ee88b994449bc4e3f23ba2dcaa62e7
  | 6, 6, 13 => 0xf138fdfb528b99450dc00f138fba2cb8b9436f138fba22e65143279c00f138fba22e8017e6f138fba22e805942b5c00f138fba27d8f5946003c4e3f1dba2a98b9800f138fc56e88b9946f138fba22e65143399fd9f138fba2a950cd77003c4e3ee8b86a950d800f138fd5f23845946003c4e3ee89e62e651800f138fba22e7bd126f138fba22e60d4335dc00f138f8b99447c3e6
  | 6, 6, 14 => 0xf138fbe22e6514327dc00f138fb8a7d8b9946003c4e3ee89f5943b9800f138fba22e6c8d76003c4e3ee8a7d6650d800f138fdf6e8aa62e60038fc8ee86507402d800f138fba2468b8956003c4e3f2f8b96c50d800f138fba22e7bcf86003d3e3ee8a7d7e50dbc4e3ee88b99450c117003c4e3ee889d9435d800f138fba194334746003c4e3ee8b028f8b9800f138fd1ae88b9946
  | 6, 6, 15 => 0x3c4e3ee8651171d1800ba22e6514c0640b6003c4e3f57651431f5800f138fba22e651436003c4e3ee88b994205bc4e3ee8b56a9845437003c4e3f4bcce2e5b1800f12e8a1a2e50c196003c4ba22e65143069800f138fba2728b97e6003d9e3ee89ca22651800f138f8ba0c5f83e6003c4e3ef2651431b1800f138fba275889946003c4e3ee88b994551800f138fba1944b4746
  | 6, 7, 0 => 0x3c4e3ee8a9e2a50d800f138fba22e5bcd76f138fba2a98ba0c205c00f138fcaae88b9436f138fdfae88b97b50dc00f138fb922e641436003c4e3ee89f594401800f13b2ba19450c7b6003c4e3ee88b9b4651800f138fba24a8b9946003c4ec2e88619450d800f138fba2bf9862e6003c4ba22e50cb3065800003c4e3ee87bc745f138fba22e6514323dc00f138fba22e448a86
  | 6, 7, 1 => 0x3c4e3ee88b97e531800f138fba22e679436f138fe2ee88b99450dc00f138fba25a8b9946003c4e3ee88b98a4e5bc4e2f7eba22e651437003c4e3f14ba1941d1bc4e3ee8a66818b9437f13a9e3f7eba22e831c00f138fc8e2e650e86003c4e3ee88b99452dbc4edf8fba22e651127f138fba22e71d94241c00f138fba2526512d6003c4e3ee89662e651800f12e85f9431d0196
  | 6, 7, 2 => 0x38f8b9945303e02d800f12e8aa61150c196003c4eeed58b99450d800f1390ba22e651436003c4e3ee8a7d9435d800f138fcce818b9436003c4e3ee88b9944c5800f138fa1a2e50c3e6003c4ba19444874065800f138fcb2e88b8d76003c4e3ee84b474199bc4e3ee8aa62e448d77003c4e3ee89c611651800f138fba1431d06560038fc62e88b99402d800f1391ba22e651436
  | 6, 7, 3 => 0x3c4ef2d58ba0c651800f13a9ba22e789736f138fba2dca6e2e50dc00ed38fba22e651436003c4e3f32ba29f50d800f138fba29f889436003c4e3e2e50cb30f9800f138fd0ee88b9946003c4e3ee88b97e20d800f138fc8ed78b9946003c4ba22e67543065bc4e3f7eba25b8b9947003c4e3f1aba22e651800f138fba20c2b4746003c4e3ee88b943199bc4e3f0bba22e650ad7
  | 6, 7, 4 => 0xf138fba2a98b943349c00f138fba21f651436f138fb922e6514335dfc4e3ee88b9d7650ad7003b7ba22e65143065bc4e3f07ba22e845947f138fba22e651562b5c00f138fba22e5f9366003c4e3ee88b9940cd800f138fba22e725436003c4c8e2e65108065800f138fda2e88b9946003c4e3d7e50c740f9800f138fb8ea98b9436003c4e3ee88ba0c135bc4e3ee89f661845947
  | 6, 7, 5 => 0x3c4e3ea9845430f9800f138fba26b8b9ef6003c4e3ee8aa62e255bc4e9f8fdfae88ba0c7f138fdfae88b98d50dc00f138fdbae88b9436003c4e3ee8aa4d71d1bc4e3ee8b72758b9947003c4e3ee8a6a2e50d800f138fba22e50cb46003c4e3d94448740f9bc4e3ee88b98750cd77003c4e3ee88ba04651800f138fba22e6510160038fba22e8319402d800e3ee88b97e35c0b6
  | 6, 7, 6 => 0x3c4e3ee8a662e831800f138fba22e651286003c4e3ee88b994501bc4e3ee88b9b9651437003c4e5ae88b943295800f13a0ba22e5f9126f138fba2d59ca2e651c00f138fcfb2cba22e6003c4e3ee89f6112b5800f138f8b99d50c3e6003c4e3ee88b99417dbc4e3ee88b99450ced7003c4ba22e7bd43065bc4e3ee88b994490d77003c4e3f3dba22e50d800f138fb922e6513f6
  | 6, 7, 7 => 0x3c4e3f4bba22e651800f12e88ba00650196003b7e3e2e651430f9bc4e3ee886211651127003c4e3f6d9522e651800f138fba22e5f8e36003c4e3effba214651800f138fba2658b9946f138fdfae88b97e50dfc4e3ee88b9e2650ad7003c4e3ee89562e651800f138fba2276513c6f138fba22e831943c9c00f138fba27d650746003cfe3ee88b97e4b5bc4e3ee8b72a98b9437
  | 6, 7, 8 => 0xf138fba22e6513c35dc00f138fba22e2b4556003c4e3ee88b97e375800f138fba22e7797e6f138fdfae88b994449c00f138fba22e671436003c4e3ee850c74135bc4e3f7edb6e88b9947003c4e3ee88b994429800f12e88b9944b8196003c4e3f578459450d800f13bcb559450c746003c4e3ea98b83e0c9800f138fc5ee88b9946003c4e3ee8b4d941d1bc4e3ee88b97e448ad7
  | 6, 7, 9 => 0x3c4ba2728b994065800f122e831940f8196003c4e3ee88b9ef419bc4e3ee8b729f8b9437f138fdfae18b99450dc00f138fba2d38b9056003c4e3e2e6503e0dd800f138fba22e2b4936003c4ecae88619435d800e3ee88b9943480b6003c4ba22e50ca8065800f138fba2a98ba016003c4e3f2e8b99450d800f138f8b9a950c3e6003c4e3e2e7bd430f9800f138fcce2e8316c6
  | 6, 7, 10 => 0x3c4e3f23ba1941d1800f138fba22e650d96f138fba2718b99435dfc4e3ee88b9c7650ad7f137ec8f07ba22e651c00f138fd8ae88b9946003c4e3ee88b94321d800f138fba22e5ecd76003c4e3ee88b9ef47d800f138fba27d1d0666003c4e3ee88b994115800f138fba22e651306003c4e22e88ba0c651bc4e3ee88ba0c5b0d77003c4e3ee88b97950d800e3ee8651431d00b6
  | 6, 7, 11 => 0x3c4e3ee89d62e2b5800f138fba29950c746f138fba22e651431f9c00f138bba22e650d76003cbe3ee88b9944b5bc4ea78fba22e830817003c4ea6e88b9734b5800f138fba22b651436003c4e3ee88b90e2b5800f138fba62e651436f138fba22e6512a2b5c00f138fba29f50c3e6003c4e3ee88b97e0a1800f138fc8ee8881946003c4e3e2e801940f9800e3ee88b9bb6500b6
  | 6, 7, 12 => 0x3c4e3ee88b9e7449800f13a9ba22e831de6003c4ba22e65153065800f138fba29f50c196f138fba22e6513935dc00f138f8b9432a03e6003c4ba22e6514c065800f138fba22e6c5946003c4e3ee89f615651bc4e3ee88b9942b4a27003c4e3f36ba22e651800003c4e3ee8a7e0c5f138fba22e8059420dc00f138fba29f8ba016f138fdfb07ba22e651fc4e3f1dba22e861947
  | 6, 7, 13 => 0xf138fc76e88b99435dc00f138fba28f845436003c4e3f23ba074199800f438fba22e5f9436003c4e3ee28b99450d800e3ee88b99d5300b6f138fba2a98b94331dc00f138fba213651436003c4ba22e2b495065800f138fccd6c50c746003c4e3ee8abea98b9800f138fba29f50d1260038fba1431d06602d800f138fd96e88b9946003c4e3e728b9940f9bc4e3ee88b994490df7
  | 6, 7, 14 => 0x3c4e22e8651431d1800e3ee89862e6500b6003c4e3ee8a7d433e1800f138fba22e829906003c4e3ee89d22e651800f138fc4e2e6510e6f138fb72d58b994449c00f138fba22e8056b6003c4e3ee89ce2e651800f119450c740f8196003c4e3f0bba2a98b9800e3ee8aa62e4b40b6003c4e3ee88b99422d800f138fbf2e88b9946003d3e3ee88b97e449800f138fc62e88b9946
  | 6, 7, 15 => 0x3c4e3ee88b994161800f138fcca2e5b1436002e88b99435c1902d800f138fba22e634d76003c4ecae886194491800f138aba22e651436003c4e3ee8a459450d800f138f8b9945303e6f138fba22e6512d2b5c00f138fd2e2e741946003c4e3edb8b99450d800f12e88b9944d8196003c4e3ee88b9c5651bc4e3ee88b99450caa7003c4c96e88b994065800f138fba22e621436
  | 6, 8, 0 => 0x3c4e3ee82b474185bc4e3ee89ca2e650577003d7f138fba2a950d800f67c4e3ee1aa5436003c4e3ee88b994361800f138f8b8ad2543e6003c4e3ee8aa62e75d800f138fba19450c756003c4e3ee88b9ef2b5800f138fba2a98b9566f138fba22e5f9433a1c00f138fba22e650606003d9f138fba2a9449800f138fdc6e88b9436f138fba2a98b9121d1c00f138fba22e795436
  | 6, 8, 1 => 0x3c4ba22e650e3065800f138f8b9944d83e6f138fdfae88b9e0651c00f138fba22a50cad6003c4ed78fba29f50d800f138f8b96c50c246f138fba2a98b943305fc4e3f14ba22e650ad7f138fdfae89ae2e651fc4e3ee88b97e50c817003c4e3e3a651430f9800f138fba22e831946003c4e3ee88b97e35d800f3ee88b9944b4196003d9e3ee88899435dbc4e3ee88b994448e87
  | 6, 8, 2 => 0x3c4e3ee88ba0c6adbc4e3f7ed3ae8651437003c4ba22e650dd065800f138fba1ef448746003c4ba22e77994065800f877eba22e6510e6003c4e3ee8aa62e789bc4e3ee898611651437f138fba22e65112205fc4e3ee88b9944d8db70038f8b99435c3e02d800f138fba22e50cfb6003c4e3ee88b9cc4b5800f138fba2a88b9436003c4e3ee88b9ef421800f138bba22e651116
  | 6, 8, 3 => 0x3c4e3ee89922e651800f138fba22e7352d6003c4e3f74a062e50d800f138fba2a983d436003c4e822e651120f9bc4e3ee88b9944b4c97003c4ea78fba22e805800f138fbfe2e650c96f138fdfae88ba02651c00f13a9ba27d8b9736003c4e3ee88b994345800f138fba22e6508e6003c4e3ee18b99435d800e3ee88b9941840b6003c4e3ee891a2e4b5bc4e3f8bba22e831947
  | 6, 8, 4 => 0x3c4ba22e65028065800f138fba22e650d26003c4e3ee8ad22e651bc4e3f7eba2a98b90e7f138fc62e8b72a98b9c00f138f8b99438c3e6003c4e3ee89ee2e651800f877eba2a98b9436003c4e3ee89ad943f9800f138f8e5940f8326003c4e3ee8a7d43139800f138bba22e6513c6003c4e3ee88ba0c199bc4e3ee8a7d7e50cd77003cfe3e2e6512d0f9800f138f8b9944583e6
  | 6, 8, 5 => 0x3c4e3ee88b98f50dbc4e3ee88b994448c570038fba22e6514c4b5bc4e3f7eba22e6511f7003c4e3e2e650dd0f9800f138fba19450c746003c4e3ee88b99407dbc2edf8fba22e651437003c4e3e2e779940f9800f138fba22e8096c6003c4e3ee8aa62e71d800f138fba194204746f138fba22e651432d5c00f3b8fba22e6510e6003c4e3ee86bd7e50dbc4dfb07ba22e651437
  | 6, 8, 6 => 0xf138fba27d8b9942b5c00f13a9c8ee88b9736003dde3edc8b99435d800f138fba22e6ed946003c4e3ee88b8ad251bc4e3f7eba26a6510e7003c4e3ee8aa62e4a9bc4e3ee8a3e2e50cd77003c4e3ee887e0c651800e3ee8aa67d8b80b6f138fbd2e88b9942b5fc4e3ee88b99435c957003c4e3ee48b97e50dbc4e3ee88b99450ce07003c4e3ee88819450d800ea6e88b97350c0b6
  | 6, 8, 7 => 0x3c4e3efeba22e651800f138fba22e6353c6003c6ba22e65143059bc4e3ee8b4e2e650ad7003c4e3ee89499450d800f12e88b9562b4196003c4e3ee8aa64f8b9800f138fba27d891946003c4e3ee8aa543009800f138fba22e61d126003c4e3ee88b8ad0c9800f138fb922e6511260038fba2d3aa62e02d800f138fba22e5f9246003d3ba22e5f943065800f138fba29b8b92d6
  | 6, 8, 8 => 0x3c4e3f578460c651800f737eba22e651436003c4e3ee8aa62e335bc4e3ee88ba01650d77003e1dfae88a99450d800f138fba2326514360038fba2aa8b94302d800f138fba1431d0666003d9f12e8aa543065800f138f8b9a76503e6f138fdfb04ba22e651fc4e3f7eba22e8317e7f138fe0ee88b99450dc00f13b1ba218651436003c4e3e2e6503e0a1bc4e3ee8b72a98ba0c7
  | 6, 8, 9 => 0x3c4e3ee89862e651bc4e3f23ba22e650ad7003c4dfae89862e651bc4e3ee8b56a98b9127003c4e3efaba22e651800f138fba2a98b92d600000f138f8e5940f9400f078fba22e651436003c4e3ee88b9fe5ed800f138fba22e5f93c6003d3e3e2e5f9430f9800e3f23ba2a98b80b6003c4e3ee89f5943f5800f138fba22e6754c6f13b8e3ee88b99450dc00f138fba2a971d676
  | 6, 8, 10 => 0x3d9f138faa5430f9800f138fba22750cad6003c4e3ee89a9944b5800f4fc4e3ee88b9ef6003c4e3ee89c62e5f9bc4e3ee89f62e650c97003c4e3ee88b9943e9bc4e3ee8a662e50cad7003c4ba22e650d7065800f138fba19450c766003c4e3ee89f6468b9800f138fba22e2b49e60038fba20c6507402dbc4e3ee88b99450cb07003c4e3ee88699450d800f138fd5611651436
  | 6, 8, 11 => 0x3c4ea78fba22e789bc4e3ee88ba0c3e0d770038fba22e674d702d800f138fc52e8aa62e6003c4e3ee8a7e2e4b5800f138fba29fa29436f138fba22e831941f9fc4e3ee88b99450c907003c4e3ee8b4e2e5a5800f138fba29f805946003c4e3ee88b98050d800e3ee88b9945200b6f638fdfae88b99450dc00f138fba1941d05f6f138fdfae8a1a2e50dc00f138fba27d8b9cd6
  | 6, 8, 12 => 0x3c4e3ee88b9fc491800f138fd2ee8650746f138fba22e6509a255c00e3ee891a2e50c0b6f138fc5f07ba22e651fc4e3ee88b994294957f138fe16e88b99450dc00f138fba2d1a7d436003c4ba2a98b912065800f138fba265650746f138fcce2e5b1432b5c00e2ee8b722e651436003c4e3ee88b97e4e5800f138fba22e719946003d9e3ee8889944e5bc4e3ee88b99450cb67
  | 6, 8, 13 => 0x3c4e3ee88a9944b5bc4e3f7eba2a9845437003c4e3ee8a6e7d8b9800f138fc8ee891a2e6f138fc2ee88b99435dc00e3ee88ba015f80b6f1388ba22e651432b5c00e3ee88b99450c0a60038fba22e7354302d800f138fba2b78b99460038fba27d8459402d800f138fba22e4fcad6003c4e3e2e650d70f9800f138fba2a959d2d6003c4ea38fba29f50d800f138fc5ee8650746
  | 6, 8, 14 => 0x3c4e3ee8aa6184b5bc4e3ee88ba0c6ec817003c4e3ee8651301d1bc4e66e88b99450ccd7003dde3edc8b9944f1800f13b2ba28f861436003c4e3ee88b9c3651800f138fc8ee88b9cd6003c4e3ee88b9944b1bc4e3f7eba22e675437003c4e3ee18b9944e5800f138fc76e88b97e6003c4e3ee88b98150d800f138fba22e650616003c4e3ee88ba0c255bc4e3f23ba22e650c97
  | 6, 8, 15 => 0xedf8fdfae88b99450dc00f138fcb30bba22e60038fba22e6505502d800e3eeb8b99450c086f138fba22e75d9435dc00f12e88b98750c196003e1dfae88b99050dbc4e3ee88b994558d77003c4e3ea98b9120f9bc4ec38fdfae8aa543700000f138fc4e2e651400f138fba22e6292d6f13b9e3f7ec8e2e651c00f12e48b99450c196003c4e3ee88b9fc651800f138fba29f50cad6
  | 6, 9, 0 => 0x3c4ba22e4b4ad065800f13a9ba22e5cd436003c4e3ee8a7d43421800f138fba27d6507d6003c4e3ee88b994389800f138fba27d93d946f138fc16e8b722e651fc4e3ed5aa6818b94370038fba29b8b94302d800e3f8bb722e651436003d3e3ee8a662e50d800f13a0ba22e7bd126003c4e3ee88ba03651800f12e88b994490196003c4e3ee8a5a2e50d800f138fba22e650396
  | 6, 9, 1 => 0x38fba22e6510e02d800f138fc32e88b9946f138fba22e7899435dc00f138fba22e6502a6003b7e3ee88b97850d800f138fba22e615436f138fba22e7bd122b5fc4e3ee8b56718b9947003c4e3f23ba29b8b9bc4ea78fba2dc8ba0c7f138fba22e8317e205c00f138fba22e7bce36003c4e3ee88b9ef6f9800f138fba22e198616003c4e3ee8aa67d8b9bc4e3f7eba22e7bd437
  | 6, 9, 2 => 0x3c4e3eff8b9940a1800f138fb8622651436003c4e3e2e651240f9800f12e88b9944f0196f138fdfae88ba00651c00f138fc62e8650746f138fba22e65143175fc4e3ee88b97e448d770038fba22e448ad02d800f138f8b98750c3e6f13a8dfae88b99450dc00f13bcb56a98b94360038fba2758b99402d800f138fba22e7bdde6003c4e3ee8b4ea98b9800f77c4e3ee88b9ef6
  | 6, 9, 3 => 0x3e1dfae88b9944fd800f12e89c62e650196f138fba22e651432b5c00f138fba1941d0606003c4e3ee89f5bf651800f138fba2868b8d76003c4e3ee88b994509800f138f8459450c206003c4ba22e8316c065800f138fba2aa8b9436f13a3e3ee88b99450dc00f138f8b92d2b43e6f877eba22e6514335dc00e3ee8aa62e50c0b6003c4e3ee8a7e7d8b9bcae3ee88b99450cd27
  | 6, 9, 4 => 0xf138fba22e5f943349c00f138fba2d36fd946003c4ecae8861432b5800f138fba22e6b9946f138fba22e651432adc00f138fba29f5f9126003c4e3ee8651431e5800f138fba22e8016c6003c4e3ee88b9904b5800f138fba29687d436003c4e3ee88b9944dd800f138fba22e35cb36003c4e3ee8aa67d59dbc4e3ee88b9c7650d77003c4e3f23ba2a98b9bc4e3f7eba2728b9947
  | 6, 9, 5 => 0xf138fba2a99d5400f12e88ba0c064136003c4e3ee88b97e255800f138f8b99450c406003c4e3ee8b622e831800f138fba2d3aa5676003c4e3ee88b9f4651800f138f8b9944f03e6003c4e3ee8831941d1800f138fba27d8a9946003c4e3ee85f8d71d1800003c4e3ee8afe2e5f138fe2edc8b99450dfc4e3ee8aa62e50cf27f138fba22e6512a35dc00f138fd2ae88b9946
  | 6, 9, 6 => 0x3c4e3ee89f62e629800f138fba22e711946003c4e3ee88ba0c415bc4e3f7eba22e6514c7003c4e3e2e8316c0f9800f138fba2a99f6186003c4e3ee88b994521800e3ee88b9ef6500b6003c4e3ee850cfb1d1800f138fba22e651416003c4e6b8fba22e831bc4e3ee88b994448d270038fba29f8b94302d800f138fba2828b9436003c4ba22e65139065800f138fba22e7bd676
  | 6, 9, 7 => 0x3c4e3ee889d944b5800e3ee8650741840b6003c4e2ee88b9432b5800f138fba22e82d9460038fba2a959d4302d800f138fba22e808f86f138fba22e50cad199c00f138fba22e731436003c4e3e718b9940f9800f138fba2a9844d76003c4e3ee8a3e2e449bc4e3f7eba22e651577003c4e3f23ba29f8b9800f138fdfae89a9946003c4e3e2e6ad430d5bc4e3ee88b9944c4ad7
  | 6, 9, 8 => 0x3c4ba27d8b8ad065800f138fba22e650216003c4e22e8aa62e50d800f138fc8ee8aa5676003c4e3ee891a2e50d800f138f8b97e0f8326f138fba2e49f62e651c00e3ee88a99450c0b6003c4aa62e50c3e065800f131dba22e650196003c4e3ee88ba187bd800f138fba2438b9436003c4e3ee8b022e651800f138fba2d3aa6186003c4e3ee88b9e55f9800f138fba22e674d76
  | 6, 9, 9 => 0xf138fc52e88ba18651fc4e3ee887d9450cad7003c4ba23465143051800edf8fba22e650d76003c4e3f23ba22a651bc4e3ee88b9944b4d77003c4e3ee88ba015f9800f138fba22e7bde46003c4e3ee88b9cd50d800f138f8b9944e43e6003c4e3ee89f611651800f138fba25b8b8ad6003c4e3ee88cd9450dbc4e3ee88b99450cc97003c4e3ee883074199bc4e3ee88b99450cd37
  | 6, 9, 10 => 0x3c4e3ee884543135800f138fba22e7bcd76003c4ec38fba27d651800f138fc8ee8aa6186003d3f138fba29f50dbc4e3ee8aa62e2b4957003c4e3ee86515e185800f138fba19450c726003c4e3ee8b4e11651800f138fba27d7350060038fba22e6294302d800f138fba194348746f138fdfae88b9944d9c00f138fba2a950c6c60038fba2a98614302dbc4e3ee88b9cd50c8f7
  | 6, 9, 11 => 0xe3f7ecc2e88b99450dfc4e3ee89962e650ad7f138fc52e88b99435dc00f138fba22e650936003c4e3ee891943135bc4e3f7eba21d651437003c4e3e7d8b8ad0f9800f138fcb2e88b92d6003c4e3ee88b994155800f138fba1bb650746002e88b9432b41902dbc4e3f07ba2dc8b9947003c4e3ee88b99850d800f138fc762e6503e6003c4e3ee88519435d800f138fc8ee88b98a6
  | 6, 9, 12 => 0x3c4e3f57ba22e7bdbc4e3ee8b568f8b9437003c4e3ee8a422e50d800f138fba27d8b9906f138fba22e6510a2b5c00f138fba2c38b9946f138fc5ee88b9942b5c00f138fba22e50c696f138fba22e80194205fc4e3f4bba22e650ad7003c4e3ee88b9a70c9800f1323ba22e2b4196003c4ea78fba2d38b9800f138fba29b8b9436003c4e3ee8a7d944b5bc4e3ee88b99450cf37
  | 6, 9, 13 => 0x3c4ba29f5f943065bc4e3ee8b72848b9437f138fba22e65143351c00f138fba2758b99460038fba22e6503202dbc4e3ee88b99450c8d7e3f7ec8f17ba22e651fc4e3ee88b99450ccb7003c4e3ee88b9944ad800f138fba22e6510e6003c4e3e2e651080a1bc4e3f7eba22e779947003c4e3ee88b8d72a1800f138fba299845436f138fba22e65143341c00f678fba22250cad6
  | 6, 9, 14 => 0x3c4e3ee18b9432b5800f138fba22d651436003c4e3ee8985941d1800f4f8fba22e5f9366003c4e3ee88b9944e9bd9edf8fba22e651437003c4e3ee8aa52d1d1bc4e3ee88b9944b4ee7003c4e3ee88b994379800f1388ba22e629436003c4e3f0bba22e5f9800e3ee88b97e4b40b6002e88b9945581902d800f138fba22e448ad60038f8b9432b43e02d800f138fdb6e88b8ad6
  | 6, 9, 15 => 0x3c4ba28f8b943065800f138fba2a99f5006003c4ba22e65095065800f138fba22e7796c6f138fba2a98b94327dc00f138fba1943e8746003c4ba19435c74065800f138fba22e5ed2a6f138fb72818b99450dc00f138fba288651436003c4e3ee8aa62e50d800f138fba27d89d9460038fba27e8b99402d800e3ee88b99050c0b6003c4e3ee8aa62e205800f138fc8e2e2b43e6
  | 6, 10, 0 => 0xf138fba27d8b99435dc00f138fbf6e88b9946003c4e3f1bba22e651800f138fd92e88b9946003c4e3e9f5f9430f9bc4e3ee8b726b8b9947003c4e3ee89a99450d800f138fba22e650626f138fba22e6512d295c00f138fba22e580ad6003c4e3ee8b2e2e7bd800f138fc8ee88b9906003c4e3ee88b9d75f9bc4e3f7eba22e79d437003c4e3ee88b99150d800f138fba22e5f9566
  | 6, 10, 1 => 0x3c4e3ee8a6e1850d800f138fba17e50c4e6003d2e3ee88b97e50d800003c4e3ee88b9a75003c4e3ee897e2e651bc4e3ee884d9450cad7003ddf138fba29f50d800f13a9ba22e831736f138fba22e5f943305c00f138fc4e2e651126003c4e3ee88b994259800dfae8b922e651436f138fe2ee8aa62e50dc00f138fba22e7bd006003c4e3f07ba22e2b5b8fdfae8b722e6512d7
  | 6, 10, 2 => 0xf138fba22e65112305c00f138fba22e7897e6003c4e3ee88b99451d800f138f650d71d03e6003c4e3ee88b9ef651800f138f8b9945643e6003c48b9940f832065800f138fba27a8b9946003c4e3ee893d94315800f13b2ba2186512d6f137ec8ee88ba18651fc4e3f18ba22e650ad70038fba2276514302dbc4e3ee8b4e2e650d77f138fba22e6514320dc00f138fba29f8b9436
  | 6, 10, 3 => 0x3c4e3ee88b97b4b5800f138fba1941d0616f67c4e3f7eba2a950dc00f138fcb2e89f62e6003c4e3ee8aa56750d800f13a9ba28b8b9436003c4ba22e80594065800e3ee88b9944540b6f138fba28ba062e50dc00f138fc8ee889d946003b4e3ee8aa62e50d800f138fa3e2e50c3e6003c4e3e2e650950f9800f778fb722e50cad6003c4e3ee88b99408d800f12ec8b99450c156
  | 6, 10, 4 => 0x3c4e3f4bba22e5c1800f138fba25e8b99460038fba22e6513f02d800e3ee8aa62e8300b6003c4e2ee88b9944b5800f138fba22e651226003e1dfae88b97e50d800f13bccb2d58b9436003c4e3ee8aa61f50d800f138fba22e651096003c4e3ee88a99450d800f137eba22a651436003c4e3ee88b9b3651800f138fba29f9f5946003c4e3ee8605431d1bc4e3f7ec26e88b9947
  | 6, 10, 5 => 0x38fcb2e88b94302d800f138fba29f59d436003e1dfae88b994449800f138fba22e71d7e6003c4e3ee88b98a50d800f138fba2d1a7d7e6f138fba2998b94335dc00e3f7eb922e651436003d8e3ee88899450dbc4e3ee88ba0c650ad7003c4e3ee8aa61850d800f137eba2a9861436f138fdfae88b97e439fc4e3f23ba22e650d77003c4e3ee88b9943e5800f138fc8ee88b98e6
  | 6, 10, 6 => 0x3c4e3ee88b994485800f12e88ba0c3e0196003c4e3ee88b994331800f138fba22e804f76003c4e3ee81d066185800f138fba2a99f47460038fba29f6514302d800f138fba22e650306f138fba27d8b9943b9c00f138fba22e6dd946003c4e3ee88b97e4a9800f13a9ba17350c7460038fba27d8b97e02d800f138f8ba016503e60038fba22e6511402d800003c4e3ee88b9e45
  | 6, 10, 7 => 0x3c4e3ee88b9ef1d1800f138fba22e815946003c4e3f17ba2a98b9800f138fd26e88b9946003c4e3ee8b4ea91d1800f138fc8ee8a7d946003c4e3f4bba2a98b9bc4e3f338b96c50cd77003c4e3ee8aa56550d800e3f24ba22e6500b6003c4ba22e50cad065bc4e3ee88b9de650817003c4e3f2cc8ee88b9800f138fba2a99962e6003d7e3edc8b99450d800f138fba26b8b8ad6
  | 6, 10, 8 => 0x3cfe3ee88ba00651bc4e22e88b99450cd77f138fba27d8b994295c00f138fbfee88b8ad6f138fba22e6512d209c00f138fcd2e88b9946003c4c2ee88b994065800ba22e6512d0640b6003c4e3ee88b98d4b5800f138fba29fa65436003c4e3ee891943269bc4e3f7eba2a98b9127003c4e3ee88ba003e1800f138fba24f8b97e6003c4e3ee8a7e1850d800f138fd5ea9845436
  | 6, 10, 9 => 0x3c4e6ae88b994449bc4e3ef6ba22e651437003c4e3ee891a2e831800f138fba22e5f8cd6003c4e3ee88b9432b1800e3ee8aa5431d00b6003c4e3ee8aa62550d800f138fba22e6511d6f138fba22e50cee311f8fdfae8b727d8b9947003c4e3ee88b994251800f138fba22e650ce6003c4e22e8aa59450d800f138fba22e808ad6e3f7ec5ee88b99450dc00f138fd76e88b9946
  | 6, 10, 10 => 0x3c4e3ee88b97e4b5800f12e88b994558196003d9e3ee8889944b5800f138fc8ee8aa4746003c4e3ee88ba0c735800f138f8b9432b43e6f138fc8ee88b9943b9c00f778fc5ee88b9946003c4e3ee88b943149800f138fba22e6503260038fc8ee88b97e02dbc4e3ee88ba0c650c97003c4e3ee88ba0c5a5800f138f8ba0c3e03e6003c4ea78fba22e205800f138fba2a98b8456
  | 6, 10, 11 => 0x3c4e3f0b8b9940f9800e3e2e6512d0f80b6f138fba2dca1a2e50dc00f4f8fba22e5f8d76f138fdfae88b98750dc00f12e88b99455912600000f13a9ba22e7797c4e3f7eb922e651437003c4e3ee88b9022b5800f138fba1ae650746003c4e3ee88ba04629800f3f8fba22e61d2d6003c4e3ee865100155800f12e88b9d7650196003c4e3ee8a7d4335d800f13b2ba27d861946
  | 6, 10, 12 => 0x3c4e3ee18b9944b5800f138fba22e650806003c4e3ee85f94326d800f138fba2368b9946f138fc8ee88b994295c00e3ee88ba0d6500b6f138fdfae88b994491c00f138fba2578b9946003c4e3ee8aa63d50d800f138fba2458b94360038fba22e6757e50d800f138fba239651436003c4e3ee89fa2e651800f138fba22e641436003c4e3ee88b91f2b5800f138fba27d8b97b6
  | 6, 10, 13 => 0x3b2ba2186514302dbc4e3ee88b99450ca77003c4e3ee88b9ef21dbc4eaf8fba22e651437003c4e3ee8aa665861bc4e3ee88b9ef448d77003c4e3f14ba22e5f9800f138fc8e2e650326003c4e3ee88b97450d800f12e88b9e2650196e3f7ec8ee8b722e651c00f13bcb562e5ed436003c4e2ee89f62e651800f138fdcee8a7d436003c4e3ee88b98335dbc4e3f23ba22e6509a7
  | 6, 10, 14 => 0xf678fba29950d400f12e88b97e44819600000f138fba2cb8b9400f138fc62e8aa62e6003c4e3ee88b994279800f138f8b9d76503e6f1393dfae88b99450dc00f138fc82e88b9946003c4e82e89862e651800f138fba29b8ba0c6003c4e3ee89d594401800f138f8b9945583e60038fba22e67543019800f67c4e3ee8aa4d76003dce3edc8b99450d800f138fd5ee8a7d436
  | 6, 10, 15 => 0x3c4e3ee8a922e50dbc4e3ee8b72a9845437f138fba22e65139369c00f12e88b994554196f138fba2a98b92d2b5c00f138fb6ea98b9436f13bae22e88b99450dc00f138fba22e804b36003c4e3ee889d9450d800e3ee88b97b50c0b6003c4e3ee8919431d1800f13b2c8ee8861946003c4e3ee88ba0c5c1800f138fba2a98d1436003c4e3ee88b98650d800f138fba22e589436
  | 6, 11, 0 => 0xf138fba22e65143301c00f138fba22e6511560038bba22e6514302d800f138fba22e751946f138fba22e651433c5fc4e3ee88699450cad7003c4e3ee899611651800f138fc8ee88b97b6003a9e3ee88ba0c02d800f138fba2015f8746003c4e3f23ba2a9855800f138fba1cd50c746f138fba2618b9942b5fc4e3f7eba22e6513c7003c4e3ee88b9b250d800f138aba2a98b9436
  | 6, 11, 1 => 0x3c4e3ee88b994159800f138f8b97e4483e6f138fba27d6510035dc00ba27d8b9940640b6f138fdfae89c62e651c00f138fba27d8b98d6003c4e2f23ba22e651800f67c4e3ee850c4d6003c4e3f00ba22e651800f778fb722e6512d6f138fe2ee889d9450dc00f12e88b9c7650196f138fdfae88ba0c5b1fc4e3ee88b99450cd77003c4e3ee88b98e50d800f138f8b9e26503e6
  | 6, 11, 2 => 0x38fba22e5f9432a1800f138fba29f50d006f138fba2a9a061850dfd9f13bce3ee8aa5437003c4e3ee865074155bc4e3ee89362e651437003c4e3ee8b3e2e651800f138fba22e5bd436f138fba22e65143245c00f138fba22e6513f6003c4e3ee8aa62e831800f138fc72e88b99460038fba25b8b99402d800f12e88b9944a8196003c4e3ee88b9c1651800f138fba22e831766
  | 6, 11, 3 => 0x3c4e3ee8b562e7bd800f138fba22e69c3e6003c4e3ee89f62e5f9800f678fba27d889946003c4e3ee88b994451800f138fba22e79d946f138fba2619522e651c00f138fcb2e88b9436003c4ba24f8b994065bc4e3f7eba22e651397003c4e3ee8a6d431d1800f13a9e3f4bba22e6003c4e3f1d8b994421800e3ee88b94c2b40b6003e1dfa2e651430f9800f138fba22e6515d6
  | 6, 11, 4 => 0x3c4e1ee88b99450d800f13bcb562e5f9436003c4e3ee86510e1d1800f138fc92e88b99460038f9f62e6503e02dbc4e3ee88b9942b4617003c4e3ee8b4e2e5f9800f138fba29f8ba0c6003d9f138fba29950d800f138fba2a950c666f138fba2998b9431d1c00e3ee88b98d50c0b6f138fba22e50cd7199c00f378fba22e6512d6003c4e3e2e71d940f9800f138fba29f651436
  | 6, 11, 5 => 0x3c4e3ee8aa60c59d800f138fba2cda662e6003c4ba22e65112335800f138fba22e6511e6003c4ba22e6512d065800f138fb867d8b9946003c4e3ee89122e50d800c8ee88b9940640b6003c4e3ee8448ad1d1bc4e3f7ec76e88b9947003c4e3f23ba22e635800f138fba275650746003cfe3ee88b994375800f12e88b994334196003c4e3ee88b8a8255800f138f8b9944a83e6
  | 6, 11, 6 => 0x38fba22e6694302d800f138fba2a950c746f138fba22e651433b9c00f138fba22e6ecc26e3f7eb722e8459450dc00f138fba22e50caf6003c4e3e4f8b9940f9800e3ee88b97e50c0b6003c4e3ee88b912135bc4e3ee887d9450cd77003c4e3ee88b98735d800f138fba22e701946003c4e3ee8b4a2e651800f138fba2a98b8d26003c4ef2d58b994449800f138fb922e650d76
  | 6, 11, 7 => 0x38fba22e6752d02d800f139fba22e6510e60038fba22e6511202d800f138fc8e2e420ad60038fdb6e88b99402d800f138fba22e8316b6003c4e3f23ba22e5f9800f678fc8ee8889946003c4e3f5fba22e651bc4e3ee88b994530d27003c4e3ee88b9940c5800003c4ba22e7bc195f138fc5ee88ba18651c00003c4e3f3dba22e5003b9e3edc8b99450d800f138fba22a831946
  | 6, 11, 8 => 0x38fc8e2e6503e02d800e3ee18b99450c0b6f138fba22e5f9433c9c00f12e88b99f50c196003c4e3ee88ba0c629800edf8fba22e50cad6003c4e3e2e650cd0f9800f138fba2a98620c6f138fba22e6514337dfc4e3ee8aa67d8b8ad7003c4e3ee88b994535800f1396e3ee88ba0c6003c4e3ee8aa62e6ed800f138fba22e7557e6003c4e3ee88b9b9651bc4ea6e88b97350cad7
  | 6, 11, 9 => 0xf138fd2ee88b99435dc00f138fba2998b9126003c4e3ee8a7d431d1b8fdfae8b722e651437003c4e3ee88b97d50d800f138fd4a2e651436003c4e3ee89f61b651800f138f8b9944b43e6f138fba2d3aa62e2b5fc4e3ee89962e650d77003c4e3ee88ba07635bc4e3ee88b99450ca570038fba22e650dd349800f138fba22e448c36003c4e3ee88b98950d800f1314ba22e650196
  | 6, 11, 10 => 0x3c4e3ee88b9e4449800003c4e3e2e7bc3e5003c4e3ee88b9ef5cd800f12e88ba0c2b4196003c4e3ee87bd941d1800f138fba22e5b5436003c4e3ee88b98450dbc4e3ee88b99450ce57003c4e3ee88fa2e651bc4e3f578459450cd77003c4e3ee88ba0d651800f778fb727d8b9946f138fba22e651123c9fc4e3f17ba22e650d77003c4e3ee88ba0e651800f138fc8ee18b9946
  | 6, 11, 11 => 0x3c4e3ee88ba002b5bc4e3ee88ba0c5b0817003c48b97e50c3e065bc4e3ee8b567d8b9947003c4e92e88b99450dbc4dfae8b567d8b9947003d9f138fba2a94e5800f138fba29f50d0460038fc1ee88b99402d800f13b2ba218651436003c4e3ee89ee2a651bc4e3ee88b994558cd7003c4e3ee88b9612b5bc4e3f7ec4ee88b9947003c4e4e2e651430e9800f138fba22e651516
  | 6, 11, 12 => 0x3c4e3ee88bd9450dbc4e3ee8b56d38b9947003c4e3f05ba22e651800f138fba194424746003c4e3ee88b97b50d800f678fba2718b9946f138fdfae8a7d7e50dc00f138fba2a99862e6f138fc8ee8aa62e2b5c00f138fc522e6503e6003c4e3ee8aa61550d800f138fdaae88b994600000f138fba22e21d400f1388ba22e5f9436003d9e22e88899450d800f138fcce2e5b1126
  | 6, 11, 13 => 0x3c4e22e18b99450d800f138fba22e651276003dde3f23b722e651bc4e3ee88b97e2b4957003c4e3ee89ca2e2b5800f138f8ba0c2b43e6003c4e3ee8629431d1800f138bba22e651436003b7ba2d58b99450d800f13a9e3ee88ba0c6003c4e22e88b994449bc4e3f80ba22e65143700000f138fb86a950d400f12e88b97f50c196003c4ba2a98b8d7065800f122e651120f8196
  | 6, 11, 14 => 0x3c4e3ee88b94c2b5800f138faa62e35c3e6f138fba2d5a662e50dc00f12e8b4e2e650196003c4e3ee88b994511800f138fba22e460ad6003c4ba1432b474065800f138fd56e8aa5436f137ed36e88b99450dc00f138fba22e83190600000f138fba29f449400f138fba25b8b9946003c4ba27d8b994065bc4e3f7eba28f8b9437f138fdfae88b994255c00f278fba22e50ca86
  | 6, 11, 15 => 0x3c4e3ee88b994179800f138fba2868b92d6003c4e3ee8aa62e185bc4e3ee89f611650ad7003c4e3f23a062e651800f12d58b99450c0c6003c4e3f35ba22e651800f138fba22e6ec8160038fba27d8b99d02d800f138fba2988b9436f138fc2ee88b9940b9c00f12e88b943134196003c4e3ee8adea98b9bc4e3f18ba22e650d77003c4e3edc9f611651800f138fba22e6505c6
  | 6, 12, 0 => 0x3c4e3ee88b92d2cd800f138f9f62e6503e6f138fdfae88ba01651c00f138fba227831946003b7e3ed58b99450d800003c4e3ee88b9e55003c4e9f8fba22e831800f138fba21f5ed436f138fba22e65143209c00ba22e651430640b6003c4e3ee88b98d50d800e3ee89ae2e6500b6003c4e3ee8b362e651bc4e3ee88ba015f8ad7f1396ba22e65143295fc4e3ee88b9cd50cad7
  | 6, 12, 1 => 0x3c4e3ee88b9362b5bc4e3ee88b98a50cb070038fbfee88b99402d800f138fb4e2e6503e6003c4e3e2e69d430f9800f138fba17e4b4746003c4ba19455874065800f1323ba22e650196003c4e3ee8b2e2e449800f138fba22e825946003c4e3d432b4740f9800edf8fba22e6512a6003c4e3ee88b99350d800f12e88b994540196003c4e3ee8650740c9bc4e3ee88b9ef448877
  | 6, 12, 2 => 0xf138fba1432cc9b6003c4e3ee88b99a50dbc4e3ee88b9942b4937003c4e3ee8641431d1bc4e3ee88ba0c650d77003c4e3ee88b97e50d800f678fba2226514360038fba22e35cad02d800f138fba2538ba0c6f138fe2ee88b98d50dc00f138f8b9431343e6003c4e3ee88b97e205800f12e8a662e50c1960038fba22e8099402d800f13b2ba265861946
  | 7, 0, 0 => 0x3c4e3ee88619450c747003c4e3ee88b9945b112700000f138fc8e2e6503e600000f138fb862e651436003c4e3f23ba22e651737003c4e3ee88b99450c787f138fba22e65143448d78003c4e3f23ba22e50cad700000f138fba22e65112600000e3e2e651430f80b600000f138fdb6e88b9946003c4e3ee88ba15651437003c4e3ee88b97e5b14370038fba22e6517350c0b7f138fba22e6514335c198003cff138fba22e650d77
  | 7, 0, 1 => 0xf138fba22e8899450c748003c4e3ee88b99450c957003c4e3ee86514335c747003c4e3ee88b97e599437f4fc4e3ee88b99450cad8003c4e3ee8aa62e50cad700000f138fc1ee88b9946003c4e3ee88b99435cd27003c4e3f55ba22e651437003c4ecae88b99450c197003c4ba22e651430640b7003caf138fba22e651437f138fba22e651433e0d78003c4e3f57ba22e831947003c4e3ee88b9944b5077003c4e3f7eba22e50cad7
  | 7, 0, 2 => 0x3c4e3ee88ba01651437003c4e3ee88b9945f8d77003c4e3e2e651430f8327003c4e3f57ba19450c747003c4e3ee88ba0c651007003c4e3ee8b562e651437003c4dfae8b562e651437003c4ecb8f8b99450c3e7003c4e3e2e651430f80b7003c4e3ee88b99450c717003c4e3ee8aa62e50d087003c4e3ee8b722e650d77003cff138fba22e61d43700000f778fb722e651436003c4e3ee88b9bb650d77003d9f138fba222651437
  | 7, 0, 3 => 0x3c4ba22e6516c50c197003c4e3ee89f62e6512d7003c4e3ee88ba1c65143700000f12e88b99450c196003c4e3ee88ba22651127003e1e3f7eba22e65143700000f138fba26b8b9946003c4e5b8fba22e50cad7003c4e3ee88b99450c6f7003d1f138fba22e651437003c4e838fba22e650d77003c4e3f32ba22e5f9437003c4e3ee88ba225f9437003c4e3ee88ba116512d7003c4e3ee86515e50c747f13a9e3ee8b722e651438
  | 7, 0, 4 => 0x3c4ba22e651430641370038fbaee88b99450c0b700000f138f8b99450c3e6003c4e3ee8b622e651437003c4e3ee88ba24651437003c4e3ee88b9945cd43700000f138fba22e35cad6f77c4e3ee88b99450cad800000f138fba22e809946003c4e3ee88ba0c50cf8700000e3ee88b99d50c0b6f138fbfee88b99450cd78003c4e3ee86514340074700000f138fbfee88b99460038fba22e6514302c077003ddf138fb722e651437
  | 7, 0, 5 => 0x3d3f138fba2a98b9437003c4e3ee88b9d7651437f87c4e3f7eba22e651438003c4e3ee88b994559437003c4e3ee88b99450cfd7003c4ea78fba22e50cad7003c4e3f23ba22e6512d7003c4e3ee88b99450c20700000f138fba22e6511f6003c4e3ee88b99450d057003c4e3e2e6516c50c3e7003cdf138fba22e651437003c4e6b8fba22e651437003c4e3ee88ba0c650747003c4e3f0bba22e6514370038fba22e651434b40b7
  | 7, 0, 6 => 0x3c4e3ee88b9e2651437003c4e3ee88b9945c9437003c4e3ee88b9944483e7003c4e3ee88b97e50c197003d9f138fba22e50cad7003c4e3ee8aa62e6512d7003c4e3ee88b99d50c0b700000f138fba22e8317e6003c4e3ee89f62e845947003c4e3ee88b97e50c3e7003c4e3f84ba22e651437003c4ef38fba22e50cad7f138fba22e6516750cad8f138fba2d58ba22651438003c4e3ee8651431d0667003c4e3f7eba22e6512d7
  | 7, 0, 7 => 0x3c4e3ee88b9c7651437003c4e3ee8b522e651437003c4ef2e8b562e65143700000e3ee88b9945300b6003c4e3f23ba22e845947f138fba22e6514335cad8f138fdfae88b99450d0e800000f138fba2868b9436003c4e3ee88b97e50cf87003c4e3ee8b4e7d8b99470038fba22e8459450c0b7003c4ba22e8899450c197003c4e3ee88b994448197003c4e3ee88b97e50d127003c4e3ee89f62e651697f138fba22e8619450cad8
  | 7, 0, 8 => 0xf138fdfb33ba22e65143800000f138fba2a9845436003c4e3ee88b99450c077f138fd5ee88b99450cad8003c4e3ee88b99450c7d7003ddf138fba2a98b9437003c4e3ee893e2e65143700000f138fba194448746003c4e3f23ba27d8b9947f138fba22e65143420d78003c4e3e2e8899450c3e700000f138fba17e50c746003c4e3ee88b99450d2a70038fba27d8b99450c0b7003c4e3ee88b994448f8700000f138fba22e50cb36
  | 7, 0, 9 => 0x3c4e3ee88b99450d2d7003c4ef38fba22e6512a7003c4e3ee8aa67d8b9947003c4e3eebba22e651437003c4ea6e88b9945cd437003c4e3ee88b99450d0770038fc8ee88b99450c0b7003e1f138fba22e650d77f138fba22e6514335cc9800000f138fc8e2e651086003c4ef38fb562e651437003e2f138fba22e651437003c4e3ee88b99450ccd7003c4e3ee8b562e83194700000f138fba22e675436003c4e3f7eba27d8b9947
  | 7, 0, 10 => 0x3c4e3ee88b9941d0617003c4e3ee8aa62e59d43700000f12e88ba0c650196003c4e3f7ec8ee88b9947003c4e3ee8aa62e50c4d7003c4e3ee88b9bf651437003c4ba22e651430f819700000f138fba22e7bd436f13bbe3ee8b722e651438003c4e3ee8b4ea98b9947003c4e3f23ba22e6517070038fdfae88b99450c0b7003c4e3ee88b9945300b7003d8f138fba22e651437003c4e3f33ba22e5b143700000edf8fba22e651436
  | 7, 0, 11 => 0x3c4e3f23ba2a98b9947003c4e3ee8b559450c747003c4ba22e65143448197003c4e3eecba22e65143700000f138fba22e801946003c4e3ee89ae2e651127f1399e3ee88b99450cd78003c4e3ee88ba2a651437003c4e3ee8651431d0717f138fba22e651432b49a8003c4e3f50ba22e651437003c4e3f14ba22e6514370038fba2a98b99450c0b7f138fba22e651432b4a58003c4ea78fba22e6512d7f138fba22e65143400ad8
  | 7, 0, 12 => 0x3c4e3f88ba22e651437003c4edf8fba22e651437003c4e3e2e651430f8197003d9f138fba22e6512d7003c4f0f8fba22e65143700000f138fba2728b994600000f138f8ba0c6503e6003c4ba22e651433e0197003c4e3ee88ba0c651737003e1f138fb922e651437003cff138fba22e50cad7003c4e3ee8aa6998b943700000f138fba22e50ca86003c4e3ee88ba0c50cad7003c4ef38fba22e6512d7003c4e3ee8aa62e861437
  | 7, 0, 13 => 0x3c4ec38fba22e651437003c4e3ee891a2e65143700000f138fba22e6514c6003c4e3ee88b9cd50d007003c4e3f03ba22e651437003c6f138fba22e651437003c4e3ee88b994449067f13b2e3f7eba22e65143800000f12e8651431d0196f4fc4e3ee88b99450cd78003c4e3ee8aa62e50cd77003c4e3ee8a2e2e651437f138fdfae88b99450c0b8003c4e3e2e651434483e7003c4e3ee88ba11651437003c4e3ee8651431d06f7
  | 7, 0, 14 => 0xf138fba22e651366003c4e3ee8b722e50cad700000f138f651431d03e6003c4e3ee86517350c747003c4e3f57ba2a98b9437003c4e3ee8b4e2e65143700000f138fba22e2b4956f138fba22e651432b4748003c4e3ee88ba016517e7003c4e3ee88b9cd651437003c4e3ee88b99450cf67003c4e3ee89f62e651437003c4e3f33ba22e650d77003c4e3ee88b9945a5437003c4e3e2e651433e03e7003c4e3ef8ba22e651437
  | 7, 0, 15 => 0x3a9e3ee88b99450c0b7003c4e3f7eba22e651437003c4e3ee88ba27651437003ddf138fba22765143700000f3f8fba22e6512d6003c4e3ee88b97e50cad7003c4e3ee88621165143700000f13a0ba22e651126003c4ef38fba27d8b9947003c4e3ee88b9945c1437003c4e3f23ba22e651437003c4e3ee8a6e2e65143700000e3ee88b99435c0b6003c4ea78fba27d8b9947f138fdfae88ba17651438003c4ea38fba22e5f9437
  | 7, 1, 0 => 0x3c4e3ee88b9945d9437003c4e3ef2ba22e651437f77c4e3ee88b99450cd7800000f138fba22e650dd6003c4e3ee88b97e50d08700000f138fba22e779946003c4ea78fc8ee88b9947003c4e3ee89ca2e889947f138fdfae88b9945b1438003c4e3f26ba22e651437003c4e3ee88b99450cc27003c4e3ee88b994448ad7003c4e3ee8aa62e50d007003d9f138fba27d8b9947003c4e838fba22e50cad700000f138fba22e650e36
  | 7, 1, 1 => 0x3c4e3ee88ba0c6512d7f138fba22e651432b4958003c4e3ee8a7e2e651437003c4e3f57ba211651437003d9f138fc8ee88b9947003c4e3ee88b9944b4ff700000f138fba22e650286003c4ecb8fba22e650d77003d9e3ee88b99450c0b7003c4e3ee88b99435c0b7003c4e3ee88b9d0651437003c4ef38fc8ee88b9947003c4e3ee88b994449087003c4e7f8fba22e6512d7003c4e3ee8aa62e651437003bce3ee88b99450c0b7
  | 7, 1, 2 => 0x3c4ba22e6514306416700000f67c4e3ee8aa5436003c4e3ee88b9945ad437003c4e3f23c5ee88b9947003c4e3ee8aa62e50c747003c4e3ee88b9ef50d127003c4e3f4bc8ee88b9947f138fba2d58b99450cad8003c4e3edcb562e651437003c4e3ee88ba0c6fd947003def138fc8ee88b9947003c4e3ee8aa59459d437f138fba22e6516750cd7800000f4f8fba22e5f9436003c4e3f30ba22e651437003cff138fba22e6512d7
  | 7, 1, 3 => 0x3c4e3ee88b99450c817003c9f138fba22e50cad700000f138fba22e650d76003ccf138fba22e651437003c4ba22e651432b4197003c4ecb8fba22e651247003c4e3e2e651430f8387003c4e3ee8651434b4747f138fdfae88ba22651438003c4e3ee88b99450ce87003d9f1388ba22e651437003c4e3ee88b994629437003e4f138fba22e651437003c4e3ee8aa618651437003c4e5b8fba22e651437f138fba22e8619450cd78
  | 7, 1, 4 => 0xf138fd5ee88b99450cd78003c4e3e2e651432b43e7003c4e3ee89f62e831947f138fba22e6517350cad8003c4ea78fba22e651437003d3f138fba22e65112700000f138fba2a98b9126003d0f138fba22e651437003c4ba22e65143420197003d3f138fba22e5f9437003c4ecae88ba18651437003c4e3ee88b9945b0d77003c4e3ee89f59450d007003c4e3ee88ba11831947003c4e3ee8b5e2e651437003c4e3ee8b722e6512d7
  | 7, 1, 5 => 0x3d9f138fba22e651437003c4e3ee88459450c7470038fba22e8319450c0b700000f138fba22e61d43600000f138fb922e651436003c4e3e2e651434203e7003c4e3ee8b662e651437003c4e3ee88b994641437003c4ef38fba22e651437003c4e838fba22e6512d7003c4e3ee88b9a0651437003c4e3ee8b4e2e831947003c4e3ee88b99450cc57003cff138fba27d8b9947003ddf138bba22e651437003c4e3ee88b9945f92d7
  | 7, 1, 6 => 0x3c4e3ee88b99450c3b7003c4e3f7eba22e831947003c4e3ee88b99450c1d7003c4e3ee89f59450c747f138fba22e65143400d78003def138fba22e651437f138fdfae88b99450c3e8003cff138fc8ee88b9947003ddf138fba22e63543700000f138fba22e4b4ad6003c4e9f8fba22e651437003e1f138fba22e50cad7003c4e3ee88b99450c007003c4e3f23ba22e83194700000f138fba22e651246003cfe3ee88b99450c0b7
  | 7, 1, 7 => 0x3c4ef38fba21f651437003c4e3ee88b994448e37003c4e3ee88b99450c127003d9e3ee88ba22651437003c4e3ee88ba22650d77f138fdfae88b99450d12800000f138fba22e6513c6003c4ec78fba22e651437003ddf138fba22e5f9437003c4e3ee8b727d8b9947003c4e3f17ba22e651437003c4e3ee894e2e651437003c4e3f4bba22e651437003c4e3ee8b56a98b9437f138fdfae88b99450c198003c4e3ee89962e651437
  | 7, 1, 8 => 0x3c4e838fba27d8b9947003d3f12e88b99450c1970038fba2dc8b99450c0b7f138fba22e8619450c74800000f12e8aa62e50c196003c4e3f23ba19450c747003c4e3ee89f62e6517e7003c4e3f2cba22e651437003dbf138fba22e651437003c4e3ee88ba0c74194700000f138fba2718b9946f138fdfae88b99450cf88003ddf138fba22e65112700000f138fba22e8316c6003c4e3ee8aa62e831947003c4e3ee88b99450cf47
  | 7, 1, 9 => 0x3c4e3ee88b99459d12700000f138faa62e50c3e6003c4e3ee88b99450c01700000f138fc76e88b9946003c4e3ee8aa62e5cd437003c4e3ee8aa59450c747003c4e3f31ba22e651437f138fba22e6514335c748003c4e3ef2ba19450c7470038fba22e6517e50c0b7003c4e3ee88b97e59d437f138fba22e65143400ee8003c4e3f23ba2dc8b9947003c4e3ee89f6618b9947003c4e3f7eba19450c74700000f138fba22e651396
  | 7, 1, 10 => 0x3c4e3ee88b99435c3e7003c4e3ee88b9944b4f77003c4e3ee88ba18651127003c4e838fc8ee88b9947f138fba22e651434b4ad8003c4e3ee8aa62e50d0570038fba22e6514302c067003c4e3ee88ba185f9437003c4e7f8fba22e65143700000f138fba27d8b8ad6003c4e3f33ba22e50cad7003a0e3ee88b99450c0b7003c4e3f23ba22e6517e7003d3f138f8b99450c3e7003c4e3f18ba22e651437003c4e3ee88ba1b651437
  | 7, 1, 11 => 0x3ddf12e88b99450c197003c4efb8fc8ee88b9947003c4e3ee88b9945ed437003c4e3ee88b99450c147003c4e3ee88b994448d7700000f138fc8ee88b8ad6003c4e3e2e651430f83a7003cff138fba22e651437003c4e3ee88b99435c197f138fba2dc8ba10651438003c4e3ee88ba0c651437003c4e3ee88b97e50cd7700000e3ee88b9432b40b6003c4e3ee88ba0c650817f13b2e3ee8b722e651438003c4e3ee88b99450cff7
  | 7, 1, 12 => 0xf138fba19435c746003c4e3ee88b99450cd27003c4ef38fba22e831947f138fba22e8459450cad8003c4e3f57ba22e651127003c4e3f6dd5ee88b9947f2bc4e3ee88b99450cd78003c4e3edc8ba11651437003c4eef8fba22e651437003c4e3ee88b99456943700000f138fba29f5f9436003c4e3f57ba22e5f9437003c4e3ee88b9943e0d77003e1f138fba22e6512d7003c4ea78fba22e831947003c4e3ee88b9432b4a87
  | 7, 1, 13 => 0x3e5f138fba22e651437003c4e3ee8b722e651437f138fba27d8b99450cad8003c4ecb8fba22e50cad7003c4ba22e6516750c197003c4e3ee88b9bb651437003c4e878fba22e651437003c4e3ee88b9432b40b7f138fbe2e88b99450cad8003d9f138fba22e831947f138fba2468b99450cad800000f138fba28f8b943600000f138fba22e650956f138fba2d58ba18651438003c4e3ee8a262e651437003ddf138f8b99450c3e7
  | 7, 1, 14 => 0x3c4e3e2e6516750c3e7003c4ef38fba19450c747003c4e3ee88b9945f9437003c4e3ee88b994449007003c4e3f4bba22e83194700000f138fba22e805946003c4ba22e8619450c197003c4e3ee89d62e6512d7003c4e3ee88b99450c357003c4e3ee88b9944b50e700000f138f8b9940f8326f138fba2d58b99450cd78003c4ea78fba22e5cd437003c4e3ee88b97e50d007003c4ea78fba19450c747003c4e3ee88b994635437
  | 7, 1, 15 => 0x3c4e3e2e8619450c3e7f138fdfae88b99450cad8003c4e3f33ba22e6512d7003e1f138fba27d8b9947003c4ba22e6514335c197003d9f138fba19450c747003c4e3ee88b99450c067f138fd5ee8b562e651438003c4e3ee89862e651437f138fc8ee88b99450cad8003c4e3f2cba2d58b9437003c4e838fba22e651437003c4e3ee8aa62e50d2d7003c4e778fba22e651437003c8f138fba22e651437003c4e738fba22e651437
  | 7, 2, 0 => 0x3c4e3e2e6514335c3e7003e1e3ee88b99450c0b7f138fba22e6517350cd78003c4e3ee88b96c50cad7003c4e3ee89f62e650557003c4d5ee88b99450c197003c4efb8fba22e651437f138fdfae88b99450d088f138fba2a98b99450cad8f13b9e3f7eba22e651438003c4e3ee88b9432b49f700000f138fba22e50cad6003c4e3ee88ba1665143700000f138fba22e830f86003c4e3effba22e650d77003c4e4f8f8b99450c3e7
  | 7, 2, 1 => 0x3c4e3ee88b9d76516c7003c4ba2348b99450c197003c4e3f578b99450c3e7003c4eab8fba22e651437003c4e3ee8aa68b8b943700000f138fba22e75d946003c4e3ee8aa62e84543700000f138fba22e651566f138fba2dc8ba22651438003c4e3ee88b994448747003e1f138fc8ee88b9947003c4e3ee88b99450c617003c4e3ee88b97e50c747003c4e6f8fba22e65143700000f138fc2ee88b994600000e3ee88b9944b40b6
  | 7, 2, 2 => 0xf877eba22e651436003d3f138fba22e651367003c4ecb8fba22e6512d7003c4e3ee88b9944b40b7003c9f138fba22e651437003c4e3f33ba27d8b994700000f138fba22e5f9126f1396e3ee88b99450cad8003c4e3ee8b4ea98b9437003cff138fba22e83194700000f138fba22e789946003c4e3ee88b99450cbc7003c4e3e3d8b99450c3e7003c4ba22e65143400197003c4e3ee8aa67d8b9437003c4e3ee88b99450cc17
  | 7, 2, 3 => 0xf4fc4e3f7eba22e651438003c4e3f7eba2a98b9437003c4e3ee88319450c747003c4e3ee88b99450cf7700000f138fba22e6512a600000e3ee89f62e6500b60038fccee88b99450c0b7003c4e3ee88ba2250cad7f138fba22e65143420e88003c4e3f23ba2a98b943700000f138fba22e71d946003c4e3ee88b99435cad7003c4e3e2e651434003e7003c4e3f7eba22e6510e70038fba22e6759450c0b7003c4e3f18ba2dc8b9947
  | 7, 2, 4 => 0x3c4e3ee88b99435cc97f138fba22e6514335ccd800000f138fba22e650cd6f13bce3ee88b99450cad8003c4e3ee8b562e5f9437003c4ba22e651431d0197003c4e3e2e6ad9450c3e7003c4e3ee8b722e831947f138fba24f8b99450cd7800000f138fba24f8b9946f13a9e3ee88b99450cad8003cff138fba19450c747003d2f138fba22e651437003c7f138fba22e651437003c4e3f33c8ee88b9947003c4e3ee88b994420d77
  | 7, 2, 5 => 0x3c4e3e2e651431d03e7003c4e838fba22e83194700000003c4e3ee88b9ef5003c4e3ee88b9d9651437003c4e3ee88b9945b12d7003c4e3ee88b994591437f67c4e3ee88b99450cad8f138fba22e651434b4d78003c4e3ee88ba0c6517e7003c4e3ee88ba015f9437003c4e3ee8b562e65112700000f138fba22e6512d6003c4e3ee89f611651437003e1f138fba22e651437003e1f137eba22e65143700000e3f23ba22e6500b6
  | 7, 2, 6 => 0x3c4e3ee88b99450d0c700000f138fba22e830ad6003c4e3f56ba22e651437003c4e3ee88b9432b43e7003c4e3ee8a1a2e65143700000f12e88b994448196003c4e678fba22e650d7700000f138fc52e88b9946003cef138fba22e651437003c4e3ee8b719450c747003c4e3ee88b99450c557003d5f138fba22e65143700000f12e88b97e50c196003c4ecb8fba27d8b9947003c4e3ee88b9945a9437003c4e3ee89f62e6500b7
  | 7, 2, 7 => 0x3c4e838fba19450c747003c4e3ee88b99450c157003c4ecb8fc8ee88b9947003c8f138fba19450c747003c4e3ee88b943448ad7003c4e3f23ba22e6500b7003c4e3ee89d62e65143700000f138f8b97e50c3e6003c4e3ee88b99450cf57003c4e3ee88b97e5cd437003c4e3ee86517e50c747003c4e3ee88b99450d0e7003c4e3ee88b9432b4197f77c4e3f7eba22e651438003b2e3ee88b99450c0b7003c4e3ee88b99450cb37
  | 7, 2, 8 => 0xf138fdfae88b99459d43800000f138fba1432b4746f138fba27d8b99450cd7800000f138fba27d8b9946003c4e3f33ba22e651437003c4e3ee88b99450cfe7003c4e3ee88b994558197003c4eab8fba22e831947003c4e3ee88b99d651437003c4e3ee88b9433e0ad7003c4e3ee8aa611651437003d3f138fba22e650d77f138fba22e8459450cd7800000f138fba2a98b8d7600000f138f8b9944483e6003c4e3ee88b9945cd127
  | 7, 2, 9 => 0x3c4e3f54ba22e65143700000e3ee88b99450c0b6f139ee3f7eba22e651438003c4e3ee8651431d0617f138fdfae88ba18651438003c4ef38fba2a98b9437f13aee3ee88ba11651438003c4e3ee88b97e5c9437003c4e3ee88b9ef65143700000f138fba22e50c4d600000f13bcb562e651436003c4ba2d58b99450c197003c4e3ee88ba226512d700000f138fba2d38b9946003c4e3ee89f62e6516c7003c4ea78fba2a98b9437
  | 7, 2, 10 => 0xf138fdfae88b99450cd78f3fc4e3ee88b99450cad8003c4e3ee88b99450ca87003c4e3f23ba22e6516c7003c4e3ee88b99450cf27f138fba22e8319450cad800000f138fba2998b9436003c4e3ed58b99450c3e700392e3ee88b99450c0b7f138fc8ee88b99450cd78003d9f138fba2a98b9437003c4edb8fba22e651437003c4e3ee88b99450c7b700000f138fc8ee88b99460038fba22e6516c50c0b7003c4e538fba22e651437
  | 7, 2, 11 => 0x3c4ecb8fba22e651437003c4e3ee88b99450c427003c4e3ee88b99450c0b7003c4e3f4bccee88b9947f138fdfb57ba22e65143800000f1388ba22e65143600000f122e651430f8196003c4e3ee88b99450c047003c4ecf8fba27d8b9947003c4ba22e6517350c197003c4e3f2fba22e651437f138fba2a98b99450cd7800000f138fcce2e5b1436003ddf138fba22e650d77f138fba22e6514335cc280038fba22e6514302c057
  | 7, 2, 12 => 0x3c4e3ee88b9944b5127f138fba2dc8b99450cad8003c4e3ee88b99459cd77003c4e3e2e6517350c3e7003d9f138fba22e629437003c4e3ee88b9944b4197003c4e3ee88b97e50d2d7003c4ba22e6515650c197003c4e3ee88b9942b495700000003c4e3ee8a7d435003c4e3ee88ba10651437003c4e3ee88b99450c327003e1f138fba22e831947003dbf138fba2a98b9437003c4e3ee89f62e889947003c4e3ee88b9944b43e7
  | 7, 2, 13 => 0x3c4ecb8fba21865143700000f138fba1944b4746f13a0e3ee88b99450cad8003e1f138fba19450c747003c4e3ee88b96350cad7003c4e3f14ba22e651127f138fba22e6517e50cad8003c4e3f23ba22e889947003c4e3ee88ba18650d77003c4e3ee88b9944b4f87f138fdfae88b99450d008003c4e3ee88ba1765143700000f138fba22e7bd1260038fba22e8899450c0b7003d5f138fba22e831947003c4e3ee896e2e845947
  | 7, 2, 14 => 0x3c4e3ee88ba11651127003c4e3ee89f62e6503e7003c4e3f8bba22e651437003cff138fba2a98b9437003c4e4b8fba22e651437003c4e3ee88b99450d3f7003c4e3ee88b99450c447003c4e3ee8aa62e831437003c4e978fba22e651437003c4e3ee88b9945b1437003c4e3ee88ba115f943700000f138fba27d651006003ddf138fba22e6513c7003c4e3ee88b99450c9f700000f138fba22e65143600000f138fba22e650816
  | 7, 2, 15 => 0x3c4e3ee88b994448f67003d3e3ee88b9945f9437003c4e3ee89f62e651127f138fdfae88b99450c748003c4e3f6dba27d8b9947f138fba22e6514335cc58003c4e3ee88b943420ad700000f138fba22e50c666003c4e3ee88b99450c137003c4e3ee89f62e650197003c4e3f57ba22e650d77003c4e3ee89f62e5f9437f13a9e3ee88b99450cd78003c4e3ee88b99450c057003c4e3f33ba22e831947003c4e3f74ba22e651437
  | 7, 3, 0 => 0x3c4e3f23ba22e5f9437003d9f138fba2a96514370038fba22e651430640b7f67c4e3ee88b99450cd78003c4e3f23ba22e6503e7003c4e3ee8b862e651437003c4e3ee89f62e650f8700000e3ee88ba0c6500b600000f138fba21f651436003c4ba22e651434b4197003c4e3ee8b7e2e6514370038fba22e651430f80b7003c4e3f53ba22e651437f138fd42e8b562e651438003c4e3ee88b994599437f13bce3ee88b99450cd78
  | 7, 3, 1 => 0x38fba22e651433e00b7003c4f038fba22e651437f138fba2d58ba11651438003c4e3e2e651434b43e700000f138fba2658b9946003c4e3f23ba22e651127003c4e3f7eba22e5f9437003c4e3f6dc8ee88b994700000f138fba27d650746003c4e3f33ba19450c747003c4ecf8fba22e651437003c4e3ee88b994400d77003c4e3ee8b72a98b9437003c4e3f23ba22e650197003c4e3ee88ba026512d70038fba22e651434480b7
  | 7, 3, 2 => 0x3c4e3f23c1ee88b9947003c4e838fba2a98b9437f138fba22e651433e0f2800000e3ee8651431d00b6f138fba2d59f62e651438003c4e3ee8aa62e5f9437003dde3ee8b722e651437003c4e3f32ba22e651437003c4e3f23ba22e650f87003c4e3ee88ba22651437003c4e3f7eba22e65112700000f138fd5e11651436f27c4e3ee88b99450cad800000f138fc5ee88b994600000f138fd2ee88b9946003c4bb2e88b99450c197
  | 7, 3, 3 => 0x3c4e3ee896e2e651437003c4ba27d8b99450c197003c4e3ee8a062e651437003c4e3ee8a7e2e5f9437003c6f12e88b99450c197003c4ea78fba22e831437003c4e3ee88b99450c247003c4ebf8fba22e651437003c4e3f27ba22e651437003c4ecb8fba22e831947003c4ba22e8459450c19700000f138fc8ee8650746003c4e3ee88ba0c6500b7003c4e3ee88b9945c5437003c4e538fba19450c747003c4e3ee8aa62e651127
  | 7, 3, 4 => 0x3c4c8ee88b99450c197f138fba2d5aa62e651438003c4e3e7d8b99450c3e7003c4ecb8fba19450c747003c4e3ee8651431d00b7003c4e3ee88b9944b4ad7003c4e3ee888a18651437f87c4e3ee88b99450cad8003c4e3ee88b97e5ad437f138fdfae8b562e651438003c4ef38fba22e5ed43700000f138fc62e88b9946003c4e3e2e8459450c3e7003c4e3ee88b99461d437003c4e3ee88b99435c747003d3f138fba22e50cad7
  | 7, 3, 5 => 0x3c4ea78fba22e5f9437003c4e3f238b99450c3e7003c4ba2a98b99450c197003c4e3ee88b99450d127003c4e3f6dba22e651437003c4e3ee88ba0c6516c7f3fc4e3ee88b99450cd78003c4e3ee88b99450c107003c4e3ee88b99450c197003c4dfae88b99450c197f138fba22e8319450cd7800000f138fba22e83194600000f138fba22e5f8d76003c4e3ee88b9944b5087003c4e3ee88b9b0651437003c4e3ee88b99450c3e7
  | 7, 3, 6 => 0x3c4e3ea98b99450c3e7003c4e3ee88b99450d0d700000f138fba19450c746003c4e3f07ba22e651437f138fba22e6514335cd28003c4ef38fba22e5f943700000f138fba22e650d26003c4e3ee8a1a2e845437003c4ea78fba22e651127f138fba2dc8ba18651438003ddf138fba22e50cad7003caf138fba22e650d77003c4e3f7e8b99450c3e7f138fdfae88b9945cd438003c4e3ee88b99450cf87003c4e3ee8a3e2e861437
  | 7, 3, 7 => 0x3c4e3ee88b96750cad7003d7f138fba22e65143700000f138fba1431d0666003c4e3ee89f62e651087003d9f138fb862e651437003c4e3ee8b562e650d77003d9f138fba22e651127f138fba2dc8b99450cd78f138fba22e6ed9450cd78003c4e3ee89f62e650ad7f138fccee88b99450cad800000f138fba22e6ed946003c4e3ee88b9735b1437003c4e3ee86516c50c747003d9f138fba22e5f9437003c4ef38fba22e651127
  | 7, 3, 8 => 0xf138fba22e651432b4a880038fba22e651434200b7003c4e3ee89ae2e65143700000f12e88b99435c196003c4e3ee88ba1850cad7f13a0e3ee88b99450cd7800000f138fba2618b9946003c4e3f23ba22e650ad7003d3f138fba22e6512d7003c4e3ee89f6548b994700000f138fba2a98b92d6003c4e3ee88ba22831947003e1f138fba2a98b9437f138fba22e6517e50cd780038fba22e651432b40b7f138fdfae88b9945c9438
  | 7, 3, 9 => 0x3c4e3ee88b99450d067003dcf138fba22e651437003e1f138fba22a651437003c4e3ee88899450c747003c4e3ee8a3e2e65143700000f138f8b99435c3e6003c4e3ee88b9945ccd77003c4ea6e88b99450c197f138fba22e6516750cc18003c4e3ee88b94335cad7003c4e3ee88ba02651437003c4e3effba22e651437003c4e3f23ba22e651087003c4e3ee8a7d945f9437f138fdfae8b522e651438003c4e3ee88ba0f651437
  | 7, 3, 10 => 0xf13a9ba22e5cd436003c4e3ee88ba0c6503e7003c4e3ee88b9c7651677f138fdfae88b99450d2d8003d9f12e88b99450c197003c4ea78f8b99450c3e7003c4e9b8fba22e651437003c4e3ee88b99450c0c7003c4e3f57ba22e50cad7003c4e3ee88b99450c027003c4e3ee88b99450d1f7003c4ef2e88b99450c197f13b2e3ee88b99450cad800000f138fba22e650616003c4ba22e6819450c197f138fba22e651432b40b8
  | 7, 3, 11 => 0x3c4e3ee88b99450c16700000f138fba2d3aa62e60038fba22e6514302c087003cff138fba22e5f9437003daf138fba27d8b9947003c4e3ee88ba0c650197003c4e3ee88b99458d437003c4e3ee88ba0c5f9437003c4e3ee88b99450c387003d3f138fba27d8b9947003c4ef38f8b99450c3e7003c4e3ee88b9944b4dd700000f138fba2a99f62e6003c4e3f33ba2a98b9437003c4ea78fba22e6511f7003ddf138fba22e6512d7
  | 7, 3, 12 => 0x3dff138fba22e651437003c4edb8fba2a98b943700000f138fc8ee8aa62e6f138fba22e651432b49f8003c4e3ee88b99450cad7003c4e3ee88ba0c650f87003d3e3ee88b99450c0b7003c4e3ee88b9432b49a700000e3ee8aa62e50c0b6003c4e3ee88b9432b4a57003c4e3ee88b943400ad7003c4ba22e65143064127003cff138fba22e651127003d9f138f8b99450c3e7003c4e3ee88ba0c651127003c4ea38fba22e651437
  | 7, 3, 13 => 0x3c4e3ee893e2e650d77003c4e3ee88ba186512d7003cbf138fba22e651437003c4e3ee8651431d0197003c4e3ee88b99450d087003c4ee78fba22e651437f138fdfae88ba1165143800000f138fba20c650746f138fba22e6516c50cad8003c4e3ee86c19450c747003c4e3ee8651431d03e7003c4e3ee88b99459d2d7003e1f138fba22e641437003d3f138fc8ee88b9947003c4e3e2e651430f83b70038fba22e6514c50c0b7
  | 7, 3, 14 => 0x3c4e3ee8aa62e50c0b70038fba22e6514302c097003c4e3f238b99450d08700000f138fba27d845946003c4e3ee88b99450cc97003ddf138fba27d8b9947003c4e3ee8651433e0747003c4e3ee88b99435ccd700000f138fba2468b9436003c4e3ee8b722e651127003c4e3ee89522e651437f138fdfae89f62e651438003c4e3ee8b7a2e651437f13b0e3f7eba22e651438003c4e3ee8b722e5f9437003c4e3ee865143448747
  | 7, 3, 15 => 0x3c4ba22e8319450c19700000f138fba22e650556003dde3ee88b99450c0b7003c4ea78fccee88b9437f138fdfb23ba22e651438f138fd56e8b722e651438003c4e3ee88b99450cb87003c4e3ee88b9945f9127003c4e838fba22e5f9437003e1f138fba22e6513f7003c4e3ee88b9432b4747003c4ecb8fba2a98b9437003c4e3ee88b9944b4d7700000f138fba22e8057e600000f138fba22e735436f87c4e3ee88b99450cd78
  | 7, 4, 0 => 0x3c4e3e2e8319450c3e7f138fdfae8aa62e65143800000f138fba2758b9946003c4e3ee88b99450c08700000f138fba22e6510e6003bcedf8fba22e651437f138fba22e8899450cad8003c4e3ee89f62e651677003c4ba22e65143064147003c4e3ee88ba00651437003ddf138fc8ee88b994700000f138fba29b8b9436003c4e678fba22e651437003c4e3f57ba22e6512d7003cff12e88b99450c197003c4e838fba22e651127
  | 7, 4, 1 => 0xf138fccee88b99450cd78003c4e3ee88b99450c0f7003c4e3ee88b994531437003c4e3ee8aa62e5b1437003c4e3f23ba22e651677003daf138fba22e651437003c4e3ee88b9944b5007003d3f138fba22e65143700000f138fba2a98b94360038fba22e6516750c0b7003c4e3ee88ba11650d77003cff138f8b99450c3e7003c4e3f23ba22e650287003c4e3ee89f62e861947003c4e3ee89ca2e65143700000f138fba22e448ad6
  | 7, 4, 2 => 0x38fba22e6514335c0b7003c4e3ee88b99450c3a700000f138fba1941d0616003c4ba22e6517e50c197003c4e3ee88b99450d36700000f138fba2a959d43600000f138fba22e7bd946003c4e3f23ba22e861947003c4e3ee88b9432b495700000f138fba29f8b9436003c4e3f74ba2a98b9437003c4e3ee88b99450c6c70038fba22e8619450c0b7003c4e3e2e6515a50c3e7003c4ba2dc8b99450c197003c4e3ee89f62e650d77
  | 7, 4, 3 => 0x3cfe3ee88b99450d2d7003c4e3e2e651430f835700000f138fba22e629436003c4e3ee88ba0c650ad7003c4e3f0bba2d58b9947003c4e82e88b99450d12700000f138fba2a9861436003c4e3ee8a6e2e889437003c4e3ee88b99450c097003c4e3f23ba22e650d77f138fba22e651432b43e8003c4e82e88b99450c19700000f138fba22a651436003c4e3ee8b562e50cad7003c4e3edc8b99450c3e7003c4e3f57ba27d8b9947
  | 7, 4, 4 => 0x3ddf138fba22e65143700000f12e88b9432b4196003c4e3ee88ba0c651087003c4e3f1dba22e6512d7003c4e3ee8b922e651437003c4e3ee88b97e50cf77f138fba22e65143448ad8003c4e3ee88b9944b47470038fd5ee88b99450c0b7003c4e3ee88b99435cc27003c4e3e2e6517e50c3e7003c4e3ee88b99450ce37003c4e3ee88b99450c037003c4e3f86ba22e651437003c4e3f7eba22e650d77f138fba22e651432b4198
  | 7, 4, 5 => 0x3c4e3ee8651432b474700000f138fba22e6503260038fba2318b99450c0b7003c4e3ee88b99450c287f13b2e3ee88b99450cd78f138fba22e6514335c0b8f77c4e3f8bba22e651438f13a9e3f7eba22e651438003c4e3ee8aa62e889437f138fba22e651433e0ad8003c4e3ee89f62e651007003c4e3ee8aa62e650d77003c4e3f57c8ee88b9947003c4e3ee88b99450cdd7003c4e838f8b99450c3e7003c4e3ee88b9de651437
  | 7, 4, 6 => 0x3c4e3ee865143420747003c4e3f23ba22e651007003c4e3ee89f6718b9947f67c4e3f7eba22e65143800000f138fba22e641436003c4e3ee8aa6818b9437003c4e3ee88b99459d437003e1f138fba22e651127003c4e3ee88b99450c4d70038fba22e651434000b700000f138fba22e5f92d600000f12e88b99455819600000f138f8b9432b43e6003e1f138fba22e5f9437f13bce3f7eba22e651438003c4e3ee88b97350cad7
  | 7, 4, 7 => 0x3c4e3ee88b9e2651737003c4e3ee88b994595437003c4e3ee89f62e650747003c4e3ee88b97e50cb3700000f138fba227651436003cef138fba22e651127003c4e3ee8a662e651437003c4e3ee88ba0c801947003c4e4f8fba22e651437003c4e7b8fba22e651437003c4e3ee88ba18651437f138fdfae88b99450c1d8003c4dfae88ba18651437f13a7e3f7eba22e651438003c4e3ee88ba1f651437003c4e3ee8a4a2e651437
  | 7, 4, 8 => 0x3c4e3ee8aa62e50d127f138fd4ee88ba18651438003c4e3ee8b562e6512d70038fba22e651431d00b7003c4e3ee88ba25651437003c4e3ee8aa62e50c197003d3f138fba22e831947f138fba22e6516c50cd7800000f138fba22e6513f600000f138fba2a98ba0c6003c4e3ee888a11651437003c4e3ee88b9944490e7003c4e3ee8aa62e50c3e7003c4e3f578ba11651437003c4e3ee88b99450cd77003c4e3f338b9945b1437
  | 7, 4, 9 => 0x3e1f12e88b99450c197003c4e3ee88f62e651437003c4e3ee88b994579437003c4ef38fba22e650d77003c4e3ee8aa62e50cf87003c4e3f33ba22e651127003c4ebb8fba22e651437003c4e3ee88b994448fe7003c4e3ee88b99435cc5700000f138fba29f651436003c4e3f57ba22e65143700000f138fba27d8b97e6003c4e3f33ba22e5f9437003c4e3f23ba22e650747003c4ea78fba22e650d7700000f138fcb2e88b9436
  | 7, 4, 10 => 0x3c4e3ee88b9434b4ad700000e3ee88b9944480b6003c4e3ee88c62e65143700000f138fc8ee88b97e6003c4e3ee88d22e651437003c4e3ee88b99450d247003d3f138fba19450c74700000f138fba2a950c746003c4e3ee88b99450cee7003c4e3ee88b9ef651127003d9f138fba22e650d7700000e3ee88b97e50c0b6003c4e3ee89962e861947003c4e3ee88b9945dd43700000f12e88b9944b4196003c7f138f8b99450c3e7
  | 7, 4, 11 => 0x3c4e3ee88ba0c779947003ddf138fba22e831947f3fc4e3f7eba22e6514380038fdfae8b722e651437003c4e3ee88b99450c9a700000f138f8b9944b43e6f138fdfae88ba0c651438003c4e3ee88b9945cd2d7003c4e3ee88b99450ca57003c4e3ee8651431d06c7003e1f138f8b99450c3e7f138fba22e6516350cad8003c4e3f23ba22e855947003c4e3ee88b99450d007003e0f138fba22e651437f138fba2dc8ba11651438
  | 7, 4, 12 => 0xf13a9e3ee88ba0c6003e3f138fba22e651437003c4e3f02ba22e651437003c4ecb8fba22e5f9437003c4e3ee88b9940f8327003c4e3ee88b97e50c0b7003c4e3ee89c62e65143700000f138fba22e5ed436003c4ba22e65143064157003c4e3ee88b9ab651437003c4e3ee88ba0c5b1437003c4e3ee8b567d8b9947f67c4ef38fba22e65143800000f13b2ba218651436f138fba22e8899450cd78003c4e3ee88b99450d3c7
  | 7, 4, 13 => 0x3ddf138fba19450c747003c4e3f23ba2d58b9947003c4e3f4dba22e651437003c4e3ee88ba1150cad700000f138fba25b8b9946003c4e3ee88ba0c65167700000f12e89f62e650196003c4ccee88b99450c197003c4e3ee89762e6514370038fba2d58b99450c0b7003c4e3ee88b99450d397003c4ecb8fba22e651127f138fba22e65143420ad8003c4e3ee88b9944480b700000f138bba22e651436003c4e3ee88b99450c667
  | 7, 4, 14 => 0xf1323ba22e650196f138fdfae88b9945f943800000f138f9f62e6503e6003c4e3f338b99450c3e7003c4e3ee89f62e65173700000ba22e651430640b6f138fba2dcaa62e65143800000f138fba22e635436003c4e3ee88ba18831947003c4e3ee89f62e50cad7003c4e3ee88b99450c0e7003c4e3ef8ba22e50cad7003c4e3ee891a2e50cad7003c4e3f1dba22e651437003c4e3ee88b99450c747f138fdfae8b722e651438
  | 7, 4, 15 => 0x3d9f138fba22e651397003c4e3ee86516750c747f138fba22e8319450c818003c4e3ee88ba0c650d7700000f138fba22e5f943600000f678fba222651436f13a0e3f7eba22e651438003c4e3ee88b9431d0667f138fba22e6514335c3e8
  | 8, 0, 0 => 0xf138fba22e8319450dfd9f138fba22e651437f13bce3ee88b99450dfc4ea78fba22e651437003c4e3ee88b99435dbc4e3ee8aa62e651437f138fdfae88b99450dfc4e3f23ba22e651437f138fba27d8b99450dfc4e3ee88ba11651437f138fba22e651434b5c00f138f8b99450c3e6f138fba22e6517350dc00f12e88b99450c196f138fba2d58b99450dc00f138fba22e651126
  | 8, 0, 1 => 0xf138fba22e8899450dfc4e3ee88b9945b1437003c4e3ee88b99450dbc4ecb8fba22e651437f138fba22e6514302dc00f138fc8ee88b99460038fba22e6514302d800f138fba27d8b9946f138fccee88b99450dc00f138fba22e6512d6f87c4e3ee88b99450dc00f138fba22e50cad6f13a0e3ee88b99450dfc4e3ee88b9945f9437f138fba2dc8b99450dfcff138fba22e651437
  | 8, 0, 2 => 0xf138fba22e65143401fc4e3f57ba22e651437f138fba22e6514335dfc4e3ee88ba18651437f138fba22e6516750dfddf138fba22e651437f4fc4e3ee88b99450dc00f138fba2a98b9436f138fba22e65143421fc4e3ee88b99450cad7003c4e3ee8651431d1bc4e3ee88b99450cf87f138fba22e65143449fc4e3ee88b99450c197003c4e3ee88ba0c651bc4e3ee88b99450c3e7
  | 8, 0, 3 => 0x3c4e3ee88b97e50dbc4e3ee88b99450c747
  | 9, 0, 0 => 0xf138fba22e651436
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
  | 0, 0 => 0x1fe3fc000001e1e1bc3000001999973200000066668cd0000001e1e43c000001fe01c0300000001ffc0000000000003ff
  | 0, 1 => 0xfc3c2000003c0fc03e0000003003ffffffffff003ffe0000000000001fffffff000001fffffff000001ffffc00000001fe003ff
  | 0, 2 => 0xffffe00003fc0ffffe00000000fc00000003ff003fc000003fc003c3c00003c30e3332000033201cccc66668cd01cccc00000cd
  | 0, 3 => 0x320001400f0000c00008000ffffffffffff0fffffffffc000ffffffe01fff0ffffe01fffff0ffffe00003ff0ffffe00003ff
  | 0, 4 => 0xf00ccc0000000f000000066800ffc3c2001e43cf003c2001e4000003020018400ffc3c2000603cf000c00006000f0003e0001c00
  | 0, 5 => 0xfffffe0066bfff1cccc00668cdf03ffe01ffc00f03ffe0066800f00ccdffffffff00ccc66668cdf00ccc01ffc00f00ccc0066800
  | 0, 6 => 0x3f3e01f9c00003c3c01e1bc3003c3c01e18000e333201997320033339999732003332019940000333200000000000000199400
  | 0, 7 => 0xf03ffe01ffffff03ffe01ffc00f03ffe01ffc00f03ffe01fe000f03ffe0000000f0000001ffc00003ff201ff400003fc001fe000
  | 0, 8 => 0xffc0020600000f1c0006600801f1c0000600000fffffe01fffffffc00001ffffff03fffffffffff03ffffe003fff03fffffffc03
  | 0, 9 => 0xffc0021e1e43cffc003fe01c03ffc0021e00400ffc00200000000e000398014020e00021800400ffc3c2060003cffc003fe01c03
  | 0, 10 => 0xf1c00c66668cdf1c00dfe01c03f1c00c6600801f1c00c0000000f000006600800ffc3c21e1e400ffc3c21e0043cffc003fffffff
  | 0, 11 => 0x19801400f1cccc6666801f1c03e6601c01fffffe6600bfff1cccc66008cdffc03ffe01c03ffc03e6600803f1c00dfffffff
  | 0, 12 => 0x3de1e1bc300003de00180300003c00000000e333399994020e333398017320e003399997320e003398014020e00320000000
  | 0, 13 => 0xf00001fe01c000fc033fe01403ffc00dfe008030fc001fe000030e003ff801c0300003df801c03003c3de1e1803003c3de001bc3
  | 0, 14 => 0xffc03e01fe3fcffc03fffffc03ffc03ffe01fffffc03ffe01c03ffc03ffe01c00ffc03ffe00003ffc03e0000000ffc001fe01c03
  | 0, 15 => 0xf00000060600001c000060000cffffffffffc030fffc1fffe003fffffffe01ffff03fc1fe01ffcfffffffe01c03ffc03ffffffff
  | 1, 0 => 0xffc3c2060603cffc3c20000000ffc0c2060600cf1c0c1ffffffff1c0c066668cdf1c0c01e1e43cf1c0c0060600cf1c0c00000000
  | 1, 1 => 0xffc0c21e0640cf1cccc066680cf1c3c2061e40cfffffe06063fff1cccc06060cdffc3c3fffffffffc3c26666bffffc3c21e1e43c
  | 1, 2 => 0xe333218187320e030399997320e030218184300e030200000000000001818400ffc3fffe07c3fffc0fffe07c0ff1c0cc660680d
  | 1, 3 => 0xfc0001e0003c0e03c2181e43c0e03c2001e03c0003c0181e43c0003c001fe3fc0003c0001e03c0e033398194320e33321999430
  | 1, 4 => 0xffc0001e1e43cf003c01e1e43cf000001e1e4000fc3c21e1e43c0fc3c01e1e03c0fc3021e1843c0000001e18400ffc0c01e0603c
  | 1, 5 => 0xffc3c21fffc3cffc3c21e1e7ffffc3c21e1e43cffc3c21e1e400ffc3c21e0003cffc3c2001e03cffc3c21818430ffc3c20000000
  | 1, 6 => 0xf03c3c1e1e7c3ffcfce1e1e4fdffc3fe1e1e43ffffffe1e1e43cffc3c3fffffffffc3c3e1e1bc3ffc3c27e7ecfdffc3c3fe1fc3f
  | 1, 7 => 0x3fde01f83f0e03f3981f43effc3ce7e1ec3dfffffe1fffc3c0ffc3c1fe183cffcfce1e7ec3cffc3fe1e1fc3cfffffe1e1e7ff
  | 1, 8 => 0xccc60668cd000ccc00660cc000cc000660cc000c3de0618c3003c3c6060bc3000c0c60608c1ffc3fffe1fc3ff00001fe1fc00
  | 1, 9 => 0xf00c0c66668c1f00001ffffc00f000006666800f00000000000001ccc066660cd01cc0c66608cd01c00066000cd01c0000000000
  | 1, 10 => 0xf1cccc66668cdf1cccc6666800f1cccc66000cdf1cccc00660ccf1cccc60608c1f1cccc0000000f1c00066668cdf00cc066668cc
  | 1, 11 => 0xffccfe66668cff1fffe66668cdf1cccdffffffff1cccd9999732f1cccc7e7ecfdf1cccdfe67ccff1cccc67ffccdf1cccc6666bff
  | 1, 12 => 0x1f33267994cdf1cfce667eccdf1ccfe6667ccdffffffffffffffffffe6666bfffffffe0000000fe33326666b32ffcfce66668fd
  | 1, 13 => 0xe0f0e7878cf1ffccfffe67ccff00001fe67c00000cfde0678cf0e0cf398674ceffcccffe67ccfffccce7e66ccdf1fffe67ffccd
  | 1, 14 => 0x30300000000000001818100000000180003020030000180300ffcffffe7fcffffcfce7e7ecfdf000007e7ec000e0fc2187e4fc
  | 1, 15 => 0x3300000000000000001980000000000000330f1f0f1878730e00303de181b030e3033998170200333381997020030318181302
  | 2, 0 => 0xe00000000000000001980000000333181993320033300198330f1f30c6798b310e3302199873000333201997300033000198330
  | 2, 1 => 0x1818100000000000000000e330199983320e30319981332fe0ccd9866b320e030398187320e003398017320e00019800332
  | 2, 2 => 0xe003399994020033339999400000001fffffff000001ffffc000000019999732000001999940000000198000000000000198000
  | 2, 3 => 0x303199997020030319999400003031818130200303000000000000019999702003001999970001cccd99994cd0e03039999430
  | 2, 4 => 0xe000000000000033319999732003331999973000330199997300033019999400003300019833000330000000000000019999730
  | 2, 5 => 0xe333201994000e333200003320e333200000000e330199997320e303199997320e000199997320e000199994000e00019800332
  | 2, 6 => 0xe333200003300e333381813020e333381810000e333380003020e333201803000e333266668cd0e333218184300e33339801402
  | 2, 7 => 0xe333399994000e333399983320e333399813320e333398003320e333398000000e333381993320e333201983300e33320198000
  | 2, 8 => 0xe33339f9f73e0e3333ff99f330e333399fff320e333399997ff0e333399997320e333399997320e333399997300e33339999702
  | 2, 9 => 0xff3f3999973e0ff33f99997330e3fff99997320e3333fffffff0e3333fffff320e3333ff997ff0e333399ff7fe0e3333f9f9ff3
  | 2, 10 => 0xffffffffffff0fffff99997ff0fffff99997320ffffe00003ff0ffffe00000000ff33399997ff0e3ff399997fe0e3f3f99997f3
  | 2, 11 => 0xfff3c21f9e73cfff33fff99f330ff333ff997330e333ff999f3300003df999c03fe3fff99fff320e3ff399ff7320e3f3f99f9f32
  | 2, 12 => 0x3c0001e03c0003c00000000000000001e000000000000003c0fff3f39f9f73effc3c39f9f43c0ff3339f9973e0e33f3999f73e
  | 2, 13 => 0xc0de060bc3f003c3e01e7c300003de001bc3000001e0003c30000000000000000001e000000003c3181e13c2fffc021fe07c0
  | 2, 14 => 0x3c01e1e1bc0003031e1e1b020fc3c3e1e183c00003de1e1803000001e1e18000000000000000003c01e1e03c3003031e1813c3
  | 2, 15 => 0x3c3c00003c3003c3c0000000003c01e1e1bc3003031e1e1bc3000001e1e1bc3000001e1e1800000001e0003c30000000000000
  | 3, 0 => 0x3c3d8181302003c3d8181000003c3d8000302003c3c0180300003c3c60608c1003c3c1e1e43c003c3de001803003c3c01e1800
  | 3, 1 => 0x3c3de1e03c3003c3de1813c3003c3de0003c3003c3de000000003c3d81e13c2003c3c01e03c0003c3c01e0000003c3c00003c0
  | 3, 2 => 0x3c3dffe1fc3003c3de1fffc3003c3de1e1bff003c3de1e1bc3003c3de1e1bc3003c3de1e1bc0003c3de1e1b02003c3de1e1800
  | 3, 3 => 0x3ffde1e1bff003fffe1e1bc3003c3dfffffff003c3dfffffc3003c3dffe1bff003c3de1ffbff003c3df9f9ff3003c3de7e7bcf
  | 3, 4 => 0x3f3fe1f9fc3003f3fe1e1bc3003f3e0199400003f3e0000000003c3de1f9fc3f03cfde1e7bc3003c3fe1e1fc30fffffe1e1bff
  | 3, 5 => 0xfffc3ffe01c030e3c3ff9e1fc3003c3df9e1fc3f1fc3de7e1bc3f03fffe1fffc3003fffe1fffc3003ffde1ffbc3003f3ff9f9ff3
  | 3, 6 => 0xf1fcfc0000000f03c3de7e7bc3f1cccde7e78cdf00001e7e7800f1cccde666bcf003cfde1e7bcff1fccc67e6bcdfffc3fffe1fc3
  | 3, 7 => 0x3f0001f83f0003c0001f83c0ffffffe7e7bfff1fcfdffffffff1fcfde7e7bcff1fcfde1e1bc3f1fcfc66668cdf1fcfc060600c
  | 3, 8 => 0xe3f3399f97f20e3f3201e03c00e3f3399997320e3f320000000003c0199f97c00e333399f973200000199f94000e333399997f2
  | 3, 9 => 0x1f8003c3003f3fe1f9ff3003f3de1f9bf3003f3de1e1bc3003f3c0198330003f3c0000000003c3de1f9bc3003c3de1e1bf3
  | 3, 10 => 0xe3333f9997f30e3333e0003c30e333399997320e33320000000000001f9997c30e3333f999732000001f9994000e0001f8003f3
  | 3, 11 => 0xe33320000000000001f9f9c00000001e1e1800000001999940000000000000000e3f33f9f97f30e3c3df9e1bf3003c3df9e1bc3
  | 3, 12 => 0x3c3de1e1bc3003c3d9999702003c3d9999400003c3c0000000000001f9f9fc30e3333f9f9f320e3333e1e18000e33339999732
  | 3, 13 => 0x3c3df9f9fc3003c3df9f9c00003c3df9e1bc3003c3df9997c3003c3df8003c3003c3de1f9bc3003c3d99f97c0003c3c01f83c0
  | 3, 14 => 0x3f3c0000000003c3df9f9ff30e3f33f9f9ff2003f01f9f9ff0003f3ff9f9fc3003c3dfffffff003c3dfffffc3003c3df9f9ff3
  | 3, 15 => 0xe3c3df9f9ff30e3333f9f9ff30e0001f9f9ff3003f3df9f9ff3003f3df9f9fc3003f3de1f9bf3003f3de1e1bc3003f3d9999730
  | 4, 0 => 0xe3f3ff9997f30e3f3ff8003f30e3f3fe1f9bf30e3f3f99f97f20e3f3e01f83f00e3f3fe1e1bc30e3f3f99997320e3f3e0000000
  | 4, 1 => 0xffffff9f9fff0e3f3ffffffff0e3f3ff9f9ff30e3f3ff9f9fc30e3f3ff9f9f320e3f3ff9f9c000e3f3ff9e1bf3
  | 4, 2 => 0x3c0001e03fc00330001983fc000cc000663fc0003c0001e3fcf0003e0001ffc00000000003fc0000000000000
  | 4, 3 => 0x1fe3fc00000001fe00000000000003fc003c0001fe3c000330001fe3300003c001fe03c0fc03e01fe00300000001fe000
  | 4, 4 => 0x3fc000003fc003fc00000000003fc001e03c0003fc00198330003fc1fe01c03003fc00000000003c0001fe3fc00330001fe3fc
  | 4, 5 => 0x3fc001fe3ff003fc001fe3fc003fc001fe3fc003fc001fe3c0003fc001fe330003fc001fe000003fc001e03fc003fc001983fc
  | 4, 6 => 0x3fc001ff7fcf03fcc01febfc003fc201fe7fc0ffffe01fe3ff003ffc01fe3ff003ffe01fe3fc003fc1fffffff003fc001ffffc
  | 4, 7 => 0xffffc207fe3fcf1ffc007fe3fcf03ffe01ffffc003ffe01ffffc003ffc01ffbff003ffc01ffbfc003ff201ff7fc003ff201fe3fc
  | 4, 8 => 0xffffc3fffffffffffc21ffe7fcffffc201fe3fcffffc21e1e43cffffc20000000ffc3c21ffe43cffc3c21e1e7fc0e3fc219fe7fc
  | 4, 9 => 0xf1ffcc67febfdf1ffcc01fe3fcf1ffcc66668cdf1ffcc0000000f03fc067febfcf1cccc67fe8cdf0000067fe800f1cccc6666bfd
  | 4, 10 => 0x199997fc0e3333999973200000199994000e000198003fe003ff181ff3fe003ff001fe3fcfffffe67febfff1ffcdfffffff
  | 4, 11 => 0x1999940000000000000000e3fc199fe3fe0e3f3399f97fe0e333399997fe0e333200003fc0e333399997320e33320000000
  | 4, 12 => 0xe3f3399ff7f2003c3199ff7c20e333399ff7320e333201fe0000e333399997320e3332000000000000199ff40000000001fe000
  | 4, 13 => 0xe333399ff7fe0e000199ff7fe003ff199ff7fe003ff001fe3fc003fc199ff7fc003fc001fe3fc003fc19999400003fc00000000
  | 4, 14 => 0xe3ff398003fe0e3ff381ff3fe0e3ff201fe3fc0e3ff399f97f20e3ff381e13c20e3ff399997320e3ff200000000e3fc199ff7fe
  | 4, 15 => 0xfffff99ff7ff0e3ff3fffffff0e3ff399ff7fe0e3ff399ff7fc0e3ff399ff7320e3ff399ff4000e3ff399fe3fe0e3ff399997fe
  | 5, 0 => 0x3f3de1f9bff003c3de1e1bff003c3c00003fc003c3de1e1bc3003c3c0000000003c3de1e1bc3000001e0003ff00000000003fc
  | 5, 1 => 0x3c3de1ffbc3003c3c01fe000003c3de1e1bc3003c3c0000000000001e1ff80000000001fe000003fc1e1fe3ff003fc001fe3fc
  | 5, 2 => 0x3fc001fe3fc003c3de1ffbff003c3c01fe3fc000001e1ffbff00000001fe3fc003fc1e1ffbfc003fc001fe3fc003f3de1ffbf3
  | 5, 3 => 0x3ffc01fe3fc003ffc01fe000003ffc00003fc003ffde1f9bf3003ffde1e1bc3003ffd8199332003ffc0000000003fc1e1ffbff
  | 5, 4 => 0x3ffde1ffbc3003ffde1ff800003ffde1fe3ff003ffde1e1bff003ffde0003ff003ffd81ff3fe003ffc01ffbfc003ffc01fe3ff
  | 5, 5 => 0xf1fffde7ffbfff1fffc67febfd003fffe1fffff003ffe01ff7fc003ffe01fe3fc003ffdfffffff003ffde1ffbff003ffde1ffbfc
  | 5, 6 => 0x1f9ffc0000000199ff4000e3ff3f9ff7ff0e3f3ff9f9fff003c3df9f9fff003c3df9f9fc30e3333f9997ff0e333399997fe
  | 5, 7 => 0x3c3df9fffc3003c3de1ffbc3003c3d99ff400003c3df9f9fc3003c3de1e1bc3003c3c00000000e3333f9fff320e333399ff732
  | 5, 8 => 0x3ffdf9f9fc3003ffde1e1bc3003ffd9999400003ffc00000000e3ff3f9ffffe003fc1f9ffffc003fc001fe3fc0e3f3ff9ffff3
  | 5, 9 => 0xe3ffff9f9ff30e3fffe1e1bc30e3fff99997320e3ffe0000000003ffdf9fffff003ffde1ffbff003ffd99ff7fc003ffc01fe3fc
  | 5, 10 => 0xe0001fe00332003ffffe00000000001fe0000000000000000000e3ffff9fffff0e3fffe1ffbff0e3fff99ff7fe0e3ffe01fe3fc
  | 5, 11 => 0xfc001e0003c30fc00198003320fc00001ffc000fc0000000000000001fe003ff000001fe003fc000001fe003fc000001fe003c3
  | 5, 12 => 0xfc001fe003fc0fc001fe003c30fc001fe003320fc001fe000000fc001e0003ff0fc00198003fe0fc00000003fc0fc0000000000
  | 5, 13 => 0xffc00dfe00bff0fc003fe017ff0fc003fe007ff0ffffffe003ff0fc001fffffff0fc001fe01fff0fc001fe003ff0fc001fe003ff
  | 5, 14 => 0xffc3c21e1e43cffc3c3fe1e43cf00001fe1e4000fc303fe187ffffc0c1fe063ffffc03ffe01fff0fc033fe017ff0fc001fe017ff
  | 5, 15 => 0xffcccdfe66bffffcccdfe003ffffcccc66668cdffcccc0000000ffc001fe66bfff1cccdfe668cdf00001fe66800ffc3c3fe1e7ff
  | 6, 0 => 0x1ff99400000001fe00000000001999940000000000000000ff301ff983ff0ff031ff813fffffffffe66bffffcccdfffffff
  | 6, 1 => 0xe3333ff997fe003301ff997fc0e3333ff997f3003031ff997c30e3333ff997320e3333fe000000e333399997320e33320000000
  | 6, 2 => 0xff33200000000ff301ff997ff0ff031ff997ff0fc001ff997ff0fc001fe003ff0fc001fe000000fc00199994000fc0000000000
  | 6, 3 => 0xff333ff983ff0ff333ff813ff0ff333fe003ff0ff33399997fe0ff33201983fc0ff333f9997f30ff333e1813c30ff3339999732
  | 6, 4 => 0x1ffe18000ffc01ffe03ff0fffffff997ff0ff333fffffff0ff333ff997ff0ff333ff997ff0ff333ff997320ff333ff99400
  | 6, 5 => 0xfc001ffe1bff0fc001fe003ff003c3dffe1bff003c3dffe1bc3003c3dfe00000003c3de1e1bc3003c3c0000000000001fe00000
  | 6, 6 => 0xe3333fff9f32000001fff9c000fff33fff97fffffcfdffe7bff0ffc3dffe1bff0ffc3dfe003ff0ffc3de1e1bc30ffc3c0000000
  | 6, 7 => 0x3f3dfff9fff0e3f3ffff9ff3003c3dfff9fc3003c3dffe1bc3003c3dff99400003c3df9f9fc3003c3de1e1bc3003c3c0000000
  | 6, 8 => 0xfff3ff9f9ff30fff3fe1e1bc30fff3f99997320fff3e00000000ffc3dfff9fff0ff333fff9fff0fc001fff9fff0fc001fe003ff
  | 6, 9 => 0x3fc1fe00000003fc001fe3fc000001fffe000000001fe000000fff3ffff9fff0fff3fffe1bff0fff3fff997ff0fff3ffe003ff
  | 6, 10 => 0xfffc1fffe3ff0fffc1fe003ff0fffc001fe3fc0fffc000000000fc001fffe3ff0fc001fe003ff0fc00001fe000003fc1fffe3fc
  | 6, 11 => 0xe3ff3ffff7fe0e3ff3fe00000003fc1ffff7fc003fc001fe3fc0e3333ffff732000001ffff400000001fe00000ffffcdfffebff
  | 6, 12 => 0xffff399997320ffff200000000fffc1ffff7ff0ff333ffff7ff0ff33201fe0000fc001ffff7ff0fc001fe003ff0fc00199ff400
  | 6, 13 => 0x3ffc01fe3fc003c3dffffbc30ffff3ffff7ff0ffff3fffe3ff0ffff3ff997ff0ffff3fe003ff0ffff399ff7fe0ffff201fe3fc
  | 6, 14 => 0x3c3dfffffc3000001ffffc00000001ffff4000ffffdffffbff0ffffdfffe3ff0ffffdfe003ff003ffdffffbff003ffdfe00000
  | 6, 15 => 0xf0000000003fff0000000000000ffffffffffff0fffffffff7ff0ffffe0000000003ffdfffffff003ffc01fe3fc003ffc0000000
  | 7, 0 => 0xf000000000000f00001e1e1800f00001e000000f000019999400f000019800000f000006666800f000001e1e400f00001fe01c00
  | 7, 1 => 0xf00001ffffc00f00001fffe000f00001ffe1800f00001ff99400f00001fe00000f00001e1ff800f0000199ff400f0000001fe000
  | 7, 2 => 0xf1cccc0000000ffc3c3ffffc3cffc3c21e1e43cffc03fffffc03f03fffffffc00f00001ffffffff00001ffffc03f00001ffffc00
  | 7, 3 => 0xfe3333ffffc00fe33339999732fe33320000000fe0001fffff32f03301fffff30f03031fffff02f1cccdffffccdf1cccc66668cd
  | 7, 4 => 0xf03c3de1e1bc3f03c3c0000000f00001fffffc3f00001ffffc00f00001e0003c3f000000000000f03c01fffffc0fe3333fffff32
  | 7, 5 => 0xf03fc00000000f00001ffffffcf00001ffffc00f0000000003fcf000000000000fe3f3fffffff3f03c3dfffffc3f03c3dffffc00
  | 7, 6 => 0xffc0000000000f03ffdffffffff03ffdffffffcf03ffc0000000fe3ff3ffffffef03fc1ffffffcf03fc1ffffc00f03fc001fe3fc
  | 7, 7 => 0xfffc3c0000000fff333ffffffffff3320000000ffc001fffffffffc001ffffc00ffc001fffe3ffffc001fe003ffffc00001fe3fc
  | 7, 8 => 0xfffffe01ffc00fffffe00003fffffffe0000000fffffe0000000ffffc1fffffffffffc001fe3fcffffc00000000fffc3dfffffff
  | 7, 9 => 0xffffff9999732ffffff9999400ffffff9800332fffffe0198330ffffff8181302fffffe66668cdfffffe1e1e43cfffffffe01c03
  | 7, 10 => 0xfffffe00003fcfffffe0000000fffffff9f9ff3fffffff9f9fc3ffffffe1e1bc3ffffffe1e1800ffffffe0003c3fffffe01e03c0
  | 7, 11 => 0xffffffffe1bffffffffff997fffffffffe003fffffffffe00000ffffffe1ffbffffffff99ff7fefffffe01fe3fcfffffe01fe000
  | 7, 12 => 0xfffffffffffffffffffffffffcfffffffffffc3fffffffffff32ffffffffffc00fffffffffe3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaa154000000a0a0140000000888811000000022220440000000a0a014000000000000000000000000000000000000000
  | 0, 1 => 0x4814000000280240140000003000000aaaa1540000000000000000000aaaa154000000aaaa154000000aaaa154000000aaaa154
  | 0, 2 => 0x6d55400002ab06d55400002ab06d55400002ab04954000002a80254140000283061110000022200c44422220cd00c4440000089
  | 0, 3 => 0x1000220001400200008000080006d554aaaa3ff06d554aaaa3ff06d55400002ab06d55400002ab06d55400002ab06d55400002ab
  | 0, 4 => 0x600888004480060088800448005483c20014428500282001440010020200104004481c00004028400080000400030002a0001c00
  | 0, 5 => 0x66dddc0044aab60cccc004488960088800448006008880044800600888aaee954600888226684460088800448006008880044800
  | 0, 6 => 0x302a2a0151c00227c3c0141a83202828014180016333201116221022228999510102222011140010222201114001022220111400
  | 0, 7 => 0x702aaa0155c00702aaa0155c00702aaa0155c00702aaa0155c00702aaa0155c00702aaa0155c00502aa20155400402a800154000
  | 0, 8 => 0x81000004000008100000400000810000040000076fffe0155eab76fffe0155eab702aaaabffd54702aaaabffd54702aaa0155c00
  | 0, 9 => 0x9900021e0a4149900021400400990002140040099000214004001800021000400180002100040085814004000288100000400000
  | 0, 10 => 0xa1400c6622845a1400c4400801a1400c4400801a1400c4400801a100084400800d9028214144009d81421400428990002beaa554
  | 0, 11 => 0x1800231001400e1488c4444801b1402e4401c01a7d55c4400aaba1c44c4400889a3401c4400803a3401c4400803a1400ceeaa955
  | 0, 12 => 0x22403de0a194322403d400180322403d40018031a223311114021e113310016221a003398895121a003310014021a00331001402
  | 0, 13 => 0xb9002b5401c009b40375401403ab401d54008038b401554000033a403f5001c033a403f5001c0322683d414180322543d4001a83
  | 0, 14 => 0xbb403ffeabd57bb403f5401c03bb403f5401c03bb403f5401c03bb403f5401c03bb403f5401c03bb403f5401c03bb403f5401c03
  | 0, 15 => 0xc100800606004818040060200cfb6abf5555c03cb6a955554003bfd57f5401eabbd956b5401ea8bb403f5401c03bb403ffeabd57
  | 1, 0 => 0xc581c0060602cc581c00404028c180c0060600cc180c0aeae15cc180c0262604cc180c00e0e01cc180c0060600cc180c00404008
  | 1, 1 => 0xd980c2160640ce188c8064680cd182c2061640cc7d5d406062afc1c4c4060608dc581c0aeae17cc581c0262606cc581c00e0e03c
  | 1, 2 => 0x1e131218186321c030298985301c030218184301c030210104201802021818410ffc1ff5607c2ffbc0ff5607c0fe1c0cc460680d
  | 1, 3 => 0x8d81401e0a03c5c83c21a1e43c5c83c21a1e43c5c83c21a1e43c4483c0aabe17c4483c00a1e03c1e033318194321c23221919430
  | 1, 4 => 0xdd83c21e1e43cdd83c21e1e43cd902821e1e414dd83c21e1e43ccd83c01e1e03c9d83421e1a43c9902021e1a414cd81c01e0e03c
  | 1, 5 => 0xdd83c21e1e43cdd83c21e1e43cdd83c21e1e43cdd83c21e1e43cdd83c21e1e43cdd83c21e1e43cdd83c21c1c438dd83c21414428
  | 1, 6 => 0xdb56961e1e697ddc7c61e1e4bddfc3d61e1e43fdd83c21e1e43cdd83c2bebe57cdd83c2b4b4568dd83c23e3e47cdd83c21e1e43c
  | 1, 7 => 0x66c3fd4a1f83f5e83f31a1f43efdc3ce5e1ec3dfdabea1f5fc3cada9681f4b83cfd8bca1e5ec3cfd83ea1e1fc3cdfd7d61e1e6bf
  | 1, 8 => 0x60cccc62668cd60cccc62668cd408cc022660cc224c3d60618c3225c1c6060ac3204c0c60608c1ffc3ff5e1fc3ff902ab5e1fc14
  | 1, 9 => 0xe14c8c66668c5e10888eeee954e108886666844e108884444800c1ccc466660cda1cc4c66628cd81c44466220cd81c4444400089
  | 1, 10 => 0xe1cccc66668cde1cccc66668cde1cccc66668cde1cccc66668cde1cccc64648c9e1cccc4444889e1cccc66668cde18cc866668cc
  | 1, 11 => 0xe3ccdc66668cfe1cccc66668cde1cccceeee9dde1cccccccc999e1cccc6e6e8dde1cccc66668cde1cccc66668cde1cccc66668cd
  | 1, 12 => 0x91e66667334cdf1cece6676ccdf1ccee6667ccde7dddceeeebffe7dddc6666aefe7dddc4444aabe719986666a66e5cdcc66668ed
  | 1, 13 => 0x3c4f0e7878cf1fbccff7667ccff908ab7667c4462ccfd62678cf5a8cf332674cef9ccce7666ccdf9ccce7666ccdf1eeee6777ccd
  | 1, 14 => 0x230310101202002021818110002101180803020030008180300ffcfff7e7fcfffdcfce7e7ecfdf90a8a7e7ec545c8fc23a7e4fc
  | 1, 15 => 0x43300011022000220089981100411008888330c3b0f1878730e22703dc181b031a3033918170212323381917020230318181302
  | 2, 0 => 0xe11111000222080001988811006333189993320633318999332a5730ccd98b311c3302999873014332289997300433008998330
  | 2, 1 => 0x182223919150018222311114000e331199983320e313199893326e199998ccb321e131398987321e113398897320e11119888332
  | 2, 2 => 0x1a223399995121822239999510182223bbbb554182223bbbb5541822239999510182223999951018222399995101822239999510
  | 2, 3 => 0x1a323399997121a323399997121a323391917021a323311116021a32339999712183223999971018e66799995991c23239999530
  | 2, 4 => 0x1e333311116221e333399997321e333399997321c332399997301c332399997301c332399997301c332311116201c33239999730
  | 2, 5 => 0x1e333311116221e333311116221e333311116221e333399997321e333399997321e333399997321e333399997321e33339999732
  | 2, 6 => 0x1e333399997321e333391917221e333391917221e333391917221e333391917221e333333336661e333319196321e33331111622
  | 2, 7 => 0x1e333399997321e333399997321e333399997321e333399997321e333399997321e333399997321e333399997321e33339999732
  | 2, 8 => 0x1e33339b9b7361e333399997321e333399997321e333399997321e333399997321e333399997321e333399997321e33339999732
  | 2, 9 => 0x1eb373999973a1e733799997331e333399997321e3333bbbb7761e3333bbbb7761e3333bbbb7761e3333bbbb7761e3333b9b9772
  | 2, 10 => 0x1ef777bbbb7ff1ef77799997bb1ef77799997bb1ef77711116ab1ef77711116ab1ef77799997bb1eb77399997ba1e773799997b3
  | 2, 11 => 0xddb3c29f9e73cbf733fdd99f339f7337dd997333e733fd999f333a623fd999d137e3bbb99ddf325e3bb399dd7323e3b3b99d9f32
  | 2, 12 => 0x3c00a1e03c0003c000140280002800a1e0140001400a0a03c0dfb3f39f9f73edda3e39f9f53c9fb3739f9b73e5eb3f39b9f73e
  | 2, 13 => 0x225c1de0e0bc3525697e0b47c322543de0a1bc3025415e0a03c30254154000283000001e0a0140023c31a1e13c2993c02b5e07c0
  | 2, 14 => 0x203c29e1e1bc0223839e1e1b4224a969e1e196822683de1e1943202829e1e19402028294141800027c15e1e03c3027435e1a13c3
  | 2, 15 => 0x227c3d4141a83227c3d4141a83227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3d4141a83
  | 3, 0 => 0x227c3dc1c1b83227c3dc1c1b83227c3dc1c1b83227c3dc1c1b83227c3d6161ac3227c3d4b4ba97227c3d4141a83227c3d4141a83
  | 3, 1 => 0x227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3
  | 3, 2 => 0x227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3227c3de1e1bc3
  | 3, 3 => 0x26fd7de1e1beb227c3de1e1bc3227c3debebbd7227c3debebbd7227c3debebbd7227c3debebbd7227c3de9e9bd3227c3de3e3bc7
  | 3, 4 => 0x327e3fe1f1fc3327e3fe1f1fc3327e3f4151e83327e3f4151e83327e3fe1f1fc3627cbde1e5bc3327c3fe1e1fc326fd7de1e1beb
  | 3, 5 => 0xbb7c3f5541e833a7c3ff1e1fc33a7c3ff1e1fc3a37c3de5e1bc3727ebfe1f5fc3727ebfe1f5fc3627ebde1f5bc3327e3fe9f9fd3
  | 3, 6 => 0xe3fcfd4545a8be37cbde7e7bc7e1ecede7e79cde128a9e7e7944e3dcdde6e6bcf62fcfde3e7bcfe1fccce7e6bcdbb7c3ff5e1fc3
  | 3, 7 => 0x43f00a9f83f0003e00a9f83d0e7fdfde7e7befe3fcfdefefbdfe3fcfde7e7bcfe3fcfde5e5bcbe3fcfd6767acfe3fcfd4747a8f
  | 3, 8 => 0x1e3f33b9f97f21e3f33b1f17e21e3f3399d97b21e3f3311516a2183e23b9f97d01e3b33b9f9772182a23b9f95501e3733b9b97f2
  | 3, 9 => 0xa5415f8a83d3367f3fe9f9ff3267f3de9f9bf3267f3de1f1be3267f3dc9d9bb3267f3d4151aa3227e3de9f9bd3267d3de9e9bf3
  | 3, 10 => 0x1e7737f9b97f31e7737f1b17e31e7737d9997b31e773751116a31a7637f9b97d31e3333f9b9772182223f9b95500e5515f8a83f3
  | 3, 11 => 0x3e3b3b5151e22382a2bf9f9d50382a2bf1f1d40382a2bd9d9d10382a2b5151c001e7f37f9f97f32e7d3df9e9bf32a7c3df9e9bd3
  | 3, 12 => 0x3a7e3ff1f1fc33a7e3fd9d9f933a7e3fd9d9f933a7e3f5151e833a7e3ff9f9fd33e3b3bf9f9f723e3b3bf1f1f623e3b3bd9d9f32
  | 3, 13 => 0x3a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd33a7e3ff9f9fd3
  | 3, 14 => 0x3e7f3f5151ea33e7f3ff9f9ff33e3f3bf9f9ff23c3f2bf9f9ff03a7e3ff9f9fd33a7e3ffbfbfd73a7e3ffbfbfd73a7e3ff9f9fd3
  | 3, 15 => 0x3e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff1f1fe33e7f3fd9d9fb3
  | 4, 0 => 0x3e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff1f1fe33e7f3fd9d9fb33e7f3f5151ea3
  | 4, 1 => 0xaaaa1543eff7ff9f9ffb3e7f3ffbfbff73e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff33e7f3ff9f9ff3
  | 4, 2 => 0x402a80015400004bd40abea3fc04b740abba3fc449dc0aaee3fc4497c0aabe3fc34956aaaabffc049540aaaa3fc04954000002a8
  | 4, 3 => 0x44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc403e80abfe3d4443b80abfe37444abc0abfe17c426a94abfe157402a80abfe154
  | 4, 4 => 0x44bfc0abfe3fc44bfc0abfe3fc44bfc0a1f43e844bfc089dc3b844bfc001542a844bfc001542a844bfc0abfe3fc44bfc0abfe3fc
  | 4, 5 => 0x44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc
  | 4, 6 => 0x54bfe2abff7fc64bfc8abfebfc54bfc2abfe7fc46ffd4abfe3ff46ffd4abfe3ff44bfc0abfe3fc44bfc0abfe3fc44bfc0abfe3fc
  | 4, 7 => 0xc5bfc0affe3fcc5bfc0affe3fc74bfeaabffffc74bfeaabffffc66fffcabffbff64bfe8abffbfc54bfe2abff7fc54bfe2abff7fc
  | 4, 8 => 0xddbfc2bffe7fcddbfc2bffe7fcddbfc2bffe7fcddbfc21f5e6bcddbfc215546a8ddabc2bffe57cdd97c2bebe7fc5cbfc2bbfe7fc
  | 4, 9 => 0xe5ffcceffebfde5ffcceffebfde5ffcc6776aede5ffcc4554aa9e5bfc8effebfce1eecceffe9dde12a88effe954e5ddcceeeebfd
  | 4, 10 => 0x1cb763bbbb7fc1e3333bbbb776182223bbbb5540e9551baaa3fe46bff1abff3fe46bff1abff3fee7ffdceffebffe5ffcceffebfd
  | 4, 11 => 0x582aa399dd510582aa311554004ebfd1bbfe3fe1ebf73bbfb7fe1eb773bbbb7fe1eb773bbbb7fe1eb77399997ba1eb77311116aa
  | 4, 12 => 0x5e3fb3bbff7f65a3eb3bbff7d65e3bb3bbff7765e3bb3bbff7765e3bb399dd7325e3bb31155622582aa3bbff554582aa3bbff554
  | 4, 13 => 0x5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5cbfe3bbff7fc5cbfe3bbff7fc5cbfe399dd7b85cbfe311556a8
  | 4, 14 => 0x5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3b9fd7fa5ebff3b1f57ea5ebff399dd7ba5ebff311556aa5ebff3bbff7fe
  | 4, 15 => 0x5efff7bbff7ff5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe5ebff3bbff7fe
  | 5, 0 => 0x26ff7debfbbff26fd7debebbff26fd7debebbff26fd7de1e1beb26fd7d4141aab227c3debebbd706d555eaaa3ff06d555eaaa3ff
  | 5, 1 => 0x627ebdebffbd7627ebdebffbd7627ebde1f5bc3627ebd4155a83602aa9ebff954602aa9ebff95446ffd5ebfe3ff46ffd5ebfe3ff
  | 5, 2 => 0x66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff64bfe9ebffbfc64bfe9ebffbfc667fbdebffbf7
  | 5, 3 => 0x66fffdebffbff66fffdebffbff66fffdebffbff66fffde9fdbfb66fffde1f5beb66fffdc9ddbbb66fffd4155aab66fffdebffbff
  | 5, 4 => 0x66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff66fffdebffbff
  | 5, 5 => 0xe7fffdefffbffe7fffdefffbff76ffffebfffff76ffffebfffff76ffffebfffff66fffdebffbff66fffdebffbff66fffdebffbff
  | 5, 6 => 0x782aabfbffd54782aabfbffd545efff7fbff7ff3eff7ffbfbfff3eff7ffbfbfff3a7e3ffbfbfd71ef777fbbb7ff1ef777fbbb7ff
  | 5, 7 => 0x7a7ebffbfffd77a7ebffbfffd77a7ebffbfffd77a7ebff9fdfd37a7ebff1f5fc37a7ebf5155e837e3bbbfbfff767e3bbbfbfff76
  | 5, 8 => 0x7efffff9fdffb7efffff1f5feb7effffd9ddfbb7effff5155eab7ebffbfbffffe7cbfebfbffffc7cbfebfbffffc7e7fbffbffff7
  | 5, 9 => 0x7efffff9fdffb7efffff1f5feb7effffd9ddfbb7effff5155eab7efffffbfffff7efffffbfffff7efffffbfffff7efffffbfffff
  | 5, 10 => 0x8f1111feaa376890001feaa154890001feaa15489000154000007efffffbfffff7efffffbfffff7efffffbfffff7efffffbfffff
  | 5, 11 => 0x8fd555f4a03eb8fd555dc883bb8fd55554002ab8fd55554002ab8fd555feaa3ff8fd555feaa3ff8d9541feaa3fc8b5415feaa3d7
  | 5, 12 => 0x8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff
  | 5, 13 => 0xafd55dfeaabff9fd557feaa7ff9fd557feaa7ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff8fd555feaa3ff
  | 5, 14 => 0xdfd7d75e1e6bfdd83c3febe57cd90283febe5549fd757feba7ffcfd5d5feae3ffbfd57ffeabfff9fd577feab7ff9fd577feab7ff
  | 5, 15 => 0xefddddfeeebffefddddfeeebffefdddd7666aefefdddd5444aabefddddfeeebffe9cccdfeee9dde90889feee954dfd7d7febe7ff
  | 6, 0 => 0x992223ffbb554992223ffbb554992223dd9951099222355114008ff755ffba3ff8ff575ffab3ffefddddfeeebffefddddfeeebff
  | 6, 1 => 0x9fb773ffbb7fe9db763ffbb7fc9f7737ffbb7f79b7637ffbb7d79f3333ffbb7769f3333ffbb7769f3333dd997329f33335511622
  | 6, 2 => 0x9ff77755116ab9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777dd997bb9ff77755116ab
  | 6, 3 => 0x9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777fdb97fb9ff777f5b17eb9ff777dd997bb
  | 6, 4 => 0xa92829ffeb9548ffd55ffea3ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff9ff777ffbb7ff
  | 6, 5 => 0xaffd7dffebbffaffd7dffebbffaffd7dffebbffab7c3dffebbd7ab7c3dffebbd7ab7c3df5e1bc3ab7c3d5541a83ab7c3dffebbd7
  | 6, 6 => 0xbf3b3bfffbf76b92a2bfffbd549fff77fffb7ffeffdfdffefbffaffd7dffebbffaffd7dffebbffaffd7df5e1bebaffd7d5541aab
  | 6, 7 => 0xbfff7ffffbfffbf7f3ffffbff7bb7e3ffffbfd7bb7e3ffffbfd7bb7e3ffffbfd7bb7e3ffdf9fd3bb7e3ff5f1fc3bb7e3f5551e83
  | 6, 8 => 0xbfff7ffdf9ffbbfff7ff5f1febbfff7fddd9fbbbfff7f5551eabbfff7ffffbfffbfff7ffffbfffbfff7ffffbfffbfff7ffffbfff
  | 6, 9 => 0xcdbfc1fffe3fccdbfc1fffe3fcc92a81fffe154c92a81fffe154bfff7ffffbfffbfff7ffffbfffbfff7ffffbfffbfff7ffffbfff
  | 6, 10 => 0xcfffd5fffe3ffcfffd5fffe3ffcfffd5fffe3ffcfffd555542abcfffd5fffe3ffcfffd5fffe3ffcfffd5fffe3ffcdbfc1fffe3fc
  | 6, 11 => 0xdfbff3ffff7fedfbff3ffff7feddbfe3ffff7fcddbfe3ffff7fcdf3bb3ffff776d92aa3ffff554d92aa3ffff554efffddfffebff
  | 6, 12 => 0xdffff7dddd7bbdffff755556abdffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ff
  | 6, 13 => 0xeffffdffffbffeb7ebdffffbd7dffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ffdffff7ffff7ff
  | 6, 14 => 0xfb7ebffffffd7f92aabffffd54f92aabffffd54effffdffffbffeffffdffffbffeffffdffffbffeffffdffffbffeffffdffffbff
  | 6, 15 => 0xf92aab5555c00f92aab5555c00ffffffffffffffffffffffffffffffff5555eabffffffffffffffffffffffffffffffff5555eab
  | 7, 0 => 0xf92aabffffd54f92aabf5f5d40f92aabf5f5d40f92aabddddd10f92aabddddd10f92aab7777c44f92aab5f5fc14f92aab5555c00
  | 7, 1 => 0xf92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54
  | 7, 2 => 0xf9eeef5555c89fdabebffffd7cfdabeb5f5fc3cfb6abfffffd57f92aabffffd54f92aabffffd54f92aabffffd54f92aabffffd54
  | 7, 3 => 0xff3bbbfffff76ff3bbbddddf32ff3bbb5555e22ff3bbbfffff76fd3babfffff74fb3abbfffff56f9eeefffffdddf9eeef7777ccd
  | 7, 4 => 0xfb7ebff5f5fc3fb7ebf5555e83fb7ebffffffd7fb7ebffffffd7fb7ebff5f5fc3fb7ebf5555e83f93eabfffffd4ff3bbbfffff76
  | 7, 5 => 0xfdbfeb5555ea8fdbfebffffffcfdbfebffffffcfdbfebffffffcfdbfeb5555ea8ff7fbfffffff7fb7ebffffffd7fb7ebffffffd7
  | 7, 6 => 0xffffff5555eabffffffffffffffffffffffffffffffff5555eabffbffbffffffefdbfebffffffcfdbfebffffffcfdbfebffffffc
  | 7, 7 => 0xffffff5555eabfffffffffffffffffff5555eabfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 8 => 0xffffff5555eabffffff5555eabffffff5555eabffffff5555eabffffffffffffffffffffffffffffffff5555eabfffffffffffff
  | 7, 9 => 0xffffffddddfbbffffffddddfbbffffffddddfbbffffffddddfbbffffffd5d5fabffffff7777eefffffff5f5febfffffff5555eab
  | 7, 10 => 0xfffffffffffffffffffffffffffffffffdfdffbfffffffdfdffbfffffff5f5febfffffff5f5febfffffff5f5febfffffff5f5feb
  | 7, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 998 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 936 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_936 : ∀ i, 936 ≤ i → i < 960 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_960 : ∀ i, 960 ≤ i → i < 984 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_984 : ∀ i, 984 ≤ i → i < 998 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 14 984 = true)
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
private theorem wjoin_912_960 : ∀ i, 912 ≤ i → i < 960 → wireDOK i = true := range_split wcheck_912 wcheck_936
private theorem wjoin_960_998 : ∀ i, 960 ≤ i → i < 998 → wireDOK i = true := range_split wcheck_960 wcheck_984
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_960 : ∀ i, 864 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_864_912 wjoin_912_960
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_998 : ∀ i, 768 ≤ i → i < 998 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_998
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_998 : ∀ i, 0 ≤ i → i < 998 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_998
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 998 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_998 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 998 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 4 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_b0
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
private theorem z4_c2 : span (Z 4) 8 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 72 → Z 4 i = true := span_ok z4_c2
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := range_split z4_m0_0 z4_b2
private theorem z4 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := z4_m1_0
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
private theorem z5_c25 : span (Z 5) 25 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 825 → Z 5 i = true := span_ok z5_c25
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
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 825 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 825 → Z 5 i = true := range_split z5_m2_2 z5_m0_12
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 825 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5 : ∀ i, 0 ≤ i → i < 825 → Z 5 i = true := z5_m4_0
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
private theorem z6_c69 : span (Z 6) 32 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 6 i = true := span_ok z6_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c70 : span (Z 6) 32 2240 = true := by decide +kernel
private theorem z6_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 6 i = true := span_ok z6_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c71 : span (Z 6) 32 2272 = true := by decide +kernel
private theorem z6_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 6 i = true := span_ok z6_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c72 : span (Z 6) 32 2304 = true := by decide +kernel
private theorem z6_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 6 i = true := span_ok z6_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c73 : span (Z 6) 32 2336 = true := by decide +kernel
private theorem z6_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 6 i = true := span_ok z6_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c74 : span (Z 6) 32 2368 = true := by decide +kernel
private theorem z6_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 6 i = true := span_ok z6_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c75 : span (Z 6) 32 2400 = true := by decide +kernel
private theorem z6_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 6 i = true := span_ok z6_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c76 : span (Z 6) 32 2432 = true := by decide +kernel
private theorem z6_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 6 i = true := span_ok z6_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c77 : span (Z 6) 32 2464 = true := by decide +kernel
private theorem z6_b77 : ∀ i, 2464 ≤ i → i < 2496 → Z 6 i = true := span_ok z6_c77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c78 : span (Z 6) 32 2496 = true := by decide +kernel
private theorem z6_b78 : ∀ i, 2496 ≤ i → i < 2528 → Z 6 i = true := span_ok z6_c78
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c79 : span (Z 6) 32 2528 = true := by decide +kernel
private theorem z6_b79 : ∀ i, 2528 ≤ i → i < 2560 → Z 6 i = true := span_ok z6_c79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c80 : span (Z 6) 32 2560 = true := by decide +kernel
private theorem z6_b80 : ∀ i, 2560 ≤ i → i < 2592 → Z 6 i = true := span_ok z6_c80
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c81 : span (Z 6) 32 2592 = true := by decide +kernel
private theorem z6_b81 : ∀ i, 2592 ≤ i → i < 2624 → Z 6 i = true := span_ok z6_c81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c82 : span (Z 6) 32 2624 = true := by decide +kernel
private theorem z6_b82 : ∀ i, 2624 ≤ i → i < 2656 → Z 6 i = true := span_ok z6_c82
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c83 : span (Z 6) 32 2656 = true := by decide +kernel
private theorem z6_b83 : ∀ i, 2656 ≤ i → i < 2688 → Z 6 i = true := span_ok z6_c83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c84 : span (Z 6) 32 2688 = true := by decide +kernel
private theorem z6_b84 : ∀ i, 2688 ≤ i → i < 2720 → Z 6 i = true := span_ok z6_c84
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c85 : span (Z 6) 32 2720 = true := by decide +kernel
private theorem z6_b85 : ∀ i, 2720 ≤ i → i < 2752 → Z 6 i = true := span_ok z6_c85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c86 : span (Z 6) 32 2752 = true := by decide +kernel
private theorem z6_b86 : ∀ i, 2752 ≤ i → i < 2784 → Z 6 i = true := span_ok z6_c86
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c87 : span (Z 6) 32 2784 = true := by decide +kernel
private theorem z6_b87 : ∀ i, 2784 ≤ i → i < 2816 → Z 6 i = true := span_ok z6_c87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c88 : span (Z 6) 32 2816 = true := by decide +kernel
private theorem z6_b88 : ∀ i, 2816 ≤ i → i < 2848 → Z 6 i = true := span_ok z6_c88
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c89 : span (Z 6) 32 2848 = true := by decide +kernel
private theorem z6_b89 : ∀ i, 2848 ≤ i → i < 2880 → Z 6 i = true := span_ok z6_c89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c90 : span (Z 6) 32 2880 = true := by decide +kernel
private theorem z6_b90 : ∀ i, 2880 ≤ i → i < 2912 → Z 6 i = true := span_ok z6_c90
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c91 : span (Z 6) 32 2912 = true := by decide +kernel
private theorem z6_b91 : ∀ i, 2912 ≤ i → i < 2944 → Z 6 i = true := span_ok z6_c91
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c92 : span (Z 6) 32 2944 = true := by decide +kernel
private theorem z6_b92 : ∀ i, 2944 ≤ i → i < 2976 → Z 6 i = true := span_ok z6_c92
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c93 : span (Z 6) 32 2976 = true := by decide +kernel
private theorem z6_b93 : ∀ i, 2976 ≤ i → i < 3008 → Z 6 i = true := span_ok z6_c93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c94 : span (Z 6) 32 3008 = true := by decide +kernel
private theorem z6_b94 : ∀ i, 3008 ≤ i → i < 3040 → Z 6 i = true := span_ok z6_c94
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c95 : span (Z 6) 32 3040 = true := by decide +kernel
private theorem z6_b95 : ∀ i, 3040 ≤ i → i < 3072 → Z 6 i = true := span_ok z6_c95
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c96 : span (Z 6) 32 3072 = true := by decide +kernel
private theorem z6_b96 : ∀ i, 3072 ≤ i → i < 3104 → Z 6 i = true := span_ok z6_c96
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c97 : span (Z 6) 15 3104 = true := by decide +kernel
private theorem z6_b97 : ∀ i, 3104 ≤ i → i < 3119 → Z 6 i = true := span_ok z6_c97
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
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 6 i = true := range_split z6_b68 z6_b69
private theorem z6_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 6 i = true := range_split z6_b70 z6_b71
private theorem z6_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 6 i = true := range_split z6_b72 z6_b73
private theorem z6_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 6 i = true := range_split z6_b74 z6_b75
private theorem z6_m0_38 : ∀ i, 2432 ≤ i → i < 2496 → Z 6 i = true := range_split z6_b76 z6_b77
private theorem z6_m0_39 : ∀ i, 2496 ≤ i → i < 2560 → Z 6 i = true := range_split z6_b78 z6_b79
private theorem z6_m0_40 : ∀ i, 2560 ≤ i → i < 2624 → Z 6 i = true := range_split z6_b80 z6_b81
private theorem z6_m0_41 : ∀ i, 2624 ≤ i → i < 2688 → Z 6 i = true := range_split z6_b82 z6_b83
private theorem z6_m0_42 : ∀ i, 2688 ≤ i → i < 2752 → Z 6 i = true := range_split z6_b84 z6_b85
private theorem z6_m0_43 : ∀ i, 2752 ≤ i → i < 2816 → Z 6 i = true := range_split z6_b86 z6_b87
private theorem z6_m0_44 : ∀ i, 2816 ≤ i → i < 2880 → Z 6 i = true := range_split z6_b88 z6_b89
private theorem z6_m0_45 : ∀ i, 2880 ≤ i → i < 2944 → Z 6 i = true := range_split z6_b90 z6_b91
private theorem z6_m0_46 : ∀ i, 2944 ≤ i → i < 3008 → Z 6 i = true := range_split z6_b92 z6_b93
private theorem z6_m0_47 : ∀ i, 3008 ≤ i → i < 3072 → Z 6 i = true := range_split z6_b94 z6_b95
private theorem z6_m0_48 : ∀ i, 3072 ≤ i → i < 3119 → Z 6 i = true := range_split z6_b96 z6_b97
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
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m0_34 z6_m0_35
private theorem z6_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 6 i = true := range_split z6_m0_36 z6_m0_37
private theorem z6_m1_19 : ∀ i, 2432 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m0_38 z6_m0_39
private theorem z6_m1_20 : ∀ i, 2560 ≤ i → i < 2688 → Z 6 i = true := range_split z6_m0_40 z6_m0_41
private theorem z6_m1_21 : ∀ i, 2688 ≤ i → i < 2816 → Z 6 i = true := range_split z6_m0_42 z6_m0_43
private theorem z6_m1_22 : ∀ i, 2816 ≤ i → i < 2944 → Z 6 i = true := range_split z6_m0_44 z6_m0_45
private theorem z6_m1_23 : ∀ i, 2944 ≤ i → i < 3072 → Z 6 i = true := range_split z6_m0_46 z6_m0_47
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m2_9 : ∀ i, 2304 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m1_18 z6_m1_19
private theorem z6_m2_10 : ∀ i, 2560 ≤ i → i < 2816 → Z 6 i = true := range_split z6_m1_20 z6_m1_21
private theorem z6_m2_11 : ∀ i, 2816 ≤ i → i < 3072 → Z 6 i = true := range_split z6_m1_22 z6_m1_23
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 6 i = true := range_split z6_m2_8 z6_m2_9
private theorem z6_m3_5 : ∀ i, 2560 ≤ i → i < 3072 → Z 6 i = true := range_split z6_m2_10 z6_m2_11
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m4_2 : ∀ i, 2048 ≤ i → i < 3072 → Z 6 i = true := range_split z6_m3_4 z6_m3_5
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m5_1 : ∀ i, 2048 ≤ i → i < 3119 → Z 6 i = true := range_split z6_m4_2 z6_m0_48
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 3119 → Z 6 i = true := range_split z6_m5_0 z6_m5_1
private theorem z6 : ∀ i, 0 ≤ i → i < 3119 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 32 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 7 i = true := span_ok z7_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c36 : span (Z 7) 32 1152 = true := by decide +kernel
private theorem z7_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 7 i = true := span_ok z7_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c37 : span (Z 7) 32 1184 = true := by decide +kernel
private theorem z7_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 7 i = true := span_ok z7_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c38 : span (Z 7) 32 1216 = true := by decide +kernel
private theorem z7_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 7 i = true := span_ok z7_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c39 : span (Z 7) 25 1248 = true := by decide +kernel
private theorem z7_b39 : ∀ i, 1248 ≤ i → i < 1273 → Z 7 i = true := span_ok z7_c39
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 7 i = true := range_split z7_b36 z7_b37
private theorem z7_m0_19 : ∀ i, 1216 ≤ i → i < 1273 → Z 7 i = true := range_split z7_b38 z7_b39
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m1_9 : ∀ i, 1152 ≤ i → i < 1273 → Z 7 i = true := range_split z7_m0_18 z7_m0_19
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1273 → Z 7 i = true := range_split z7_m1_8 z7_m1_9
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1273 → Z 7 i = true := range_split z7_m4_0 z7_m2_4
private theorem z7 : ∀ i, 0 ≤ i → i < 1273 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 18 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 50 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446458204712861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446458204712861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446458204712861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114206__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (48 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114206__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446458204712861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446458204712861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114206__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114206__k11

theorem PEqualNP.Outside.V_meta_114206__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841690958154371122251100585984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114206__k11.Seven.upper, PEqualNP.Outside.V_meta_114206__k11.Seven.lower⟩
