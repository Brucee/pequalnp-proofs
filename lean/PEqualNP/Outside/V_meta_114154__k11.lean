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

namespace PEqualNP.Outside.V_meta_114154__k11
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
def goal_63 : Nat := 0xfffffffcffc08080fffffffcffc08080fffffffcffc08080fffffffcffc08080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 7), (3, 35), (4, 36), (5, 7), (5, 37), (6, 7), (6, 22), (6, 38), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 6, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [34, 7, 35, 36, 7, 37, 7, 22, 38, 24, 40, 25, 41, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [23231799105060, 20938521849880, 36344367034402, 15535081728036, 14435739768872, 21032640979504, 15535217058344, 23171904578055, 36365842777890, 36344335177252, 15453528664086, 23150059849494, 15483912984598, 23150110967559, 23231715218992, 20951036593954, 21032673421346, 36374398251044, 12151018365959, 36331482132514, 20938522371096, 15475323449366, 23150430529560, 20938150577927, 21032810321442, 20938184132359, 21032674535472, 36374314361890, 36340039292452, 15474954340118, 23231714566704, 20946741626646, 36339905464100]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 23
  | 5 => 279
  | 6 => 1751
  | 7 => 1005
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe14bde0f9689774f79b9676eb890474ddc3915bcf463759ceceb265c3166890b48f094b7e6aff4573abbcd96dd1dfac5ab04d1a4b4f707939d715ac31b4a4c7122ead4d099dd4ae06f82754038ad1e8026814de017d1cfd007effea
  | 5, 0 => 0x3baed5373b5f0c91387e2cdb36522a8334952aa933632627316f04702e34c3e22b0719cb29ae17b227d74021260ac01225c9f1582413eafa215c3c9221349c7f210111c11fcacef91f4d0a251f44884e1f14c67b1f139f521cdb627a1b7d2e701ab4ca2719f37879190a317a1851330b183952b9182573be17ce290b173371db15e68d47156f9e5914b36301148473b913ae514b131c926812b6d5f21160bf5b113f471f0fdbf8460f8fc4b50e8c7ff20bcff98d0b04b8f30a6cc9a30a3928f4088f9676083a7c60078138130731585e06a85abc0524cb04051d746704ac57b2048e1fd0043d29d6040873c503ee507d0300865902214f7f0208b0e300da57b7
  | 5, 1 => 0x69f2b7b868e6ad9366c1c99065ca38df6597f03c654c635d63a0d86963076b8962531cc860add8c4604f2aa25fd9e9c25e56b7345d493c095a6a6e375a1cc2c959e8525559916b345927943b58eb6c44588839d157bccbeb56b20eba55fd3b79539b2a71515079bc5139595550c16c734fb3ee284f85e0064f84c84b4f29cdb14f07a4da4e7690984ce79d254cc139bf4abd08af49d3712d48ea7d824892a4424770f2ed468768b54651384146365c7f45fb80c04563cc514444154f43cc7e7643ad34e5436abe2042c7a34d424779f540f0b60840f007b9404895dc3ecaf4ee3ec4aefe3ec4a2f13e400e993dd90fdb3cc9f7413cae9b063c5cbf843c3c27ee
  | 5, 2 => 0xa2ddbc3aa2d89362a2764f31a1a5b468a194c80ba08101559d8ae1fe9ccb74169bb016e99b52ce8f9b4cca0d9b2c8cfe98df534c98c39f26979fec6096f8a628951640d9914f4074913412f78f783fea8e1359348de3a0ef8bfcf6f18bcc6c4d8850a98387df3d2b87d90bee869a8cae85cd57a3856017dc837b95cf828600cd825fa8f38236225d81d4a82a81b1d29a819d35ba7fd027ed7f5226277f1e82c97d8186c27d7a76357cac68067c7b6bcc79f64ac0799bb6c679125e5578ce692678c2105e77f515ad77abfcaf7659f05b75c4f01774f369ee747cacf674451508735d018370a1adbe707991d670101ca8700d18096f8931196e56f6a56b56f85e
  | 5, 3 => 0xdfaa12bdde75a330dde1df93dd680c34dca2ee36dc4e9026db1142e2dacd9facdaad167ad8c458cbd80b27c4d769ce4bd5b21ed8d4a28179d3f321d2d2e97e24d2bad0b0d2573a2cd0996a28ce7eaf45cd8cca32cd39813dcceab43bccceb564cb649322ca2b8b81c87cf934c7ce1594c7b12e3ac77fe4e1c50eb80fc3158424c2ec782cc1c6d95ec14bc4bbc123d119c0c76375c0584e7abe72e73fbcc4838fba8a27ddba376d64b9a49645b92224f9b9154098b7d063b9b74c7cc9b4905af8b3344079b32991b0b0b68054b0b13c70af500badac1a0a43ab732be0ab4943f9a9f22172a914f2cea905a175a896ba08a86dd56ea84ab352a6ef484ca6b3929a
  | 5, 4 => 0xff80c455ff3a8b08fcbe428afc84a2c0fbc8ee3ef777320ef7108738f4f1b879f4dc4d35f2f2f485f2f2dc26ef9f0356ef900c94ec558534ebeb8a70e9e7fc6fe9992840e99658fee7bc92d5e727e803e1f291ffe19d2694e1528627
  | 6, 0 => 0x8904824088fc13e0885999c087edc3e087600ac084de90c083bce0d07e8fdfb07b39713073c680f0731718306fc084b06e7df0d06ac1f1606aa83e806aa428206a973f706a658720683a34e05f6320805cfeca305a0c98105518964053de0eb04c24e3a04ac57b204a4860c045dd3cc045c690e045a31c5041fddb20413870c04031eb703f7a40b03cc4e7a03c84656039424b803521989033d4fa7032c26c1032bb4cc031cc44e0317847202f084a502de112f02931e60028e06ff0282d72b02620266025e508401f4ed6b01d7979901d1a7a201cfc98501bb348101765b48015e878b0110f0d100d2cec2008d9db2008169d60044de7a00336c5600276699
  | 6, 1 => 0x1120eaba10db8f9d10d5488e10b44504108d6dfb107ccc2b105df8b210583fa81045747f103572de10306e62102a083d101c01b70fcd11680fc3aaee0fabb6c30fa4b9670f78671a0f4cb4460f3e842d0f25e6780f1d4f220ecdba470ec96f1a0e7a64700e62efad0e38b01a0e35ce700de3fee00de3c6b80dd920b80dd09ea60d8980780d63db320d5989820ce0e7820cb2a2ff0cb26ec30c8aade10c6b475c0c5b24f60c4f09050c4e1af20c3031440c2ff2a20bed97cd0bcb2eff0b8506bb0b72b0840b49dce00b1253e10aaa7d3a0a642bcd0a52c01809e33d1b0985e6eb095cae8a094735c209447f510936727009308a85090ddc7708d010fd0890e91d
  | 6, 2 => 0x18a5700018846076184b8856184038d51801d73117f2a71617d8dfc617b577ad17a4fc3a179426ee178dd166177c84401768039c1766b2a617616bc017442904172c9edc1705032816f2b71316ef6bb616c82cb9169a44a51692fa0816827204163e42871631d0491627d0d115ffe28815f978b815c7d8c515ad4233156585c315522d0015231f5a150af0cd1501900414fbe9f214dca63e14b67c2e14a92a141492531c147ca2171478c2a51456a98c1450c3d01444352b1440bb001426d7f9141710ed137f9474133c75d6133622cf130ad00412e51c7e12e45208128f11a5128d22c3125b452f12529928123d7664118661c7117c6c9f11647fb0112cf0ca
  | 6, 3 => 0x2251ff68222d90072225c94e2219ec76220256a921f09a2a21c625b821ad4121215bed4a2142ed052117784220ee334f209e212c208757682079e9312012dee12001fb171ffca32d1fa9db7a1f87832b1f84781b1f6655fc1f5043851f1208151f01a0ae1efe0db01ef4fbe41eef67921ee34bfc1eac8e6b1e2b10ba1e19118e1e080dae1de9dcf51ddb27851dc13c901d9b67cf1d96888e1d6f3fd21d5b138f1d5416331d0450ab1cbb9fa91c7200081c6d42381c5f5fae1c37c9811c29f4031c1b380d1bc500281af6a3d61a8473661a7543dd19e5543e19c2bfe619801457197916fb196ebce1195d11de195ba19d1943efde1939724f1934811018f7901a
  | 6, 4 => 0x2add4adb2aceb5e62abb43152a5e4fbe2a5da1ce2a43abb72a348fdd2a12a1d929faa0ef29e98c4a29bfe8eb29ae17b22988b0dc295e1a1f2944d2ec29439e12293ab3902938c7a728c57cdb28b0994228ae8e0b28a600a22875243727bc766a27a490b4276f336c2747c8d4271c0af926c3059626bbc30c26b7adad2686b2d4264d853d262c23dc2611bc6e260455f325bfb28025be15cd25939c4725826ef3254d64432512cf27250324b124fc642624ac9576247d35e92449ded2243361de2418bf8f241148c523fe273c23e1773223c36239239759de2391042423844d18235f7753233463e32332c8b522ff1e5d22ed074d22d90ce822c9969a227d7602
  | 6, 5 => 0x343038db33bb8756339ae0f833905d71338eee31336a64763334e2be333277b333292e07331d4d4f331a168c32c6875432631be532211645321213ce31fe0d0531f93b9e31f109a731edca903144511730fbee6230d9089d30cf848730cbe07c30a56afb306914e63058c0652f5a073d2f3f17542f08af502f085c782ec5bb312e85e4ec2e672da42e63948d2e61a2d32e5ce8c32e4278472e34c3e22e1f77a52e1e3c662df5eb342dd3b0c72dc80cf12db25ffa2d7c113b2d15b2c82cd8b91f2cd656902cab5dc82ca157c72c6fcbe02c6ac61b2c68382b2c5227c92c1706cb2c06c3442be1a00b2bc607db2ba593ef2b7175392b2d316e2b0586a02ae09e97
  | 6, 6 => 0x3d192f863d0964093cf2d1dd3ce31c9c3cdc011d3c9b23ae3c998df33c631bf23c144d0b3b819cd73b4da7f03b4051343b1828e53ae911df3ae7d0a73ad0183e3a9a58ff3a7849183a3ec4f939c998d039c3e6ce397c2e233974e3e63963151439107a1838f58705389d09c43882791f386a585f381b167138167ae6380a297437f3088337afc7eb37a610c0378b21f73787ac1e37866f1137334e0e373305e4372947ae370d76eb36ba137536a75b373698c59b367ff6ad366f997f3649c639363250b435bd609135a90238359e05143571c98535676a72355c5a49353ea5f835073c9e34ecdbd434d3cd2334c87da234c590fd349cce1f348f592734477e94
  | 6, 7 => 0x481a46ba48055a2148052aaa47abf32c47a1a9ce4768e364476781d14745c130472d29ea4728242346d93eaa46c276fb469df156469a77254677a632466710ac45fb5cad45f7fb9a45ecefed459636134572d42b455891e0455665ca45492157452dd6fb452209ab44a77b0d446fe93d4444bb3743ce69ec43a44fc6434afcaa43176d064209a8fe4206553241f6af72417e354b416702884163ba0f415e26f64158260c414f5b9b411f391140ec389d40bba6ab40998d924069bbff4023311f3fa6ae2d3f6dc2573f4d2ac13f3a527e3f349da03f2cff073eb96c723e92487b3e6a56283e3740d13e3495853e2197f13e1787fc3ddcaf603d936f843d75b7c8
  | 6, 8 => 0x50f19bae50ef708950e9533d50d6f14a50d52bc6505d9a43502fe9645018a23e501732fe4ffd24aa4fd792004fd23c924fbb12c84fb903f54fb1818e4fa8ae874fa780704fa25b594f6cd6a04f5a5bb44f577c8a4f4d4ca74f3fb9f84ea3d3374e2f67324e11a42f4def34be4db190334d9e22714d84dce64d793c804d57133d4d54c2514d5425494d4ed8184d4d36414d0e54054ce105324c759e394c4ec5324c41a5474c18075c4c0908514bc75c214bbe19544b75c0c24b6a24814b558ce54aef72714ae52d904ae1a1674ade30344a5bf5944a5051be4a3a347d4979c319497971f74974297e49363034490a157348ee625548dc2ce34866a60f4828e075
  | 6, 9 => 0x591381dd5890fe33587984ba585cb54c584e7c46581edb6c580ac76057e4acff57d2d917578abe42577fa7ce57701574575a7dd157561487574ccc7f56d28a0656c745bf569dbf215694a49256934c7f5672e7af56301aa355fa001055d85f3c55d024dc55b5fbe655b48776557ba261556673e855664940550abdec54fc347854d6aa0e54d31b0054beeeb254b5fefb549e8582549a0f155485cacc545d2aa354592a365448f617541fe29d5415a57f541366c4540c696853f10e8e53d9e845539b2a7153924461531b61cf52e5fe1d52d83cd952c2bfe9529b351c5295d8ff52384ea751d9883e51cb8b3351c85018518bc3c5515e6cf951042cd050f3d635
  | 6, 10 => 0x6354f842634afbfd62d7517862d0424562c19303627534ba6269df11624a6bf46205dfe961cb900d61aa4e78615ffae861313ef8612fbfda60e511ce60c3e96260984bd1606e855d604e749d5ff46bb55fd341775fce5da45fc9a70c5fbd69ea5fb4ab965f83559f5f634dc05f5e53d75f5e014b5f5887305ee1a3815e047cd25de64c605dc0b3195d3f7c1f5d0ada5e5d06d9565c5f6f745c5e339a5c39cccb5c22b63d5c1c8a2d5c1c1f025bef5c035bd6837c5bbfac375b8cab0a5b6021595b43d9fb5b0f21b05abdb0d15aae4c025a9fccc95a6792895a2630c359d783b559d038e15979cd845951222e5948ee2a59417320592ec8b7592e0344592bda1e
  | 6, 11 => 0x6baead9e6b9577d26b8e682c6b56f85e6b50fa1b6afa25aa6aed17256ae61b7a6addc8c76ab0add56aafcc266a937e0a6a77798b6a5b304c69e439ed699eb8cf69877c04692ce4c4690ea34068fc363068fc125968f336c768d60ea468b18ed36846f5ca6814245667fbc51767ade17b679aee0e6734239e6710b3c06704624e6704377b66f62a33669fd4ba6681e4f8664c1a9c662d86e8661348b065c3b99765ab0aa86592fe75658562766581a161657d22846564cbee654c635d6537953b652113216518378f64e4416864cf1649649790ec648dba396486675a64678459645746f164498495642a547b6403955063ce05fd63a95cdc63767e4c6361f676
  | 6, 12 => 0x75b70d8475812e527546f8377541a4a2750ac3d8750a9f4874fb71a574f2347474f16fde749da2637403392b73c1b73e73abece17391a299738d3c09737be1037365bd0172ede9d372b54774727e8ec5722597be7206a3bd71f8f1c771ddad4f71dac97b715b5fcd715539327154627170e8ab197094df4c705fabec7028ecde701b844b70051b006ffa79d46fd9253a6f96436a6f8047b06f7dafcd6ed5839e6eba0fb56eab5bb86ea524106e9c42ba6e75901b6e67fb316e0726606dc5ca206dbd6eae6d3af7706d163e0c6d07e3fc6c73f9c46c6352d66c4deda66c0d15956c08eb346c02236f6bfa6d0d6bec80e66be2a0816bdd55766bd0e6d36bb0531f
  | 6, 13 => 0x81f8d22381f7e2f181e036f781831c85813201a18115ff0681029ce3809fa5f5808bda1d8082700e802683fb8011cfdf7feacf6f7fe38c177fd69ac67fab2d3b7f8677f87f432cc57eeadc2b7e685c9b7e509ae17e4c1a387e2239197de4a6ad7d36d36a7d24f7ed7d2293997d20909e7cef36237cd2d2eb7cb2d9547ca64ce07c948efd7c8c76107c6e8e9e7c696c817c088cdf7beb928d7bbcc2a87b8035137ae098ff7a2ddffc79fd4a7279cbbf4879baccb27981b3dc791436eb790fd28278ed8fab78eaae9c78c8c111788e6d497875334a78019503779c4eed776ca1d1775fc3917730f7cf76ed538b76d959267652266776023d3275f1962675c9bd8f
  | 6, 14 => 0x8c22ca0a8bf354c18bcca44d8b67f2148b2a03508b0dc3298af03ffe8a90f3578a44cc9a8a25b51b89ec9e8789e2b31789b7e9ab8955cc2788d3531a88ca71bb88a54dd588659a438847cad2883bcfd187b7621e87b2772887a419f18799548b87613c02875c9fc48756ee26871a62ca86eee22e86ee53f2864adbad8649fc98863c4b93861b18348601ea8a85f987dc85d58be585c92b7c85add12885a6dfa285a0a7a985972e5d859703a08587a68e84bd147584a4658f847c4d188427d92283d798bb83cd53da83c2499d8398f88d8369ee1c83441bde833ea177830a29c582f9f87c82e5648582d2062982b5cbb5826bb2988256b78f82435bd3821b4342
  | 6, 15 => 0x952f0602952d84f894c54a44949861fc946d8184945f04c8945ed843944c28d99439bc76940a0bbf93bf2c8b938889679387f313936766e19343bd6f93248d5592f8097f92e3794a9294944c92766803923b4d43921f6130921916fa91d02bb991bec33e919d30bc9193c3f3918482f09183b672917a7941917853b291760406913376dd90f4a3c290dff35d9093fc1290681ab090583bbe90571a8c901c981a8f9f458d8f68be378f65cc748f5b1dec8f4ff6308f4951688f42f14c8f3ff0668eeb3e168ee7445a8ebfe1518e74c8688e46b5d48e03bf888db529bc8d87724e8d7d9de38d5612568d3c490e8ceca6aa8cc53a928c6cdaab8c6aa49d8c34d2ca
  | 6, 16 => 0x9e687bc49e0dbd169dcfbc789dc063eb9dbd4bc09d704a089d6fc8f59d5ddd8e9d1618869cbc28c69cb62c479caa7f969ca689659c79d4429c6bd0e49c64f7779c4fe18a9c3e1d799be5e6819b7a383c9b5d5b049b0c8a479afc5c499acf7e069a91fdfd9a61b0119a6137be9a480a4b9a17e6249a11fa2699e054549972bd209970388c9941429c993d5a91990f3f6698bb67c19890d1ac98594b8498547015984507759838bfd69821c74097f66f0a97eb23e597bcbf8d97af4afb9758a7fa973574c89728d2d096bfc6b2969ade58967d50c896731662962ced2c9618f2c795f373c695f2c4f69597bde89569885d956870619557d9409551033e9545b3bd
  | 6, 17 => 0xa8bf0d0aa8bef6f2a7e6d61da7d8973ba791a954a7876473a76625afa7413c57a7402b2ea719dc19a6fe2c77a6f02346a6dedfa7a6d91a4fa6c563d3a6a9c46ca659fc6ba6402e78a60e9a5ba5e78c65a5d39200a5b24607a5894032a57bc4e7a552b688a52d92a2a46cdf88a42185e1a3df32f3a3c03731a3a2a797a38efe62a35f9fd5a34c049aa32b6c76a2d337a6a2b20ddea2845312a2822732a258083ca252df2ba210f606a194c80ba188d53da1550e8fa138dcc6a116c3ada0e6f21aa07a0ca7a0570c04a05598a7a04e9b4ba04686a99fe88e689fd456449fab89fc9f90bdbe9f6df0e49f5d440c9f59e4c69f15bd259ec531a99eaceaa39e7a808a
  | 6, 18 => 0xb27bb61fb23e9c82b1acf4cfb18b9d34b184f7d2b17c3c0fb13bb3ffb10f5cc3b1072594b0c28d96b0be351ab0b59da7b0ae4428b0655dbeb04949e8b043c4f8b01037e0aff18c23afc590f7afbff875afacd222af8d2de0af60f015aebf4213add15b64adca1f7cad8d5eedad89fd59ad5e3b4dad41bf5ead1a4d52acf202e9acac4508ac79d0f8ac44923cac40f360ac3dd80eac37cd3bac262f76ac05f031abee1141abaa3e3eaba6a522aba085baab78ae7eab6263abab32ee62ab31f666ab2666fdaad92bafaabbbd70aab6fb82aa9e0b5faa994619aa6fb7cdaa4d5ccaa9f65c2ca9f38682a9e238aca9d017a7a9c5e82fa9850113a90b9588a8f4fd7d
  | 6, 19 => 0xbbf2500fbbe22993bbdb6806bb9e01f2bb9df1ffbb64dd77bb5f1f93bb1d02e4bb13f43abb03698cbb03507abaed8d9bbae1668cbacc23dbbab9d668ba7213bfba69ed33ba5d7f9cba5b6c0cba07fc03b9f80dc2b9e5d7d3b9cb3344b98710abb9740067b9586fefb8dffdc6b8d98466b8b723fbb8749894b7ed4b8fb7d870d8b7cd6d02b7b29f24b78887c6b784a116b77da3bab755253db74203acb73bfb24b6a9ebddb6689921b617eccfb6149ba4b6067ccdb6043ba0b5f92f41b5a988f9b587f407b53cc585b4ff49ecb4f3c0b6b4d3b8d7b4909cdfb47eb3d7b45cd7a1b443ccb6b4124c57b3fd9929b33b6ccfb321bfb6b2e55436b2d771ebb2ac420d
  | 6, 20 => 0xc6c5dee2c6a3b830c606effbc5938cacc592b5b5c56ca22bc4e4b0cdc44b3c18c444b9b7c4300942c429391cc3fc7435c3d86648c3acaabdc396b020c386462ec364b02dc2f26ad5c2e24138c2db43dcc2cf8e29c290f99bc26fd132c25bd6cdc2278493c1f999d8c183ea12c16c928fc14dc08dc10baab8c107291bc0ed9045c0d9fedcc09a65a7c094a830c07d2ccfc0703ce0c05321bfc0507792c02c271dc003e921bfe4b16abf818b26bf2582a5bf176b9dbee49a65be934fb4be4c855bbe4b7f02bdd1f6bdbda89a98bd9f050dbd83b7bbbd336f56bd1b794ebcfc5e97bcf785dabcdb4307bccebb4cbca2df68bc82cd3abc811ed7bc75785abc6cfce5
  | 6, 21 => 0xd04f4769d046bf35d036affccf3c2a5fcf14380cceff9216cee07796cea0ddaece7d85b8ce64c7f7ce2d2e4bcdfd96b0cdbf8c0bcd573a87cd5739facd4d26edcd380d04ccefe047ccd6cac3cc9b7c2ecc6d8373cc679555cc6021e9cc5fb16fcc3dbc0acc3a7a0ecc23ef13cc22c925cc22b246cbd6fda2cbd0e412cbb96a99cbb451b6cb6d6a53cb6cee0fcb6188e6cb42f746cb386321caf4afa6ca8ab1a8ca629f8bca511233c9dda500c9d7e03fc9d5182dc97c4edfc94ada6fc90bced1c8f46d55c8e55ee7c8d6c0e0c8d3dbd6c861adecc828ca87c7f0881dc7b194f6c7af3e81c74b3492c73f404fc7261422c71c2625c719b06ec7189b43c6e0ea3b
  | 6, 22 => 0xd8af0c8ed8a49560d88dc970d833f3e3d801cf71d7ed2244d7ecf578d7cf16e2d7b1e63cd7b0afd5d7a547b1d794942dd7896a74d7806947d775e161d775d268d732f190d6f7dcf9d6f41cafd6e942bbd68801e5d66fbae1d66030a0d643a811d634439fd62dfe99d5c70b38d5becfc7d5620d4dd5218509d4fd6b31d49a26f2d493f687d48eede0d459d9bfd3e3d855d3dd6a0ad3ca4879d3bfc934d3b30d2cd3988779d2faf011d2ed4bbbd2ce36d3d2bb76ced2a19f05d29ce071d28779c3d27b0670d2594467d2534c70d21c960ad1d895e8d19883dbd17c0583d15bca1bd15456abd1370472d1348cf6d123383dd0fec72ed0ef8261d087785ed069b8bf
  | 6, 23 => 0xe16589fde12b4448e1091038e1077c27e0d380e5e0d059afe0c609b9e077b685e0580566e0506808e04e7595e047c9dbe03b2f70e03b15bde0055f76e0015e6edfb2d70adfac60a8df580298df31e557df281febdf0a453fdf076dcfdebd7a25deba314fde3adcd2de32a814de00f521ddecb329ddbe194dddb835e9dd7a362cdd571fd7dd2e1100dcf881addcde9eaedcd8bc5fdc94a494dc8c2deedc6cf637dc68c8a8dc404a56dc3bf838dc331ca6dc181b07dc078996dc02d297dbe51880db8b834bdb7409d2daa2021eda85435ada696530da499a3bda45ffc3d9e8e44cd9c87b51d9984439d994495bd92de8d4d90a1490d8fdbd27d8f6c28dd8e398f2
  | 6, 24 => 0xe9eff5dce9d57298e9cf6fdfe98c7748e98753e6e950b0d4e945fffbe92ff9f7e92b4558e924f584e8f85e2ae8e5eedfe8e2d05ee894f86ce867989ce843adc7e788c630e7859d7ae775cbafe754bd06e7535509e74409ade73ffacae731a210e6e6fc24e6ae5d5de6a3e1f4e689cb6ce66b32cee6597bbee643407be5d8f9e1e5c296c6e5a50fd1e59f57d4e598f35be597b23ee5926f73e5809539e572c578e55cd9d3e546899ce52e107de507d126e5006501e4d6378be4c5bc9de480fe41e460bd64e4162ea8e3875fe0e3433d8ae33301d0e3120e08e2cd9d63e298795de29091b2e28233c5e25fbd7fe235a5a9e224fbc1e21c3aa4e1933521e16d968b
  | 6, 25 => 0xf4abc912f496cb4af48d1ed8f486283cf38dfe05f32371f6f32330cff309a03df305966ef3003d3bf2ef1263f2ecd598f2e0340cf2ba8bbaf29fa219f1f7af5cf1f50eeef1c8d2f0f1a0e09df16f0b5cf1365513f126c3acf118a607f0d93679f0c74ca8f06c1d22f037184ef02f1c02f0062482f0026914efeea7d8efeca372efde14fdef551625ef50bf6bef370ff6ef265ff7eec703b6eec1b166ee484ac1ee1cb024ee1892baee174f11ee086729edf3e471ede93c7ded73095eed214f0decd78c36ec993de7ec40473cec23eb2febf69771ebedbbdfebc46f2cebbdf64feb6d7619eb60b92eeb2b5246eac2e996eaac87b0ea87845be9fd8954e9fbbe01
  | 6, 26 => 0xfc24eccafc194883fbc8ee3efb8c5fccfb872f22fb7326b3fb6b10b0fb607e87fb57f77cfb43fd17fb42761cfb3bb51ffb1e27edfb0411dcfad88e56fab00132fa6726e9fa5c7d51fa4e3850fa407ab6fa0ed644f964ae18f90e07c7f90b500df8ea9930f8e35ce1f8ce71c0f8c43d05f8c23d90f8b6e0daf8abbd26f89eea86f8867918f87bb36af865492af8368496f821d21ff813c818f7fc4e9ff7fb6bf1f777320ef7759eb3f7306ae8f73066ddf71b9671f719df12f70d7b72f6f17fddf68d60bbf6561caff61a6ac5f609a54af60545d0f5d3183cf5bf0662f58341b2f582fd0ff55a79e4f5392904f52ffd90f5170febf50128d5f4e73e58f4ca4fdd
  | 6, 27 => 0xffe9bb3bffbed04cff995fd2ff7c3e98ff6cf4caff63f199ff62afe9ff2c663afee8feb7fed977edfebdea76fe8a5985fe7c009ffe3526a8fe1b79eefe182bdcfdfb2e21fdf889b6fdd331f3fdd2ea63fcf7cf8afccb5bb4fc9d3e49
  | 7, 0 => 0x10645627105b00a60f1d4f220f13f97e0ee46b7e0ec8db060eaedc2b0e9dd9ce0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea2090f95ba08a9cc26089f33cb086460ee084bb7c307fa652907ca88f707978f740758a4b0072cc77206fc084b06edc88306ac1f16068b880005fd5b9805c16e280580a2f7053de0eb050d062a04d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee503b6595c032f527402de112f027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee0096d21400472e260028900600276699
  | 7, 1 => 0x20c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1face0891f6655fc1e268b4a1dc4750a1d96888e1d2c03951ca116c71c6d42381c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b1a0381c218fbccf4188fb27018723762184b8856184038d516be2ba416a993be1660a9ab163e428715ecfb5014ba503714b33fef148099ea145da40e13d2224a13b45aae137a88fd13659f5c1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a3
  | 7, 2 => 0x2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d6758192d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d0299997342962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af926e9630d26c4925a269d98d625f1c52f2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca241148c523e17732233e2fb2228477082264100421bd913e216e0155216351582151742e
  | 7, 3 => 0x3f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3c5929e03bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3a46a2a239084ce838ed936338a530ae3882791f3800e7bd37f376e3378b21f73728610b3726a6e33702131136b9e36f36a436823686c9cc35ee7aef35a0434c35847f2a3542839334225f2a340c034a33cfe40333c9d70033c0338b33ab47e9337bd49d332af0ac331a168c32f0feb832dbd398328c7aad3237c45431fb38f831d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f702ff722cb
  | 7, 4 => 0x5004196a4fed32064f161cee4eaf84f14e0075444def34be4dbd02604d10a3b14cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4afeec724a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe47cd49bb47b89e9c47970275478290824769b0084745c13047262b3a46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed0452209ab44a77b0d443626984421c37643839dd5437ad2c443511705434afcaa431ed64b4318d0d442d74538425fb333425f623e41f7bc0441d1bbf6416bc30e40cf7f4240a16cae405b27603fe5749c3faa0f863f904bf9
  | 7, 5 => 0x5ee98ae25ea5d7675e98b8775e75f30c5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715cb94f8c5c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675bdd6f095acdc93c5ac0007d5aa9db335a9fccc95a2630c3598009fc592ec8b758f343c758c48c98589acb7d584e7c465795b1c4570f4bc156e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e14755b5fbe65597d1b05547b9d855152d4e54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d530589cf528ae3b35283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe9500fc61b
  | 7, 6 => 0x709395f4704d82d86fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36da6c4016d2c97716c1b06786bdd55766bd916aa6b528ff76b51130e6b3d70826a7a24be6a10869769f57920698ccbd569312ed567e78b16672bcafc6710b3c066c328366681e4f86645b3a5662d86e866077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d6592fe7565440bea64de2bae648dba396424cfef6403955063f86b9f63e804d863ce05fd62ec02f962c48a1a6222d9da61e3275261ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fd341775fa7d13f5f8f9c1d5f634dc0
  | 7, 7 => 0x804e352d800c08e37fe38c177fba74437f29db1a7ed86a567ec4ae837e584d187e26d7447e0276857df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7c088cdf7bbdec157bbcc2a87ba446cd7b885a3e7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b783810287825282078247a4177f551e777c869c377a4d5ec7778a69a7733446677161f9976d6d9ae7634d98b75a50a60758f9198753e177d751d4ba074f2347473cc3af873c9d6b4734110bf7333f1ae7306f3a57220167d720dae277202970771c04099717442d67147ddb0
  | 7, 8 => 0x9306df01922d4f2d9224dfdb917853b2907c9566904ea41b901a8c909014d366900c538b8f8d75078f8d1c798f65cc748dc45a808d69d10f8d5e72bd8cd412cf8ca504ad8c2ce74c8c2983ba8bbdd7668b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88ca71bb88a54dd5884a1a7e87d0b47b87a82f6b879233e58786864c8756ee26871cce66871a62ca86e89b8e868fea9e8654e00085a4aeb38583242f856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b79831a15d582c5682982859975823479d081e036f781c9af7b8115ff0680b8d94280a0c4e6
  | 7, 9 => 0xa13c7f5ea0ce4e93a0ca0feca05598a7a04e9b4ba0451f0a9fa82ea49f59e4c69f58456f9f4d40e79f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69afc5c499acb4d9c9ab8b7ce9ab057009a8677eb9a6b20e899eeea2499e0545499cf20bc99a208f7997ef51b997cdd4f9949cbf999330d2b98eb3ddb98c0fff49847b04f983672d69831b2f1980c8a4997f66f0a978f8c23977d3d9c9716e5d696f293b496dc2e2596d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139327a54893248d55
  | 7, 10 => 0xb511a1d5b4f3c0b6b4b100a1b43a8cbdb4368c92b32ec8b4b2d0f0e0b20d9da0b1ce9eb1b151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae7dab5fae5d2921adeb8e97adbee75dad8192d2acfc9db3acfa5fb3abf8c158abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaab6fb82aaa2ac27aa62649baa5c6920a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea659fc6ba5e78c65a5d39200a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3c0adf6a33b3f73a326021fa2daddbea2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116
  | 7, 11 => 0xc40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c300d66fc2605d6dc216fef1c200fca8c1e72d5ec1d46443c18aba8dc11f18b5c0913df2c0804dacc0703ce0c0689cc3c021465fc003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc770586bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b91c13b8b0067bb8660fa5b7f033fdb7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b676c421b665dce9b645ef01b6149ba4b5e5cf7cb5183c56
  | 7, 12 => 0xd5917888d541c232d5067746d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d29ce071d1fce127d1f178f1d14559c6d04f4769d04b8feecfcea77fcfab6502cf764727cf3c2a5fcf14380ccefdef5bcec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cbf350a5cbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6d6c48fc5dfd410c5c1d921c551dce4c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec44b3c18c4421c25c4222444
  | 7, 13 => 0xe3638e9fe334c597e27d7739e26bf825e235a5a9e1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de09dfbcce08f6067e0655558e04f2be7e0015e6edf1e7feedeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb8b834bdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044
  | 7, 14 => 0xf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1c331a0f1a5004df101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efea776eefa6e514efa45349ef860791ef0811efef06b74aeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec993de7ec8750edebfb57f7ebf69771ebedbbdfebcf3f33eba48d01eaf7c09eeae4bbcbeaddbe6fea3a2400e9bd5441e98d26d8e97a4e34e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e78db220e758e99fe74409ade6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94e4fb287ce4bbaa12e4716d0fe3c2c3b4e3b8f07de3b4f0e8
  | 7, 15 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfdf88911fd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb75c936fb579f69fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7d55f41f78bea83f76d0a1af738a0e1f6a2d07af672b767f65560c0f62e76c6f5aafe1cf529912bf5013eedf50128d5f4e98e04f4b826c9f48b452bf32371f6
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444440000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff000000000000aaaa0000000000005555
  | 0, 1 => 0xaaaaaaaa00000000a0a0a0a00000000088888888000000007f7f7f7f0000000077777777000000005f5f5f5f00000000555555550000000050505050
  | 0, 2 => 0xff0000ffff000000ff000000ff00000000ffffffff00000000ffffaaaa00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 3 => 0x4444000044440000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff
  | 0, 4 => 0x88880000888800007f7f00007f7f000077770000777700005f5f00005f5f0000555555555555000055550000555500005555000000000000505000005050
  | 0, 5 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000a0a00000a0a0
  | 0, 6 => 0xf000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff0000aaaa0000ffff000000000000ff00ff00ff00
  | 0, 7 => 0x55005500000000003f003f003f003f003333330033333300330033333333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f000f0f0f0f0f
  | 0, 8 => 0xcc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055
  | 0, 9 => 0xff00ff00ff000000ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc
  | 0, 10 => 0x30303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff
  | 0, 11 => 0x707070707070707055505550555055505055555050555550505050555555555050505050505050505050505000000000303030333333333030303030f0f0f0f
  | 0, 12 => 0xf0f00000f0f00000f000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 13 => 0xf0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0000ffff0000
  | 0, 14 => 0x111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff
  | 0, 15 => 0x2222aaaa2222aaaa22222222aaaaaaaa222222222222222215151515151515151313131313131313115511551155115511115555111155551111111155555555
  | 1, 0 => 0x3333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff00330033003300330030303030f0f0f0f03030303030303030
  | 1, 1 => 0x3333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f33333333333377773333333333333333
  | 1, 2 => 0x444444444444444440404040404040403f3f3f3f3f3f3f3f3f003f003f003f003c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff
  | 1, 3 => 0x55554444555544445555000055550000555055505550555055445544554455445500550055005500545454545454545450505050505050504c4c4c4c4c4c4c4c
  | 1, 4 => 0x555555555555ffff5555555555555555555555555555000055555555550055005555555550505050555555554444444455555555000000005555505055555050
  | 1, 5 => 0x555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff
  | 1, 6 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa
  | 1, 7 => 0x8880888088808880880088008800880080808080808080807f7f7f7f7f7f7f7f7777777777777777707070707070707066666666666666665f5f5f5f5f5f5f5f
  | 1, 8 => 0x88aa88aa88aa88aa8888aaaa8888aaaa88888888aaaaaaaa88888888888888888888888880808080888888880000000088888080888880808888000088880000
  | 1, 9 => 0xa0a00000a0a00000a080a080a080a080a000a000a000a00099999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88cc88cc88cc88cc
  | 1, 10 => 0xa0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a000000000a0a08080a0a08080
  | 1, 11 => 0xa8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888a8a0a8a0a8a0a8a0a888a888a888a888a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2
  | 1, 12 => 0xaa80aa80aa80aa80aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8
  | 1, 13 => 0xaaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa8888888888aa888888aa888888
  | 1, 14 => 0xaaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa888888888888aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000aaaaaaaaaaaa0000aaaa0000
  | 1, 15 => 0xaaaaaaaa80808080aaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8
  | 2, 0 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888
  | 2, 1 => 0xaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0
  | 2, 2 => 0xababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaa
  | 2, 3 => 0xbabababababababab3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0afafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeae
  | 2, 4 => 0xc0c08080c0c08080c0c00000c0c00000c000c000c000c000bfbfbfbfbfbfbfbfbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbaabbaabbaabbaa
  | 2, 5 => 0xc0ffc0ffc0ffc0ffc0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c080808080c0c0c0c000000000
  | 2, 6 => 0xcc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c888888888c8c88888c8c88888c3c3c3c3c3c3c3c3
  | 2, 7 => 0xcccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc8888888888cc888888cc888888
  | 2, 8 => 0xcccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8c8ccccc8c8ccccc8888cccc8888cccc888888888888cccc8080cccc8080
  | 2, 9 => 0xcccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c88888ccccccccc0c0c0c0ccccccccc0c08080cccccccc88888888cccccccc80808080cccccccc44444444
  | 2, 10 => 0xccccccccffffffffcccccccccfcfcfcfccccccccccccccccccccccccccccc0c0cccccccccccc8888cccccccccccc8080cccccccccccc0000ccccccccccc0ccc0
  | 2, 11 => 0xcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcccfcccfcccfccccffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffff
  | 2, 12 => 0xddddddddccccccccdddddddd88888888dddddddd55555555dddddddd00000000dddd5555dddd5555ddccddccddccddccdd55dd55dd55dd55d5d5d5d5d5d5d5d5
  | 2, 13 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0e0a0a0e0e0a0a0ddddddddffffffffdddddddddddddddd
  | 2, 14 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececececa0a0a0a0ececa0a0ececa0a0
  | 2, 15 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccc
  | 3, 0 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 3, 1 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0f0a0a0a0f0a0a0a0f00ff00ff00ff00f
  | 3, 2 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0b0b0f0f0b0b0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f08080f0f08080f0f05050f0f05050
  | 3, 3 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c08080f0f0f0f0a0a0a0a0f0f0f0f080808080f0f0f0f050505050f0f0f0f00f0f0f0f
  | 3, 4 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f08080f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000
  | 3, 5 => 0xf3f3f3f333333333f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0ffffffff
  | 3, 6 => 0xf5f5f5f5f0f0f0f0f5f5f5f5a0a0a0a0f5f5f5f555555555f5f5f5f500000000f5f55555f5f55555f5f0f5f0f5f0f5f0f555f555f555f555f3f3f3f3f3f3f3f3
  | 3, 7 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f888888888f8f88888f8f88888f5f5f5f5fffffffff5f5f5f5f5f5f5f5
  | 3, 8 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaa
  | 3, 9 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 3, 10 => 0xfcfca8a8fcfca8a8fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 3, 11 => 0xfcfcfcfcccccccccfcfcfcfcc0c0c0c0fcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 3, 12 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafefeaaaafefeaaaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 3, 13 => 0xff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff003300ff003300ff000f00ff000f00ff0000ffff0000ffff000000ffffffff
  | 3, 14 => 0xff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00a000a000ff00ff0000ff00ff
  | 3, 15 => 0xff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ffccff00ffccff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000
  | 4, 0 => 0xff55ff5500000000ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0f
  | 4, 1 => 0xff88ff88ff00ff00ff88ff8888888888ff888888ff888888ff80ff80ff80ff80ff55ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00ff55ff5555555555
  | 4, 2 => 0xffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88
  | 4, 3 => 0xffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 4, 4 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 4, 5 => 0xffddffddffddffddffccffccffccffccffccffccffccccccffccffccffc0ffc0ffccffccff00ff00ffccffccccccccccffccffccaa88aa88ffccffcc00000000
  | 4, 6 => 0xfff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeffeeaaaaaaaaffeeaaaaffeeaaaa
  | 4, 7 => 0xfff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00
  | 4, 8 => 0xfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcfffc00000000fffafffafffafffafffafffaaaaaaaaafffaaaaafffaaaaafff5fff5fff5fff5
  | 4, 9 => 0xffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff000088880000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 4, 10 => 0xffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffaaaaffff0000ffff5555ffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 4, 11 => 0xffff555555555555ffff555500000000ffff5050ffff5050ffff4444ffff4444ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0f
  | 4, 12 => 0xffff8888ffff0000ffff888888888888ffff8080ffff8080ffff7777ffff7777ffff5f5fffff5f5fffff5555ffffffffffff5555ffff5555ffff5555ffff0000
  | 4, 13 => 0xffffaa00ffff0000ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffff8080ffffa0a0ffff0000ffffa0a0a0a0a0a0ffff8888ffff8888ffff8888ffff8080
  | 4, 14 => 0xffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa00ffffaa00
  | 4, 15 => 0xffffbbbbffffbbbbffffafafffffafafffffaaaaffffaaaaffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaafafaaaaa
  | 5, 0 => 0xffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff8080ffffc0c0ffff0000
  | 5, 1 => 0xffffeeeeffffaaaaffffeeeeaaaaaaaaffffddddffffddddffffccccffffccccffffccccffff8888ffffccccffff8080ffffccccffff0000ffffccccffcccccc
  | 5, 2 => 0xfffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 3 => 0xfffffcfc00000000fffffafafffffafafffffafaffffaaaafffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffffa0a0fffff0f0ffff8080
  | 5, 4 => 0xffffff00ffff0000ffffff00ff00ff00ffffff00ff000000ffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfcf0f0f0f0fffffcfccccccccc
  | 5, 5 => 0xffffffccff00ff00ffffffccccccccccffffffcc00000000ffffffaaffffffaaffffffaaffffaaaaffffffaaaaaaaaaaffffff55ffffff55ffffff00ffffff00
  | 5, 6 => 0xfffffffc00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccffff0000
  | 5, 7 => 0xffffffff0000aaaaffffffff00005555ffffffff00000000fffffffcfffffffcfffffffcffff0000fffffffcff00ff00fffffffcf0f0f0f0fffffffccccccccc
  | 5, 8 => 0xffffffff5f5f5f5fffffffff55555555ffffffff50505050ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 5, 9 => 0xffffffffaa88aa88ffffffffaa00aa00ffffffffaa000000ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffff88888888ffffffff80808080ffffffff77777777
  | 5, 10 => 0xffffffffc0c00000ffffffffbbbbbbbbffffffffafafafafffffffffaaaaaaaaffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0
  | 5, 11 => 0xffffffffeeeeaaaaffffffffccccccccffffffffcccc8888ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c08080
  | 5, 12 => 0xfffffffffafafafafffffffffafaaaaafffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeee
  | 5, 13 => 0xffffffffffaaffaaffffffffffaaaaaaffffffffffa0a0a0ffffffffff888888ffffffffff80ff80ffffffffff00ff00ffffffffff000000fffffffffcfcfcfc
  | 5, 14 => 0xffffffffffffccccffffffffffffaaaaffffffffffffa0a0ffffffffffff8888ffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | 5, 15 => 0xffffffffffffff00fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c994a2c699000ba66d8fd554002e4949f977d2ebb26528b9a65bb2e994a2e699400b66a27e5094002d9949f97752eab26528b9a65ba6ca94a2e699400af66c8f5554002dd949f9781000af6658fe2e4002c994a3d555000af6698da2e4002f2a99a654d000af665885e14
  | 4, 0, 1 => 0xb26528fe2e4002d8949f9785000b2652885e14002bd9b63f895000ba6698b9a64002f2a99a4555000af6688b1a64
  | 5, 0, 0 => 0x2c9949f9675555002bd9b63f79d555002bd9a1f9699555002d9a5df9555095bcabdabda6555096002bd949f9554d95002bd949f9699525002bd995f9699555002f2925f9699535002bda89f94a9095af669985f9699556002d8949f9699555002bd949f9554b75002c994a21699555002527c1a6555095002e9aa217699555
  | 5, 0, 1 => 0x2f2a99a6554a65002bd94a3f894d35002bd9960c699555002bd949f967d4a5002bda05f9699555002bd9963f7e5555002f2a9a74699555b26bd94a3f7e5556bcad9949f9785096002eaa9da6554a65002bda5df9691555002bd9a6367e5555002c994a0c699555002bd99621699555002bd9b1f9699555002c994a3f7e5555
  | 5, 0, 2 => 0x2bd7e5a6554f25002bd949f9698b95ba6bd94a2e698c46002bd94988555095002f2a99a6554d35002bd949f9698cc5af67d981f9699556af6b8949f9699096002bda69f9645555002527e5a654c155002eaa9da6554d35002c9949f95546b5002bd9a5f9699515002e994a2e698c45002c9995f9699555002bd9b1f9675555
  | 5, 0, 3 => 0xaf6ba949a6555096002bd949f96994b5002bd949f9691535002eaa9da6424885002ca949f96f1555002c9949f9699735002bd9a62e79da65002e9aa1a6555095bcad9a69f9555096002bd949f9699535002bd949a6424915002bd949f9651555002bd94a3d554d25002bda2df96993d5002bd94a2166d555002bd995f95546b5
  | 5, 0, 4 => 0x2e9a9da6555095002bda65f9639555002e994a3b555095002bd949f9779095af6527e5a654c226002c9949f97852a5002d9949f96994a5002e99b5f9699555002bda61f9699555af6bb7e5a6555096002bd7e5a6554b05ba6ca949f9699556002bd94a368b8c45002f269955424185002f2a99a6424885002a669955424025
  | 5, 0, 5 => 0x2bd94a3d554d35002e4949f965d555af6527e5a4554a66002f6bcaa6699555002e9aa1554246b5002bd995f97852a5002bd94955424745af6527e5e14c1096002e5a5df977d095002e5b52527e5df5002d9b52527e5e15002bd949f954c6b5baac9949f9699556002e9b52a8699555b2ebd949f5699556002c9949f96994c5
  | 5, 0, 6 => 0xbb6e9949f9699556002eeba6a8699555002f2ad1a6555095af66d985f9699556002bd949f9671555002bd69955424545ade527e5a6555096002dea25f9781095af67d985f9699556002bd7a5a6555095b26527e5a6554a66002e9aa27d699555af6527e5a6554d96af6527e5a6599556002bd9a1f96994c5002bd7e5a64248f5
  | 5, 0, 7 => 0x2d9a25f9699095b2abda56527e5556002c9949f96f5555baabd94a3f64d556b76bda32527e5a66002eaa9da6555095002bd9b5f9689555002bd949f966d4c5002bd7e58f555095af6b9949f9555096bcabdad1a6555096002527e5a64248c5001f969955424345002ca949f96994c5002e5a5e3c555095af6657e5a6554a66
  | 5, 0, 8 => 0x2e994a2a699095002e5949f9669555002eaa9e1b699555002527e5a6554ab5002bd9b6257e5a65002c97e5a6554335002bd949a4554505002e9aa236555095002bda5df964d555002bd7e5a4554335002bda31f9699405002dea262b699095002f2a56877e5095b2abda1e527e5a66002ca949f9781555002f2a99a6555095
  | 5, 0, 9 => 0x2de949f9699495002e5949f96ed555002eaa9d554246b5002bd995a6554505002bd949f9781425baec9949f9699556af6527e5a6554cc6af6527e5a654ca66af6527e5a6554ab6bcabda85f9555096002dd949f9699465002eab52a7699555bb2e9949f9699556002bd9a5f5699555002bd949f6691555002c9949a6554505
  | 5, 0, 10 => 0x2bd94a474a9095002de949f9781815002bd9962e7e5a65b26bd94a2e7e5a66002bd94a2c698c35002f2a9a7d699555002e994a2d699095002eaa9e3b555095002c994a2e7e5a65002f2a99554246b5002eaa9e7d699555002e9aa225699095b2ac6949f9699556b2abd94a2e79da66b96bdad252555096002f2b52a6699555
  | 5, 0, 11 => 0xb92bd94a3f7e5556002bd7e5a654c335002bd949f9698895002bd94a3f8b8bd5b2ebd94a3f7e5556002bd94a216994a5002e9aa1a6554c45002bd949f96994d5002bd94a2b699425002f2a95a6555095002e994a3e555095002bd94a21784bd5002bd7e5a6554265002cb949f9675555002bd949f95546c5002bd949f977d935
  | 5, 0, 12 => 0x2bd94a2b675095002bd949f96795550025269955424525002bd949f9699435002527e5a651d095002eaad5a65550950024a7e5a6555095002bd949f6699535002bd94a3c64d555002bda5df9531095002bd949a64dd095002bd949f5691555002e969955424165002bd949f94c1095002bd949f96754a5002bd949a654c505
  | 5, 0, 13 => 0x2e5949f977dcb5002eaa9e2a699095002cb949f9699725002d9949f966d555bcaa669955424a66002eaac1a6555095002f2a9a87699095af6527e5b6699556b2ebda9df9699556002bda25f9699535b2ebd94a3b7e5556bcabda81f9699096002bda25f9699425002f2a9a95555095b2abda9a52699556ba6cb949f9699556
  | 5, 0, 14 => 0x2a869955424045002f2925f9691555002bda25f9675095002bd9b5f5699555b2abd949f5699556002bd949f950c6b5bcabda69f9531096002c9949f9698885bcad9a31f9699096002bd94a2c698c45002bd949f9690885002eaaaea7699555002cb949f977da65baabdac1a6555096002bd949f9424935002527e5a6554fe5
  | 5, 0, 15 => 0x2bd94a3c531095002e994a3f554d35002bd949f9785275baabd94a2e698bd6002deb52527e5e05b96bda82527e5096002bda29f9699555002bd949f5699535002f2a99a6554c45002e9aa1a6554a65002a769955424035002bd7e555424725002bd995f9698885002eaa9da6554c45002527e5a65540c5002de949f9699715
  | 5, 1, 0 => 0x2657e5a6554155002bd949f97752a5002527e5554246f5002bd949a6554b45b2ebd94a2a7e5a66002bd949f966d4e5002ea69955424175002bd949f968d555002e99a5f9699555baa52911a6555096002bd94a3e8b5095002527e5a4554155002bd7e5a64f9095002e9aa1a6554d35002d9949f9771095002bd949a6554e65
  | 5, 1, 1 => 0x2f2abda6555095002e9aa1a6424885002527e598555095b2ec6949f9699556002c9949f9699555002bd949f9691555002bd949f9650885
  | 6, 0, 0 => 0x2bd94a2a86df9699800b9693949f9555096002bd7e5a6555420cdaf2af6857e5a6555097002d4949f9698fc221800af62e69936424336002bdad5f969955425abd949f9554d3298997002bd9f5f9698f0221abda5df969955424a67002526995542450055abd9f6527e5a6554ac7002bd7e5a6554970cd800af67d7e5a6220336b2ebd94a3f7e55534ded4af6527e5a6554a67
  | 6, 0, 1 => 0x2f2a99f969955425800af6527e5a65551f6002bd949f948c881ad800b52bd949f9781556af67d949f969955101c00baaa7949a6555096002bd94a2d7e5a6425800af687949f94246b6002bda1a527e5a6555800b52bd94a257e5a66002bd94a2c6994c425800b26bd949f9699556002bd949f969955311800af6528d9f9554eb6002bda567d949f9555800949f9699553d4156
  | 6, 0, 2 => 0x2bd949f969909191800af664949f9699556002527e5a655523055800af652875f5699556002bd949a655542141800af6527e5a6554af6baae5af6528fd55425c00af6527e5a6554ed6002bd9f6528f1a6555800002bd995f9699555002c4af6527e5a6555800b7a527e5a6605466002bd949a655497141800af6528b9ed699096002bd9f65269888141800b7abda25f9699096
  | 6, 0, 3 => 0x2bd8b9f9698c40cd800af6527e5d1699096001f9699550cc29055800af6527e5551ac0f6002bd94a257e5091ad800af6ae949f9699096b2ebd949f979da6555c00af6527e5554646b6002d5af6527e5551ad800baabd94a3f554d36002d4af6528a9f9699800baa527bda6555096002bd949a65552f425800af6528ada6555096002bd949f969955461800b52527e5ca699556
  | 6, 0, 4 => 0x2bd949f969991555800af5f9699550cc326002bd949eb69955425abd949f9699554245d7ba6527e5a655509299c00af6527e5bd554bd6002bd9b5f96995533dae5af693949f9555097002f2a9a5269955425800bcaa6925a6555096002bda6a337e555425800af652885a6554c46002bda1e7d949f9699800ba6528b9a6555096002bd949f969955451800949f9698d3220156
  | 6, 0, 5 => 0x2bd7e5ce554d30cdaeaaf6528fda6554c47002e994a257e5a6425800af6527e5a65f1556002ca949f969955055800af5f969955424336002bd94a2a7e5091ad800af6528b9a6310506002bd949f969962299800b2ebd7e5a6554336002d3af6527e5a6555800b52bda69f9639556002bd949f967546425800af674949f9698886002f2af6527e5a654dabd9f6527e5a6554a67
  | 6, 0, 6 => 0x2bd949f967555311abd94a3b7e555424a67002bd949f96995544d800af6a893da6555096002bd9f6527e5e0555800af6527e5a6298886002bd949f969955239800af6527e5a6530c36002bd9f652895f9699800af6528d5f9555096002bdaa1a655509159abd949f969963555097af6527e5a6554d3285c00af6527e59f555096002bd949a65551610d800af6528fd87554c46
  | 6, 0, 7 => 0x2bd7e5a6554990cd800b7a528a1f9699096af66d949f969955299c00af6527e5a65b5556002bd949a655509141800af6528fdf4555096af6a77e5a655509299c0094a1e6995538c156002bd9ee527e5a6555ae9af6528b9a6555097002bd94a3f61d553b5800b2ebd949a6554506af6527e5a65a15534debd949f9789a6555097baabd94a3f699553b5c00949f9554c41ac156
  | 6, 0, 8 => 0x2d4b1a527e5a6555800af6897e5a64a9096002bd7e5a64ad090cd800af671949f9699556002bd885a6555090cd800af652831a6554c46002e5af6977e555425800af67d94a2a7e5a66002bd94a3e7e555425800af6527e5a65550f6002bd985f969955279800af6527e5a6554f56002bd94a0d7e5a6555800af6527e5a6554d86002bd949ce554d3141abd949f969955424aa7
  | 6, 0, 9 => 0x2bd94a2e7e5a6509800af6527d9a6555096002bd94e527e5a6555800af652811f9699096002bd949a655499141800af65290df9554d36002bd965f95550919dabd949f969967555097af6527e5c769955175c00af6527e5a655462600261949f969955055800a25f969955424156002bd949f96991c221acaaf69a949f9699557af6527e5a655509295c00b51f9699550cc156
  | 6, 0, 10 => 0x2bd949f969955319800af6527e5a65293d6002bd949f9698f7221800af6527e5555286b6002bd9bdf969955425800af5f971da6554336002e5b52527e597555800af6528ee2a7e5096002bd949f96995548dabd949f9699554245c7002bd949f9698b8221800b26527e5a6554c46002bdac1f969955425800bca74925f9699556002bd949f569909221800af6527e5a6575096
  | 6, 0, 11 => 0x2c6949f969955285800af5f9699552f4336002bd949f9698d3221800af5f9699550cc296002d4949a655450055800b76bd949f9699556002bd949f96999a555800af6527e5a6554d56002bd8fd87555090cdabd949f9699554243f7002bda6a7d7e58e555800b96977e597555096002bda9e2a7e5a6425800af65269955358506002527e5cb69955055abd97e527e5a6555097
  | 6, 0, 12 => 0x2bd949a6554500a5af2b66527e5a6555097002bda5df969955311800af67d93df9699556002bd949c769955141800af6527e5a62ec976002bd94a146995538d8007e5554246b0cc156002bd7e59d555090cdaeaaf6527e5df699097002bd949f9699553e1800baa5286def699556002bd949f969955339800b2e527e5a6554fc6002f4af6527e5a6555800bca497e5a6554a66
  | 6, 0, 13 => 0x2bd949f969955349800af6528f1df699096002d4af6528ada6555800af6527e5ae555096002bd949f969955439abd949f96e1a6555097002bdaaea77e5a6555800949554246b140156002bd9499d55509141abda6a528b9f94a9097af6527e5b255509299c00af6527e5551ac226002caaf6527e5a6555800af652699552f4506002bdad25269955425800af6527e5a6554ba6
  | 6, 0, 14 => 0x2bd9adf969955425800af6527e1a6555096002bd949f969955289800bca497d5a65550960027d7e5a655433055800af6527e5553106b6002bd7f9f969955425800af61b7e5a6554336002bda01f969955425800af5f969993554336002bd949f969901221800af65c949f9699556002bd995f969955311800a9a5269955424156002eab52527bda6555800949f969955400156
  | 6, 0, 15 => 0x2bd949f955509129800af6527e5bc554c46002f2925f96995534d800af6527e5bb699556002bd94a1e7c9a6555800b967d949f965d556002bd949f9554ed1ad800b72bda31f9699096002bd949f969555425aeaaf6528b9a64a9097002bd949f9699554c5800af6527e5a65e10960027d7e5a6554f0055800af65269955424666002bd949f97255534d800af652879a6554e36
  | 6, 1, 0 => 0x2f2af6957e555425800af6897e5a6555096002bd949f9699552f1800b52bd7e5a6554336002bd949f9699090f1800af6527e5a6554e96002bd949f969955481800baa527bd554246b60027d949a655450055800af6528ad554246b6002bd949f9555181ad800af6527e5a6554ff6002bd94a1b69955141800af65269993554506002bd949f96996b555800af6527e5c3555096
  | 6, 1, 1 => 0x2527e5a65550d03d800af6527e5a6555056002f6af6527d5a6555acaaf65292df9699557af6527e5a6554ea299eeaaf6527e5a6531097002bd949f969955281800af6527e5a6554fd6002bd949f969955455800b52bd949f967d556002bd949f969955429800af6527e5a6554086af6527e5df69909299c00af6527e5a6555216002e9949f969955311800af661949f9699556
  | 6, 1, 2 => 0x2bd7e5554246b0cd800af67d94a2b699556af6527e5a655509109ebd949f9699554705b7af652829f969955311c00af69769955424506002bd949f9699231f5800b52bd949a6554506af6527e5e14a90915debd94a287e5a64a9097002bd94a127e5a6555800af6527e5cb699556002bda56527e5553d9800af6528fdf934c886002bd949f96995528d800af6527e5a65549d6
  | 6, 1, 3 => 0x2bd949f969922221800af6527e59d554d26002f2af6877e5a6425800af676949f9699556002bd949f969909165800af6a77e5a6554c46002c6af6527e5a6221800af6a3949f94a9096002e2af6528fd55425800949f96a155424116002bd949f9554d3125800002bd949f9699535002ea9f6527bda6555800af6528edf9554c46af6527e5a65f5551e5ecbaf652851f9699557
  | 6, 1, 4 => 0x2bd94a2e7e59d425abd949f96995534c5b7af6b6949f95552a425c00af6a879da6554a66002bd949f969955005aeaaf6528f1a6555097002d4af6527d9a6555800af6527e5a6554786af6528fdf96e155425c00af6528b9f9698bd6002bd94a1f69955425800af6527e4a62206b6ba6bd949f969955311c009d2527e5a6554156002bd949f978da6555800af6527e5a65551a6
  | 6, 1, 5 => 0x2bd949f9699554fd800af6a6949a6555096002bd949a655509145800baaa77bda6555096002527e5a6554a6055800af672949f969955600000ba6a8699554256bd949f97852a424a67002e97e5a6555090cd800b5e527e5a6555096002bd949f969955401800af67e949f9699556002bd94a368b955425800baa528edef555096002bd949554246b141abd949f969955424a97
  | 6, 1, 6 => 0x2e9949a655509141800bcaeaaa1a6555096002bd949f9575091ad800af6527e5e1531096af6527e5a653109299c00af6527e51c2206b6002bd949f970955425800b52527e5a6554fc6002e3af69a7e555425800af6527e5a6604886002bd9f5f9699553c1800af68c7e5a64f4c46002bd9f5f9699550cdabd94a367e555424a67002ea94a3969955425800af6527e5553d46b6
  | 6, 1, 7 => 0x2bd9f6157e5a6555800af652909f9699556002bda69f968955425800949f969955470156002bd949f96995532d800af687949f9698f46002bd94a2e69936299800af63b7e555424336002bd94a1369955425800af695a1e527e5096002bd9f65269955141800af6527e55548c6b6af6527e5a655509291c00af6528fde7554d36002bd94a0569909209800af6528da257e5096
  | 6, 1, 8 => 0x2527e5a6554f7055800baa5269955424536002bd9b5f9699553c1800af6a879da6554d36af695949f955509299c00949f9699552e0156002e9af6a869955425800af658949f9555096002dfaf6527e5a6555800949f569955424156002bd949f934c881ad800af5f95546b0cc296b52bd949f96e1a6555c00af6527e5e0531096002bd9b5f9699550cd800af5a6554a6140336
  | 6, 1, 9 => 0x2bda9da655509141800af67d949f6699556af6528f1a655509299c00949f96995534c156002bd9a6527e5a6221800af69a939f9555096002bd94a177e5a6221abd949f969969555097002557e5a65550904d800af6528ed55424506bcae5af69a7e555425c00af6527e5a65f9096002bd949f96999b221800b96bd949f977d096af6527e5a6554ac03dc00b66bd949f9785096
  | 6, 1, 10 => 0x2bd949f967555401800af6527e5a65ccc46002bd949f9699551fd800bcebd949f9699556002bd94a057e5a6311800af6527e5a6554dc6002efaf6527c9a6555800af6a1949f9555096002bd949f969955261800b2abd949f95546b6b7ad4af68c949f9699c00b7a527e5a6519096002bd9b65269955141800af6526b155424496002bd949f9698e0221800af6527e5ad424886
  | 6, 1, 11 => 0x2bd949a65550920d800af68c6993d424506af65e949f969955425c00af6527e5a65f4886002bd949f96995509d800af6528795538c6b6002bd949f9699842ed800af6528b9a64d8d36af687949f969909299c00af652921f94a9096002bda3e527e5a6555800b52bda25f9699556002e5949f977d97425800af652859f9699556002bd9d2527e5a6555800bda73949f9699556
  | 6, 1, 12 => 0x2bd949f96d5a6555800bca497e5a6424886002497e5a655509009abd94a447e5a6555097002bda5df972da6555abd949f96cda6555097002bda31f96993d3d5800af6527e5df698c46af661949f969955311ebd949f969955424777002527e5a655501055800af6527e5a64241e6002bd949f969955299800af6527e5a65540b6002bd9a5f979da6555800af5a6554d3140336
  | 6, 1, 13 => 0xb2ebdaa2527e5a6555ebd949f978155424a67002bd949f9699a4555800af5f969955424176002bd7e5a6555091a1abd949f9699552980f7002bd949f96995507dabd94a257e5a6424a67002bd94a0f69955425800af6527e5a6310976002527e5a651909019800baabd94a2e698c46002bd986527e5551ad800af6897e5554246b6002d4af5f95546b0cdabd9f6527e5b8699557
  | 6, 1, 14 => 0x2528fdf9554d3055800bdabd949f9698886002bd949f9699553dd800b52bda9a52699556af6528a9f969909299c00af6697e5a65553d6002bd949f969979425800b7a527e59d519096002bd949f9699553cd800af6527e5a6554b86002bd949f569955425800af652885a6554a66002d4af6525546b141800af6527e55e555096002bd949f972d551ad800af6527e5a65551c6
  | 6, 1, 15 => 0x2c6949f969955025800b3ebd949f9699556002bd949f97852a311800af6528c5f9699556af6527e5a6554d31edc00af6527e5554686b6002e5949f965d4c425800af6527e5a6554d36002bd949f96e9a6555800af69a94a21555096002bd949f9699552b9800af6517e5a6555096002bda267d7e5a6555800af6527e5a6424876002bd949f96996a555800b96527e5dc555096
  | 6, 2, 0 => 0x2bda9a52555091ad800949f9554a61ac156002bd949f96994c311800af6527e59d554a66002bd949f9555001ad800af67e949f95546b6002bd949f9699550a1800af5f9699553a8336002e5af6528f155425800b1a527e5a6554156002bd949f9699552c9800af6528fd87554a66002bd94a367e555311800af5f9699594242b6002bd7e5df699090cdaeaaf652921a6555097
  | 6, 2, 1 => 0x2bd949a6554ea141800b52527e5553f06b6002bd949f9698c41dd800af6527e5a6555416002bd7e5a6310880cd800af67d7e5553c06b6b2ebd94a3f7e555425c00b2e527e5a6554d16002bd949df69909141abd949f969955424a87af6527e5a6554c417dc00af67d7e5551ac336002bd976527e5a6555800b26527e5a65552a6002bd7e5a655509215aeaaf69a94a3f555097
  | 6, 2, 2 => 0x2bd7e5a655509075800af67d949551ac506002bd949f969955411800af6527e5a6571096002bda56527e555311800af696949f9555096b66bd94a3f7e555425c00af6527e5a6554e76af6527e5a658155425c00b96528f197555096002bd949f969955405acaaf6527e5a6554887002bd94a216995534d800949f969955054146002bd949f95552c425abd949f969955310ac7
  | 6, 2, 3 => 0x2bd94a2e6994f425abd949f969955424797002bd949a631088141800b66d4949f9699556af65281df969955425ebd949f969955310407002bd949f969956425800949f95551c1ac156002bd949f9554cb1ad800af6527e5dd699556af6527e5a65554a299c00bdaf2925f9699556002bd949f969955449800af6528fe2e698c46002deb52527e5a6519800949f969981554156
  | 6, 2, 4 => 0x2bd9f6617e5a6555800af6528fdf9554b86002bda6a527e593555800af6a879da6424886002e1949f969955425800af6367e555424336002bd949f969951311800af6527e5a6424486002bd94a3f61d5534d800af5f97852a424336baabd94a3f6995534dc00af68c889f9699096002bd94a3c69955311800af6527e5a6554df6002bd941f969955425800af6a69f652699556
  | 6, 2, 5 => 0x2bd94a1d7e5a6555800949f969909220156af6bc949f969955425c00af5f96994c424336002bd7e5a6554bb0cd800af6526992d424506002bdaa21779da6555800af6528fdf9554f76002bd995f9699554a9800949f969984310156af6527e5a65550929dc00b7a527e5a64248d6002527e55534c6b055800af6527e59d554d36af6ad949f969955425c00af5f96993d4241c6
  | 6, 2, 6 => 0x269949f969955055800af6528d955424506002bdaa1f569955425800af6527e5a64248a60025285df969955055800af6977e5a6554a66002bda1e527e5a6311800949f96999b554156002bd949f9699090f5800af6528fdf9554d36002bd949e14a909141800af6527e5a6554456001f9699550cc1503dad4af6527e5a6554777002de949f9519091ad800af652885a6554e76
  | 6, 2, 7 => 0x2da949f969955425800af6526994c424506002bd949a6554bb141800af6527e5a625c886af6527e5a6554c4299c00bdabd931f9699556002bd94a327e5a6311800af5f9699550cc096af652829a65550926dc00af6526995531c506af6527e5a6555091e9c00af674949f95546b6002bd949f95551c34d800949f969955380156002bd94a0c6995534d800af6527e5a660d556
  | 6, 2, 8 => 0x2bd94a257e5a6311800b7a7d949f9699466002bd69909220500cdabd949f9699553b4a67002bd949f9554a61ad800b26527e5a6554d36af6527e5a655509285c00af6527e5a6555226002bd949f969942221800949f969955424046002bd949f969955271800b36527e5a655509600252699551401503d800b1abd949f9699556002d494a1a7e5a6555800af6957e555424336
  | 6, 2, 9 => 0xaf652825f969955425c00af6527e5bf699556002bd949f969955051800af6525552e424506002bda565255509141800af6528fdf9555016af6527e5a65a155425ecbaf6527e5ef699557002527e5a65f555055abd94a2b69955424a67002e7af6527e59b555800af6527e5e0554c46002d4af6527d5a6555800af65269955140096002bd949f969984529800af63c69955424336
  | 6, 2, 10 => 0x2bd949f969955329800af5f969923220336002bd9a5f969955301800af6527e5e1424956002bd949f95551c1ad800af6877e5a6424336002bd949f969955175800af6528ade0555096002bd94a2e69909249800ba6527e5a6554a66002bd949f969981555800af6977e5a6554d36002bda89f969955425800af6528a9f9698c46002527e5a6554d4055800af6527e5a65c1556
  | 6, 2, 11 => 0x2bd949f969963555800af6657e5a6554d36002bd949f957d0918d800af6527e5df72da66002bd949f9699554e1800af6527e5553dc6b6002bd9f5f96997b555800af6527e5c4554d36002bd949a6424c8141800af6527e5a6589096002bd949f9554b81ad800b96527e555424706002bd9f5f9699552c5800af6527d5554246b6af652819f969955425ebd9f6527e5a6554777
  | 6, 2, 12 => 0x2bd7e5a65543303d800af6257e5a6424336002f2a91f969955425800949f9699553f0096002bd94a3b7e555299800af6527e5a6424886002bda7a527e593555800af679949f9699556002bda69f963955311800af65269923220506002cbaf6527e5a6221800af6527e5a6610c46002bd949f9554d31ad800af687949a6424506002ea94a2a7bda6425800af6aa949f9699556
  | 6, 2, 13 => 0x2bd949f965d93555abda6e527e5a6555097baacaaf6527e5a6555c00af669949f9699556002bd949f9699552a9800af65285df9699556002e9949f569955425800af5f978155424336002bd94a1469955335800af6527e5a666d556bcadeaf68c7e5a6425c00af5f963955424196002bda9df969955299800af6527e5ce34c88600000baaa769955425400bda527e5a6554156
  | 6, 2, 14 => 0xb52c6949f969955299c00af62a7e5a6424336002bd949f96995527d800af6527e5a6264886002bd949a65545003d800af652895a6424506002bd94a1869955425800ba6527e5a6554d36002527e5a6554f1055800af6527e5a6539096002bd94a2e7e5a62edabd949f9699553d4a67002bd949f969954425800af67d949f5699556002bd949f969955381800af6527e5ad555096
  | 6, 2, 15 => 0xaf6527e5a655523299c00af6527e5a6554b66002eaaf6528ed55425800002f2a99a6555095002bd949f969955171ae5b52bd94a3f7e5557002bd949f955509161800af652885a6424886af67d985f969955089c00af6527e59b5552a6af6527e5ce6e155425c00af68c7e5a64f4a66002bd949f9555011ad800af6527e5a1555096002bd949a6555090ed800af65278155424506
  | 6, 3, 0 => 0x2bd949f9698c4119800af6527e59b639556af652829f96995534dc00af6528a9a6424506002eaaf6a769955425800af65f949f9699556001f96995531033055800af6a77d5a6555096002bd949a65550913d800b52527e5a6220156002bd98e527e5a6555abd949f969955424417002bd949f9571091ad800af6527e5a65f5556002bd94a2e79da6311abdaa6527e5a6555097
  | 6, 3, 1 => 0x2bd949f9698880a5abd98a527e5a6555097002bd949fd69955425ae9af6527e5a6554d37002bd9b5f96998e555800af6528fd87424886002bd94a3a7e5a6555800af6527e5a6474886002e5949f965d55311800af6a77e5a6554d36002bd94a307e5a6555800af6527e5a6554d46002bd949f971da6221800bca497e5a6555096002bd949f969955441800af6528edf9554d36
  | 6, 3, 2 => 0xb1abd949f969955311c00af6527e5a6554256002bd949f9699554a5800bcabda99a6555096002a879da655509055800af69a63955424506002d0af6527e5a6555acaaf6527e5a6554a67002bd949f96c955299800949f9424881ac156b52bd949f969955285c00af6527e59d424886002bd949f9699553b9800b5273949f9699556002bd949f9698bd221800949a6554c4140156
  | 6, 3, 3 => 0x2c6af6527e5551ad800af6525550935c506002e994a3f69955425af2b2ebd949f9699557002bda82527e5a6425800af6677e5a6555096002bd949f96995546d800bdabd949f9699556bcabda31f96992a425c00af5f969955394336002bd94a3f7e59b555800af68c7e5a64f4d36002bd94a0e7e5a6555800af5f969955528336b52bd949f969968555c00af68e949f9699556
  | 6, 3, 4 => 0xaf6527e5a65550916dc0094a2e69936424156002bd94a417e5a6555800b95f965d55424336002bd949f955509205800af6527e5a6554f16002527e5a655497055800af652699555285060027d949f969888055800949f965d55424056002bd94a1b7e5a6221800af6527e5a664c886002ea949ef69955311800af6528ada6554c46002bd949f769955425800af6528f1cb699556
  | 6, 3, 5 => 0x2bd949f96997234dabd949f972da6554a67ba6bd94a3f69955425c00b965265d55424506002bd7e5a6554c40cd800af6527e5815546b6002d4af6527e5a6221800af6527e55534c366002bda9a9594955425800af5f9699553c0226001a65550914033055800af6527e5df698a66002527bda65550900dabda25f969955424a67002bd7e5a655433089800949f969955508156
  | 6, 3, 6 => 0x2e0af6527e5a6529800b52bd949f96994e6af67d949f969968555c00af5f9699553b4336002bd949f969990555abd94a1b7e5a6554417002bd949f9699553a1800af6527e5a6554426002bda31f969909241abd949f969955424ad7002bda25f978155425800af6527e5553286b6002bd949a655450089800af6527e5a6554c16af67d949f969955285c00af6977e5a6424886
  | 6, 3, 7 => 0x2bd949f969975555800af6527e5a6554a96002bdaa1e769955425800af6a6a1e52699096002bd949fc69955425800af6527e5092206b6002bd7e5a6555110a5abd94a087e5a6555097002bd949f9610c41ad800af65280df9699096002ea7bda6555090cd800af6528a9f9698e96b2ebd94a2e7e5a6555c00af65269955310506002bd8ada6555090cd80094a2e7e5a6310156
  | 6, 3, 8 => 0xaf6a6949a655509299c00949f969955424156002f6af6527e5a4555800af6527e5553806b6002cb949f969955055abd949f969955400a67002bd949f97852a299800af669949f95546b6002bd949f977da634d800b0a527e555424696af661949f96995534dc00af65285df95546b6bcabd949f967555425ebd949f96e155424997002bd949a6554ed141800af6527e59b5546b6
  | 6, 3, 9 => 0xb52527e5a6554fc299c00af6527e5a6530a66002bfaf6527e5a6555800ba6527e5a6424886002bd949a655514141abd9f5f9699553c0a67002527e5a65550c055800af6527e5c6699556002527e5e869955425800af6527e5a65d9556002f2b52497e5a6555800af6527e5d8699096002f27e5a6555090d5800949f97395534c156af6527e5a658555425c00af6528d9f9554a66
  | 6, 3, 10 => 0x2bd94a2e69936425800af6527e57d5546b6002bd7e5a6298880cd800949f969955264156002bd949ab69955425800baa527d5a6555096af6527e5a659155425c00ba65285df9699556002bda5674949f9555800af6527e52a424576002bd949f96995525d800af67d949f9698886002bd94a2e7e5a6529800b0652699554244e6002bd949f96997a311800af6527e5a6554bf6
  | 6, 3, 11 => 0x2bd949a629888141800af6a77e5a6424886002bda324d7e5a6425800af5f9699553d4336002bd949f97712a425800af6528edf9424886002f2925f9555091ad800af695949f9554a66af6528bdf969955425c0094a2169955424156002bd949f96995554d800af652881a6555096002bd69955424500cd800af6527e5d2698c46002bda6a527e54c425800af6527e5a6555426
  | 6, 3, 12 => 0xbaabd94a146995534dc00af6917e5a6555096002528fd8755509055ad9af68c949f9699097af68c94a3f8b9a6425c00af6879d2527e5a66002527e5c769955055800af6527e5a2554d36002bd94a2e7cda6425800af6528d9f9554d36af6b1949f96992a425ebd949f96e1a6554c47002bd94a3c69955299800af6527e5e14a8d36002bd9b6527e5a6221af6af6527e5a6554227
  | 6, 3, 13 => 0x2bda1e527e5a6299800bca7d925f9699556002bd7e5a6554d50cd800949f967555424156af6527e5a6554d32c5ebd9d2527e5a6554a67002bd7e5a6554c60cdad4af6527e5a65545b7002527e5a6554bd055800af5f96995548c336002bd94a2e7e5a6311800949f9699550a4156002bd949f96998a555800af6527e5a6530d36002bd949a6554f5141abd949f969955424767
  | 6, 3, 14 => 0x2e5949f972d97555800af65280955424656002bd7e5a655509069800af66d7e5e7699556002bd949f9739552e1800af6527e5a6554326002bd949f975da6555800af65269955424306af6527e5a6554d32b1c00af6527e5a65fcc46002de949f978146425acaaf6527e5e7699557002bd949f95551b1ad800bdabd949f95546b6baabd949f96995534dc00af5f9698d3220336
  | 6, 3, 15 => 0x2bd94a2e6993b425800af6527e5c0699556af6527e5a6554d3101c00af652891f9699096002e4af6527e5a6555800af6527e5ce554d36002bda69f9555091cd800af6527e5b3699556af65282df969955425c00af6527e5a6649556002bda56527e55534d800af6528fd55424756002bd949f969955425800af6897e5a6554c46002bd949a655523141800b2ebd949f9699556
  | 6, 4, 0 => 0x2bda262b69955425800af6527e5e0554a66af6527e5a6310a625dc00b7a85949f9699096002bd94a257e5a6299800af6528ede75550960025286df969955055800949f969993554156002bd94a3c6995534d800af6527e5a6531016002caaf5f9699550cd800af652879a6554b56002bd949f969955431800af6527e5a6554246002bd949a634c88141800af5a6554500cc296
  | 6, 4, 1 => 0x2bd949f969955111800af67d931f9699556002bd879a6554e30cd800b52bdaa1e7699556af6527e5a65551c299c00af5f9554c41ac336002bda31f96997d4f5abd982527e5a6555097002d4af6527e4881ad800af6527e5554241b6baabd949f969955405c00af6527e5a6554996002bd94a1e7b1a6555800b2e527e5a665d556002bd949a655509251800af6a779da6555096
  | 6, 4, 2 => 0xaf6527e5a659555425c00af65b7e5a6424846002977e5a655509055abd9f6527e5a65545b7af6527e5a6554f7299c00af652845f9699556002d4949f969955055abd949f969968424977002bd94a2a7e5a6299800af687949f9698d36002bd949f969955359acaaf669949f9699557af6527d5a655509299c00af6527e5a64ad096002bd94a2169955425800b2abd949a6554506
  | 6, 4, 3 => 0x2bdaa1e7555091adaeaaf6528fda6555097002bd949f969955475800af6527e5a65546e6002bda9a5269955311800af6617e5a6554226002bd949f971da6555800af6617e5a6554336002f5af6527e5a6555800af6527e597531096af6527e5a6554d3299c00af652809f9554d36002bd94a10699552f9800af6528a5f9699556002bd949553106b141800af6527e5a6555076
  | 6, 4, 4 => 0x2bd949f969955375800af6527e5e0554d36002527e5554246b055800af6527e59d555096002bd7e5cb699550cdaeaaf6528fdf9554d37002d4af6528b9a64d9800af652895f9698d36002bda69f963955299abda7e527e5a6555097002bd94a2669955425800af6527e5a6554bd6002bd949f9699550a5800af6528b9f9698f56002bd7e5a6554fd0cd800af6528fd87555096
  | 6, 4, 5 => 0xaf6527e5a655501299c00ba6a879da6555096baabd94a3f5552a425ebd949f969981554787002bd996527e5a6555800af6527e5a6424476002ca949f9699553f1800af6527e5a4555096002bd949a655515141800af6527e9a6555096002cbaf6528fdf9555800baabd94a2a699096002bd949f9698ea221800af661949a6554506002bda25a655509141800b52bd69955140336
  | 6, 4, 6 => 0x27d949f969955055800af5554246b140336002bd949f9699551e5800af65286df9699556002bd949f969993555800af652885a6554bd6002d9949f969946425800af68b949f9699556002bd949f9555421ad800af6528b9364246b6002bdaa27d79da6555800af65272da6554506002bd949f9554971ad800af6528a9f9698d36002bd9f6527e4881ad800af652831a6555096
  | 6, 4, 7 => 0xbaabdaa2526995534dc00af69a7e58e554d36002bd949f969955491800b7a527e5a6518c46002bda99a6555090cd8007e5a6554a60cc156002bda69f9639553ddabd949f9699554245e7002bd949f976955425800af6528fda0555096002bd7e5a6555000cd800af652805f9555096002d4949f96995503d800af6527e5a65b9556002bd9495534c50125800b26527e5a6555096
  | 6, 4, 8 => 0xaf6528fdf9554d3299c00af65269955400506002bd949a64d9090e9800b52bd949f9699556002bd94a367e509221800bcabd9a5f9699556002bd949f97815537d80094a3b7e555424156002d47e5a6554fc0cd800b96527e597554a66002bd949f9554b8265800af6528fe2e554d36af6527e5cb69955171c00af6527e5a6555496af67d985f969955299c00b2abd94a2e7e5a66
  | 6, 4, 9 => 0xaf6527e5b469955425c00af6527e5a62ec886002bd9f5a6554500cd800af6528fe25699096002bd94a3685df9555800af6527e5e14a8e06002bd949f969955001800af6527e55534c996002bd94a2e7e4c41ad8009b6527e5a6554156002de94a2b69946425800af6977e5a6555096af6527e5a6555002a9c00949a6554a6140156002a77e5a655509055800af67d94a2e699366
  | 6, 4, 10 => 0x2bd949f9555091ad800af6527e5a6555176baabd949f96999b555c00af6527e5a6220096002cbaf6527e5551ad800af6657e5a6555096002bd94a0c699552f5800af6527e5cd699556002d4949a6554fc141800af6528fdf9554bd6af6527e5a6554c41ddc00af6527e5a6554716002bd9f5a6554f0141800949f9698880540f6002bd949f969999555800af652829a65549b6
  | 6, 4, 11 => 0x2c9949f9699552f5800af6527e5bd554d36002de7e5a6519090cd800baa527bda6554a66002bd9e2527e5a6555800af6527e5a63103a6002bd94a2b69955299800b52bd94a21699556002bda56527e509221800949f969955390156002bda5df95552a4258007e5a6554d30cc156002bd94a0f69955311abd949f96dda65550970028c7e5a64f509055800af6527e5a6541096
  | 6, 4, 12 => 0x2de949a651909141aeab52bd94a3f699557002bda52527e5a6555800ba6527e5a6555096af6527e5a660555299c00949a6554d3140156002bd949f9554991ad800af6528b5f5699096002bd94a3f7e593555800af6747e5a6554336002bd949f569955311800af6528f1a6424886002e5949f965d5534d800b01f969955424316002bd949f96f155425800af6527e5ce66d556
  | 6, 4, 13 => 0xb1abd949f96995534dc00af6527e5a6554ec6002bd949f9555091b5800b52527e5551ac156002d4af6527e59d555800af6527e5a6554c96002bd7e5a6554a60cdabd949f969962424a67af652901f969955425c00af652885554246b6af6527e5a655509085c00af67d949f9699556002bd7e5a65543309d800af652819f9699556002f6af6527e5a654d800b52bd94a3f61d556
  | 6, 4, 14 => 0x2bd94a2b6995534dacaaf652925f9699557002bd94a2e7e5a6401800af6528edf9555096002bd949f971d551ad800af6528fdee555096002e5949f965d55405800b52bd949f9691556af6527e5a6610c4299ebd94a0a7e5a6555097af6527e5a6555091f1c00af6527e5a64242c6002bd7e5a655509135800af6527e5e0605556002bd9d25269955141800af656949a6555096
  | 6, 4, 15 => 0xaf669949f969955299c00af6527e5552f46b6002d2af6527e5a6555800af6527e5551ac296af65285df969955299c00af66d949f9699556002bd995f9699552f5800af65269955298506002bd94a2c69955425abd949f96999b554a67002bd9fe527e5a6221800af6a77e5a6555096002f2a56497e555425af2af6527e5e14a9097002ea949ef6995534d800af6527e5a65549a6
  | 6, 5, 0 => 0x2527eda655509049800af5f569955424336bcabd949f96994c425c00af6527e5e0424886af6527e5a661168425ebd985f9699554249e7af65287a0a69955425c00af6527e5a62200f6002bd949f969955379800af6527e5a6555396af6b2949f969955425c00af6527e5a6554fb6002bd949f9699553adabd949f969955380a67002bd7e5a65551c0cd800af67d94a21699556
  | 6, 5, 1 => 0x2bd949f969955501aeaaf67d94a3f699557002527e5a6554ea055800af6527e5a6554e46002bd7e5a6554d30cd800af69a9a5f9699556002bd949a65551c141800b5abd949f9698886002bda31f96993d425800af6527a9a6555096002527e5df69909055800b7a527e5dc699096002bd7e5a6554f70cd800bbabd949f9699556002bd94a2585df9699800af5f9699552e0336
  | 6, 5, 2 => 0x2bd7e5a6554330a1800af652699553dc5060027d949f95546b055800af67d949f9675556002d4af6977e5a6555800af6af949a6555096002bd94a1b7e5551ad800af6527e5935546b6002bd949a6554b8141ad4af6527e5a6554227002f2a1e497e5a6425800b22bd949f9699556af6527e5a65f555299c00af6527e5a6554416002bd9f6528fd87555abd949f96995548c777
  | 6, 5, 3 => 0x2bd949f96995530d800af5f95552c424336002bda69f963909221800af6527e5a65542a6002bd949a6555090f9800af6528b9a64d8ea6002bd9f6527e5a4555800af6526995534c506002bd94987555090d9800af652915f9699096002527e5a631088055800af6527e5d5554d36bca497e5a655509299c00af6528f9f5555096002bd949a656955425ac6949f969955424a17
  | 6, 5, 4 => 0x2527e5e14a909055800af6527e5a6608c46002bd949f969972425800af6527e5e1699426002bd949a656d09119800af6977e5554246b6002bdaa23679d55425800af5f96a5a6555096002bd949f969955421800af6527e5b2555096002d4af6527e5551ad800b32bd949f9699556002bd949f9741a6425800af5f969955404336002e5b2a527e5a6555800ba6a87e5a6555096
  | 6, 5, 5 => 0xaf6527e5a65a155311c00af5f96a9554242d6002bd949f96994a221abd949f96e5a6555097002bda326d7e5a6555800af675949f9699556002bd949a655501141abd949f969955424a27bdabd949f969955299ecaaf68c949f9699557002528d9f955509055800af5f969958555096002bd9b6528fdf9555abd949f969955310a17bcabda8df969955425c00b7a897e5a6519096
  | 6, 5, 6 => 0x2bdab2527b1a6555800af6527e5a6554da6002e5af6527e59b555800b7abd949f9781096002bd94a2a79da6425800af6528ee1b7e5556b2abdaa2527e5a6555c00af6527e555470606002deb2e527e5a6555800ba6a8949a6555096002bd949f96991e221800ba6d4949f9699556002beaf6527e5a6555800af68fa25f9699556002527e5a653109055800949f9699552ec156
  | 6, 5, 7 => 0x2bd949f9699553a9800a56527e555424156002bd949f969923311800af6527e5df699096af661949f969955425c00949f969955054096002bd8fdf9554d30cd800af6897e5a6554a66002bd9f5f9699550a5800af66a949f9699556002bda5e7d7e5a65558007e5a6424880cc156002bd94a007e555425ad9af6528b9f9699097af67d949f969955089c00af6a786df9699556
  | 6, 5, 8 => 0x2528f1a655509055800b1abd7e5a6554336002eaa925269955425800b52bda9df9699556002526990922050055abd949f969955424a37002e9949f9555091ad800af6527e5a6554fa6af6527e5b86995534dc00b52bd94a3b7e5556002bda22527e5a6425800af6526995538c406002bd949f974d55425800af6527e5a6220226b52bd94a0a7e5a6555c00b96527e597424886
  | 6, 5, 9 => 0xbcabda69f95552a425c00af6527e5a654d096002bd949f977d2a425800af6527e5a6310886002bd949f9554c91ad800af5f9554a61ac336002bd9adf96995534d800af69c949f9699556002bd949f975155425800af6527e5a65548b6002f293df969955425800b7a527e5a6519006002bd94a3f554d3141800af6527e5a6555026002bd9f6527e5551ad800af6528ada6605556
  | 6, 5, 10 => 0x2d4af68c7e5a64f5abd949f969955424787002bd949f9699732f5800a1e527e5a6424156002bd94a257e5a63a1800af68c949f9699426002bd949f969955029800af6527e5a63b4886002c6af65269955141800af6527e5a65547e6002bda9a74949a6555800af652821f9699556002bd949f972155425800af6527e5a6554616002bd949f96991f221800af6527e5a6554db6
  | 6, 5, 11 => 0x2bd949f97852a425abd9f6527e5a6554217002bd7e5a6605550cd800af6b3949f9555096002ea949ef69909221800af66d949f95546b6002bd7fda6555090bd800af6897e5a6554d36002bd94a2b69909221800af6527e5a65550b6002bd949552986b141800af6527e5a64b5096002527e5a648c88055800ba67d949f9699556002bd949f96e155265800af6a77e5554246b6
  | 6, 5, 12 => 0x2bd949f96994c425800af6527e5a6554bb6af661949f9699550a5c00af6527e5a6554c76002deaf6527e5a6529800af6527e5a6554f66002bdaa22579da6425800af6528fd8c555096002bda66527e5a6555800af6528d9f9555096002f2af6527e5a4555800af66e949f9699556baabdada5269955425c00af5f95551c1ac336002bda9a5269955299800af6528d1f9699556
  | 6, 5, 13 => 0xbaacbaf6527e5a6555c00af5f969984310336002bd7e55534c6b0cd800949f978155424156002bd949554706b141800af67d94a3b7e5556002bda31f94f5091ad800af6527a9554246b6002bd949a660555141800af6527e555424396002527e5a65541503d80094a257e5a6424156002bd949eb69909221800af6527e5e04a9096002bd949f977d9d425abd9f652829f9699557
  | 6, 5, 14 => 0x2d4949f969980555800af6697e5a6554336002bd85df9699550cd800bca937e5a6555096af6527e5a655509169c00af6527e5b0424806002bd94a217852a425800af5f96999b554336002bd949f969955025abd949f969955508a67002bd94a3b7e5553b1abd949f969955424ac7002bda76527e5a6555800bca497e5a6554c46002bd7e5a6424880cd800af6a79f5f9699556
  | 6, 5, 15 => 0x2ca949f969955519800af677949f9699556002bd949a6610c4141abd949f969955424407002bd9495534c6b141800af6829f5f9699556002bd9a5f9699553c1800af652919f9555096002bd949f97859d425800bbae9949f9699556002bd949f9699553d180094a2a7e5a6424156002bd7e5a6554e00cda527e5a6555093f0a17002bd949f95552e425800af695949f9555096
  | 6, 6, 0 => 0x2bd99df969955311800af65269955380506002bd9a65269955141800af6527e5a63d4886002bd94a1769955141800b7a527e5a6518a66002bd94a237e5a6555800af6526999b554506002bda327d7e5a64f5800af6527e5a6360886002ea94a2869955425800af6528f1a6555096002bda9a526995534d800af6527e55534c5b6002bd949a642488141800af6a78edf9555096
  | 6, 6, 1 => 0x2bd9f5f9715a6555800af666949f9699556002bd949f97315534d800949f969957424106002bd949f969d55425aeaaf6528b9a6554d37002bd94a3f8b92a425800af6527e5a6554b36002e9949ef69955425800a69f963955424156002bd949f9699554c9800af5f96997d554336002bd949f969909321abd94a2e7e5a6310a67002e594a397e555425800af6527e5e14a8bd6
  | 6, 6, 2 => 0x2bd94a106995538d800af68c94a2169909600254949f969955055800af6977e5df699096002bd94a3c5552a425800af6527e5a648c886af6527e5a6555012a5c00af5f969955440336002bd94a136995534d800b7abd94a2b699096002bda1e527e5a6425800af6527e5a6554236002d4af6527e5df699af2af6937e5a6555097b52bd986527e5a6555c00af6528f5a6555096
  | 6, 6, 3 => 0x2bd949f969984509800af6527e5a65292a6af6527e5ce554d3299eeaaf6527e5a6554bd7baabd94a2869955425c00949f9699550540d6002bd7e5a6220330a5800949f9699550540e6002bd949f969955259800af5fd69955424336af6527e5a655509299ebd94a2e7e5a65a1097002bd949a65f555141acbaf6527e5a6554a67002bd949f96995549dabd949f9699553105b7
  | 6, 6, 4 => 0x2bd949f9554ea1ad800af6527e5e0555096002de949f96994634dacbaf6528fdf9699557002bd949f96995503d800af652895f9699096002bd949f977d091ad800b52bd949f9699536002f2925a655509141800af6527e5a6555196002d5af6527e5a6555800af652698c4140466002527e5a65554a055abd949f96d5a6555097002bd9fe527e5a6555800af6528fdf9531096
  | 6, 6, 5 => 0x2d4af6527e5e14a9800af6527e5a6555486af652885a655509299c00af6527d5a6554a66002d6af6527e5a6555800af6527e5ae424886002bd949f96bda6425800af67c949f9699556002f6af5f9699550cd800949f969955314156b66bda6a527e555425c00b52527e5a6554ac6002bda32527e59d425abda6a528fe2e555097002caaf6527e5a6221800af6527e5a6554206
  | 6, 6, 6 => 0xaf6527e5a6554d31ddc00af67d949f977da66af67d986527e5a6555c00af6527e5a6595556002bdaa1e769955311800b9abd949f9699556002bd94a1e698e3221800af6527e5a6554076002d4af6528d9f9555800af6527e4c42206b6002bd94a4769955425800949f969955088156baabd949f969993555c00af6528a9f9699096002bd949f96996825d800af6897e5a6605556
  | 6, 6, 7 => 0x2bd949f969946509800af6527e5a6480886002bd95da655509131abd949f969955298297002527e5a655509155800949f969955310156002bda31f969951425800af66994a2e7e5a66002ca949f969955309abda36527e5a6555097002bd94a3769955425800af6527e5ce64d556af6527e5c769955299c00b52bd949f96994c6002bd94a3d67555425800bdabd949a6554506
  | 6, 6, 8 => 0x2f6af6527d9a6555800af6527e5554242e6002bd94a2b6992a425800af6ab949f9699556002bda76977e5a6555aeaaf6977e5a6555097af6527e59d55509299c00949f9699553b4156002bd949f969921221800af6837e5a6555096002bd986527e5a6221ad4af6527e5a6554ac7002bda25f969909221800af69a7e58e555096002d4af5f9698880cdabd949f9699552f4a67
  | 6, 6, 9 => 0x2c7af6527e5a6555800af6527e555424d76002bd949f56995534dad4af6527e5a6554407002bd949f972da6221800af6527e54c4246b6002bd949f9554bb1ad800af6528b9a64d8c4600000af6527e5a4555400af65269955424376002bd952527e5a6555800b52bda56527e5556002bd9f6527e5a654d800af65a949f9699096002bd949f9555091a980094a2b69955424156
  | 6, 6, 10 => 0x2bd949f969955529800af5fc69955424336002bda5e3c69955425800af5f9424881ac336002bd949f969971555800b52bd94a3c699556002bd69955310500cd800af6527e5a65540d6002bd949f969955039800af6527e555424386002c3949f969909219800949f95546b0540f6002d4af65269888141800af6527e5a6554d06002bd949f977da6379acbaf6527e5f1699557
  | 6, 6, 11 => 0x2bd9f6528d9f9555800af5e76995542416600000b26527e5a6555400af6527e5e164d556af6527e5b169955425c00af6527e5a6554e56af65285df969955109c00b16bd949f9699556af65286df969955299ebd949f969993554a67002bd949f95546b025800af67d949f97852a6002bd949f969955479800ba6528d9f9555096002d9949f965d55425800bca857e5a6555096
  | 6, 6, 12 => 0x2bfaf5f9699550cd800af69a7e5c7639556002bd949f969900221800af6528f1554246b6bcacaaf6527e5a6555ebd9f6617e5a6555097002bda42527e5a6509800af652424881ac506002bd9f6527e5a6531800af6527e5a6625556002eaa9df969955425800af6527e5a6554c56002d4af687949f96998007e5a6555090cc156002bd949f95550912d800af6527e5e4699556
  | 6, 6, 13 => 0xaf6527e5a6554226002bd949a655509061800b6ebd94a2e699096002f2af66d7e5a6555800af6a6949a6424886002e5949f965d55425800949f9698a6220156
  | 7, 0, 0 => 0x2c6af6527e5a6555097002d4af6528fdf9699557af6527e5a655509310a6800000af6527e5a6554c46002bd94a497e5a6424887002bd949f9639554246b7002bd949f969955424707af6527e5a6555093c0a68002bd94a1e7e5a642488700000949a655509140156002bd949f96998b555097002527e5a65553d424157002bd94a3f7e555424d37002eaaf67d949f9699557af6527e5a655509298338002d4af6527e5a6554a67
  | 7, 0, 1 => 0x2bd949f97bda6554a6700000baa527bda6555096002bd949f969968554a6700000af6528ada6555096002e5af6527e597555097002bd949f9699554247d7002bd9f6527e5a65552a7002bd949f9555092986b700000af6527e5a6554ed6b7abd949f969955424888002bd949f9785a6424887002bd949f969955298a17002bd94a3b7e5a6555097002bda69f969955424337002bd949f9699554d8c47002bd7e5a6555090cc157
  | 7, 0, 2 => 0x2dbaf6527e5a6555097002bd9f6527e5a6554a67002bd949f95551c4246b7002bd949f969981555097002bd949f969955518a67002d4af6527e5a6554d37002bd949a655509140437002bd94a3f7e5554246b7002bd949f969984554d37002bd949f979da6555097002bda6a5269955424507002bd9f6527e5a6639557002bd949a655509140157002bd949f969955424697002bd949f96995534cd17002bd949f9785a6554e07
  | 7, 0, 3 => 0x2bd949f9699554f5097002bd949f97bda6554d3700000af6527e5a6298886002bd9f6528fdf9699557002bd949f969984424c47af652829f969955424a68002bd949f95550934c6b7002bd949f969997554c47002527e5a655509054117002eaaf6527bda6555097002bd7e5a655536424337002bd949f96999555509700000af5f969955424336002f294a497e5a6555097002bd96e527e5a6424887002bd949f969955424677
  | 7, 0, 4 => 0x2bda32527e5a6424887002bd949f96995542436700000af6527e5a6554f56002bd949f969955424e07002bd949a655536424507002d4af6527e5a65546b7002ceaf6527e5a6555097002bd9a6527e5a6555097002bd94a177e5a6555097002527e5a6555093f0157002bd7e5a6555090cc2b7002527edf969955424157af6527e5ce699554245b800000af65269955424506002bd949f97b5a6555097002bd949f96999b555097
  | 7, 0, 5 => 0xaf6527e5a634c88600000af5f9699550cc296002bd949f96997d555097002bd949f9699554f1097002e5af6527e5a642488700000af6527e5a6555236bcabd949f9785a6555098002bd94a4c7e5a6555097002bd9f6527e5a6554d37002bdaa2527e5a6424887002bd949f9555091ac637002deaf6527e5e1699097002bd949f969977555097002bd949f969955445097002bd949f969955518d37002bd949f969955424cd7
  | 7, 0, 6 => 0x2bd9f6527e5a65546b7af6527e5a65550938ca6800000b2abd949f9699556002bd949a665d55424507002bd949f969955424f97002527e5ce69955424157002bd949f9699553c0c47002bd949f96996f555097002bd949f9799a6555097002bdaa1f979da6555097af6527e5a655509298888002bd949f969955310337002bd9b6527e5a6554d37002527e5a661d55424157002bd949f969955310507002bd7e5a665d55424337
  | 7, 0, 7 => 0x2bd949f969955424fc7002bd949fb7e5a6555097002bda31f9699554f5097002bd949f969955424e2700252879f969955424157002f2af6527e5a6554a67af6527e5a6555092989b800000af652879a6554e36002bdaa25279da6555097002f6af6527e5a6555097002d4af6527e5e7699557002bd949f9699554249e700000af6527e5553106b6002bd949f969955424117002bd949f969955424757002bd949f96e1a6555097
  | 7, 0, 8 => 0xaf661949f969955424a68002bd949f9699a2555097002bd949f9555091ac69700000af661949f9699556002bd94a367e5a6555097002bd94a197e5a6555097002527e5e16995542415700000af6897e5a655509600000b52bd7e5a6554336002bd949f9785a64a9097002bd949f96996c555097002bd7e5a65550914033700252925f969955424157002deaf68c949f9699097002e3af6527e5a6555097002bd94a2e7e5a64d9097
  | 7, 0, 9 => 0x2bd94a4e7e5a6555097002bda92527e5a6555097002bd949a65550914033700000b52bd949a6554506002d4af6527e5a666d557002d4af6527e5a65553d7002bdada527e5a6555097bcae5af6527e5a655509800000af6527e5cb699556002bd7e5a655509310337002f2af6527d5a6555097002d4af6527e5a6424887002bd949f969984424887002bd949f979d554246b7002bd7e5a6555093c0337002bd949ff7e5a6555097
  | 7, 0, 10 => 0x2bd94a2e7e5a6554a67002bd949f9699554cd097002bd949a655509310507002bd94a057e5a6555097002bda56527e5a6555097002bd949f96c1a6555097002e9949f979da6555097002bd94a147e5a6555097002c0af6527e5a6555097002f2af6527e5a6554d3700000af5f9555091ac336b7abd949f969955424a68002bd949f9759a6555097002bd949a6555093c0507002bd949f969987555097002bd949f9555091ac677
  | 7, 0, 11 => 0x2bd949f977da655509700000af67d7e5a655433600000af6a6949a655509600000949f96995529815600000af6527e5a6555006002bd949f97bda6424887baabd949f9699554a909800000af652555091ac506002bd949f95553d4246b7002bd949f9795a6555097002d4af652931f9699557002bd949f969981555467002bd949f969973555097002bd949f969955424c07002bd949f9739a6555097002bd9f6527e5e7699557
  | 7, 0, 12 => 0xaf67d949a6554506002bd9f6527e5a65553d7002bd949f972da665d557002bd94a217e5a6555097002bd949f969955424977002bd9f6527e5a6424887002eaaf6528b9a65550970028c949f969955424157002bd94a497e5a6555097002bd949f9699a0555097002bda32527e5a64a909700000b52527e5a6554fc6002bd949f96994642488700000af67d7e5a6554f06002bd949f9699554e9097002bd94a1e7e5a6555097
  | 7, 0, 13 => 0x2f6b52bd949f9699557baabd94a3f7e5a6555098002caaf6527e5a6554c47002bd949f96995538cc47002bda6a527e5a6554a67002e5949f969955424157002bd949f969955298157002bd949f969974555097002bd949f969955310887002bd94a2e7e5a6554d37002bd949f9785a6555097002bd949f96995534ccf7002a8949f969955424157002bd949f969955509097002bd94a027e5a6555097baabd949f969955424a68
  | 7, 0, 14 => 0x2f8af6527e5a6555097002bd96e527e5a6555097af6527e5a663955424a68002bd7e5a6555090cc31700000af674949f9699556002bd949f9699554d5097002bd94a2e7e5a6424c47002bd949ef79da6555097002bd949f9785554a9097af6527e5a65552a424a6800000b7a527e5a6519096002bd94a287e5a6555097002d4af6527e5a6554fc700000949f96995534c156002bd949f9781a6555097002bd94a3f7e587555097
  | 7, 0, 15 => 0x2bd949f9699554d8a67002bd949f973955424d37002bda6a527e5a6554d37002bd949f97b1a6555097002bd949f96995534c157002bd949f969955424777002c3af6527e5a642488700000af6527e5a6554a66002cbaf6527e5a6555097002bd7e5a655509220337002bda6a527e5a6554f77002bd949a655509140497002bd949f9555093f06b7002bd949f969955424b57baabd949f969955424d38002bd949f969955531097
  | 7, 1, 0 => 0x2bd9f6527e5a6554fc700000af6527e5a65551c6002deaf6527e5a6554c47002bd949f969959555097002bd949f969955424997002f6af67d949f9699557002d4af6527e5ce699557af6528fdf969955424a68002bd949a655509220507002bda32527e5a6555097002d9af6527e5a6555097002bd94a3f8b9a6555097002bd7e5a65550938c337002d4af6527e5a661d557002deaf6527e5a6519097002bda69f96998e555097
  | 7, 1, 1 => 0xaf6527e5a6554d36002d4af652879f9699557002bda1e527e5a6555097002f2af6527e5a6424887002bd949f96995542402700000af6527e5a6554f76002d4949f969955424157002e5af6527e5a6555097002bd949f961d554246b7002527e5a66115542415700000af6527e5a6554b8600000af6527d5a6555096002bd949a65550938c507002bd949f97b9a6555097002bd949f969955545097002bdaa2527e5a6555097
  | 7, 1, 2 => 0x2bd949f969955424297002e5949f969997555097002bd949f969997554a67002bda5e527e5a6555097002bd94a1a7e5a6555097002bd949f96f5a6555097002bd94a327e5a6555097002d4af652925f9699557002bd949f9699554d8d37002bd949f971da6555097002bd949f9699554244e7002bd949f969955424357002bd949f9739554246b7af6527e5a65550934ca68002bd949f96995548c887002efaf6527e5a6555097
  | 7, 1, 3 => 0x2bd94a027e5554246b7002527e5a655546424157002bd949f9699464a9097002bd94a367e5e7555097002bd94a497e5554246b700000af6527e5a6555016002bd9f6527e5ce699557002eaaf6527e5a6554c47002deaf5f969955424337002527e5ef69955424157002bd94a1e7e5554246b7002bd94a257e5a6555097002e8af6527e5a6555097002bd9f6527e5a661d557002d4af6527e5e1699557002bd949f969955424bd7
  | 7, 1, 4 => 0x2e5af6528fdf9555097002bd949f969955298507002bd949f969997554d37002bd949f9699554a8c47002bd9f652879f9699557002527e5a655509054107002bd9ea527e5a6555097002bd94a2e7e5a64248870027d949f969955424157002deaf65269955424507002bd94a1b7e5a6555097002bd949f969993555097002bd949f969955424037002bd949f9785554246b7002bd94a2a7e5a6555097af6527e5a6555092986b8
  | 7, 1, 5 => 0x2f6bcabd949f9699557002eaaf5f969955424337002bd949f969955515097002bd949f9699554242d7002bd949f9699553c0a67002bd9f6527e5e1699557002bd9f6527e5a6555427002bd949a6555091404c700000af6528fdf9554d36002d4af6527e5a6555097002bd949f969955298337002bd949f96998e554c47002bd949f96998455509700000949f969909220156002bd9f652925f9699557002bd949f969955424d17
  | 7, 1, 6 => 0x2bd949f969968555097002bda0a527e5a6555097002bd949f969909220157002bd94a3f7e5a6554c47002bd949f9755a6555097002eaaf65269955424507002d4af6a8949f969955700000af6527e5552986b6002bd949f969955424a17b1abd949f969955424a6800000b1abd949f9699556002bda9e527e5a6555097002bd949f969955459097002d4af68c949f9699557002bd949f969955310a67002bd949f969909220867
  | 7, 1, 7 => 0x2bd7e5a663955424337002bd949f969955424467002efb52bd949f9699557002bd949f96995534c337002bd94a3f7e5a6554ed7af6527e5e769955424a68002bda32527e5a64f5097002bda32527e5554246b7002bd949f96995553d097002f9af6527e5a6555097002bd949f96995534c507002bd94a2e79da6555097002bd949f97bda6555097002e5b52bd949f9699557002bda6a527e5a6424887002bd7e5a65552a424337
  | 7, 1, 8 => 0x2bd949f969955424107002bd9f6527e5ec699557002bd949f96995534cc47002bd949f9715a6555097002bd94a257e5e7699097002bd9f6527e5a6555097002bd9ce527e5a6555097002c2af6527e5a6555097002bd9c2527e5a6555097002deaf6528b9f9699097002bd949a65552a424507002bdaa2527e5554246b700000af6527e5554706b6002bd949f969955519097002bd949f9699553c0d3700000af6527e5a6605556
  | 7, 1, 9 => 0xaf6527e5a65553d424a68002bd949f969936424887002bd8fdf96995542433700000af6527e5a666d556002bdab2527e5a6555097002bd949f96990922082700000af6527e5a6424886002bd949f96998c55509700000af6527e5a6610c46002bda327d949f9699557002bd94a0a7e5a6554a6700000af6527e55534c6b6002bd95e5269955424507002bd949a663955424507002bd7e5a655509298337002e5af6527e5554246b7
  | 7, 1, 10 => 0xaf6527e5a6555093f0ac8002bd949f969955424957002bd7e5aa69955424337002bd949f9699553106b7002bd94a3f69955424507002bda42527e5a6555097002e5af67d949f9699557002bd949f96995542460700000af6527e5a6554e06002bd94a107e5a6554c4700000af669949f9699556002bd9b6527e5a655509700000af65285df9699556002bdaa27d949f9699557002bd949a655509298507002f2949f969955424157
  | 7, 1, 11 => 0x2528b9f969955424157002bd949f969997424887002bd94a2e7e5a64a9097002bd949f969955298887002bd949a65550934c507002527e5a655d55424157002bd94a1b7e5ef69955700000bca497e5a6555096002deaf6527e5a6555007af6a8949f969955424168002c3af6527e5a6555097002d4af6527e5a661155700000af6527e5a65f5556002bd949f969955424927002bd949ac69955424507002bd7e5a65550934c337
  | 7, 1, 12 => 0x2f2af6527e5a6555097002f2af6497e5a6555097002bd949f9699552989b7af6527e5a6555092989e800000bdabd949f9699556002d4af6527e5ef699557002bd7e5a6555091ac337002bd9f6527e5a664d557002bd949a656d55424507af6527e5b869955424a68002d4af6527e5554246b7002dcaf6527e5a6555097002c1af6527e5a6555097002bd949f96995538ca67002bd949f9611554246b7002bd949f969955424c27
  | 7, 1, 13 => 0x2d1af6527e5a6555097002bd949f97bd554246b7002bd949f9699554245b7002e0af6527e5a6555097002bd949f96995534c887af67d949f969955424228af69a94a2e7e5a6555098002d4af67d949f9699557002bd949f979da6554c47002bd949f9699554d1097002bd949a6555091ac507002bd9f6527e5a6611557002bd949f96997a555097002bd949f969955495097002d4af6527e5a6555467af6527e5a6555093f0a68
  | 7, 1, 14 => 0x2bd949f9731a6555097002bd949f969955424be7002bd949f9555464246b7002bd949f969955424ef700000af5f969955310336002bd949f96990922033700000b52bd949f96988860029a949f969955424157baabd949f9699a0555098002bd949f9699554248d7002bd949f969955424ea7002bd949f96995538cd37002bd94a3c7e5a6555097002bd949f969909220507002bd949f9749a6555097002bd986527e5a6554a67
  | 7, 1, 15 => 0x2bd94a2e7e5a6555097002bd949f969955424cf700000af65269955310506002bd949f9699554f4c47002bd9f6527e5ef699557002bd949f969957555097002bd949f969909310887002deaf6527e5a6554a67af6527e5a661d55424a68baabd949f9785a6555098002bda5652925f9555097002bd9f6527e5554246b7af652879f969955424408002bd949f9699554242f7002c2af6527e5554246b7002bd949f9699093c0887
  | 7, 2, 0 => 0x2bd966527e5a6555097002bd94a397e5a6555097002bda1e52925f9699097002bda9df97bda655509700000949f969955424156002bd949f9555091ac607002bd94a3b7e5ef555097002bd9f673949f9699557af6527e5e169955424578002bd949f96997f555097002bd9f6527e5a655546700000af6a879da6555096002bd7e5e76995542433700000af6527e5092206b6002bd9a6527e5a6554c47af6527e5ce69955424a68
  | 7, 2, 1 => 0xaf6527e5a655509298978002f2af6a87e5a6555097002deaf6527e5a6554d3700000af6527e5a6554976002527e5a6555090540f700000af67d949f9698886af652925f969955424a68002bd949f969955424867002bd949f969955424bb7002bd949e769955424507002f2af68c7e5a655509700255949f969955424157af652879f969955424a68002bda8e527e5a6555097002bd949f969955424737002527e5a655536424157
  | 7, 2, 2 => 0x2bd7e5a655511424337002bd949f969986555097002bd949f969955424437002bda427d949f9699557002bda6a527e5a6555097002bd949f969955424537002bd949f96995542415700000af5a655509140336002bd949f969955424097002bd7e5a65553d424337002bd94a277e5a6555097af6527e5e169955424a6800000af6527e5a655542600000af6528b9a64d9096002eaaf6527e5a6554a67002bdab27d949f9699557
  | 7, 2, 3 => 0x2bda6a527e58e555097002f2af6527e5554246b7002bd949f969923424887002eaaf6527e5a6554d37002bda6a527e5554a9097002bd949f96998e554a67002bd949f9699553f0c47002e0b52bd949f9699557002bd949f96998d555097baae5af6527e5a6555098002527e5a665d5542415700000af6528b9f9698c46002bd949f9699554a8a67002bd949a65553d424507002e5af6527e5a6531097002f2b52bd949f9699557
  | 7, 2, 4 => 0x2bd94a3f7e5a6554a67002bd949f9699554a8d37af68c949f969955424a68002bd949f9699554240f7002bd94a487e5a6555097002bd94a4f7e5a6555097002bd956527e5a6555097002bd949f969955425067002bd949f969955424567002bda12527e5a6555097002bd949f9699554d909700000af6527e5ce554d36002bd949f96995542482700000af6527e5a6555096af6a8949f9699554a909800000b2ebd949f9699556
  | 7, 2, 5 => 0xaf652885a6555096002bda6a528fdf9555097002bd949f97cda6555097002527e5a655509140157002bd949f96998e554d37002bd94a387e5a6555097002bd949f9699554a1097af6a8949f969955424a68002de949f969955519097af6527e5a655509298998002bd949f96990938c887002f2af67d949f9699557002bd949f969987554c4700000af6527e5a6554996002bd949f9699554242b7002d4af6528b9f9699557
  | 7, 2, 6 => 0x2bdac6527e5a6555097002bd949a6555093f050700000af6527e5c7699556002bd94a2e7e5554246b7002bda7a527e5a6555097002bd949f96995534ca67002527e5a6555093c0157002e5af6527e5e1555097002527e5a6555090cc15700000b52527e5a6554156b96bd949f969955424a68002bd949f97d1a6555097002bd949f969955310c07002bd949f9739a6554c47af68c94a3f7e5a6555098002bd7e5a6555093f0337
  | 7, 2, 7 => 0x2bd966527e5554246b7002bd94a497e5a6554c47002d4af6527e5a655409700000949f9555091ac15600000af6527e59d555096002bd94a3f7e5a6554d37002ea949f97bda655509700000af6527e5a6554bd6002bd94a2b7e5a6555097002bd94a1e7e5a6554c47002bd949f96999755509700000af6527e5a655429600000af6528fd87555096002eaaf6528fda6555097002bd7fdf969955424337002527e5a655509310157
  | 7, 2, 8 => 0x2deaf6527e5a6424887002bd949f9705a6555097002bd949f965d554a9097002bd7e5ce69955424337002bd949f96995534cb87002bd949f973da6555097002bd949f9785a6554c47002bd9f6528b9f9699557002c0af5f969955424337002d4af69a949f9699557002bd949f9699554243a7002bda4e527e5a6555097002bd94a227e5a6555097002d4af6527e5a6554157002bd7e5a661d55424337002bd949f9699554ed097
  | 7, 2, 9 => 0xb52bd949f9699556002bd925f969955424337002bd949f9699554706b7af6527e5a661155424a68002bd949f96995f555097002bd949f969955424507002bd879f969955424337002bd949ce69955424507002bda6a527e5554246b7002bd949f9555091ac157000009f6527e5a655415600000af65286df969955600000af6527e5a664d556002bd949a661d55424507002bd949f969955529097002bd949f9699552986b7
  | 7, 2, 10 => 0x2eaaf6527e5a6424887002c6af6527e5a6554a67002bd94a4969955424507002bd949f96995534c6b7002bda6a7d949f9699557002bd949f969955424c47002bd9f6527e5a6554157002bd94a1e69955424507002bd7e5e169955424337002d4af6527e5a6555367002bd949f969955424f07002bd94a437e5a655509700000af6977e5a6555096b52bd949f969955424a68002bd949f969955424227002bd949f969955424337
  | 7, 2, 11 => 0x2527e5a65550922015700000ba6527e5a6555096002e5af6527e5a6554c47002bd949f96992a424887002e2af6527e5a6555097002bd949f979da6554a67002bdaa2527e5a6554c47af6527e5ef69955424a68af6527e5a65a155424a68002bd949f9555364246b7002bd949e169955424507002bda32527e5a6554c47002bd949f969955424ed700000af6527e5554246b6002bd94a157e5a6555097af6527e5a655509298a18
  | 7, 2, 12 => 0x2bd949f978155519097002f2baa527e5a6555097002bd949f96f5a6554c47002bd949f969985555097002527e5a65550938c157002bda5df969997555097002bd9f6527e5a6555367002bd949f9725a655509700000af5f969955298336002bd949f96998e424887002d4af6527e5a665d557af67d949f969955424a68002bd949f9699550cc29700000af67d949f9699556bcadeaf6527e5a6555098af6527e5a655546424a68
  | 7, 2, 13 => 0x2bd949f969955424e17002e9af6527e5a6555097002bd949f965d554246b7002bd949f9765a655509700000af66d949f969955600000af65269955298506002bd949f9699554f4a6700000af6a77e5a6555096002bda31f96995542433700000af6528edf9555096002bd949f969909298887002bd949f969982555097002bd949f969955310bd7002bd94a0a7e5a6555097002bd94a2a7e5ef699097002bd94a1e7e5a6554e37
  | 7, 2, 14 => 0x2d4af6527e5a6554507002bda32527e5a6554f5700000af68c7e5a64f5096002bda7a7d949f9699557002e5af5f969955424337002bda325269955424507002bda16527e5a6555097002bd949f969955424167002bd94a3f7e5a6424887002bd949f969955424057002bd949f969955424f57002bd94a2e7e5a6554ea7002bdaa1f969955424337002d4af6527e5a65554a7002bd949f979da6554d37002bd7e5a656555424337
  | 7, 2, 15 => 0x2de949f969955424157002bd949f969909220807002bd949f969909220847002bd949f96990934c887002bd7e5a6555090cc297002d4af6527e5a6554f07002e5af65269955424507002bda26527e5a6555097002bd949f969955424317002d4af6527e5a6554337002bd9f6527e5a665d557002527e5a655509054127002bd949f96995548d097002bd949f969955424497002bdaa2526995542450700000af5f96995534c336
  | 7, 3, 0 => 0x2bd949f9555091ac33700000b52bd949f95546b6002bd949f969955424e37002bda9a527e5a6555097002bd949f96995534ccd7002bd949f957d554246b7002bd949f9555091ac507bcabd949f9699554a9098002bd949a6555091404e7002527e5a65550d424157002f0af6527e5a6555097002d4af6527e5a6554c47002bd949f96995542488700000af6526995534c506002bd949f969984554c47002bd949f9699554f4d37
  | 7, 3, 1 => 0x2bd949f97bda6554c47002bd9f6527e5a6554507002bd949f9699092206b7002bd949f9699553f0a67bcabd949f969955424a68002527e5a655509054137002bd94a1e69955424e37002bd949f9699554249b7002bd949f9555093106b7002bd949f9699552989e7002bd949f96f9a6555097002bd949f97c9a6555097002bd94a3f79da6555097002bd949f9555093c06b7002bd949f96e1a6554a67002caaf6527e5a6555097
  | 7, 3, 2 => 0x2bd9f6527e5a6554c47002bd7e5a6555090cc2d7002bd949f969980555097002f2af69a7e5a655509700000af6527e5df699096002bd986527e5a6555097002bd949f969955518c47002d4af5f969955424337002bd9f6527e5a6554f07002bd7e5a661155424337002ea949f969955424157002bda32528b9f9699097002bd949f969955424907002bd9f6527e5a6554227002bd9f6527e5a6554337002bda9a52925a6555097
  | 7, 3, 3 => 0xbaabda6a527e5a6555098002bd949f9699554241c7002bd949f969955435097002e7af6527e5a6555097002bd949f9699553f0d3700000af6527e5a6310886002deaf6527e5a6555097002527e5a65552a424157002bd949f969987554a67002bd94a2b69955519097002d4af6526995542450700000af67d949f95546b6002bd949f972da6555097002bd949a661155424507002bd949f96995542412700000af6527e5a6554ea6
  | 7, 3, 4 => 0x2bd949f979da6424887002bd949ef6995542450700000af6528d9f9555096002527e5a655509298157002bd949f9699554244c7002bd9d252925f9699557002bd7e5a655546424337002bd949f96995542500700000af6527e5e14a9096002bd949f9699092207d7002bd949f969955424657002527e5a663955424157002bd949a655516424507002bd7e5ef69955424337002bd949f9739a6554a67af6528b9f969955424a68
  | 7, 3, 5 => 0x2bd949f969987554d37002bd949f96995542406700000949f9699550540f6002bd94a4d7e5a6555097002bd94a497e5a6554a67002d4af6527e5a6554887002d4949f969955424fc7002bd949a65550914046700000af6527e5a653109600000af6527e5a6554bb6002bd94a177e5e7699557002bd9f5f969955424f07002bd949f977da665d097002bd949f969955424137002bd94a1e7e5a6554a67002bd9f5f969955424337
  | 7, 3, 6 => 0x2bd949f969973554d37002bd949f9739a6554d3700000af6527e5a6554096002d4af6527e5a6554e37002bd949f9785a6554a67002bd949f969955424ac7002bd9f65269955424507002bd949f96997b555097002eaaf6527e5a655509700000af5f969909220336002bd94a147e5a6554d37002bd949f97d5a6555097002528fdf969955424157002bd949f969955298977002bd949a655546424507002bd949f969955424b17
  | 7, 3, 7 => 0x2bd949f9699550540f7002bd949f9699554a9097002bd949f969955424577002527e5a65550934c15700000af6528f1a655509600000af65269909220506002bd949f96993d424887002bd949f9555092206b7002527e5a869955424157002bd949f969955424407af69a949f969955424a68002bd949f969955310c27002deaf6527e59d555097af6527e5a655509298158002d4af6527e5f269955700000af695949f9555096
  | 7, 3, 8 => 0x2bd949f969955499097002bd949f9785a6554d37002bd9f6527e5a655488700000af6527e5a648c88600000af687949f9699096002bd949f9771a6555097002bd95e527e5a6555097002bd9d2527e5a6555097002bd949f96998e555097002bd94a497e5a6554d37002f2af6527e5a6554c47002bd949f969996555097002bd949f976da6555097af6a8949f9785a6555098002bd949f95550938c6b7002bd94a1e7e5a6554d37
  | 7, 3, 9 => 0x2bda32527e5a6554a6700000af6527e5a65540f600000af652895f9699096002e7b52bd949f9699557002bd949f969955310be7002deb52bd949f9699557002527e5a6555091ac157002bd949f96999d555097af6527e5a655536424a68002bd9f6527e5a6554e37002bd94a21699554a9097baabd949f969997555098002bd94a3f69987555097002bd949f969955424a67002bd94a2e699554d9097002bd949f96997d5553d7
  | 7, 3, 10 => 0xaf6528a9f9699096002e5af6527e5a6554a67002bd949f971da6639557002bd94a2e7e5a6554c47002bd949f969955511097002c1af65269955424507002bd949f9699554a8bd7002f2af5f969955424337002bd949f96b1a6555097002bd949f969955471097002bdaa2527e5a6554a67002bd94a3c69997555097002bda4a527e5a6555097002bd949f96995529899700000af6527e5e0555096002bd94a3f7e5a6555097
  | 7, 3, 11 => 0x2bd949f969955424807002bd949f969955424847002bd949f9555091ac657002f2af65269955424507002e5af69a949f9555097002bd949f969955424d37002f1af6527e5a6555097002bd949f9699093f0887002cbaf6527e5a6554d37002bd94a3f7e5554a9097002bd949f96a1a6555097002bd949f96a9a6555097002bd949f969955424f77002deaf6527e5554246b7002bda25f969955519097002bd949f969955424b87
  | 7, 3, 12 => 0x2bd949f969955424637002f7af6527e5a6555097002bd94a107e5a6555097002bdaa2527e5a6554d37002bd949f9729a6555097002bd7e5a6555090cc2f7002deaf67d949f9699557002bd949f96995b555097002bd949f969955310bb7002bda32527e5a6554d37002eaaf6a8949a655509700000af69a7e58e555096002eab52bd949f9699557af6527e5a665d55424a68002bd949f96995542503700000949f969955310156
  | 7, 3, 13 => 0x2bd94a057e5a6424887002bd949f96c1a6424887002bd94a1c7e5a6555097002bda6a527e5a6554c47002bd949f9699554246b700000af6527e5a65554a6002d4af6527e5a65552a7002bd949f969955310157002eaaf6527e5554246b7002bd94a337e5a6555097002bd949f969987424887002bd8b9f969955424337002bd949f9711a6555097002e5af6527e5a6554d37002527e5e769955424157002bd949f969955425017
  | 7, 3, 14 => 0xaf6527e5a6554226002e5af6527e5a6555017002bd949f95552a4246b7af6527e5a661155424778002bd949f969984554a6700000b96527e597555096af6527e5a655509298508002bd949f96995534cbd7002bd94a2e69955424507000007e5a6555090cc156002d4af6527e5a6639557002bd949f9739a6424887002bd949f969955424197
  | 8, 0, 0 => 0x2bd949f96995534dae5af6527e5a6555097af6a8949f969955425ebda32527e5a6555097002bd949f969955299abd949f9785a6555097af652925f969955425ebd94a1e7e5a6555097af6527e5ce69955425ebd949f969987555097af6527e5a6555093f1c00af65269955424506af6527e5a65553d425c00af5f969955424336af6527e5e769955425c00af6527e5a6554c46
  | 8, 0, 1 => 0x2d4af6527e5a6555abd949f969955424507af6527e5a665d55425ebd949f9699554d9097002bd949f969955425abda6a527e5a6555097af6527e5a655509055c00949f969955424156af6528b9f969955425ef2af6527e5a6555097002bd949f969909221abd9f6527e5a6555097af6527e5a655546425ebd949f97bda6555097b52bd949f969955425ebd949f969984555097
  | 8, 0, 2 => 0x2bd949f9699554246b7af6527e5a65550934debd94a3f7e5a6555097af6527e5a655509299ebd949f96998e555097af6527e5a65552a425eeaaf6527e5a6555097b7abd949f969955425ebd949f969955424e37af6527e5a655509221c00af67d949f9699556002bd949f9555091adabd949f969955424c47af6527e5a6555093c1ebd949f969955424337
  | 9, 0, 0 => 0xaf6527e5a6555096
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
  | 0, 0 => 0x70e01870403f03c7c1e380003ff00ff81c03ffffffffff00ffff00007fc000003ffffff0000001ce60d80000038c67c9
  | 0, 1 => 0xe38c1ce60d803800070003000038000e001803ffffffffff00fc7fff1ffe4007fff8fffcf001c73e319f240070038c01c8
  | 0, 2 => 0xff0000ffffffffc00000001ff00ffffffffffc03fffc73983600ffff0000000000003fffe0000fc00ff007e0000fc383e1c7
  | 0, 3 => 0xe018707fff03c7c1e38ff0000ffffffffc00007c1e38ff03ff00ff81ffc0003ffffffff000000ff81ffffffc0001ff
  | 0, 4 => 0xe001bfc0003ffffffff0000ff1ffe7fc00038fffcf0f1c73e319f243c00038c67c90f000000000000000038c01c8
  | 0, 5 => 0xffff80003f003fc01f8000000ff007e0000fc383e1c7000000e0f871fc38e30739836f000001ce60d8000000700030
  | 0, 6 => 0xffffff00007fffc0ffc000007ffffffffffffffffffc000000ff0000ffffffffc0000739836ff00000000000000003fffe00
  | 0, 7 => 0xf00000000003fffffc00003ffffc0f1f078e3fff03c7c1e38ffffff00007fffff03c000038ff03ff00ff81ffc0ffc03fe07
  | 0, 8 => 0x3f0e0f871c000fc00001c7f0e38c1ce60dbc38e30739836f0e38c00000d83c71cf8c67c90f1c73e319f243c71cc0001c9
  | 0, 9 => 0xffffff0000003fc000000000000ffff000000003fffc00000000fc00ff007e003f003fc01f800fc0000007e0000fc383e1c7
  | 0, 10 => 0xff000f0007803ffffffffffffff0000000000003fffffffe00ffffffffffffffc0003fffe00ffffffffffffffffffc0001ff
  | 0, 11 => 0xff007f001f8043c71cc0067c90f0073e319f243c71cf8c67c90f007300198043c0000000000fffc0f1f078e3fc0ffc03fe07
  | 0, 12 => 0x3ff0000000000003fffe0000000000ff800000fc383e1c70003f000f801fc00e30739836f0e38c1ce60dbc00e30039806
  | 0, 13 => 0xfffc00ff007e3fc7fff8fffcfffffff1fff8fffc0fff8fffcfff03ff00ff81ffc0fc003e007ff0000000000003fffc000000
  | 0, 14 => 0xf1c0303018203c0000000000ffffff00ffffc03f00003fff8ff03ffffffffc000ffffc01f8ff03ffe3fff3fffffffffffff
  | 0, 15 => 0xf0e00c1ce60dbc38e30739836f0e00c1c060c03c71cc0c6609ff1c0f03078203c71cc0c07c90f1c03e319f243c71cf8c67c9
  | 1, 0 => 0xfffc001f000e3fc000000000000ffff000000003f03c000000000000ffff8000000007c1e0000fc00ff007e003f0007c0038
  | 1, 1 => 0xfc0fe0f871ffff03ffc7ff9ffffffffffffffc0fc383e1c7fffc7fff1ffe7fffffc7ffe3ffffc0fff1ffe7fff03c7c1e38
  | 1, 2 => 0x70e0187040000038001c0ffffff1fff8fc0000007ffe0000fff01ff80fffffffc7c1fff0003f01f07f1ffff03fffffff
  | 1, 3 => 0x1c73e0187040071cc000000001c00e319f200001c38c67c1000000e3198000071c38c61c9001c00e300720000fc383e1c7
  | 1, 4 => 0xf1c73ffffffc3c71cf8c67c90f1c7300000003c00038c66000f1c00e3007203c01c38061c10f000000000000071cf8c01c8
  | 1, 5 => 0xff1c73ff1ffe7fc71cf8fffcfff1c73e319ffc3fffffffffff0fe38c1ce60d83ff1fffc7ff90f1fffe3fff3c3fffff8c67ff
  | 1, 6 => 0xf01f8ce3e673bfc71ff8c7fc9ffffffe319fffc38e338c6636fffc7fe319fe7fc7fff8c67cfff1c73fffffffc071cc739836
  | 1, 7 => 0xe00000000000380000000000000003fffffffffffffffc7fff1ffe403f003fc01f8f0e07cfc1e7c7fc7fff8fffcf
  | 1, 8 => 0xf0e38c00e00dbc00e0073983600e38c1ce60d8000e0003800600000000000000000000000000003800000000000e00000000
  | 1, 9 => 0xe00000000000000007000000000001c000003c7e0c0f860eff03ff00ff81c000fc003e007f0038c00e6018000fc00381c7
  | 1, 10 => 0xfc001c007e3c38e30700036f0e0001ce60d8038e3073983600e0001c000c00000000000000000000000000038000000000
  | 1, 11 => 0xe0001c000c0000e0003800600e3801c000c0038e0003800600e0001ce00c0000e007380060fe0731c198c7c38030701830
  | 1, 12 => 0x1ce60003c71cc7399c9f000001ce60d8038e307398360000001ce60000000000000000000000000000038e00738036
  | 1, 13 => 0x38e0073983600e0001ce60c003800070003000e0001c000c0000e0073980600038000e0018000e00038006
  | 1, 14 => 0xe38c1c000c003800070003000e38c00e0018000e0003800600e38c00000003f8e338c67c900e38c1ce60d8038e30000000
  | 1, 15 => 0xf000000000003c071cf8c67c9f000001ce60dbc0000000000000e38c1ce60c0038e3073980600e38c1ce6000038e30738036
  | 2, 0 => 0xf0e38c00e001bc38e30000000f0e0001ce60c3c00e00739806f000001ce6003c38e00738036f0e0001c000c3c00e00038006
  | 2, 1 => 0xffe38c1fe78fbff8e3073fe37f0fffffffffffc3fffc739836f0ff8f1fe78fbc38ffc73fe37f0e38c1ce60dbc38e30700030
  | 2, 2 => 0xffe38f1ce78dbfffffc7399ffffe38c1ce60dbc3fffc739836ffff8f1ce60fbff8ffc739837ffe38cfffffffff8e30739836
  | 2, 3 => 0xf0ff8c1fe60fbfff03c7c1e3800fc001f000e3ff8ffc73fe37ffe38c1ce60dbc38ffc739836f0e38c1cff8dbc38ff073f837
  | 2, 4 => 0xe000003fffffc7ffe3fffff8f1fe78fbff8e30739836f0ff8f1ce60dbc38e307f9e36
  | 2, 5 => 0xffffffe0007fc03f0038001f80003f0e00071c000003fc01f8000000e0f871c0000038001c00000000000000000000000000
  | 2, 6 => 0xfffc0fe0f80e000000383e0000000000000000000000000000000380e0e0718000e0003800600038000e001bfc003f801fc0
  | 2, 7 => 0x3f0e018707fc0fc07c1e380003f00000000000000000000000000e0f8700000e0383e00600038000e0018000e00038006
  | 2, 8 => 0xfc0f1f078e00000000000000003f0e0f8000000fc38001c00003f000f801c000fc003800600038000e0018000fc0000000
  | 2, 9 => 0xe0f8000000e038381c600038000e00180000038001c00000000000000000e0003800600000000000000001c38061c1
  | 2, 10 => 0xffffffffffc000fff83ffc70003f0e0f871c000fc38001c00003f000e0018000fc00000000003f0000000000000383e1c0
  | 2, 11 => 0xff03ffe0fff1ffc0ffc03fe070003ffe0f871c000fc383ffc7ffffffe0f87fffffffc0001ffff03f0ffffffffc0003ffffff
  | 2, 12 => 0xf03f0e0f871c3c0e000380060f1c73e319f243c00000000000f1ff3e319f24000fc38fe7c70f1c73e3f9f243c71cf8c67c9
  | 2, 13 => 0xf0e38cfce67dbc38e30739836f0e38c1ce60d8038003f001f000e0001c000c00380007000300fffffffffffc3c7fcf8fe7cf
  | 2, 14 => 0xf0e38cfcfe0dbc38e30739836f0e38c1ce60d8000003f3f80000e3f0fcf87dc000fc383e1c700e0001c000c0038fc0700030
  | 2, 15 => 0xe3fce0f871c000fc383e1c7f0e3fc1ce60dbc38e3073983600e3fc0000000000fc3f3f9c70003f0e0f871c000fc383e1c7
  | 3, 0 => 0xff000000000000000000000000000003c38ff3f3f9f7f0e3fc1ce60dbc00fc383e1c7f0e38c1ce60dbc00000000000
  | 3, 1 => 0xfffc0000ff81c03f0000000000000000000000000003fc01c000e000ff000c003800070003000e0001c000c3fc0ffffc0007
  | 3, 2 => 0x3f003fc000000fc00e00070003f0007c003800fc001c000c003800070003000fc00000000003f0038c01c8
  | 3, 3 => 0xe000fc007c0038000700030000000e00070000000000000000e0001c000c0000000000000001c00e300720000ffc03fe07
  | 3, 4 => 0xfc0fff07fe003f003fc01f800fc00e00070003f00070003000fc00000000003f000000000000000ff00700000003fc0000
  | 3, 5 => 0xfffc0f1f078e003f03ffc01f800fc00ff07fe3fffffffc01ffffffff00007fffff003ffffffff0000ffffffc03ffffffffff
  | 3, 6 => 0xffc00ff007e03f80007000300f1c73e319f243c00000000000ffc73e319f2403f003fc67f80f1c73ff19f27fff03ffc1ff8
  | 3, 7 => 0xf0e38c1ce60d8000003ff980000ff80ffe07f803f003fc01f800038000e001803fe000380060fffffffffffc3ff1cffc67f9
  | 3, 8 => 0xf0ff8c1ce60dbc38e3073983600ff8c000000003f003ff99f800fc00ff007e003f003fc01f8f0e38cffe60dbc38e30739836
  | 3, 9 => 0xfff8003c3fe33ff99fef0ff8c1ce60dbc3f003fc01f8f0e38c1ce60dbc0000000000000ff8cff007e003f003fc01f8
  | 3, 10 => 0xfff01ce00d803ffc000000000fc00fff87e003f003fc01f800fc00ff007e0000fc3ffe1c70003f0e0f871c000fc383e1c7
  | 3, 11 => 0x3f0e0f871c0000038001c000e3801ce00d800000000000000fff0ff007e003f003fc01f800fff0e0f871c000fc383e1c7
  | 3, 12 => 0xf0fffcfffe7ffc38e30739836f0fffc1ce60d83fffcfffe7ff00fff0fff87fc03f003fc01f8
  | 3, 13 => 0x3fc0000000000e0f80000000007398000000001f0780000000003fe00ff000000007fc03ffffffffff
  | 3, 14 => 0xe0f80000000007398000000000000000000003fc0000000000e0f80000000007398000000001c0000003fffc0001ff
  | 3, 15 => 0xff0000ffffffffc0003ffffff000000fffffe0000003ffffc700ffffffffffc000003ffffff000000ffff800000003fc0000
  | 4, 0 => 0xf000000000003c71cf8c67c9fffc0fffff8e3fff03c7c1e38fffc0f1f078e3fc0ffffffe07ff03ff00ff81ffc0ffc03fe07
  | 4, 1 => 0xffff800000e0003800600038000e0018000003fffe000fffffffffffc3c71cfffffc90f0000ffff8003c71cf8c67c9
  | 4, 2 => 0xf0e38c1ce60dbc38e3073983600e38c0000000038003fffe30000000ffff80003800070003000e0001c000c0000e03fffe06
  | 4, 3 => 0xffff803c38e33fffe36f0e38c1ce60dbc00003fffe00f0e38c1ce60dbc0000000000000e38cffff800000003fffe00
  | 4, 4 => 0x3f0ffff800000003fffe000003f0e0f871c000fc383e1c70003f01ce6018000fc0000000000000fffff00000003fffe00
  | 4, 5 => 0xf1ff3fffff3c000fc3ffffc70003f0e0f871c000003ffffc0000000ffff800000fc383e1c70003801ce6018000000000000
  | 4, 6 => 0xffff80003f003fc01f800fc00ff007e003f00073983000fc000000003c38ff3fffff7f0e38c1ce60dbc38ff0739836
  | 4, 7 => 0xfc00fffffe003f003fc01f8000000fffff00000003fffe0000fc00ff007e0038000739830000000000000003f003fffe00
  | 4, 8 => 0xffff80003f003fc01f80003f0e0f871c000000000000f0ff8cffffffbc38e30739836f0ff8c1ce60d83ff1cffffff9
  | 4, 9 => 0x3f0000000000003f00000000038e300000000003800000000000003ffffff000000000000003ffc3ffffff
  | 4, 10 => 0xffffff00007fffffffc0001ff00ffffffffffc03fffc73983600ffffe319f2403fffc00000000fc000000000000fc0000000
  | 4, 11 => 0xf1c73e319f243c000000000000ffffe30072003ffff8061c1ffffff1f078e3fff03c7c1e38ffffff00ff81ffc0ffc03fe07
  | 4, 12 => 0xffff0000000000e0003800600ffff0000003fffffffc7ff9ffffffe3fff3c3fffffffffff0fffffe319f243ffffc000000
  | 4, 13 => 0xffff000000003fffc73803600ffff1c000c003fffc00000000ffff000000003800070003000ffff00e001803fffc000000
  | 4, 14 => 0xf0fc001c000c3c38ff0739836f003f000e001bc38e30739836f00000000000003fffc73983000ffff1ce601803fffc739800
  | 4, 15 => 0xffffff1fe78fbfffffc73fe37f0ffff1ce60dbc3fffc700030f0ffff00e001bc3fffc000000f0e38c1ce60dbc3fe30739836
  | 5, 0 => 0x3f0e0f871c038e30038006000000000000003ffff83e00000ffff000000003ffff8001c000ffff000000003fffc000000
  | 5, 1 => 0xf0ffff1ce60dbc38e307398360fffffe3f9f3c03ffff83e1c700ffff00e001803fffc00000000ffff0000000000fc383e1c7
  | 5, 2 => 0xffff000000003f003fc01f800fc00ff007e0038e30700030000000000000003fffffc000000ffff0000003c3fffff3f9f7
  | 5, 3 => 0x3c3ffffff99fef0ffff1ce60dbc38e307398360fffffff19fe403fffffc01f800ffff1c000c003fffc000000
  | 5, 4 => 0xffff0000000000003fffe00000000000000000000000000000fffffff87fc03fffc00000000fc00ff007e0000fc383e1c7
  | 5, 5 => 0xffff800000fc383e1c70000000000003c3fffffffe36f0ffff1ce60dbc38e307398360ffffffffff2403fffffffe00
  | 5, 6 => 0x3fffffffff800ffff0000000000003fffe0000fc00ff007e000000000000000fffffffff1c03fffc000000
  | 5, 7 => 0xff00001ce60dbfc00038c67c9ff0000000000003ffffffffff00ffff0000000000003fffe0000fc00ff007e0000fc383e1c7
  | 5, 8 => 0xff1fffe3fff3ffc71cf8c67c9ff1c00e300723fc01c38061c1fffc0f1f078e3fc0ffc03fe07ffffff00007fffc0003ffffff
  | 5, 9 => 0xff03801ce601bfc0000739800ff00000000003ff8e00738036ffe0001c000c3fc0e00038006ff00000000003fff1fffc7ff9
  | 5, 10 => 0xff00000000003fffe3c7f9e3effe3ff1cff8dfff8e30739836ffe38c1c000c3ff8e30038006ffe38c0000003ff8000739830
  | 5, 11 => 0xffe3fc1ce60dbfc0fc383e1c7ff03f000e001bfc0fc0000000ff0000e0f8003fc0000000000ff0000e000703fc0000000000
  | 5, 12 => 0xffff8cffe67fbfffe30739836fffc00ff007e3fff000700030fffc000000003fc0003fc0000ff00000000003ff8ff3f3f9f7
  | 5, 13 => 0xffe38cffff8dbff8e30739836ffe0001c000c3fc0e00038006ff0000ffff803fc0003fffe00ff00000000003ffffc3ffe1ff
  | 5, 14 => 0xffffffe0f871ffffffc739836ffffff1c000c3fffffc038006ffffffe319f27fffffc000000fffc00fffffe3fc0fc3ffffc7
  | 5, 15 => 0xffffffffff803fffffffc01f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4304008200012014240a00000125004a8000092409080d200249000003480000009080520000002420148000000000000
  | 0, 1 => 0x61842c62148018200b0805200218024601480134d5252a80004c35490aa000034d5052a80000c314108a00003041040080
  | 0, 2 => 0x33000024205fccc000000017f006db56d6ab4801b6d5b5aad2006db5494aa00012495b5aa00006c906d203480096c191a0d2
  | 0, 3 => 0x1000080104059920146c1e2866000036251e998000048142855012500df81554000092d4575500000095014cc92400001ff
  | 0, 4 => 0x10000024a0159dc00024a552d67000092154a55c00020a550d070c31c319e241c00020845090700008211424080002080108
  | 0, 5 => 0x440000b6b500089b243fc81fa220000b6205e84496c393e1d7110000a4b055dc18610f3987670000034a41d8800000d08072
  | 0, 6 => 0x9926da000035e640928000005776db5ffffffdddb6d76f7fad770000b6b55fddc0002dad57f77000092954b5112497fffe00
  | 0, 7 => 0xb10420000426ee492800002dee900a12050a2ab603c240a28aab49a00003eaaa4028000028dd024a0095016640dbc012a05
  | 0, 8 => 0x1127f0646875c449b400001d7f0a28834a41dac38e30b18876b0a28800001d83c514a0845890b1c734108e242c5148000189
  | 0, 9 => 0xbbb6da00006b6ee492800012d88ffff494aa0222db6800008022b490b6207e88bf241b481fa22b49000007e8449b4292c1d7
  | 0, 10 => 0xcc000f0007803fedb6adad5ffff924a92954b732db6adad480bbffff6d6affeef6dbdb5ab2dbbb6da24207feeedb680001ff
  | 0, 11 => 0xcd006f001f8043c51cc0067890f00638219c243431cd0466810d00630019804340108004401cc480f09078033004bc013e00
  | 0, 12 => 0x88036f004a801112495b7fe0044012500df800449fc193e0d711036000d8017c00c30d39876d0638c2ce615b400c30031804
  | 0, 13 => 0xdd6eda6db535f743dfd077e85dd4b6f09df817740dbc037e05dd036f00df817740da8037405dd024a009501621bffd252a80
  | 0, 14 => 0xe18030301820384008080408ffb7ff00dfffd9ad6d4037ffaff036fb6ffdfea80dbed9ab7adf036f82dfc3775bffdb7fed7
  | 0, 15 => 0xf0c00c3ca61db838630f19872e0c00c18060803c618c0c6609ce180f03078203c714c0c07890f18038311c243870cd0c2688
  | 1, 0 => 0xeed80a1b050a3ba402848142888fdbf494aa0223603c240a004449257f6f8011120146c1e0022fc907f203e88b60006c0028
  | 1, 1 => 0x99d80fadb2d5fbf603e6c5f29eefdbf7f6fbebbad6e9d9b4faeedc3f5b0faa3bb64bc6d3e28eed80f1b078a3bb603c6c1e28
  | 1, 2 => 0x10470c018604001043000180ffdb6f1bdf8b51124946f7e0033db601bd80b7fffb7c6c1fff556ed51b07f5fff603efedf7f
  | 1, 3 => 0x91c73c118e042071cd042280061c31c319e201431c70c6781040821c3198000c71c30c6189021c10c300620441dc3036185
  | 1, 4 => 0xf1c73e739f6c3c71cf0c67890f1c73c319e243c618f0c67090f1c52c3116243c51cb0865890f104282114242871cf0c2388
  | 1, 5 => 0x6f1c73d31dea57c71cf0e778d3f1c73c319ffc3df7dfbdefdb0f71c6ae7356c3d71df2c6f890f1d77c35be243cf3cf0c67db
  | 1, 6 => 0xd21f1cc3c66333c71ff0c7f89bfbefbc319ffed2aaa70c6676af9c7bc319ea67c79ef0c678d7f1c73f7bdffde071cdd6b2f6
  | 1, 7 => 0x218024e0148000400938000002080242014bff7dff6f7fadefdc7fdb1fea48b70436c01a8e1c47cd81e6877c7dff0f7f8d
  | 1, 8 => 0xb0a38824e01d9c08e00d390761063842ce2158408e0093805610228024a01584008000200040023802460148008e00010000
  | 1, 9 => 0xe0800800000018200f080520040003c2000078ee0c9f865edd23ef24ff95c448f8093e057d0238c24e6158449f409381d7
  | 1, 10 => 0x22f4903c207eac38a20f0807670e0803ca41d8838610f1887220e0803c201c8828200d080722080001000080038200b08052
  | 1, 11 => 0x30e2803ca01d8c28e00d3807620e3803c601c8438e00b3805620e1803ce01c8418e00f380562de0e33c399cf838230f09872
  | 1, 12 => 0x4061843ce61492d5558f399897041043ce61d9018610f398524041043ce60010000004210000041040842000c38e00f38076
  | 1, 13 => 0x8082080000001c38e10f3987660e1843ce61c9838200f2907220e1843c621c9418e10f3985650238034e4158418e10b38856
  | 1, 14 => 0xa0e38c3c621ca838a20f0807290e38c2ce215a428e2093805680e38c2c6214a1f8e32294d0980e38c2c6214a038e30210800
  | 1, 15 => 0xf0a28834a41dbc238e54632a4f0820834a41dbc20820421024e0e38c3ce61cb438e30f39856c0e38c3ce6002c38e30f38876
  | 2, 0 => 0xf0e38c3ce61dbc38e30631824f0e38c3ce61dbc38e30f39876f0c30c3ce6093c38e20f39076f0e2883ca41dbc28e20d39076
  | 2, 1 => 0xf6e38c3ee71fbd78e30f3dc77f0efbd7deebdbc3bef5f7baf6f0eb8d3de69dbc38eb4f3ba76f0e38c3ce61dbc38e30f39876
  | 2, 2 => 0xfce38f3ce79dbefdf78f399fffbf3ce3ce65ffe3df78f398f6faf38e3ce61fbe78f38f39877f7e38cbef75ffdf8e32fbdd7f
  | 2, 3 => 0xf2fb8c3fe61fbbbe23cfc9e7a22f8803f201ebf78fbcf3fe77fde3ce3cf71dfe38fbcf3ba76f4e3ad3cff9dbc78fb0f3f877
  | 2, 4 => 0x24906420348009241000080000000e420003ffefbcfffe7ffefb8f3fe79fbfbce38fb9c7ef8fb8f3de69dbd3ae34ff9e76
  | 2, 5 => 0xbbb6dae4207fc8ad2439081fa1126d0e42075c889243d881fa112490e4b075c0092439081d2002080a420548000002000100
  | 2, 6 => 0xaa912ae4f80a000048393e0000000008090000000481012000102790e4e0758408e0293815610279064e035b30927f909fd2
  | 2, 7 => 0x127f0c058605989fc14934a80027f040482000009000000000025b0e4f8748408e8393e056102380a4f0158408e8193a056
  | 2, 8 => 0x114a458992c144409020241050027f0e4f8200009fc391a1d21127f064f835c409fc193a0d61023c024e0158009fc191a0d2
  | 2, 9 => 0x110360e4f8414449f4393c1d71127d0e4f075c449b4392c1d71126d0e4b075c448f0293c1571122c0a4b055c4419c3026185
  | 2, 10 => 0x116ff5edfaf5c449fd793ebd71127f0e4f875c449fc393e1d71127f0e4f875c449fc393e1d71127f0c0d8614449fc393e1d7
  | 2, 11 => 0xdd27ffe4fff5f740dbe037f059927ffe4faf5d549fd793ffd7bbb7fae4f87feeedb6a0241ff7727f0f6fd7fddc0902dad57f
  | 2, 12 => 0x1f37f2e6f977c7ccf0a9bc55f1f1e73c399e347c490a0a450d0f3ff3c359e2454bfc79fe7d70f1d73e7f9e243cf3cf9ce7db
  | 2, 13 => 0xf0e79cfce67dbc38e32f39976f0e79c7ce63d8839243f081f220e080bc205c8839241f080f21f7ff7effbf7c7cffcf9fe7df
  | 2, 14 => 0xf0e3acfcfe1dbc38e32f3d876f0e3ac7cee1d9010493f3f80031e7f0fcf87dcc69fc3d3e1f731e2c0bcb05dc839fc1f1a0f2
  | 2, 15 => 0x91e7fcecfa75e469fe393e1d7f0e7fc7cee3dbc38f30f3987680e7fc484a201459fd3f3f9d75127f0f4fc75c459fd3b3e9d7
  | 3, 0 => 0x4800ff200000000024800000048004900003c79ff3f3f9f7f1e7fcfcfe7dfc69fe3d3f1f7f1e3ccbcf65dfc60922425125
  | 3, 1 => 0x55fc90499521403f241240080009000000000001b243fc81d220e880ff201c8838202f8807220e8807d201ca65292bfc8005
  | 3, 2 => 0x22900092004a003f243fc808000fc90ed207488bf241fc80fa20fc907d203c883c200f0807200fc906d203480bf2432c0188
  | 3, 3 => 0x22f490fe207e88bd243f881fa22b490f6207e88ad243d881fa22f080be205e88ac202d8817a229c10d3006a08a4496492b28
  | 3, 4 => 0x22fc95ff22fe88bf243fc81fa22fc90ff207e88bf243fc81fa22fc90ff207e88bf2436c01a822fc90ff207e88b6003fc8128
  | 3, 5 => 0xeed80f9b07ca2abf27ffc8bfa66fc95ff27feaeffb6bfc81ffbbb6da92007fddff243fed5ff779000b6b55fc8bf6d7fdabfa
  | 3, 6 => 0x2ffcd2ff317ecbfc30af8c57b2f9c73d319ea4be410a4845290ffcf3cb19e249bf2c7fce7fa0f5c73ff39e27bbf27ffc9ffa
  | 3, 7 => 0xf0eb8c7de61d9012413ff980032ff90ffe07f8cbfa43fe81fe32b380b6e05f843fe41b780d62ffdf7ff7bfecbff3cffce7fb
  | 3, 8 => 0xf0ff9c7de63dbc3ce30f3987680ff9c49422018bf653ff99fa62fc90ffa47e88bf653fd89faf0eb8cffe61dbc38e32fb9876
  | 3, 9 => 0x4920fff8003cbfe73ff99fef2ff9cffe67fbcbfa63fe91fef2f38cbee65fbca48224a112ca2ff9cff627ea8bfa63fc81fa
  | 3, 10 => 0x30fff07de83d803ffc125208022fdb0fff87e88bf243fec1fa22fdb0ff687e845bfc3ffe1d71127f0f6f875c45bfc3b7e1d7
  | 3, 11 => 0x33b7f0f6f87fccedb43dac1ff33f3c0bef05fcce49024a412d22fff0ff687e88bfb43fc81fa11fff0edf875c46dfc393e1d7
  | 3, 12 => 0x4925494a800000000000000f3fffcfffe7ffcfcf32fbd97ff0fffc7dee3d8ffffcfffe7ff33fff0fff87fccffb43fec1ff
  | 3, 13 => 0x4400009295000012497fdaa00004925edfa801012495f7ba004449255b4f801112495277e00334925494adfc01b6d5b5aad2
  | 3, 14 => 0x444925ffff801112497fffe00444925dbdf801112003fed400440120f6fd001110412fbdc00444000beb50011092424a54d2
  | 3, 15 => 0x774925ffffdfddc0002dad57f664925ffffde9552497ffff57446db5ffffb49112497fffe52444925ffff801112497fffe00
  | 4, 0 => 0x4f104292954243d75df2d6f89eed92fffff8a3bb603e6e5e28eed92f5b4f8a3752dbffffe05dd036f92df817752dbd277e05
  | 4, 1 => 0x544b25ffff811508e02dbd456106ba56dea95911a697fffe524f7df7fffff6d3d75dfffff894f5967ffffc253c71cf4e7789
  | 4, 2 => 0xf0ebad7dee9dbc38e30f3987680ebad494a80193a697fffe7264c925ffff881938202fad47220e9a57d6a9c951ae97fffe56
  | 4, 3 => 0x446db5ffffa03d3aeb7fffe76f4ebadffff9dbd32cb7fffe24f4e38cbef71dbd208224a5424c4ebadffff803132cb7fffe00
  | 4, 4 => 0x446ff5ffffa01112d97fffe00116ff5edfaf5c449fc393e1d7506ff57deeb5801bfd5252a80446db5fffff49112497ffff00
  | 4, 5 => 0x5f7ff7fffff7d55bfd7ffffd7556ff5fffff5d55bfd7ffffd7554b65ffffc15549fc3dbf5d75563c4bef755d5409024a5505
  | 4, 6 => 0x44d925ffff8008bf6d7fdabfa22fc90ff207e983f6d5f7baf200fdb5494aa03d7bff7fffff7f5e3ccbef75dfc3bff5f7baf6
  | 4, 7 => 0x66fdb5fffffe99bf6d7fffffa66fdb5fffffe99b6497ffff2866fc90ffb57e99bc612fbdd7a66900092954a113f6d7fffe80
  | 4, 8 => 0x77db65ffffcb5dffb43fed5ff77b7f0f6fd7fdde49024a552df6ffbdffffffbdbce32fbdd7ef0ffbd7deebd9bff7dffffffb
  | 4, 9 => 0x88db6f494a80223fb6924008088b7fa404820223cf3821080088b3ca004000222492890805288924a0000001dfffd7ffffff
  | 4, 10 => 0xbbffff494affeeedb680001ff88ffff6d6ab4a23fffdb5aad288ffff494aa0223fffd252a8088ffff494aa0223fffd252a80
  | 4, 11 => 0x8f9e7bc319e263e492a0845098affffcb4ae2227ffff256b81eeffff5b4faa3bb693c6c1e28ddffff49dfa17764dbc037e05
  | 4, 12 => 0x98ffff49caa1262cf2893805688ffff6d6ab4bbfffff6d7fa9dfffffcbdfe363fffffbdefdb8fffffcb5be263fffff2d6f89
  | 4, 13 => 0xc8ffff59cea02e3fffdf7aaf6a8ffff7d6abcaa3fffdf5aaf2a8ffff594aa82a3cb28f0807298ffff6deab5a63fffdb7aad6
  | 4, 14 => 0xf8feda7da43dbe3dff9f3b8f6f8b7fa74ec3dbe3cf38f39876f8924a1084093a3fffdf7baf2d8ffff7deeb5b23fffdf7ba80
  | 4, 15 => 0xfeffff7fefbfbf7fffdf7fef7f8ffff7deebdbe3fffdf7baf6f8ffff7deebdbe3fffd673aa4f8fbef7dee9dbe3ff79f798f6
  | 5, 0 => 0x99b7fae4f875e67cf3ab3c95799924a809041623ffffb7ea8088ffffc9daa0223ffffb5abd288ffffed6af4a23ffff252b80
  | 5, 1 => 0xf9fffffdfefdfe7cf3af3d9779fffffeffbf7e67ffffb7ebd799ffffedfaf5e67ffffb7ebd799ffffc9dae1667ffffb7ebd7
  | 5, 2 => 0xaaffffdb4aea2abfffffdabfaaafedaff207eaabcf3af9897aaa924a92004a223fffffdaa8088ffffdb4aa03e7fffff7fbf7
  | 5, 3 => 0xbb924a92904b7ebffffffbbfefaffffffeeffbebcf3afb997eafffffff7bfeeabfffffdabfaaaffffff6afeaabfffffdabfa
  | 5, 4 => 0xccffffdbdfa03336dbffffe00ccdb6fdbdf80332492a4a5400bbfffffffaffeefffff6f6badbbfedaffb07feeedfebdbe1ff
  | 5, 5 => 0xdddb6fffffc1776dfebdbf5d7dd924a9295417f3fffffffef6fcffffffffbdbf3cf3afbdc76cfffffffffe2733fffffffe80
  | 5, 6 => 0xff924a92954b7bbfffffffffaeeffffdbdfea3bb6dbfffff28eefedaffb57ebba492a4a5528ddfffffffff5f77ffff6f7f85
  | 5, 7 => 0xff924ab6b55fffe492a4a552dff924a92954b7ffffffffffffffffffdbdfeb7ff6dbfffff2dfffedaffb57fffedfebdbf5ff
  | 5, 8 => 0xff9f7fd3dfeb7fe79ef4e77adff9e5ad3956b7fe59eb4a75adffda4f9b97cb7fe4dbe4b7f2dffb6da92957fffe492adad57f
  | 5, 9 => 0xfff3cebef75ffff4d3afbdd2dffd34e9ad74b7ffcf2afbd57ffff2cabeb55fffecf2adbd57fffb2cab6b55ffff79ff6e7fad
  | 5, 10 => 0xffb6dad2956b7ffef3effdf7ffff3efbeffdffffcf3afbdd7ffff3cebef75ffffcf3afbdd7ffff3ce9ad74b7ffcf3afbdd7f
  | 5, 11 => 0xfff7fefeff7fffedfebdbf5ffffb7faf6fd7fffedfeb4b75adff936af6fd4b7fe4dab4b752dffb6daf6b57fffedb6bdad5ff
  | 5, 12 => 0xffffdefff77ffffff7bffddfffffedaffb57fffffb6bfed5fffffedadb956b7ff692bfed52dffda4adb954b7ffdffbfbfdff
  | 5, 13 => 0xfffbefffffdffffefbfffff7ffffbefffffdffffefbfffff7ffffbefffffdffff6dbfffff2dffdb6fdbdfcb7ffffebfff5ff
  | 5, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbdfeb7ffffff6f7fadfffffffffffffffffffffffff
  | 5, 15 => 0xffffffffffeb7ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 762 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 762 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 18 744 = true)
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
private theorem wjoin_720_762 : ∀ i, 720 ≤ i → i < 762 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_762 : ∀ i, 672 ≤ i → i < 762 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_762
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_762 : ∀ i, 576 ≤ i → i < 762 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_762
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_762 : ∀ i, 384 ≤ i → i < 762 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_762
private theorem wjoin_0_762 : ∀ i, 0 ≤ i → i < 762 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_762
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 762 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_762 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 762 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 23 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := z4_b0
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
private theorem z5_c8 : span (Z 5) 23 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 279 → Z 5 i = true := span_ok z5_c8
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 279 → Z 5 i = true := range_split z5_m2_0 z5_b8
private theorem z5 : ∀ i, 0 ≤ i → i < 279 → Z 5 i = true := z5_m3_0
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
private theorem z6_c54 : span (Z 6) 23 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1751 → Z 6 i = true := span_ok z6_c54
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
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1751 → Z 6 i = true := range_split z6_m0_26 z6_b54
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1751 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1751 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1751 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1751 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 13 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1005 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1005 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1005 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1005 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1005 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1005 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1005 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060820488320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060820488320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060820488320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114154__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114154__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744060820488320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744060820488320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114154__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114154__k11

theorem PEqualNP.Outside.V_meta_114154__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177211492219307133365125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114154__k11.Seven.upper, PEqualNP.Outside.V_meta_114154__k11.Seven.lower⟩
