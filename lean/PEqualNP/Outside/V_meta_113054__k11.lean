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

namespace PEqualNP.Outside.V_meta_113054__k11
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
def goal_63 : Nat := 0xfffffffcffaac000fffffffcffaac000fffffffcffaac000fffffffcffaac000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (2, 34), (3, 19), (3, 35), (4, 36), (5, 21), (5, 37), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 17), (16, 24), (16, 48), (18, 19), (18, 26), (18, 50), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 16, 18, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [17, 34, 19, 35, 36, 21, 37, 14, 38, 15, 23, 39, 24, 40, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 17, 24, 48, 19, 26, 50, 21, 28, 52, 23, 30, 54, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [36339903768612, 14435503448616, 24331175864368, 36331348823586, 7744382052366, 24245208944152, 36378592028706, 24331208959024, 24237057255448, 36331499818536, 24284116553240, 12151018496526, 14435755765800, 12189487206673, 7752972243214, 24331176513840, 14435570557476, 36378558474276, 24331176515601, 24245646272526, 12189236859160, 24237055223832, 36378593466385, 24284116424728, 12189673464846, 12236582555170, 7838534345745, 24331108290072, 14435572256273, 24236719672866, 12151018500110, 24331209417776]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 83
  | 5 => 675
  | 6 => 2197
  | 7 => 1071
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbf65312ebce309acbc9d2695b8c5f768b8a55fd2b7f08779b78c163db61d4e44b19bb269ae996f44adf82d21ada5b146a918b0fda423fdd8a120033da0009d669e2ee9fd98eed9c9979efb7c968a3b9e95080011949b00e192e81fac911d6c7986a371268520b2307d2d0f5e7c8eee07798af36c74c3cc167416cfed71d451276223339f5b51fb6b4dfaf7de4838343b4481772f4357d072420d8db23f15dbb53e653c483db8401f3d77b4953ccab86c3bfffbc4356579682eeff0402edb07fb2e367cff2dbd155c271e82f0241a885522d2faa31f07b7d71cec675e1cc861c71c03bd3c14b5edb21231ca7e113e39120b567e0507b7c8510448750f00c656ce
  | 4, 1 => 0xf8244a16f7a3d8bfeb89641de7c03042e7692a8ee4b9d55ce4044114e21d56b4e13f184cdec2b59fdbd33ab0dabe0b52d64035ecd14db3b9cf7a7a84ccf2a202c77bfc47c6501e7cc49b16b9
  | 5, 0 => 0x15e68d4715e0d822153e679a152f9aef14fb83bf14d86eb2148cc58a141af914141710ed140a9a24140a89eb13ac90e712b6d5f21294332c123aa32011f410f311ac279a11636862113b11c9110b2d2410fe600f0fdbf8460fc59e340f36b5c40f34e4e40eb7ed590d82c8f20d4376b20d0c47da0cc1a3990c5a3f070bf3bed20b77bd350b5f49180b4c0fd709d86e59090d3fc607f5ec540769c2f307105abc07029d4b066f640a0660cea806313ef2056f0e970547257e0524cb04051dc2f8044feab2043d29d6033a14e80300865902e75cd802e2409502bf6a850245efed0242c7850208b0e301fc1f6f01a1f4ad0116a23300da57b70096b5540040d09f
  | 5, 1 => 0x2b421ebc2b0953da2ac094a22aa4471a2a63fced29c992d228ac5b4e2893e2042815199927d81fc327d7402127ba831c271e82f0271dedba26d0571e26a0a2f225b76b4725657635251f6b30241a885523fae13823cebfab23ad9b8d23a3797722ebc41022b9909d228fcea2226a6c06218082fc2172d9782168d34e2126fcd4210111c1204470601fcacef91fc31d6c1fadd69d1f98ee581f98866d1f44884e1f411fe61f139f521f12a88a1e7afbb91e3933db1d6cc8751d37155a1ca40f641ca390a31c9741281c4489181c1c96c51bdbf73b1b88fa791a877b951a71d7111a4f146d1a06713419a7b7871991c93d189ec82d1855a17717dc694d17c6f085
  | 5, 2 => 0x40acdd03405da13c401b7f863fc03b243f7683993ee41e5f3e51e2723e400e993dc6784d3d77b4953d0ac7cd3cae9b063c6463423c5cbf843c3c27ee3bfe42a73becfae23ac2b51d3a57518f39a19ca038f61a9838b97b16389811ca3846d62338112dff37bad15e3763daf836522a83364449433600bce335e5228e3551fb3b354c0f6234e1035c3464ae1a344911f4342031973415b6cf33cf035133ac40ad336ad38c33639d7433234fe932eef57d31b4b329319edf18316d7e2a3160b37f3137d18d3117db253082b266301d0f532f266d1a2f2322a52e4619572e359af22e34c3e22e1cffab2d8c9c312d09bd272bfb9ad52ba2fd4e2b5f23cc2b514343
  | 5, 3 => 0x59bacd7c59916b3459913b725927943b591d676458efcfd358414a9f5818355757f914b757bccbeb57bc7b3e56dabce755f2451955c18f8255660296549965c854111492520fb09f51f57f0751d4542f515079bc5117fd9e4f607da74f424ece4f29cdb14f0f3a9a4eca347b4e290aa24e1dbb624ddb7a004d260d7b4c8d8e094c6c50524c314e344b8c7fe74abddfbf4abd08af4aa9e2fe4a002e4349dfdea64907e94948ea7d824892a4424883995a483e026647f4030f4701dcc747000f8846707be6463fbc974580bc814563cc514500298e4497ed8c444037454438a074441a831b43c1292d433fd6534296a57f424779f54209878e41f423ac40e7dbf1
  | 5, 4 => 0x70e72c4270dd9872703287a570101ca86f4f71596f2439406ea9ab796e4ed43b6e4d4a246df692086dd049e66d4cd4646c642a426b56f85e6afc37c76a9ee7476a528db06a48d9c9697af502694f452f68f28d6668b993016898da4167b3b3f066e1a8f26603ea6c65f45d3165f15b1865d3c59b6581b273654c635d64e9ac27647ec513647ab7006456e86863eb2bff63c2e1e963b0d7c663a3b3bd639ec1de636455436292378462531cc86212601d61bc5a1361afd311614bb2656102d6e860c0e5415fdfec465fd9e9c25f94d2205f4663625f0531d05edde8c15ec21ed85e56b7345dd85a9b5ce5e6095ce551e85c23a6bd5b20c7135a6a6e375a49b68b
  | 5, 5 => 0x8b3f9f8a8b01aa758aca40f38abc7a79898fb3e5895c6e2f89541e5d8806d7b987df3d2b872d762686c07463869a8cae860151f785dae0c485c62bdf85c5e66e858ad7d8855a0dac848b027784879a708459640784590f2a843bf8bd83afb9f083a60609828600cd81e1f01481d4a82a80815bc2806c569b80029b6e7fad5bdb7f9a5f5c7e1d82627e0973747e0612dc7dd7e3407c7b6bcc7c46960d7bdb74907bda0d087bd62cae7ba7abe87a9865ae7954c254794a3e3077cf0be977ae745377abfcaf775914dc7659f05b7643124975b75d947580d2fd747af55b74451508727a89e6725cd275724cfc1371e2734a71ada614716d14b37119a77e71172269
  | 5, 6 => 0xaa09da94a9d00edfa98f5408a97f1f37a9669253a914f2cea905a175a8ae6dd6a86dd56ea858d3d5a84ab352a849fc9aa76016a2a72e8f7ca7083773a6f7ef47a6c944c3a6514ce3a4ad6409a45757e0a3e2bdeea1db79b9a0975a4ba0674d8d9f5e7e379f50d3879f36e4759e6e271b9e340a539db63b6a9d0835879c81411d9c725f589b9dc8a19b15c64f9a91b84199d6975a98508274984502e09838ecb29652dec69563c19e951640d994ee960b94e1e43592a1067091dde99a911d6c79911004d39106e4fd902221998f54fe958eecd05a8eb0d92e8e2bb7048e02ea628dd8219b8dd1633c8dc0c8ac8d2b25728cc09f458bd7b6268bcc6c4d8b9f027f
  | 5, 7 => 0xc3158424c2203e81c20b9a16c1e9cde5c1e7b20ac1c6d95ec15ee0bcc0e147c6c061436cc0584e7abf8272efbf1c5a73bf06c7edbe72e73fbdeb2073bdeaa7b5bd631c24bc83f5cebc50804ebc47cf28bbca085fbb7059eababcce74b9dea8fdb9c479cdb8fc4184b8eab6d4b8d1a1d8b8b8b1d8b892567cb88b14e2b7d063b9b7a3661eb6eae1a4b6c87f91b66d1ae4b61b617fb58b6970b558fd16b4c1317fb4963e8ab46955e0b4680342b348c5b2b33c2577b3344079b2f1ac83b2518a4ab19618f2b10a9678b0b68054b0a432d2af500badae5321eaae15097dad3ebfdcac98c224ac513829ac4ba5f4ac1a0a43ab732be0ab62b030aad06588aa8e7708
  | 5, 8 => 0xdaddd583d9010bcfd8caeb4ad8c458cbd8bffd1dd80b27c4d7fd0b26d7ecbc43d769ce4bd623daeed521433ed4b4f23fd3f9cdc4d2f7c001d2bad0b0d2b5681cd247e314d22ece18d225b303d1ff591ed1fc586fd1ef82bcd0f0480fd0d5b293d0996a28cfcf1620cf1cc0c9cefb5e83cea392aece9bf037ce58d327ce1e5dbfcdb24f2fcd8d7c64cd1a61c6cc026e61cbaebc9acaf38a42ca2d56a6c9eb6072c9625dd6c936c91cc9220e86c8f1cbd8c8c74b52c77bfc47c758aa55c733258cc6c0dcd2c5f5ee64c57ce487c55bc9e4c524391cc50eb80fc4bfdc70c4928650c4773cf3c45106bcc3eba348c3d45eaec3a64f9ec38db2a8c373cbe5c3518990
  | 5, 9 => 0xf1ef14a6f1eee397f1ae59bff1807043f127b95cf0bf5decefdb208aeee7c6a9ee98c014ee842306ee121e7fee0c96b3edb32e7ceda5710bed6e3c04ed5df760ed56fa04ed3f9180ec558534ebe9f93eeb544963ea5f0122ea4dbe8be968f521e8e23073e88ab32ee879ed09e861bf1ce8588ac3e7c03042e727e803e6eaa8a4e6778e06e6457f96e5e32fe9e5105111e4fb6de7e4bb44a3e42a2119e426b377e3bb6a59e39d4faae34927b9e3488cb2e293df31e1dedbc9e1dc0f24e1acdd4fe19d2694e1528627e0de2fa0e09051ccdfd8970ddfc9a7c9dfaa12bddf4bb833defddea0de75c3e2de41d7b9dc3e4fe9dba49f40db7d6ac1db7c93b1daf06dc1
  | 5, 10 => 0xff9d871bff80c455ff3a8b08ff047324fef9dc4afe59b50dfe589a27fe10f4e3fdeea55dfd83dfb7fd68f87efd189699fcbe428afc7da6d2fbeb2ff2fb37bac9f9791e03f94468bef8a8e473f875aeaef8428500f7f7a274f7d2f022f6a0dbf2f685b57bf672d37df63127f8f5fdc2ecf5d7b8a4f5064847f4b1e106f46e8de9f3af1b9af2f2f485f2f2dc26
  | 6, 0 => 0x72c6d1f07192a6806fdb91506fc084b06d8340c06ac1f1606aa428206a973f706a0f18c0676988605d866b405d132ca05a0c981050458f204e74cd204c8704804b2f78004acf974049fc547049ba3aa0476ccc0045dd3cc045a31c504539cf10413870c040f9ee504031eb703c8465603b633bb03a932b80363e39203521989033d4fa7032c26c1032bb4cc0320301c031cc44e02cf3d8b02b1f750029909dc0282d72b0276de4e02620266025e50840244ff43021bc785021aeacf01ec9eeb01dd576b01dbd5b801d1a7a201cfc98501bb3481016217b8015e878b01339fc10110f0d100f0f7d200d31b4700d2cec20083fc0b005fda4900276699001d606f
  | 6, 1 => 0xe7799c10e72c4850e62efad0e38b01a0e35ce700de3c6b80dd920b80dbe9d660db7a00a0d8980780d73b5410d5989820d2a8f590ce0e7820cb592470cb26ec30cab1d8f0c99dd980c8aade10c62c50a0c4e1af20c3031440c2ff2a20c1508ab0bed97cd0be385490bdb49890bce859c0bb5193e0b95f8430b7a86f00b38ebe60b2ade930afd9e660aaa7d3a0a642bcd0a2a255709b87a7709a60369098ce8660980b12c095cae8a094735c209447f510935e1c20922807808df58de08da930f08c24c0a08b930c908aec0ce0892d6c1088fc13e08896db0087edc3e087600ac084de90c07fb97b207e8fdfb07ad4529079f87b80773eaa8074b4eaa07317183
  | 6, 2 => 0x161b544f15f978b815e1829e15dd518d15c7d8c515b3558a159fa24f1589fe21158781a5156585c3156271861501900414e4897514e2bddd14d86eb214b67c2e14a68a171456a98c144353ac1440bb0014390a691426d7f9141710ed140a89eb1406885c13d56c2a137f9474137556b7133c75d6130cc59b12f4feb712e4520812948a1e128d22c3128c7367125b452f1257206612529928123d7664123aa32011e323be11d58a0811d49fc71165b80e11647fb0114b651f112cf0ca10db8f9d10b0d6d4108d6dfb107ccc2b105df8b210583fa810557f0c103642c10ffcef120f78671a0f6adb3d0f3e842d0f3882430f24e2180f1d4f220efb16280ee4c90c
  | 6, 3 => 0x1e2b10ba1e12bc351de9dcf51de485bd1ddb27851dc13c901db803aa1d9b67cf1d793c9f1d6ac6a41d5b138f1d5416331cb981321ca390a31c37c9811c1389a81c0f29a01c0005191bafcb001b3ea7541b3c56f91b24770d1ac90d1a1a78a32c1a3047871a159d1d1a00182819db8055198e54c219801457197916fb196a41ab195fc4ba195d11de195ba19d19098a7918f7901a18a570001853cbba183396281801d73117dc694d17a4fc3a177c84401768039c1766b2a617616bc0174baffd17442904172149d816f2b71316f0239516e7c4d316dff81016d2f6e416c82cb916b599cd169617811692fa081682720416764e001642b0ca163500e31631d049
  | 6, 4 => 0x25a7cb8425939c47254d644325449d5a2512cf2724ac95762418bf8f241148c523e1773223cb270a23c362392391042423844d182375690e2367f2b12344111a233463e322ed074d22e19f1022a37d33227d7602225cc5752253b8b0225293a72251ff68224b0b2c224712a02213da2a220ed72c22094a8b220256a921d9f9f721ad4121215bed4a2150b515212a005b20f75b5a20ee334f20d116e8209e212c208757682079e9312077d1f7203b1ed7203283662012dee12001fb171ffca32d1ff5872e1fe8adaf1faaa9621f92d0461f5bcb891f5043851f2117ee1f1208151f03ffb41f01a0ae1f0113411eb9402d1eac8e6b1ea40c521e771d801e647e26
  | 6, 5 => 0x2cd656902cd4fb9f2ccb393b2c6fcbe02c5f7a752c54595b2c1706cb2c02c2ac2bdc6d1a2bce28e12bb370f72bacb5dd2ba63e472ba593ef2b3e42892b2d316e2affde8e2add4adb2ac2e44e2abb43152a7ab71e2a6a78342a5da1ce2a348fdd2a12a1d92a10d2a929faa0ef29f975fa29e98c4a29e3170329e1415e29b2ab4c29b13d06293ab390290896962904927728ea49a228df5ed828c57cdb28a600a2289db7bc28787444287524372856925a2841f54c282c00da27ca68f927bc766a27a490b427966615277100c227634351275a19cd273d8d5f271c0af926c174ae26866330268447f4266c06c0264d853d26355f7a25d1c9d725be15cd25a9f5f8
  | 6, 6 => 0x331d4d4f32f44c3732c76deb32631be5325e1c6c325dd8cc323f48cf321213ce31fe0d0531f93b9e31f109a731eea58131edca9031e4ed4231c9766531b12043316ac36031445117313e1908312fa3cc311523a930fbee6230cf848730cbe07c30a56afb309c702a30843acc306914e63058c065303d24502fdaeecf2fcf19442fc59a5b2fbb95322f958aea2f8aa7a62f76b8ec2f6977a52f53ef9a2f2806c62f08af502f085c782eedf6b22ec5bb312e672da42e61a2d32e5ce8c32e55b6562e4a8d7d2e359af22e34c3e22e1f77a52e1e3c662e15aeb62daa50022da6a7942d80fbe62d7c113b2d6cede02d22499f2d15b2c82d06d4eb2cfde35d2cd8b91f
  | 6, 7 => 0x3a25176d3a0d2d5f39d94ba6399f79f5399be097398fafa639761b0f3974e3e6396315143904a0f138dbb0d738ca7f2e38c792da38b8f7c93882791f387ed2f3383c03dd381b167138178753380a297437f3088337bdf5e537a610c037866f113751054e374c20dd37334e0e372947ae370d76eb36ffb97a36c989cd36b918a336a75b37369da750367ff6ad3663e3d33649c639363250b43626a5f93600bce335ed1da435bdf35535bd609135a902383580f4663574572e3571c985355c5a49354c0f62353ea5f8351bb1a934ed6b9034dd53e1349cce1f346bedbe34477e94343038db33fdbcb033f8aeaf33bb8756339ae0f83334e2be333277b333292e07
  | 6, 8 => 0x440f88a043ce69ec43a44fc6437c8be14319c2e0430b758942cb120c42a671fb4209a8fe41f6af7241d0b38c41cce2274195fe36417e354b41670288415e26f64158260c411f391140eb049540da08e240cfc2e240a5866140998d924069bbff405da13c4022c6b93fcf6c393fa6ae2d3f8917d63f6dc2573f4d2ac13f4a49733f349da03f2ef6173f2cff073edba1bf3ecf576d3ec8bb423eb96c723e5889e93e3740d13e2197f13e1787fc3dc1e23a3d192f863d0964093cf7e72e3ca52f1e3c9b23ae3c998df33c87552c3c7d3ccb3c73a5c93c4a66443c370faf3c144d0b3b819cd73b63b02a3b4051343b1828e53ae911df3ae7d0a73adf412f3a3e870d
  | 6, 9 => 0x4c18075c4bf08a6f4be611734bd252364bb48a4d4ba3d5f54b86fea84b6a24814b69f9e04b6036db4b4823bb4b32ea604b213aa84affe19c4aef72714ae52d904ade30344a9d18b04a423f4b49d0a9a949a4d5c4497971f74974297e494836734941b5ad490a157348f4880a48dc2ce348becf0948a52ad34875bf9f4866a60f486582b048554a5848442c18481eb311481a46ba47abf32c47a7b9bd478537a3476781d1476695b3475fb523472f1f1d470148f846d93eaa469a7725467f75df466710ac4661748a4618114d45ecefed45d1d18145b3bc37459636134572d42b455665ca45492157452dd6fb44cefaef44809a334471ded44444bb374438a074
  | 6, 10 => 0x534612a7532f5c3452e5fe1d52d83cd952c2bfe952aeeac65295d8ff5270a026526db96e5247eb0451d9883e51c8501851c3ae4151b4e80b51aa1af15170c53451541fdc5149c4d650f19bae50ef708950d732fa50d0fdf250a658f4502fe96450282051501ff7e9501631724fc110ab4fb1818e4fa8ae874fa780704f9eaa684f5a5bb44f54ea984f4d4ca74f4337e44f2ad7144efc39e04ed554144e9640f84e93893b4e800dbd4e7817e84e51bb324e4a97d04e2f67324e11dfbb4e11a42f4dec8d244dddbd3a4dccafbf4d9404604d793c804d6d5f514d6a632d4d5425494d4ed8184d4e38404d093abf4d0522bd4ce105324ccff76b4c41a5474c314e34
  | 6, 11 => 0x592bda1e5918e547591381dd58e8558958df139658a77c295890fe33586ad387581edb6c58126138581235c857fecb5157f7062157e4acff57d2d91757c880cc5799dad3578abe42577fa7ce57701574572a9abb56b8adc256b2438e569dbf215694a49256934c7f5691abf85672e7af566162e956454b8156301aa3561c13c355f2451955eceb2955d024dc55cc539355b4877655b13bb655a79284557ba261556673e855664940550abdec54d6aa0e54d31b0054b5fefb54a15171549a0f155485cacc546fa0ed5451683c5448f61754454ddb54373690542fa9575415a57f540ce6b353da739953d9e84553d94a1b53c4437a53b65d9b5358e49b534f9b83
  | 6, 12 => 0x5f7c0a1b5f634dc05f5e014b5f48d9705f23304a5f056b5d5ee1a3815edb8c485ec9a9675e99ad0f5e4e28745e4a749e5e32b7215df0df425de64c605dd85a9b5dc350cd5dc0b3195d6cb4e05d6b6dd35d69a1635d19db805d0ada5e5d06d9565d017bdb5c827b615c8091a95c7e43435c76ef205c6c73625c619ea65c5e339a5c4da0e85c1ce2e75c1c8a2d5c1c1f025bdfd0575bbfac375b8cab0a5b6021595b419de15b0b15e75abdb0d15a9fccc95a73293c5a67f1405a57b7e95a5144175a3ab9d05a38db5f5a1edad05a0242a659d783b559d5a08d59bacd7c59ba51d15979cd845963140c5956c09e5948ee2a5948d5da59417320592ec8b7592e0344
  | 6, 13 => 0x6704624e67025b0466a03fbe669194e7662d86e865e6457265c3b99765acf12965a6801c6581a161657d22846564cbee6560cf94654c635d65489c2465382343652362f0652113216518378f65116b2264e4416864cf164964a54ffb649790ec648dba396489d37b647b292164678459644cb1436421cf336403955063cc1f8063b5384863a95cdc63a25544639bd41963767e4c6361f6766343286f62d7517862d04245627534ba626a2d94624719bb623b9085619b7ecf618573c2617e5c61615ffae861313ef861104d2d60e511ce60dfba3a60d6266a60008e555ff654bb5ff46bb55ff120485fe2bf8a5fce5da45fbd69ea5fba2c345fb4ab965f83559f
  | 6, 14 => 0x6d8ea1006d62cd1b6d4bb8f06d13f0646d07e3fc6d047c6a6ce044256cccf6586cbc1b146c9066906c73f9c46c6352d66c5f3b6c6c02236f6be2a0816bb0531f6b8e682c6b56f85e6b50fa1b6b3bd1b46b1e85c56aed17256ae811116ab9a2006a937e0a6a7be9356a60d4496a5b304c6a4084ac6a08248d69fd30a169eaaf3769e439ed69d97a09699eb8cf69877c046981d8ec695fe4d2692d3cc6692ce4c469121b33690ea34068fc125968f336c768e43f6068d9236068d60ea468d3848068b4214d6899b2cf68719e196864d2b36858d30f684f99756846f5ca68355d6a6814245667b3b3f067ade17b67ab0e37679aee0e677b167c675fa1d5671e27a7
  | 6, 15 => 0x75c9bd8f75becae675b70d847584e522758349f87561bf90755bad6475464425752c84ca7516f587750ac3d8750a9f4875033b5d74fb71a574f70e5074f16fde74cc0a5b74c1541f74b3d2c8748df5c5747af55b74650d0a741523d5738d3c09737be103736e90817362fa8572e4e7ad72a45890727e8ec57270a650722597be7213fbba7206a3bd7204a86971b691eb7186c0587178a3a4715b5fcd7157192271546271713604d370caec667094df4c707dbe0470778bd6705b80cb704b9525703a3aa46ffbabf06f8047b06f4f71596f0858da6f0136706e9c42ba6e67fb316e3f9ba66e3c20066e3bd3816e3690cf6e0726606dcccd2d6db828076db1567c
  | 6, 16 => 0x7ca64ce07c8c76107c83fa2e7c6b04577c696c817c6543ea7c5c07db7c0c76ca7c0231e97beb928d7bd557067bbf90d27bbcc2a87bb688c17ba28bc27b4643357b12a20e7ae098ff7ad66d417abafbee7ab508717a9cfeb77a74ad4e7a465dde7a33a75f7a2ddffc7a1b738279fd4a7279dcfad579cbbf4879baccb27981b3dc797e0d6a793c7825790614fe78ed8fab78eaae9c78a1f0a5788e6d497875334a7862979d7838b8887801950377f6526377d54c2a77c9e2ae77b77db7777e5ac07730f7cf7726053d771adf5076ed538b76e3448f76dffcb676cddde576bfe6e57692163976757d8d766b6d2c76603bd6760d33a87601fb9d75f1962675db4fb3
  | 6, 17 => 0x8521f79c85164c9d84e7240384d4a58184bd147584a4658f847c4d188427d92283eb238383da7b5d83d798bb83cd53da83cbef1f83c2ec51833ea17782e5648582b5cbb58256b78f825602948215202f81f8d22381e036f781cdeb3081ac586b81831c858115ff0681029ce380fb55b980fadcfb80d842bc809fa5f5808bda1d8082700e802683fb800365927ffd8edd7ff578267fe42b567fdda5807fdc51257fd69ac67fb6138e7f99808e7f8677f87f6ebf8b7f432cc57f3e8ec77eda3da57ec0d3d37eba6ccf7e808f307e7129a27e5c28fa7e43fb347e0973747dfe098b7df672ba7df2ebf87de4a6ad7d7440407d36d36a7d24f7ed7d2293997cff8184
  | 6, 18 => 0x8b2a03508b0dc3298b0d9f6e8b0005b88aff8d4d8af03ffe8a90f3578a579df08a480fa58a2c9e528a27aab289e2b31789b7e9ab89867d528983c80789430429891a839388d3531a88a54dd588a1ec3f88973082888d19cd88548aaf8847cad287fe473587ce878387cc16fc87ca609387bb583487b7621e87b2772887a82b5187a215718799548b87994c4687613c02875f9e6c875c9fc48759805b870e083b87085e3a86ee53f28661bed6863c4b938628e9d9861b183485f987dc85e4d3c685c92b7c85ac7c6885a6dfa285a630e385a0a7a9859c4fc9859ba3a585972e5d859703a0858d40ba8587a68e857430ff855bc94d854a522d853f845b85266f5f
  | 6, 19 => 0x91dcf4d591d02bb9919d30bc9193c3f3918b802a9183b672917a4d84916aa19a9156398191544f28913376dd9093fc129083317d9075958f90583bbe90539ba690486502901c981a9008da148fe71d538fb0175f8f7d75788f42f14c8f2c0d788f124cd18f0bfe4e8ee7445a8edb04f08ebfe1518e9c40878e907d5b8e750c088e74c8688e7421c78e57380e8e24b6c48e124cfe8e03bf888dd8219b8d9c7ce88d827fa68d7d9de38d5331338ce7b9ed8cce3aa18cc53a928cc4d0488cc170658ca266bc8c79b5268c3243cc8c22ca0a8c1f30358c02011e8bf8ad168bf354c18bdc89f78bcd82e58bcca44d8bbcd1228b7d14a98b7127fa8b70a3758b67f214
  | 6, 20 => 0x9bd032639b718e509b5d5b049b5960639afc5c499acf7e069aafbc649a91fdfd9a7eb7879a6137be9a11fa2699e249eb9970388c996f2f4d9941429c993e6740993d5a9199358bae990f3f66985470159845862b984507759838ecb29838bfd697eb23e5979dde0e9799a5ed97607c8e973574c89728d2d096a3b84f969ade58967d50c896402df9962ced2c95e1790395c4bcf295b72b5d958a96379569885d952d84f894ee960b94a0a44b949861fc945f04c8945ed8439426f9e093f6543493ebb1c393a3241d93923913938889679387f313935303b89306338592f8097f92e3794a92b0cdd992ada219929bee449294944c9263413e923b4d4391e3f231
  | 6, 21 => 0xa3fa20aba3e19919a34c049aa2f7c798a2de94f8a2d337a6a2a03069a2845312a26437d8a255ec0da252df2ba24a1842a23b4720a234c135a209da88a1f45cc2a1eb9c3fa1c8336ca19e916aa19657b4a1959c35a188d53da1520cffa116c3ada109bfc6a0fc95f1a0e6f21aa0ca0feca0c0e1c5a0674d8da062358da060c86ba05598a7a04e9b4ba04686a99fd456449fc0eaad9f90bdbe9f6083199f5d440c9f5933989f4c8d889eccec0a9eb9419e9e7e28689e7a808a9e687bc49e3889469d4a38e39d2edf449d204a039d098c519ce8810a9cbc28c69c88d9da9c6e8cca9c64f7779c5d05f59c58eaf39c4fe18a9c44899d9c3e1d799c162c729be5e681
  | 6, 22 => 0xab32ee62ab2ae6f9aaf3f215aae6c979aad06588aaca9169aabbbd70aab6fb82aab09c49aa9e0b5faa4d5ccaaa3f9f59aa1f4fbcaa0c4fd3aa037cc0a9f65c2ca9f38682a9f059eba9c5e82fa9a59142a9503cd9a93f0c6fa8677dbfa84515efa7f96cc7a7cb79e9a7af5e17a791a954a78ee3f4a78e1c2ca7876473a76714d6a76625afa7413c57a7402b2ea719dc19a710032aa7023bcca6f02346a6dedfa7a6d91a4fa6d4cbb2a6d411dda6cf7934a6c944c3a6ba2feda6821a40a6402e78a621fc88a5eb7ddea5e78c65a5c4e61ca5a41477a5894032a55a74b0a52dee66a52d92a2a500f4f5a4ec446aa4ba0a0da4329f1ea42185e1a4105ff6a406ac0f
  | 6, 23 => 0xb34f931db33b6ccfb32c20e1b2e55436b2d771ebb2c9f5a5b2ac420db24e74b2b2104017b1acf4cfb19618f2b19242abb18b9d34b16343eeb1576eb4b1503b6eb13bb3ffb111525ab1072594b0cefa4ab0c28d96b0be351ab0b208f8b082c79fb07b80feb079b9a3b04949e8b043c4f8b01037e0afde1ae6afbff875afbdf924afa13e39af639754af5121a9aef42069aecef14dae5f5ab6ae38c7a1ae1a9e91adfdd08badf0db2aadd15b64ada1eb12ad6f3668ad5e3b4dad41bf5ead3d4463ad0896e6acf202e9acdd9c1bacb904a5acb02ff8ac9ed1a0ac7be725ac3dd80eac385c2cabf3719aaba6a522aba085baaba04590ab96558dab88981cab6263ab
  | 6, 24 => 0xbb20fe0dbb1e73e5bb1d02e4baed8d9bbae1668cbacc23dbba731674ba61643aba5e10acba07fc03b9fa3e92b9e5d7d3b9c479cdb9afb235b9ae9075b995eac1b9586fefb93a79d0b91a9c7eb9111ea7b9059ab5b8e54ac2b8dffdc6b8d98466b8b723fbb8b1287ab8749894b8139d58b7f8aa33b7ed4b8fb7d870d8b7cc6bbeb78887c6b784a116b77ec32fb77da3bab74203acb72a9255b709cdf7b6b3ec66b6a49d94b678cda6b63efbf5b630cbeeb6043ba0b5a988f9b587f407b5532aa1b4ff49ecb4f3c0b6b4d3b8d7b4680342b4568036b44b9905b443d81ab4124c57b403759bb3ff2ee4b3f967a6b3f3eee5b3d2d00eb3cf9332b3cd69dab3b73b5c
  | 6, 25 => 0xc416bf1ec396df4cc396b020c3880913c386462ec34afc7cc300f68ac2f26ad5c2cf8e29c2bd3f7bc2ad6919c2a6c748c290f99bc2715381c26fd132c23c1fbfc22c862bc1f999d8c183ea12c1778f6fc155cd02c1212a29c10baab8c104a0b1c0f2d3edc0d262bac0ca83e9c0a29196c08895f2c07d2ccfc003e921bfb944e0bf854633bf818b26bf49e520bf2582a5bf1c5a73bf17dff2bf176b9dbf0a187fbef7e71bbeeb6019bee49a65bea01cbabe934fb4be70358cbe4b7f02be43ef97be16e170be0a1de6bdd53dcabd9f0e1dbd9f050dbd83b7bbbd336f56bd1b794ebcfc5e97bcbad3a3bca2df68bc651ef1bc0d4457bbdb6806bbbf6990bb9df1ff
  | 6, 26 => 0xcc5a1f5acc3a7a0ecc22c925cc026e61cbd0e412cb9bbbe0cb6d6a53cb521ba7cb269dc3cae3379ecac03323caadef0eca8ab1a8ca6a809aca3d6618c9dff3dfc9dda500c9d7e03fc9c73859c97f9950c91b2564c90bced1c8f46d55c8d6c0e0c8aaa2a0c8a4b566c87f43ddc874eb62c861adecc828ca87c7f2201ec7f0881dc7c0bca8c7b194f6c7af3e81c7aa896dc78f3582c78466d1c747e7f7c73f404fc733258cc71c2625c709aed7c6e1c14bc6e0ea3bc6b9f796c6b1f2e9c6a4e1adc6a3b830c692d8d1c65e3ff9c643f0dac63b577dc606effbc5cbebe2c5938cacc51487c6c4f8b4ddc4ce51a5c4573584c444b9b7c43a86e2c4300942c426d779
  | 6, 27 => 0xd2e4cd81d2db6c16d2bb95c3d295d5b1d28c6d29d28779c3d27ce222d27b0670d2594467d2534c70d24ecfdcd24421bfd21c960ad20e54bad2098f46d2086eb0d1f6bef8d1d895e8d19883dbd1926dd6d18fb7f8d18e0e53d189894dd17c0583d1729d00d15bca1bd1591894d1370472d1348cf6d1294701d123383dd104d8d8d0fec72ed0d5b293d087785ed069b8bfd046bf35cfd43243cf8f4eabcf8ee26fcf8df82ecf85801dcf468f73cf3c2a5fcf14380cceff9216ceace33ccea0ddaece9abd74ce5abbf3cdfd96b0cdbf8c0bcd5aaeb0cd5693e6cd4d26edcd4472fccd19dcd5cd14679ccd03c5cbccd6a789cc9b7c2ecc9b146acc679555cc5fb16f
  | 6, 28 => 0xda86b7b4da85435ada7cb18ada7b5f73da5e0d86da578f1ada45ffc3da3f8560da251fd3d99b76ead9984439d9392a2ed9167120d90d3b3ad8f6c28dd8af0c8ed8997d34d88dc970d86744bfd854fe22d84718c9d833f3e3d8323b7ed801cf71d7fd48fad7ecf578d7b1e63cd7a547b1d794942dd778a424d775e161d775d268d7663560d75d32d1d732f190d71acf6ad70c055fd6f7dcf9d6e942bbd6ae20bad63f1363d634439fd62dfe99d62a6ee8d60d5102d5ce376ed5c70b38d5becfc7d5620d4dd5218509d5044639d4e80776d46c1991d463dac8d459d9bfd3ca4879d3c3ff33d3b30d2cd3988779d351c58ed3218eabd3011eefd2f2ee2bd2ed4bbb
  | 6, 29 => 0xe1d217a2e1c42e7fe1933521e190c29ee16d968be16a19d6e148ad8ce12d3c39e126c867e1091038e0e19311e0c609b9e09051cce077b685e0746716e0580566e0506808e047c9dbe02ce590e0055f76e0015e6edfb2d70adf7db92fdf7d60e7df7d0079df580298df31e557df114634df0a453fdeba314fde852e0fde635768de4c9931de279771de1adeb5de13b04bddb835e9dda09034dd7c1569dd2e1100dd1acfd1dce83a72dce4c6cddcde9eaedcd025a5dc8c2deedc68c8a8dc509933dc404a56dc3bf838dc331ca6dc1add0fdc078996dc02d297dbfd7f9cdbd0fff0dbaefd73dba4b892db8b834bdb77ddafdb578244db1ce77fdb0cbae0db0ba4e8
  | 6, 30 => 0xe8f85e2ae8ee5800e8d1228fe8a1a56fe832a85be82fa076e7879311e754bd06e7535509e731a210e6def4f1e6dc491ce6c6a498e6b34bcce6ae5d5de6a3e1f4e68f825fe689cb6ce6742d63e66b32cee65b3ebbe656946ae643407be63e6c14e632b7aee5e696c4e5d8ff68e5ca48eee5c9c5e3e5c42ea4e59f2db7e598f35be597b23ee546899ce5208276e50bb6ebe5004e88e4c5bc9de4b4ac56e4aa6efee498d51de447bd72e3e5771fe3d471ebe3cd2715e3bb6a59e37a2083e36e75c8e3433d8ae33301d0e3120e08e303f5b9e2ddd790e26c401ce25fbd7fe24f79efe235a5a9e21c3aa4e21470d9e2044deee1fe0030e1f53bece1e09a37e1dd8b03
  | 6, 31 => 0xefd8b582efd04255efc78b5fefbc91e9ef924ed6ef52b502ef493bb6ef43da90ef1976a2ef102f1cef102adceee49c29eeddce05eec703b6eec1b166ee862914ee7f03c5ee70bfd5ee6f5912ee65d977ee2db70dee1892baee086729edfae1cdedf6860bedf3e471edd55083edd0674eed1ce0b4ed133a0aec993de7ec501a6bec1fc9b0ebf69771ebedbbdfebc46f2ceb7f10a0eb6d7619eb698929eb60b92eeb5f57cbeb3e776aeb3e268deb2249b4eaf670b1eaead4afeae300c0ea8e0162ea87845bea812dcdea2e2300ea18acbfea0a409dea0862eeea04092dea024f1be9ffccc4e9fbbe01e9fa2499e9f56816e9dc8f09e9cf24fbe9c195fce91f8d80
  | 6, 32 => 0xf69be126f6561caff641f30df63fdbb0f633852ff629cceaf61a6ac5f60e5294f5bf0662f59df86ff578094ff5679c8ff55a79e4f5170febf50dd10ff50128d5f4e73e58f4e22f4df496cb4af48d1ed8f486daccf4289207f428106bf4210e79f4170662f3d68d79f3b8beaef39aeafff38dfe05f38cd58bf334bfbcf32330cff3003d3bf2ef1263f2d60a2cf2ba8bbaf2a8891af28f741ef2843c28f266f3d5f261284cf25028c2f23bc34ff22bff2af2138996f2128b75f208b645f1f944f1f1ef3ec7f1d18543f1cd710cf19d343af16f0b5cf1365899f118a607f0fdf4d9f0f24b23f0c74ca8f0878f2af037184ef0026914efeea7d8efeca372efde14fd
  | 6, 33 => 0xfdd0f259fdb58106fda36235fd8ed468fd4c2470fd189699fcf7cf8afcd77fedfccb5bb4fcb1a52ffc9d3e49fc606629fc5a6972fc2a9b04fc194883fc054546fbde10c7fb872f22fb7b3aa1fb6b10b0fb57f77cfb42761cfb242862fb0411dcfadbde29fad88e56fac74616fac1ce00fab7042cfab00132fa4e3850fa407ab6f9ba6bfdf964ae18f961b1d5f945cee0f8f42195f8e35ce1f8da2cb9f8ce71c0f8c43d05f8c23d90f8b7fbc7f8aaeed9f88a61d5f8777387f86fda8ff85c44a8f8490f30f83a78a0f821d21ff813c818f7e8f787f7c083a8f794ffadf786a4aaf7759eb3f73066ddf720ee6af719df12f7122462f70d7b72f6f17fddf6b8ca74
  | 6, 34 => 0xffc6a3c0ffbed04cff995fd2ff982a3aff6cf4caff63f199ff62afe9fef58494fed6f818febdea76febcfa88fe7c009ffe4c734cfe40c84dfe1b79eefe08e54afdff2131fdf889b6fdf5ad07fdd331f3fdd2ea63
  | 7, 0 => 0xec8db060eaedc2b0e7799c10e6bec110e3d41a10e239eb20df434990cfc97570cefa10e0cb26ec30cb0c0710c6db15d0c5108db0c1f0e000c1508ab0bbdcae60b8506bb0b657f9e0ad3837a0ac395b80ab417a50a4423ee0a37662809e5025809559fcd092efea2090f95ba089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904c8704804b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f527402dfa17f027df79d024753ff0233cdd80232bda8021bc78501f2afb10143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1face0891e268b4a1dfb4ab11dc4750a1d96888e1d793c9f1cbeb3591ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a44c5b71a3cac2518fbccf418723762182129ae16beacff16be2ba416a993be16a299131660a9ab15ecfb5014d5f4d614ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11d58a0811cf33d111ce637311bc967a1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e
  | 7, 2 => 0x2c7a8afd2be958a62b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734299687c8293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a867271c0af926e9630d269d98d625f1c52f255e3d8d25449d5a2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca241148c523e1773223453a87233e2fb223068a0122ecda2f22e70b582284770822641004224712a021bdd8fa21bd913e216e0155216351582151742e20c46e7420bdcc172061d50f
  | 7, 3 => 0x3b2b78583ae7d0a73aca590b3ab4eac63a90ed8d3a8189a33a2c9a133a25176d38f8099238ed936338a530ae3882791f383cba103800e7bd37f376e33751054e3728610b3726a6e33702131136e93c0f369da7503626a5f935ee7aef35a0434c35847f2a3542839335092c4e3499b06f33cfe40333c0338b33ab47e9337bd49d33645858332af0ac32fa1c9832dbd398328c7aad327b491d325e1c6c3237c454323545cd31fb38f831d4a15631c9766531b123d5317830773155c7bc311523a930f9371a30da0ebd30cbe07c30ad9865308d52963058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d9604fc2d6758192d15b2c82cec9af4
  | 7, 4 => 0x4a11bb6049f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e648509f2348476cbe4844a42a47cd49bb47b89e9c479702754769b008473ddc2347262b3a470a126f46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed0453133a9443626984421c37643839dd5437ad2c44318d0d442d74538425f623e421188b841f7bc0441d1bbf6416bc30e4131bcee40cfc2e240cf7f42405b27603fe5749c3fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a49
  | 7, 5 => 0x5a57b7e95a2630c359f055ac598009fc592ec8b759199dcf58f343c758c48c98589acb7d584e7c4657fff4be57fecb515795b1c456e5014556d2657456b6aa0b56a42bcf56816423566162e956447cf1561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f15283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e509dca56507949fc505828d05040efe9500fc61b5004196a4fed32064f89ea6c4f161cee4eaf84f14e9640f84e81372a4e2b8c134e0075444cf333df4ce293504c8f8b814c7f67984c2c42b44c06b8254baae61a4b238a544afeec724a3abaf44a135152
  | 7, 6 => 0x698ccbd569312ed568d384806899b2cf68085fc3673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626b4c7a6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fe2bf8a5fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e4e28745e32b7215e23e5ff5e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15b06b72c5acdc93c5ac0007d5aa9db335aa1e07d5a9fccc9
  | 7, 7 => 0x7a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b92217925775678ed8fab78e5caf778d5a2f57838102878247a4177c869c377a4d5ec7733446677161f9976e6d03676d6d9ae765bb5537634d98b7608388a75a50a60758f9198755bad64753e177d751d4ba075033b5d74cc0a5b74787b7f73cc3af873c9d6b47333f1ae7306f3a57220167d721410dd7213fbba720dae277202970771dc8eb771c04099717442d67147ddb070caec66709395f4704d82d870300dc96fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e69b79a6e67fb316d2c97716cbc1b146c1b06786bd916aa6b528ff76b51130e6b50e7f46a7a24be6a154a566a10869769d97a09
  | 7, 8 => 0x879233e5871cce6686e89b8e868fea9e865812738654e00085ac7c6885a4aeb38583242f856bdd2585678de2853f845b8533794e851cbea085164c9d850f19b08505f60184e7240384b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b7982c568298285997581e036f781c9af7b81752d298115ff06811087fe80a0c4e6804e352d800c08e37fc9e4ab7f1d799d7ed86a567ec4ae837e6f39f97e584d187e26d7447e0276857df672ba7df19bd27dcd5ae67d9c6bf17d7db69f7d76abdf7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977ae1cc02
  | 7, 9 => 0x98eb3ddb98c33da398c0fff498995e8e9847b04f983672d6978f8c23977d3d9c9716e5d696dc2e2596d76d9f96a2744c96402df9961f70ec95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139327a5489306df0193002bab922d4f2d9224dfdb9186531291201bea90d6153c907c9566904ea41b9014d366900c538b8fb0175f8f8d75078f8d1c798f2ae6e28ee8e5178e750c088e2d73338dc45a808d69d10f8d5e72bd8cd412cf8ca504ad8c2ce74c8c2983ba8bbcd1228b7127fa8b5ee6068b5e8acf8b0255648af4ea418a5dd6a789b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b
  | 7, 10 => 0xa5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3bb02e7a33d1ad6a33b3f73a2c412e4a291472fa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda19e916aa1537116a13c7f5ea138e8c2a137a000a0ca0feca05598a7a04e9b4b9fa82ea49f6e672d9f58456f9f4d40e79f47bbb29ee135369e7a808a9e1595ea9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9cd679fa9ccdd7609cc9eb919cb62c479c88d9da9c5d05f59c467e799c172ec79b13b0519afd85b69afc5c499acb4d9c9ac7edde9ab8b7ce9a6b20e899eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b
  | 7, 11 => 0xb9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7760c77b7604e59b74b3e38b74203acb6d677fbb6c4d658b676c421b665dce9b65a9a98b5e7039ab5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b32ec8b4b2c3e744b20d9da0b1ce9eb1b151fdb6b1503b6eb0e3d783b0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaed4c7cdaec04cbbae9f33ceae9abaf8ae7dab5fae38c7a1adbee75dad78ba00ad4d1a65acfc9db3acfa5fb3abf8c158abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaab6fb82aaa2ac27aa5c6920aa427bafa9578f43a9399454a9272e61a9219e7ba835d4b7a7e72ad3a77d2f0e
  | 7, 12 => 0xca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc733258cc730abb0c71353fdc5dfd410c5c1d921c55711b9c551dce4c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec34a5386c32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c021465fc003e921be855e35be713df6bdd53dcabdc03678bdb3e450bdac25f6bd8d1813bd27e8bbbd1e4c92bca54e74bc770586bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba26f742ba07fc03b9fe2550b9fa3e92
  | 7, 13 => 0xd9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d878299ed74d68bcd70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4cb7836d4c31f21d4a036c4d3c8b82fd37a265ed3460116d2d8c274d2cbfd42d2bb95c3d29d4c98d295d5b1d1fce127d1f6bef8d1f178f1d1729d00d14559c6cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccec24d60cea4683ace5e7691ce5abbf3ce1679b9ce0c3e43cdffe65ccdf37e53cd974070cd10d5fecc576b08cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572
  | 7, 14 => 0xe5bf0f32e4bbaa12e4716d0fe3c2c3b4e3b8f07de3b4f0e8e3638e9fe334c597e30e0f1fe27d7739e26f020fe26bf825e235a5a9e1c42e7fe1933521e16a1d4de15485dbe148ad8ce1470e65e12d3c39e117b3d2e1077c27e0cf511de09051cce08f6067e0655558e04f2be7e0015e6edf7d0079deee27ecdec00046deba314fde5fb41fde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dd3ef29adcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb8b834bdb44c7a0db399693db0cbae0dafbf2fedab80af6da86b7b4da251fd3da1fed82d9a4faf1d9a2ad71
  | 7, 15 => 0xf334bfbcf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f24db3b8f226975ef2184e9af1ca359af1a5004df1699345f1365899f101ad9ef0e60ae7f0cdc61bf0c2a293f050fcfcf03126f1f002dfd9f0026914efee9e34efea776eef860791ef0811efeecf8610eeb392ddee4d150fee2bd2d8ee0a67adedf56e48edb739eced80b709ed750da2ed66da21eced04d8ec993de7ec8750edec2db48eebfb57f7ebf69771ebedbbdfebcf3f33eb734685eb5f57cbeaf7c09eeae4bbcbeaddbe6fea3a2400ea18acbfe9e711a8e97bcb6ae909a3aee8fc5d97e8f85e2ae8e3d4aae8937318e6c6a498e6bb6c5ce6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5
  | 7, 16 => 0xffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfdb58106fd53b015fcf7cf8afcee17a1fcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa63ce06fa42ca62fa2d8d55fa0265aef9bc3353f9ba6bfdf978b0ddf9771726f91bc0fbf8e49492f8da2cb9f8d00aecf8c7eac5f85def00f85d6e15f85c44a8f7d55f41f78bea83f76d0a1af6fa4ecdf6dedd7af6a2d07af672b767f62e76c6f5013eedf50128d5f4e98e04f4b826c9f48b452b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e40cfc2e23e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000f0f0f0f0000000000ffffff0000000000ff00ff0000000000aa00aa000000000055ffff0000000000550055000000000000ffff
  | 0, 1 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000aaaa0000000000005555ffff000000005555555500000000555500000000000055005500
  | 0, 2 => 0xff00ff00ff000000ff005500ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ffaaffaa00000000ff00ff00
  | 0, 3 => 0x5555000055550000333333333333000033330000ffff0000333300003333000011110000111100000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f
  | 0, 4 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 5 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff0055ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 6 => 0x55000000550000003333330033333300330033333333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff
  | 0, 7 => 0xaa00aa00aa00aa00aa000000aa00000055ffff0055ffff0055555500555555005500ff005500ff005500555555555500550055005500550055005500000000
  | 0, 8 => 0xf0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 9 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00ff00ff0000000000ff0000ffff000000ff000000ff0000
  | 0, 10 => 0x505050505050505030333330303333303030f0f03030f0f0303030333333333030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff00000000
  | 0, 11 => 0xc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555050555550505555505050f0f05050f0f0505050555555555
  | 0, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0ccccccccc
  | 0, 13 => 0xf0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f00
  | 0, 14 => 0x115511551155115511115555111155551111333311113333111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 15 => 0x33003300330033003030f0f03030f0f030303030f0f0f0f0303030303030303022aa22aa22aa22aa22222222aaaaaaaa22222222222222221515151515151515
  | 1, 0 => 0x3333333333ff33ff333333333333333333333333330033003333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff00
  | 1, 1 => 0x33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc333333333f3f3f3f
  | 1, 2 => 0x5500ff005500ff0055005500550055005050f0f05050f0f050505050505050504444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 3 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 4 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 5 => 0x5555ffff5555ffff5555ffff000000005555f0f05555f0f05555cccc5555cccc5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 6 => 0x66666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f
  | 1, 7 => 0x8888cccc8888cccc88888888aaaaaaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 8 => 0xa0a0f0f0a0a0f0f0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa
  | 1, 9 => 0xaa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aa
  | 1, 10 => 0xaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 1, 11 => 0xaaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa3333aaaa3333aaaa2222aaaa2222aaaa0f0faaaa0f0f
  | 1, 12 => 0xaaaaaaa0aaaa0000aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000
  | 1, 13 => 0xaaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0
  | 1, 14 => 0xaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 15 => 0xaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaf0f0aaaaf0f0aaaaeeeeaaaaeeeeaaaaccccaaaaccccaaaabbbbaaaabbbbaaaaafafaaaaafaf
  | 2, 0 => 0xafafafafafafafafafafafafaaaaaaaaafaf0f0fafaf0f0fafaaafaaafaaafaaaaffaaffaaffaaffaaffaaffaaaaaaaaaaff00ffaaff00ffaaaaffffaaaaffff
  | 2, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbb3333bbbb3333bbaabbaabbaabbaa
  | 2, 2 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0ccccc0c0cccc
  | 2, 3 => 0xcccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc00cc88cc00cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc00cc00cc00
  | 2, 4 => 0xcccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000
  | 2, 5 => 0xcccccccccc88cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c8c0c0ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888cccccccc88880000
  | 2, 6 => 0xcccccccccfcfcfcfccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88
  | 2, 7 => 0xccffccffccffccffccffccff00ff00ffccffccccccffccccccfcccfcccfcccfcccccffffccccffffccccffff0000ffffccccccccffffffffccccccccffffcccc
  | 2, 8 => 0xdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcf0f0fcfcf0f0fcfcccfcccfcccfcc
  | 2, 9 => 0xececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555ddddccccddddcccc
  | 2, 10 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececcccccccc
  | 2, 11 => 0xeeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceecccccceecccccc
  | 2, 12 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccceeaacc00eeeecccccccccccc
  | 2, 13 => 0xf0a0f0a0f0a0f0a0f0a0f000f0a0f000f030f030f030f030f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000f000f00000000000f0000000f0000000
  | 2, 14 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 2, 15 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f00f0f0f0ff0f0f0f00000f0f0
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f000f0f0f0f0f000f000
  | 3, 1 => 0xf0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0fffff0f0f0f0f0f0f3f3f3f3f0f0f0f0f0fff0ff
  | 3, 2 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f0f0f3f3f0f0f3f33333f3f33333f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0ff00ff00ff
  | 3, 3 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0f5f55555f5f55555
  | 3, 4 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000
  | 3, 5 => 0xfafaf0f0fafaf0f0fafaf0f0faaaf000fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000
  | 3, 6 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 7 => 0xfcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfccc
  | 3, 8 => 0xfcfcfcfcfcfcccccfcfcfcfcf8f8f0f0fcfcfcfcf0f0f0f0fcfcfcfcececccccfcfcfcfcccccccccfcfcfcfcc0c0c0c0fcfcfcfc00000000fcfcf0f0fcfcf0f0
  | 3, 9 => 0xff00000000000000fefefefefefefefefefefefeaaaaaaaafefef0f0fefef0f0fefeccccfefeccccfeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0
  | 3, 10 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 3, 11 => 0xff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa000000
  | 3, 12 => 0xff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffaaffaaff00ff00ffaaff00ff00ff00ff55ff55
  | 3, 13 => 0xff55ff5555555555ff55ff00ff55ff00ff555555ff555555ff550000ff550000ff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0f
  | 3, 14 => 0xffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ffffff55ffffff55ff55ff55ff55ff55ff55ff00ff00
  | 3, 15 => 0xffaaeeaaffaaeeaaffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa5500ffaa5500ffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0
  | 4, 0 => 0xffaaff88ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaaff0000000000ffaafaaaffaafaaaffaaf0a0ffaaf0a0
  | 4, 1 => 0xffaaffaaffaa0000ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaffa0ffaaff00
  | 4, 2 => 0xffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffffffaaffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaa
  | 4, 3 => 0xffccffccff88ff00ffccffccff00ff00ffccffcceeccccccffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffcccccc
  | 4, 4 => 0xffeeffeeaaaaaaaaffeeffccffeeffccffeeffccffaaff00ffeeffccccccccccffeeff00ffaaff00ffeeccccffeeccccffccffccffccffccffccffccffcccccc
  | 4, 5 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffaaffaa
  | 4, 6 => 0xfffaff00ffaaff00fffaf0f0fffaf0f0fff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0ffa0ff00fff0fff0ff00ff00fff0fff0faf0f0f0fff0fff0f0f0f0f0
  | 4, 7 => 0xfffcccccfffcccccfffafffafffafffafffafffaffaaffaafffafffaaaaaaaaafffafff0fffafff0fffafff0ffaaff00fffafff0f0f0f0f0fffafff0aaaa0000
  | 4, 8 => 0xffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffcf0f0fffcf0f0
  | 4, 9 => 0xffff0000ffffffffffff0000ffff5555ffff0000ffff0000ffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 4, 10 => 0xffff333333333333ffff1111ffff1111ffff0f0fffff0f0fffff0f0f0f0f0f0fffff0505ffff0505ffff00ffffff00ffffff00ff00ff00ffffff0055ffff0055
  | 4, 11 => 0xffff8888ffff0000ffff55ffffff55ffffff5555ffff5555ffff5555ffff0000ffff5555aaaa0000ffff555555555555ffff5500ffff5500ffff3333ffff3333
  | 4, 12 => 0xffffaaaaffaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888
  | 4, 13 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000
  | 4, 14 => 0xffffccccffccccccffffccccffaacc88ffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888
  | 4, 15 => 0xffffeeeeaaaaaaaaffffddddffffddddffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffffc000ffffccccffff0000ffffccccffeecccc
  | 5, 0 => 0xfffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 1 => 0xfffff0f0ffffc0c0fffff0f0ffffc000fffff0f0ffff0000fffff0f0fffaf0f0fffff0f0fff0f0f0fffff0f0ffaaf0a0fffff0f0ff00f000fffff0f0fcfcf0f0
  | 5, 2 => 0xfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffcfc00000000fffffafafffffafafffffafaaaaaaaaafffff0f0fffff0f0fffff0f0fffff000
  | 5, 3 => 0xffffff00ffaaff00ffffff00ffaa0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfcfffff0f0fffffcfcffffcccc
  | 5, 4 => 0xffffffccccccccccffffffcc00000000ffffffaaffffffaaffffffaaffaaffaaffffffaaaaaaaaaaffffff55ffffff55ffffff00ffffff00ffffff00ffff0000
  | 5, 5 => 0xfffffff0fffff0f0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccffffccccffffffccffff0000ffffffccff00ff00
  | 5, 6 => 0xffffffff0000ffffffffffff00000000fffffffcfffffffcfffffffcffffccccfffffffcff00ff00fffffffcf0f0f0f0fffffffc00000000fffffff0fffffff0
  | 5, 7 => 0xffffffff55550000ffffffff55005500ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff00aa00aaffffffff00aa0000ffffffff00550055
  | 5, 8 => 0xffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88880000ffffffff55ff55ffffffffff5555ffffffffffff55555555
  | 5, 9 => 0xffffffffc000c000ffffffffaaaaffffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaa00aa00
  | 5, 10 => 0xffffffffeeeeccccffffffffeeaaeeaaffffffffeeaa0000ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0
  | 5, 11 => 0xfffffffffaaafaaafffffffffaaa0000fffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeee
  | 5, 12 => 0xffffffffff55ff55ffffffffff00ff00ffffffffff00f000ffffffffff00cc00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafaf0f0
  | 5, 13 => 0xffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffffaaff00ffffffffffaaaaaaffffffffffaa0000
  | 5, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffc0c0ffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2e3a7d874d5000a467d814134002e8a45df4d5000b26919f5df4002eea7e7261d000ba291815354ba27d77d87285400bba8a77d354002c9a467d815000ba29d61d3540027d77d87009000b8e91815354002e861d35051000ada9fa467d4002eea7d351a5000ada6c815c94
  | 4, 0, 1 => 0x2e8a8587219000ba1df61c1c4002ee61d35059000ada91862054002e89f587131000b7a9177d354002eea7e874d5000b9a9e61d354002e8a86914d5000ba2a18d9354002b6a467d815000ada7d8da054002e8a7d874d5000bba9f9f5874002e8a462277d000b2691861df4
  | 4, 0, 2 => 0x2c9a45df6f9000ba2a1889874002e877d35061000ada7d815c04002eea7e914d5000b267d77c184ada919f605285400ba2a161d354002c99eddf61d000baaa061d354002c99f5df7012e8a45df4d4a15b26919f5df285400ba2919f5df4002e89f63677d000a45df4d4024
  | 4, 0, 3 => 0x2e89f60561d000b267d8b1df4002ee9d9df61d000bba9f61c8640029f61d35001000b269177c1c4002b6a46056f9000b268f77d354002e39f60561d000b567d77d874002b69f605061000ba2a14d4694002919f5df02d000ba2914d44c4002c9a467d131000ada7b815874
  | 4, 0, 4 => 0x2eea7d874d5000b266c77dc94adab2935d43cd400ba27d77c694002e8a31df4d5000ba27877d874002e8a867d61d000a85874d4024ac64d751873cd400ada7d8b2054002b6a4605071000ada8f815354002e89c5df61d000ba27d77d874002e8a19df4d5000ada919f43b4
  | 4, 0, 5 => 0xba29177c864002b6a4622815000b424d90cf34
  | 5, 0, 0 => 0x2917e9df4d4135002b6a5ddf43cf35002c9a464d77d625002b6935df4d4b55002c9935df70d875002b69362361d355b265d935df61d356002c99ca4d77d875002b6935f361d6250024d75d874d4f35002e39360561d355002b6a75fa61d355002eea1e4877d355002e3a85fd61d355002b69a20561d355ada9f935874d4a16
  | 5, 0, 1 => 0x2e3a85874d4e55bbab6a460077d356002b69b20561d355ada7d7e9df61ca16002c9935df6b5355002b6a820561d355002b69f64d815af5002b693630815355002b6a46054d42a5002eeab6914d4f35ada4d815f161d356002cd9f5df61c005002eeb35df4d4185002b69f605741875002b6935df4d4c95002b6a7e87935355
  | 5, 0, 2 => 0xb264d77d874d4a76002c977d872182a5002cd9f66877d875002b6935874d4165002c99363177d355002e6a81874d4a15002e89360561d355002c9935df61d2b5ada4d815af4d4a16002c99624d77d875002b6a39df4d4f35002c99362c77d355002b69f60561d205002c99f64d815875002c9935df7250f5002b6a46057e9355
  | 5, 0, 3 => 0x2eea75874d4a15002c99363261d355002c9935872184c5002b6935f66bd355002b6a464d4d43b5002c99f64d77d875b264d815874d4a16002d4b367977d875b36c0935df61d356bbacd939df61d356002b6a45fa77d355002c9a1a4d77d355002eea766661d355002e6a82914d4f35ada4d849f161d356002eeb36914d44c5
  | 5, 0, 4 => 0xb264d77d874d4a16002b6a464d815625002b69360570d875ada5d9360561d356002b6a46227e9df5b6ab693635849356002c9935f661d355002c9935df601355002c99c64d77d875002c9935df61d095002b69f64c77d875002c977daf4d42a5002eea76914d4f35bbec9935df61d356002e8935df61d355002e8915df61d355
  | 5, 0, 5 => 0x2b677d874d4db5002c9935df715355002b6935df61cb75002e3a861261d355002e89362277d875002c99361877d875002c9935df61d2c5002b69356c4d4f35002b6931df601355002b6935df61cc15002e6a81874d4e450027d9360561c135002c9935874d5015002c9935af4d44c50024d77d872180b5002b69f5df61c3d5
  | 5, 0, 6 => 0x2b6936057250f50024d77daf4d40b5002eea466677d35500000b26919f5df4002b6a7d874d42a5002ee921874d44c5002c99361c77d875002b6935df6b9355002ddb368d77d355002eeb367277d875002c9935df4d4595002b6936056b5355002c9a1e4d77d355ada4c77d874d4a16002b6931df61d305002b69b1df724d35
  | 5, 0, 7 => 0x2c9ada919f5df5ada4d815874d4a76002b6815872182a5002b6a86367e9355002c9935df4d5055002e8a85df61d355002c9a45df5c9355002b69360561d2b5002b69624d815875b42b69361277dc96002b6935873cc8e5002e89f5df61d35500000ba29177d354002eebae7d77d875002ea935d661d355002b69362c815355
  | 5, 0, 8 => 0x2d7935df61d285002eea929d61d355002c9935df61d2e5adab4ab9df61cf36002c9935df6bd625002e8a864d61d355002e8ada9177d355002b69f64d815875002e3a85874d4f35ada7d9364277cf36002e8a861261d355002b6a1a4d815355ada919f65d77cf36002c992ddf61d355bbacd9f5df61c0a6002b6a86917e9355
  | 5, 0, 9 => 0x2eeb367d77d875002d29e5df61cf35002e8935df4d4695002b6a324c77d355002eeb368677d355002de935df61d355002b693605601355002b69c64d815875002b69e24c77d875002b69360561d095002ee9d5df61cf35002b6815af4d42a5002d3b367d77d875002e3a45df4d4d35002b69f5fa61c4c5002c99f64d77c695
  | 5, 0, 10 => 0x2b6936054d4595002eeb367177d875002c99361e61d355002b693605715355002b693618815875002b6935872183b5002d49361e714f35002c9815874d42a5002b6935df61d615b26c0935df61d356002b9935df61d355002e6a81873cc865002d4935df61d5f5ada4d815874d4a16002c9935df61d2f5002b6931df61d2e5
  | 5, 0, 11 => 0x2dbb369177d355002c977d874d42a5002ee9c1df61d355002c9935df4d4255002e6931d661d355002c9935df671355002eea25df4d4f35002b677d874d4ab5002d0936324d4f3500000ada919f6054002b69361c815875002ee61d353cc175002c9a467d77cd35002eea75873cc8650029d61d353cc005002e8a85874d4f35
  | 5, 0, 12 => 0x2eeb2a7d77d875002c9935874d43b5002c9a464d77c865002e3b36a161d355002b692e0561d355002b69360661d355002c99f66977d875002c9935874d44c50024d815874d40b5002b6936054d5055002e8a45fa77d355002c5935df6bd355002b6935df708f35002b6a46055c9355002eeb368777d355002b6935af4d43b5
  | 5, 0, 13 => 0x2dd936055dd3550024d77d874d40b5002c9a45df741355002b69f64d814695002e3a85353cc695002b6935df4d4fc50020561d350a8135002b69360561d2e5002b6931874d44c5002b6935353cc715ada4d77dc9450f36002b6936056bd625002b67e9df61c1c5ada7d971df61cf36002b6935df61cda5002b6a467d77cef5
  | 5, 0, 14 => 0x2eea464877d355002c9935f361d355002b6a427d77cf35002eeb367d77c695002b6749874d4f35b02b69360561d356adaae9f5df61cf36002b69360561d2f5002b677d873cc8c5002b6a85fa61c865002c9935df719355adaa19421261d356002919f5df34c135002c99360561d625002eeaa27d61cf35002d09361e61cf35
  | 5, 0, 15 => 0x2b6815874d42a5002e9b8ea161d355002b693635689355002eeab5874d4f35002b6936054d4255002eeb267d77d875002b693605671355002b6a7e919353550024d61d350ec135002b661d353cc4f5002c99e5df61d355002e6a821261d355002c9935df61d625002b6a467d814d35ada5b935df61d356002c9935df61d585
  | 5, 1, 0 => 0x2c9935351a44c5ada7d936127c58760024d77d873cc8950024d81587588135002b693639815355002b6a860f61d355002b6a464d814865adaaaaa5df61cf36001df61d353cc2d5002b6a467d77cd35002c977d351a42a5002eea761261d355002c9935df4d4955002cf935df724f35002dda36324d4f35002c3935df61d625
  | 5, 1, 1 => 0x2b677d873e82a5002c9935df695355002b6931df609355002e89f61277d875002b69360861d355adaa19b1df724f36002b69363a61d355adaa99f5df61cf36ada4d8e1df61d3560024d77d874d4025002b677d734d4f35002c9a764d61d355b36c09f64d77d876002b6a467d7e9df5002c59360561d355002b69f6367e9df5
  | 5, 1, 2 => 0x2c9935df61d605b267d935df61ca16ada917e9df4d4a16002ee9f5df61c0a5002eea7e4861d3550024d77d351a40b5002b6a461877cd35002b6935874d43b5002b6a764c61d355002b69363b5b9355002eeb369177c865bbab6aadd461cf36002cda45df4d4005002e89f64d77d875002e6a81874d4f35002b6a4605741355
  | 5, 1, 3 => 0xb36be935df61d356002cda466877d355b264d77d874d4b36002d49e61e61cf35002b69360561d625adaae77d874d4d36002c9a467d77d875002a17e9874d4135002ebb9aa061d355002b69360561d585002c99564d77d355ba24d77d874d4a16002c9a464d815355002eea75874d4f35002c9935df61c235ada4d8159b61d356
  | 5, 1, 4 => 0x2e6a820b61d355002e0935df5e93550024d77d874d4a65002b6815351a42a5bbae49f5df61cf36002b6936054d4955002c9a464d77d355002e3a862c4d4f35002c9935df588695002e89f5df61cf35002eeada7d815875b264d77d874d4736002e8a45df61d355002c9935df6bc865002b69e60561d355ada7d959df61cf36
  | 5, 1, 5 => 0x24d785874d413500291936054d4135002b6a85fa61d355002dd9363270cf35002b693605695355002e6b36a061d355002b6a45df4d43d5002b6a360861d355002e3a867d61cf35002b6a7e4d61c865002b69362161d555002daa35df4d4f35b9ad0935df724f36002b6a464c77d355002ee921df61c8650024877d874d4005
  | 5, 1, 6 => 0x2d49360561d255002c99a5df61d625002b67e9df4d4185ada7d9421277d876002b69360561c235002c9a467d77d355002b6935351a43b5002b69360561d605ada7d9360561ca16002eeb369d61d355002b6a7dd061d355002e6a81353cc695002c99361d77d875002eea7ddf61d355002b69363761d355002b69da4d77d875
  | 5, 1, 7 => 0xada4d815874d4736bbacda45df4d40a6002b6936056bc865bbacd9f5df61ca16ada4d815874d4b36002c9a7e4d61d355adab39f64d61cf36002b6a467d815875002eea75353cc695002b69564d815355002eebae9177d355002e3a861861cf35002c9935df605355002b6a86227e9875002dd935df6b1355002eea7e4d61d355
  | 5, 1, 8 => 0x2b6a45fa4d44c5002e877d874d42a5002c99360561c865002b6935e161d355002c9935df6f9875002b6a467d77caf5002b6a7e4c61d355002c99f5df61c2a5002b6a464d815355b264d77d874d49c6002ee9f67077d875002b693636815355ada4d7eddf61d356002b693605588695002e6a82304d4f35ada4d77d874d4b26
  | 5, 1, 9 => 0x2e6abea04d4f35002e3a85874d4d350029f935874d4135002b6a85fa4d46950027d935df61c0b5002c9936056bd355002e8adaa161d355002c9935df61c865bbad29f5df61cf36002b69f60f77d875002b69364343cf35002eeb369177d355002e8935874d44c5002eea7d874d4f35002c99f64d61c4c500000ba2a161d354
  | 5, 1, 10 => 0x2ee921df61d355002c79360561d3550027d7e9df61c135ac67d935df61cf36002c9a466977d3550024d81587218135002b69362661d1c5002c9935df6bd355002b693605605355002dda35df6c5355002eea468477d355bbadaa45df4d4f36002da935df70cf35002b6a467d815355002b6931df61c865002c99360461d355
  | 5, 1, 11 => 0x24d815af4d4135002eeb369f61d355935df61d353bc9c6002ea9360261d355ada4d81587529356002b6a35df4acf35002b69358746cf35002c9935df61c1c5002e361d353cc145adaae77d874d4e76002b6935df450f35002b6936056f9875002b69f60561c2a5ada4d815874d49c6002c9981df61d355002ee931df61d355
  | 5, 1, 12 => 0x2b69360561c865002c99363361d3550024d61d353cc4d50024d815874d4ae50024d77d8749cf35adab29f64d77cf36002e6aaaa061cf35002e8a85fa61d355b264d77d874d4576002b69f6057e9875002b6a45df681355002e6ab9874d4f350024677d874d4f35b264d77d87588a16002b6a7e4d61d355002c9931df61d355
  | 5, 1, 13 => 0x2c99361f61d355002b69f5df700d35ada4d849f061d356bc6b6935df724f36002b677d874d42b5002c9a85d061d355002b69f64d61c3b5002c9935df218695ada6c9364477cf36002b9935874d44c5002b69f5fa77d875ada919f5df34ca16002b6a19fa77d355002b69361e5f4f35002e6a827d61cf35002eeb367d61c4c5
  | 5, 1, 14 => 0x2c961d351302a5002b69a9df724f35002c99362161d1850024c77d874d4135bbae5a45df4d4f36002ee9160561d355b9aa061d353cca16002b69c5fa77d875002b6936056bd355002eea767d61cf35002c977d350a8255002c9935df61c935adaa29360561d356002eeb269177d355002e6a81804d4f35002eea76864d4f35
  | 5, 1, 15 => 0x24d77d874d4eb5002c9a467d935df5002b69360561c1c5adab4935df61cf36002eea75874d4ef5002e6a821c61cf35b36c0a464d77d356002e693630870f35002b69eddf61cd35002e6aa5874d4f35ada91936127c5356002c99360561d355ada4d77d874d4db6002eea767161cf35002eea71df61d355002eea4a9177d355
  | 5, 2, 0 => 0x2b6a467d921df5ada4d815874d4576002ee9f66677d875001df61d350a80b5002e8a464d77d355002b6935df3cc905ada4d81587588a16adaa29361261d356002e89363677d355002eea1a6677d355002b69320561d355002b677d353f02a5002c9935df5f9355002e8a461277d355002c39360561d355002ee921df4d4695
  | 5, 2, 1 => 0x2b6a467d77ce55002c9935df701355002c9935df61d4f5002b6931df61d355002b6a867d7e9875002ee9c66677d875ada4d815874d4a86b2691935df4d4a16002c9935874d49750024d61d351300b5002eeb35df61c1c5002eea45df4d40a5002d49e5df61d64500000ba27d77d874002b6a7e4d4d4695002c9935df61d355
  | 5, 2, 2 => 0x2b6815350a8255002b69360561c935002c9936355a9355002e8a45df4d4f35002e39f5df61cd35002eeada91815355002b69f5fa77c6950024d815874d4135002b69e5df5f4f35002c99a5df6bd355002c977d875882a5002c9a467d77cf35002e8ada7d77d875002e6a81874b8f35002b69f5df34c185002b693605218695
  | 5, 2, 3 => 0x2b6a467d34c4c50024d815874d4d55adab5935d461cf36002e3a85874d4a15002eea75874d4d35002a061d353cc045adaa6935d461cf36002b6a45df6f8d35002b677d353cc6f5002b6a467d815df5002b69e60661d355002c9935df61c755002c9935df5f5355002c9935875884c5002a161d353cc055002e6a81874d4d35
  | 5, 2, 4 => 0x2d0935df704f35002b6935874d4cf5002b661d350ec2a5002b69360561d355002b6a2a4d77d355002ea935d861d355002b6936324acf35002c9a35df61d355b92b69362161cf36b264d77d874d41f6002ee77d874d42c5002c9935df711875002c9936054d4695002b6a467d936055002e3a86914d4f350024d77d875880b5
  | 5, 2, 5 => 0x2b69360561d4f5002b6a85874d43d5002b6a7e72935875002b6a45fa77c865002c9935df4d4185bba7d77d873cc9c6ada919421277d356002c977d870a8235002c9935df4d4695002e89f5fa77d875002b6a864c61d355ada91936054d4a16002eeb36919f5df5002b69f5df61d535002ee9ca4877d875002b693624815875
  | 5, 2, 6 => 0x2b6936055f5355002e3921df61d355002e661d353cc155002c99f5df741875002b6935df61cfa5bbacda45df4d4a16002b6a467c77cf35002b69362561d355002e8935df61c865002b6931df4d4695002b6815875882a5002b693622815875002b6a467d814f3500000bba9f61d354002b677d87484f35002b693605701355
  | 5, 2, 7 => 0x2eea11df61d355002c99b1df61d355002b6a45df34c1c5002c9a464d4d44c5b4ab693621849876002eebaea161d355002b6a3ddf4d4d35002eeada9f61d355002c9a81df61d355002c99a60561d355002b69360561c755002c99f64d77daf5002c99363077d355002c9a45df4d42a5002e3931df61d3550024d815351a4135
  | 5, 2, 8 => 0x2b6a7e7d935875002b67e9874d4145002b6935df4d4ad5ada4d815874d41f6002b69f62c77cd35002eeb2e9177d355002b6935875883b5002e69360361d355002c9991df61d355b264d77daf4d4a16002b6a460f77d355bbecd935df61d356002ee9f64877d875002c99f5df61d2050024d77d353cc6c5002b6935874d4b25
  | 5, 2, 9 => 0x2b69e9df61cf35002d5935df61d355b264d77d874d4966002b6936054d4185002ee9fe7d77d875002b6935df4d4d85002b6815870a8235002d2935df714f35002b6936054d46950024d77d794d4f35b92b6aae4d61cf36002c9989df61d355002e8931df61d35500291935df4d40b5002b6a86919f6125002b6a360561d355
  | 5, 2, 10 => 0x2b6935df61cac5002eeaa1874d4f35002e3a85873cc865
  | 6, 0, 0 => 0x24d77d874d4af2b9adaada7d935df61cf37002cd935df61ce9219800ada2161d183cc2a6002b6ab9df61d353cd800ada89935df4d4f36002b69a5df61cd3219800ada7d9a1df61cf36ada8d77d874d4f3285c00ada4d77d874d4d36002c9935df61d623cd800935874d4f3130136002b677d87464f30a9800ada4d77d874d43b6b36b6935df61d35285c00b36b6935df61d306
  | 6, 0, 1 => 0x2b69362077d873cd800ada71935df3cc696002b69c24d77d874d5800ada4d61d3534c976002cdada4d861df61d800ada4d77d872bc866002eeb364d61d35131800b8e7d935df61cf360024d77d874d4df04d800ada4d77dc95d4f36002b69361c82ddf61d800b7683935df4d4f36002b64d4f31302a095800ada4d849874d44c600291935df3cc8604d800bbab6a45353cc4c6
  | 6, 0, 2 => 0x2b6915fa77d874d5800ada4d8d5a45a9356002b6a4e4d77d35389800ada0561d353cc2a6002b6955df4d4f3061800b524d77d87591256002b693621751873cd800ada4d815af61d356002d4ada7977d873cdac0ada4d77d874d4f37002eea75df61d353cd800b36b6935df715356002b6aaaa077d873cdab6a464d77d3534ca17002b6a464d849df219800b9aa0935874d4f36
  | 6, 0, 3 => 0x2b6935df61c860e5ab6935f177d874d43f7ada7d935f177d873cdc00b9a4d759874d4f36002b6935df61d4f34d800ada4d879874d4f36002cd935df6c1874d5800ada4d77d873cc606002b6935df4d4ef1a5800b02b6a464d77d356002ebada4d77d874b9800ada4d77dbe61ca16002b6935df61d352a9800b36b6a1e4d77d356002b69f5df61ca10a9800ada4d7e9df61d356
  | 6, 0, 4 => 0x2b69f64d61ca1131800ada919f5df3ccd36002b6935df61d35031800adaa09f5df61cf36002b6935df6dd873cd800ada91935df6f8f36002b6935df4d469035800ada4d861df3cc696002b6a9e4d77d873cd800ada4d815df61d626002b6935df4d5041a5800ada7d9363077cf36002b6a467d77cf30a9800b52c9935df61d356002b6935df7013534d800b36b69361c77d876
  | 6, 0, 5 => 0x2b69564d77cf3219800ada4d77daf4d4af6ada4d77d874d4f3169ee3935df61d353cca17b36c0935df61d35029c00ada4d77d8756d356ada91935df529353cdc00ada6977daf4d4d36002caada7d935df61d800bba9d935874d4f36002eea764561d353cd800ada918a9df4d4f36002b69360561d3532dab69361277d874d4387002b6935df61d353a9800ad9df61d6234c2a6
  | 6, 0, 6 => 0x2b6a464d77d644d5800ada4d889fa77d876002b69361c77cf31a5800ada4d77d87400236002cbada4d77d874d5800b36b6a45df5c9356002b6935df5f5253cd800ada4d77d353cc256002b699a4d77d87219800ada4d8d56a4d4d36002b677d35400c70a9800ada4d77d874d4036002ccada4d77d874d5800ada91935351303f6002b6a467d934f3131800ada4d77d9c4d4f36
  | 6, 0, 7 => 0x2b6935f177d874d5800ada4d77d8734c756002b69362b77d353cd800adaa161d353cc516ada4d77d8751d353cdc00ada4d77d7f4d4f36002b6935874d5030fd800935df4d4d31a4136002b6935df5f53534d800ad9df6d1353142a6ada4d77da461d3516dc00b8e4d861df61cf36002b6a467d935df37d800ada4d77d87575356002b693587588d3131800ad9df61d353cc2a6
  | 6, 0, 8 => 0x2b6935df468f31a5800ada4d61d353cc4c6002b69363576d353cdab6a81df61d353cca170024d849874d4cd04d800b264d77d874d4af6002b6aa27d935873cd800baee6935d661d356ada4d8c1df4d4f3285c00ada4d77d353cc556002b6a864b61d353cd800ada4d77d87588bb6ada4d849df66d874d5c00ada4d77d87284866002b69f64d7f9df61d800b266977d874d4d36
  | 6, 0, 9 => 0x2b6935874d4f30ed800ada4d8d1df4d4f360024d77d87588f304d800ada4d77d874d4f96002b6935df61d363cd800ada5d77d874d4986002b6935df61d3537d800ada4d849f161d356002b6935df61d353f9800ada91935df3cc866002b69360561d35219800b9ac9935df61d356002b6935b44d4c5131800ada91935df59cbd6ada4d77d874d4f3295c00b524d86ddf61cf36
  | 6, 0, 10 => 0x2b69f5fa77d874d58009e5df61d353cc136002c5935df61d353cdab6935df61d353cca07002b69360561d35335800b35df61d350a8136002cdb024d77d874d5800002b6a45fa77d355002cdada4d77d874b9800ada4d849df61d626002b69e5df61d0f3cd800ada91935fd77d356002b677d87440f30a9800ad9df701353cc2a6002c1ada4d77d874d5800b76b6a35df4d4f36
  | 6, 0, 11 => 0x2b6a464d77d574d5800adaa977d874d4f36002b6a464d77d35401800bba66935df61d356002ee99a4577d874d5800baeb677d874d42a6002b69e61277d874d5800bba7d77d873cc136002b6a861261d350a9800ada4d77d87508f36002b6936054d4d31a5800ada4d7a9df61cf36002cdada7d935df1a5800ada91935df4ccf3600000b267d935df61d400ada5577d353cc646
  | 6, 0, 12 => 0xada5a935df61d353cdc00ada919364877d356002b6935df61ce2219aeeada9a9f5df61cf37002b6935c04d4f3131800b264d77d874d50f6002eeada7d849df61d800ada6377d874d4f36002b6a85fa77d874d5800ada4d849874d4146002ddb364d77d774d5800ada4d8c21c77cf36ada4d77d874d4f32d1c00ada4d77da44d4696002e6ada4c77d874d5ab6935df61d353cc587
  | 6, 0, 13 => 0x2b6935df4b8f31a5800ada4d77d874d4e36002e69360b759874d5800ada8d77d874d4d36002ee915df61d35285800b024d77d874d49c6ada7d935df61cf3259eb6935df61d3534c1f7002cd935874d44c04d800002e8935df61d355002b68d56a4d4f30a9800b768d77d774d4f36002b6a821c77d873cd800ada4d61d353204c60024d77db161d3504d800ada4d77daf4d4a16
  | 6, 0, 14 => 0x2b6a864d7e9874d5800b26b69f64d77d876002eea464577d353cdacdb02b6935df61d357ada4d77d87520f3285c00ada73935df61cf36002b6849df4d4690a9800adaa1849fa61d356002b69360561d623cdaeeada9177d6a4d4f37002b69360077d874d5800ada4d77dc35a8f36002ebada4d61d3513180077d353cc690a8136002b677d7d4d4f30a9800b264d77d875c9356
  | 6, 0, 15 => 0x2e6b364d759874d5800ada91935df4d4e56002b69363270d873cd800ad9df61cd30a8236002cdada4d879874d5800ada4d77d944d4f36002b69564d77d3535d800ada4d77d874d4f86002b6935df4d4d31a5800ada4d849df6093560024d4d4f31a44c04d800ada4d5f5353cc4c6ada7d9764d77d873cdc00b264d77d874d4a16002b6ab64d61d353cd800935df61d353d4136
  | 6, 1, 0 => 0x2b6a764d849874d5800ad9df61d352bc986002b6a224d77d353cd800ada4d77d872841c6002c9a464d77d353cd800ad9e477d874d4f36002b6935df6bd35389800ada0b77d874d42a6002e8ada4d77d874d5800ada6b77d874d4f36002b69f64d77d87399800ada4d77d3534c1860029d935874d4f304d800ada4d849351a44c6ada7d93635751873cdc00ada4d7cd874d4f36
  | 6, 1, 1 => 0x2d3ada7d77d873cd800ada4d77d854d4f36002b6935fa77d351a5acdada4d77d874d4087002b69a1df61d3534d800ada4d77d87560f36002d4ada4d815874d58009a5df61d3534c136002b6935874d4f318d800ada4d77daf4d4c56002b6a3e4d77d353cdab69f64d849df61c397002c99363577d874d5800ada4d849874d4cd6002b6985df61d353cd800ada4d779874d4f36
  | 6, 1, 2 => 0x2b69361e4d4f31a5800ada4d82d874d44c6b9ab6935df7250f3cdc00a464d849df4d4136002b6935df699353cd800b8e4d77d874d4d36002b6935df61d3c3cd800ada95a464d77cf36002b6935df4d4f3119800ada91935df3cc1c6002b6935df61d623cd800ada91935df4d49860024d77d874d4af04d800ada4d8499f61d356002b693612765874d5800adaab935d461cf36
  | 6, 1, 3 => 0x2b69f5df7418734d800ada4d77d874d49a6002b6935df61d35409800bbab69f5df61cf36002cdada4d77d7f4d5ab6935df70d873cca17002eeada8677d353cd800ada7977d874d4f36002cdad9df61d350a9ac9ada4d77d874d4a17002b6935df61cf30d5800ada4d77d874d5086002e6935d64d4f31a5800ada4d8f9df5bd356002b6935df61caf24d800b36b6935df4d4256
  | 6, 1, 4 => 0xada4d77dc943cf3149c00935df61cf308c136002b69363077d3534d800ada9177d3534c2a6b26b69363577d874d5c00ada7d9362c77cf36002b6935df6c5874d5ab6935f177d874d4d37bbab69f5df61d183cdc00ada919360577d3560024d77d874d43904d800935df61d353d80d6ada91935df4d4f315dc00b264d77d874d4c56b9ab6935df61d2b3cdc00ada4d77dac61d356
  | 6, 1, 5 => 0x2b6935df61d35365800ad9df4d4f31a42a6002b677cf30a82508d800b36b6a464d77c866002b6a85fa61d353cd800ada4d849df61c236ada4d77d874d4f30f1c00ada8d61d353cc4c6002b6935df61cfb08d800ada4d77d353cc956002b6935df61d0b1e5800adaa077d874d4d36002b69a60561d3534dab69f64d849df61ca17002b69f64d77daf34d800b36b6935874d44c6
  | 6, 1, 6 => 0x2b6935f177d351a5800ada4d77d87428866002e6ada4d815874d5800bbab69c5df61cf36002b677d353cc2a0618009564d77d353cc136002b6935df61cf3151800b02b6935df61c866002b6a6a4d77d0f3cd800b524d849df61d256002daada4d8d5353cd800ad9df5e1353cc2a60024d77d8b4d4f303d800aeab6935874d44c60027d935df61c13035800ada4d815874d4af6
  | 6, 1, 7 => 0x2b69362177d7d3cd800ada4d8c96a4d4f36ada4d77d8755d351ddc00adaa1741874d4a16002b69f64d77d87029800ada4d8160261d356002b6935df61d351d1800ada9f9364861d356002b6935df609353cd800ada4d77d874d4f56002b69564d849df4d5800ada6c77d874d4d36ada7d935df61cf329dc00ada4d77ca1218696002b6a464d4d4d313180099a4d77d874d4136
  | 6, 1, 8 => 0x2c9935df61d351a5800002b69f64d81587500000b8ea161d353cd6b6935df7250f3cca17002e377d874d4f30a9ab69361277d874d4b37002b69361377d874d5800ada869f64d77cf36002b661cf31302a08d800b9a4d8c1d64d4f36002b69f5df61d2034d800b267d935df61cd36002b6935353cc69131800ada4d77d8e4d4f36002b6a464d805df4d5ab6935df61d353cca47
  | 6, 1, 9 => 0xada4d849df61d351cdc00ada6477d874d4d36ada4d77daf4d4d3285eeeadaab9f5df61cf37002eeada9177d35285800ada7d77d874002a6002b6935872184c0fd800adaa1a45d04d4f36ada4d8b1df4d4f3285c00b9a4d8bd874d4f36002b69f64d77d870fd800ada4d77d3537c696002b6a764d61d353cd800b9aa0759874d4f360024d77d874d4a104d800ada4d4d4f3130186
  | 6, 1, 10 => 0x2dbb364d77d874d5800ada4d77dc94acf36002cead9df61d350a9800ada98935df61cf3600291935df4d4f304dab6935df61d2b3cca17002b6935df695353cd800b364d77d874d4e96002dbada9177d353cd800ada4d77d874d4d66002b6935df6cd874d5800ada4d77d87590866002b69a5df61d3534d800ada4d815874d50f6002b69f64d8c9873cd800ad9df4d4a10a8256
  | 6, 1, 11 => 0x2b6a1a71935df3cd800bbacda464d77d356002b69360561d724d5ab6935df61d353cc9f7002b6a464d849df4d5ad0ada4d849df61d357002b6935df61d534d5800ada4d7ad873cc7f6002b69362c861df3cd800b8e4d61d353cc4c6002eeb9aa161d353cd800ada4d77d874d44b6002b6935df508f31a5800b264d77d874d40b6002b6935df61d352bd800ada4d8da1277d356
  | 6, 1, 12 => 0xbbacd9f5df61d400ada54935df4d4f36bba4d77d874d4f3271ec9935df61d3534ca17002ebada4d77d824d5800ada4d77dc54acf36002b69f64d77d803cd800ad9874d4a11302a6002b69a5fa77d874d5800ba24d7e9df61d356002b6935874d4af25d800ada4d8f1df61d356002b6a45df611353cd800ada4d88587460a16002b68c1df4d4f30a9800ada4d7dd874d4f36
  | 6, 1, 13 => 0x2b6935df61d603cdab69f64d77d873cca17002ddada4d77dc33cd800ada9a935df48cf36002d0ada4d77dc93cd800935df61d35388136002b6935df61d350e5800ada4d815874d4a16002b6a464d885183cd800ada4d845df61d356002e6935874d4f3139800ada6277d874d4d36bbab6a45df755353cdc00ada4d8c9804d4f36ada86935df4d4f3285c00b8eb6a85874d4f36
  | 6, 1, 14 => 0x2b6a45df6f1353cd800ada4d645353cc456ada4d77d874d4d3259c00ada4d77d923cc866002b6a81874d4f3131800ada7d935df61cef6ada4d8c9874d4f3285c00ada91929df4d4f36002b6935df61cf308d800bbab6a45df4d4e26002b6935fd77d8721980093ddf61d353cc126002b6936304d4f3131800ada914d4f31302a6002b677d353ccc70a9ab6935df61d352843f7
  | 6, 1, 15 => 0x2b69564d77d353cd800ada4d77dca61d356002b6935df61d57219800ada4d77d87400866002b69f64d77d87035800ada4d8d60561d356002cdada4d77d87589800baeb6935d961d356002b6a5a4d77d353cd800ada919f64d77ca16002b7ada9177d353cdab699a4d77d874d4207b92b69f64d77d873cdc00ada91936054d4f36002d4935df61d253cd800adaa57e9df61d356
  | 6, 2, 0 => 0x2b6936124d4cd1a5800ada4d77d8759cb86ada4d77d874d4f32cdeb69764d77d874d4d37002eeb36b69f5df61d800b264d77dd061d356ada4d77d804d4f3285eb69c64d77d873cca17002b69364477d0f3cd800ada4d77d353e0186002cdada7977d874d5800b764d77dc35dcf36002b6935fc77d874d5800ada66935df61d356002b69364877d87219800ada7d935df714f36
  | 6, 2, 1 => 0x2b6a35df6c5874d5800ada4d815874d4c56ada4d77d9861d353cdc009f64d77d8734c136002b6935df588f31a5800ada529361261d356002b69f5df61d2037d800ada4d77d873cc616ada4d77d874d4f31cdc00ada4d77d873cc1e6002b6935df61d35285800ada4d77daf3cc866002b6935874d4f3201800ada7d61d203cc4c6002b6a464d77d6234d800ada4d77dc361cd36
  | 6, 2, 2 => 0x2b6935f461d353cd800935df61d253cc076002b6921df741874d5800ada919f64d77ce26002b6a464d77d353cdab69fa7d935df61cf37002b69e5df4d4f31a5800b36b677d351a42a600000b25df61d350a9400ada4d8d9df4d4f36002eeb369177d353cd800ada4d77d9a61d356ada4d77d874d4ef285c00bba4577d873cc8660024577d874d4f3001ab69f64d8d5df43cf37
  | 6, 2, 3 => 0x2c9935df61d35481800ada4d77d434d4f36002b6935df6c5351a5800ada9f935df61d356002c9935df61cf3219800b36b6935df609356002b6935df6b53534d800ada919f5df5c8f36ada4d77dc54d4f3285c00ad9df61d353cc156002b6935df61ce5219800bbab69f5df3cc696002b69360977d874d5800ad9df61d353cc656ada4d77d874d4a1035eb69361877d873cca17
  | 6, 2, 4 => 0x2dd935df705353cd8009361277d87218136002b6935df7250f34d800ada4d77d874d4e26002b6935df61c98219800ada4d781df61d356002cdada9d935874d5ab69361c77d873cca17002b6935df61d593cd800b524d77d7d494f36002b6935df61d35371800bba4d921df61d356ad9df61d3534ca1261c00ada4d77dc04d4a16002cdada4d4d469131800002c9935874d44c5
  | 6, 2, 5 => 0x2c99364877d874d5800bba7d9bddf61cf36002cda464d77d3504d800ada4d901df4d4f36002c0935df61d35029800ada4d89ddf61d356002b69360561d351a5800b26b677d874d42a6002dd935df5dd2b3cd800ada74935df61cf36002b69f64d77da461d800ada7d77d873cc236002b69362c77d3534d800ada4d77d874d4a96002b6935df61cf3211800ada7d9360561cd36
  | 6, 2, 6 => 0x2b6935df5f5352858009f5df61cf30a8136002b69360577d87219800baeb6a464d77d356002b6a8691936124d5800b76b6936324d4f36002c0935df61d3504d800ada98a35df61cf36002c9935df761874d5800ada4d8d56a4d4a16002b6935df61d2b34d800ad9df61d3b3cc236b72b69f64d77d873cdeb6a464d77d35388a17002b69624d77d8734d800ad9df70d873cc2a6
  | 6, 2, 7 => 0xada4d77d874d4f328deb69f64d77d873cc1b7002b69f61277d870a9800ada4d80ddf61d356ada4d849df61d35271c00ada4d77d87400bf60024d77dbe61cf304d800ad9df61d353cc826ada4d77d874d4d329dc00b26b6935874d44c6002c9935df6bd353cd800b35df61d350a8296002b677d8734c860a9800bae4d829df61d356002b6a764d4d4f31a5800935df4d4a11a4136
  | 6, 2, 8 => 0xada4d849df61d4a4d5c00ada4d77d414d4f36b36b69f64d77d87285c00ada4d77d874d45e6002b6935df4d5113cd800adaa1935874d4396002b6a1a4d77d3534d800b364d77d353a4696002b6935df61cbd1cd800ada4d77d874d4e46002dd9f64d77d773cd800ada4d77d884d4f36002b69a5df4d4d31a5800ada4d849df6f9876002b6935c361cf31318000024d77d874d40b5
  | 6, 2, 9 => 0x2b6935df61d403cd800ada1261d350a8276002b6a2e4d77d353cd800ada4d7fddf61d356ada4d77da461d35285c00ada4d61cd32184c6002b6935df71d873cd800ada7d935df61cd360024d61d351303f04d800b36b6935df61c2360027d935873cc4c04d800ada4d77d352bc696ada4d815874d4d3285eb6935df61d454d4f37b36b6a464d77d35029c00b764d8c9774d4f36
  | 6, 2, 10 => 0x2cdada55935df4d5800ada4d77d994d4a16002b69362161d2e3cdab6935df61d353cc767002b69f6127e9df61d800ada7d9c24d77d876002b6935df65d874d5800ada4d77d874dcf360027d935df61cdf04d800ada4d7c9df61d356002b6935df6012e3cd800ada7d9361261c4c6002d4b364d77d87495800935df61d644d4136002b677d874d4f3075800ada4d8c9874d4d36
  | 6, 2, 11 => 0x2b69f64d77d872a9800ada919360b77d356002b6a85d061cf3219800b664d77d874d4f36002b68b1df4d4f30a9800ada4d77d351a4396002b6935df61cf3111800ada4d815df6bd356002b69f64d7e9df61dab6935df61d2e3cca17002b677dc943cf30a9800ada7d859df61cf36002b69b24d77dc93cdac0ada7d935df61cf37002ee921df61d353cd800ada4d8a21e61d356
  | 6, 2, 12 => 0x2b6a85fd741874d5800b264d77d874d4e96002b69f64d879873cd800935df61d672f4136002b6935f661d3534d800ada5877d873cc2a6002b6935df6013534d800b524d77d873cc8a6002b69c64d77d8734d800ada9a935df5d4f36002b677d87480f3071800ada4d77cf31a4236002b6935df61d0934dacdada4d77d874d4b37002b6935df61d3502d800ad9df6bd3534c2a6
  | 6, 2, 13 => 0xb264d77d87589400bbab6a45df3cc866002b6935df61cf30d9800ada9177d353cc006002b6935c943cf3131800ada9f935874d4f36002b693605741874d5800ada4d77d874d4416001df61d350a813035acdada4d77d874d4737002d4935df494f31a5800ada4d841df61d3560024d77d873cc8604d800ad9df61d2b3cc2a6002e69f64d759873cd800ada4d61d123cc4c6
  | 6, 2, 14 => 0xada4d77d874d4f326dc00ada4d61d353004c6ada4d77d874d4f31ddc00ada66935df4d4696002b6935af4d4d3131800ada4d77d9361cf36002eeb364d77d87219800ada4d8b1353cc4c6002b6a85dc61d353cd800ada4d77d873cc886002cd935df61d35001800935fd77d874d4136ada4d77d874d4d3285c00ad9df3cc860a8256002b6a35df61d35285800ada4d849df61c866
  | 6, 2, 15 => 0x2b6a19df4d4f30a9800935df61d574d4136002d1935df61d353cd800ada91a35df4d4f360024d77d874d50004d800b25df61d3534c2a6002b6935874acf3131ab6935df61d353cc6e7002f0ada4877d874d5ab6a464d77d353cc1f7002b69624d61cf3131800b36b6a464d77d356002b6935874d50134d800ad9df61d350a80a6ada4d7c5874d4f3259c00b264d815df61d356
  | 6, 3, 0 => 0x2e6935d6601353cdab6935fa77d874d4a170024d921df61d3504d800ada4d77dc54d4d36002b6935df61d35429800ada4d61d351303e600000ada0561d350a9400ada7d935df3cc2560024d77d874d4f3015ad2ada7d935df61cf37002b69361877d8734d800b1e4d77d874d4f36002b6a924d77d874d5800935874d44c04c0d6002c0ada4d77d874d5800b364d829df61d356
  | 6, 3, 1 => 0x2b6935df4d4d3165800ada7d935f177d876ada4d879874d4f3285c00b86b6935df5ed356002b6935df4d4a1061800ada4d61d351300a6002b6935df61d674a5800ada3261d353cc2a6002b6935df6f9873cd800ad9df61ca10a8236002b661cf32184c0a9800ada4d77d35284696002b677d874d43f0a9ab6935df61d35394a87002b69f5df61cf30a9800ad9df4d5000a8256
  | 6, 3, 2 => 0x2b6a45df3cc2a08d800ada4d77da161d356002b69360561d35481800ada4d871df61cd36002b6935df61d5f4d5800b26b6935df61d626002b69353544cf3131800ada86935353cc4c60024d77daf4d4f304d800b264d61d3534c4c6002b6935df61d35381ac0ada4d77d874d40d7002b69360561cf3219ae6935d661d353cca17002c9935df61d6a4d5ab6935df61d4a4d4f37
  | 6, 3, 3 => 0x2b6935ee77d874d5800ada4d77d87591356002b6a5ddf61d353cd800ada7d7e9df61cf36002b6a85d061d35395800b264d77d874d4bb60024d77d874d4c604d800b264d77db461d356002b661d354004c0a9800ada917e9df61d356002b6935874d44c0fd800ada4d849df6bd356002b69f64d61cf3131800ada4d8858755d186ada4d7c1df61d353cdc00002b6a467d77cd35
  | 6, 3, 4 => 0x2dd935df4d4f31b5800ada6977d874d4af60024d77d874d4e504dab6935ed77d874d4f37afab6935df61d353cdc00ada919a1df4d4f36002b69f64d77d873e5800bba45849df61d356002b6935df724f3245800ad9df601353cc2a6002b69f64d77d8737d800ada7177d873cc2a6002b69361e715353cdab6936127c5874d4397002b69362161cf323d800b8e4d77d874d4a16
  | 6, 3, 5 => 0x2b6935df4d4e2061800ada71935873cc4c6002c99361277d874d5800935df61d353ccae6002e69361c759873cd800adaa3935df61d356002b677d874d4ef0a9800ada4d77d443cc5f6002b6935df70db161d800ada4d77d35388696002b6a45df5c93534d800ada91a124d77d356002e3a464d77d353cd800b3668935df61d356ada4d77d353cca1095edaada91935df4d4f37
  | 6, 3, 6 => 0x2c99364577d874d5800ad9df61d350a80d6002b6861df61cf30a9800935df61d35260136002eea6ddf61d353cd800935df61d353a40a6002b6936056bd353cd800ada4d8c1df4d4a16002b6935df61cf3219800ada9177d352842a60024d77d874d4d302d800ada67935df61d356002b6935df61d35385800ada4d77d35414d36002b6935df61d672f5800ada4d601353cc4c6
  | 6, 3, 7 => 0x2b6935df649353cd800ada7d935df61ce36ada91935f177d353cdc00ada4d849df61c1c6002b6935fd77d874d5800ada9177d353cc256002b677dc54d4f30a9800ada4d77d873cc856002cf935df61d353cd800ad9df5c9353cc186002b6a81df61d35285800ada4d77db4314866002b692ddf61d3534d800002e6a81874d4f350024d77d873cc1c04d800ada4d63d353cc4c6
  | 6, 3, 8 => 0x2b69360561d35395800ada4d77d874d5006002b69321277d874d5800ada91935352844c6002b6935df61d350dd800bbae69f5df61cf360024d77d874d4d404d800adaa0a45df4d4f36002b6935df61d2d3cd800002b6935874d43b5ada4d77d874d4df285eb6936127c5874d4a17002b6935df61d333cd800b264d77dc961d356002b6a664d77d353cd800ada4d61d353bc4c6
  | 6, 3, 9 => 0x2b6935874d4f30d1800ada4d921df61d356002b6935c54d4f3131acdb024d77d874d4a170024d815df61d3504d800ada4d77d874d4a06002b6935df61d3d3cd800ada1c77d873cc2a6ada7d9363577d753cdc00ada4d77d874d4996002b6935874d44c035800ada4d861873cc4c6002b6935df6bd6234d800bbacd921df61d356002b69360461d353cd800ada4d77d8755d356
  | 6, 3, 10 => 0x2e6ada4d8c1353cd800002eea75874d4f35002b6935df61d35161ab69f64d77d9b61cf37002b69f64d77cd31a5800ada4d77d353cc536002b6935df700f3219ab69b24d8d5df4d4f37002b69f5df61d20285ab69361277d874d4577001df61d3534c2a04d800ada4d77d834d4f36002b6935df61d2e34d800ada4d931df61d356002c99360561d353cd800ada91935df4d4e86
  | 6, 3, 11 => 0x2ebada4d77d87219800adaa19361261c866002b6a467d77d203cd800ada4d77d353f4256002b69361c61cf3131800ada4d77d874d43d6002cdada9f935874d5800b764d77d774d4d36002b6935df6bd353cd800ada4d77dc9430f36002e6adaa061d353cd800ada5a935df61d356002b6a45df4d4e20a9800b364d77d87218136002b6935df500f31a5ab6a8a4d77d874d4f37
  | 6, 3, 12 => 0x2b6a464d4d4e2131800ada4d879874b8f36002b6936355a8f3219800002b69360561d625002e0b264d77d874d5800ada7d935df614f36002b6935df61d35319800bba4577d874d4f36002da935df5dd353cd800b264d77d87588d360024d61d3534c4c04dab6a866c77d874d4f37002b6935df61d353fd800ada4d815874d4e96002b69f64d84987335800ad9df61d353f42a6
  | 6, 3, 13 => 0x2c9935df61d353cd800ada915c9353cc4c6002b6815874d4d30a9800ada7d9e5df61cf36002cdada7d77d870a9ac0ada4d77d874d4d370024d77cf32186904d800ada4d77dcb61cf36002b6935df5f4f3219800ada58935df61cd96002b6935df61d35395800b3665935df61d356002b6a45df6a5353cd800b4a4d77d87494f36002b6935df61d48285800b9a4d759874b8f36
  | 6, 3, 14 => 0x2b6935df61d35261800ada7d935df6c5876002b6a81df61d35391800ada4d849874d4e5600000b2691935df4d5400b9a4d759874d4d36002b69361e61d3534dacdada4d77d87529357002b69fe4d77d874d5800adaa1849d061d356002b6935df61d6737d800ad9df691874d42a6002b69361277c861a5800bbab6a75874d4f36002cdada4d77dbe61d800a85d061d353cc136
  | 6, 3, 15 => 0x2b6936326c5874d5800ada4d815875a9356002c0ada4d77d351a580077d353cc2a094136ada4d849874d4cd285c00b36b69f64d61c4c60024d849df61d3504d800ada4d77d6b4d4f36002eea45df4d4f304d800b267d935df61d356002b6a564d77d873cd800ada5f77d874d4f36002b6935df61cf3071800ada4d77d874d5066002b6a464d77d353c5aeeada7d77d8743cf37
  | 6, 4, 0 => 0x24d77d774d4f3019800b26a1935df61d356002b6935df61d3535d800ada4d82ddf61c866002b6931df61d353cd800ada7d77cf31a42a6002b6849df4d42a095800ada4d691874d44c6002b6935df61cf32fd800bbab6a461277d356002c3935df61d353cd800ada4d77d6d3cc866002b6935df61cf3159800ad9df61d2e3cc2a6002b6935dd61d353cd800ada4d77d874d4dd6
  | 6, 4, 1 => 0x2b6935df4d4d3095800ada4d815df61d356002ddb264d77d874d5ab6935df61d353cc5770024d88587460f304d800ada4d77d9c4d4d36002dd77d774d4f30a9800ada4d77d353cc7d6002b69360561d352ed800ada4d815b461d356002b6935df61d35351ab6a464d77d353cc967ada59935df61d353cdc00ada4d77dbe3cc696ada4d77d87588f3285c00bbaeb935df61d356
  | 6, 4, 2 => 0x2b6935ec77d874d5800ada9da1a4d4d4f36002b6935351a44c0fd800ada7d934f31a44c6bbab69f5df61cf3285c009f5df61cf304c126002d6ada4d77d874d5800b264d77d874d5286002b69362184987461800ad9df61d3534c1f6002b677d874d4d30a980061d353cc4c0a8136002b6935874b8f3131800ada4d77dc361ca160024d759874d4f3011ab69e5df61d353cca17
  | 6, 4, 3 => 0x2b6a35df61cf3219ab6935df6c5874d4a17002b6a464d77dc33cd800ada7d935df37c696002dd935774d4f3131800ada8d77d874d4e16ada919764d77d353cdc00ada9d9f64d61cf360027d935df61ca104d800ada4d77d644d4696002eeada7d77d873bdaeeb364d77d874d40a7002cdada4d77d872198009360561d353cc136002c9ada91935df4d5800ada1261d351302a6
  | 6, 4, 4 => 0x2b6961df61cf3071800a467d935df3cc136002b693645815874d5800b367d935df61ce96002b6935df61d263cdaeeada7d8d5df61cf3700000adaa17e9874d5400ada7d9a5df61cd36002b6935874d4d3131800ad9fa77d874d42a6002b6935df61d350f1800adaa1935fd61d356002b69f5df61cf3235ab6935df61d353cca87002b69e5df715353cd800ada4d84a0561d356
  | 6, 4, 5 => 0x2b6935e977d873cd800b99d661d353cc2a6002b6a467d9361277d800ada4d61d3534c3b60024d77d87588d304d800baeb6931df61d356ada919361277d350e5eb6935df61d354001f7002b6879874d4f30a9800ada4d805df61d356002b69e5df61d35379800b62b6935df61d296002b69f64d77d872bd800b36b6935df61d2d6002b6a464d77cd3219ae5ada91935df4d4f37
  | 6, 4, 6 => 0x2b6935fd77d351a5ab6935df66d353cc947002b6935df3cc86061800b4ecd935df61d356002b6935df61d544d5800adaa1741874d4f36002b6935fa61d35131800b164d77d874d4d36002b6a7671935873cd800ada4d77cf3218696002b677d874d500085800ada9c935df61d356002b6a4a91935df4d5800ada4d815c961d356ada4d7bddf61d353cdc00ada4d77d672f4696
  | 6, 4, 7 => 0x2b6935df4d5001a5800ada4d849df61d356002eeada9177d353cd800ada4d77d874d4fb6002ee77d874d4f30b9800935df6d135314136ada4d77d87519353cdc00ada4d8b1df4d4a16002cdada4d77daf4d5ae6b424d77d874d4f37ada9d935874d4f3285c00935df61d353cc136002b69f64d77d870e5800ada4d77db3601356002b6935df7250f285800af24d77d353cc666
  | 6, 4, 8 => 0xada6977d874d4d3285c00bbacd935df61d356002b6935df6a9874d5ab69f64d86ddf61cf370024d77dd161d353cd800ada58935df61ca16002b6935df61d35005800ada4d77d87559356002eeb364577d874d5800ad9df61d000a8236002b6935df6f5873cd800ada4d815875b9356002b6935df55d351a5800ada9177dd04d4d36002b677d353cc2a095800ada4d77d873cc936
  | 6, 4, 9 => 0x2b67c5df61d350a9800b8e4d7f5df61d356002b69360561d6234d800ada8699a4d77d356002b69363d77d874d5800ada4d77d0f3cc526002b6935df61d193cd800ada4d77d7c4d4f36002b6a5a7d935df3cd800aee4d61d353cc4a6002b69364877d351a5acd935df61d353a4a17bbab6a45df4d5183cdc00ada4d77d874aca16002e3935df61cf3219800ada4d61d353a84c6
  | 6, 4, 10 => 0x2b6935353cc4c095800ada91935df4acf36002b69362161d183cdab6a864d77dc943cf37002c9935df61d674d5800ada7d99a4d77d876002b6a4658935df3cd800ad9df61ca12182a6002b6935df66535261ab6a464d849df4d4a17002b6935df61d554d5800ada7d9564d77cf36002b6935df61d351ed800ada4d641874d4f36002e6935dc61d353cd800ada80935df61cdf6
  | 6, 4, 11 => 0x2b6935df7050f3cd800ada4d8c1df3cc866002b677d874d4fe0a9800ada9177cf32182a6ada4d77d9b61d3534dc00bba4577d353cc696002b6a1a4d77d35285800ada7d77d873cc126ada4d77d874d4b30fdeb69f64d77d873ccb370024d77dc04d4f304d800ada4d851874d4f36002b661d353cc4c0a9800ada4d77d8759935600291935df4d413035800b36c9935df61d356
  | 6, 4, 12 => 0x2a19361261d3504d800bba91a0ddf4d4f36002cdada4d77d87071800ada4d61ca12184c6002b69364777d874d5800ada91935df4d40a60024d77d874d4f3355800adaa077d873cc866ada7d935df61cf31cdc00ada4d7cd874d4d36002b69f64977d873cd800ada7d935df61ca16002b6935f161d35131800ada4d815874d4f36002b69361277dc04d5800ad9df61d3537c2a6
  | 6, 4, 13 => 0xb42b69f64d77d873cdc00ada7d9360561d356002b6935df61d5834d800ada4d84987549356002cdada4c77d874d5800ada7199a4d77d87600000ada91936054d5400ada4d77dc5460f36002b69f5df61d5c3cd800ada4d885da61cf36002b6935df4d4e51a5800ada4d88a1277d876002eb935df61d3504d800ada4d8c9874d4a16002c9a464d77d3534dab6935df61cf3284237
  | 6, 4, 14 => 0x2c9935df759874d5acdada4d77d874d4577002b6936358496a4d5800ada4d89a0561d356002b6935df61d6234d800ada91936324d4f36002b6935874d4df131aeeb6a4d77d874d4f370024d77d874e0f304d800ada9177d354002a6002b6a05df61d353cd800ada91934f32184c60024d8d56a4d4f304d800b264d77d353cc696002b6a464d77d350fd800ada919f64d77cf36
  | 6, 4, 15 => 0x2b69361277d7d4d5800ada4d61d353cc286002b6935df61d622f5800b524d77dc5494f36002b6935df3cc69071800ada4d77d35418696002b69e5df61d3534dab6935df61d353cc207002b6935df60135285800ada4d77d35260696002b69c64d77d87285800935df5f5353cc136002b6a864d815874d5800ada4d81ddf61d356ada66935df61d35285eb6935df61d353ccb17
  | 6, 5, 0 => 0x2b6a4671935df3cd800ada4d77d3535c696002b69f64d77d87389800ada4d8d5353cc726002b6935df61d353cd800b264d77d874d5256002b6935df6d135389800b764d77db15dd356002b6935e84d4f3189800ada4d77d35400c76002eeada7d77d8734daebada4d77d874d40a7002b677d874d4f3065800b76b69360561d356002b6935df6d1352d98009361277d351a4136
  | 6, 5, 1 => 0x2b69361877d87285ab6a464d77d353cca170024d82ddf61d3504d800ada4d77d3534c956002b69360577d351a5800ada4d61d353cc976002eeb367d77d874d5800ada4d849874d4b36002b6935df68d874d5800002eeb369177d355002c99a64d77d874d5800ada4d85ddf61cf36002b6935df6d135315800ada9177d353cc7060024d789df61d3504d800ada91955df4d4f36
  | 6, 5, 2 => 0x2b6849874d4cd0a9800ada919361877cf36002cdadaa1741874d5ab69724d77d874d4f37b4ab69362177d873cdc00b36b6935df21869600000b264d77d87219400ada4d77d353cc1a6002b69361274d874d5800ada4d831df61d356002eeb36a177d874d5800ada91935df4d4ef6002b69e61e61d353cd800ada4d77dc54d4a16002b677d3534c690a9800b526f935df61cf36
  | 6, 5, 3 => 0x2b6a764d61d3534d800ad9df61d623cc2a6ada4d77d874d4e2285c00ada4d889df61cf36002cd935df61d3504dab6935df61d4a3cc927002b69363f77d873cd800ada4d871df61ca16002b69353534c69131800ada4d77d874d4c86002b6935df61d103cd800ada4d77dc04d4f36002b6935df61d35101800ada4d77d8753cf36002b69a64877d874d5800ada91935df4d40d6
  | 6, 5, 4 => 0x2b6a464d871df3cd800ada8d849df61d356002b6a0a7d77d873cd800ada4d77da061d356002b69f64d7fddf61d800ada4d77d774acf36002ebada4d77d874d5800b36b677d350a8256002b6935df61d353c1800adaa19361261d356ada4d849df61d3507deb6935df61d494d4f37002b69363b815874d5800ada5877d873cc816002eeb36b6a45df4d5800a35df61d353cc136
  | 6, 5, 5 => 0x24d77d353cc6904d800ada4d77d7d4d4f36002b677db161d350a9800b36b69362161d186adaae935df61d353cdc00ada9177d724d4a16002c9ada4d77d87219800ada4d865874d4f36002b6935874f0f3131800ada4d61d623cc4c6002b6935df61d383cdaeeada7d77d875d4f3700291935df4d4d304d800ada4d8d56a4d4f36002b6a85d04d4f31a5800ada4d77da54d4d36
  | 6, 5, 6 => 0xada9a935df751873cdc00ad9df61cfb0a8236002b69361277d351a5ab6a9a7d935df61cf370024d77d353cc1804d800b9ab69361c61cf36002b6935df61d350b1800ada7961d353cc4c6002b6935df61cf31d5800ada4d77d87588df6002cdad9874d44c0a9acdada4d77d874d40a7001df61cf30a82304d800002c9935df6bd355002b6a86919f5df3cdaeeada6c77d874d4f37
  | 6, 5, 7 => 0x2eeada7d77d8737d800ada4d789df61d356002e3a85d061d353cd800ada4d77db45bd356002b69361277d35061ab6935df61d644d4747002cdada4d815874d5800ada4d77d873cc436adab59f64d77d873cdc00ada90935df4d4f36002b6935874d502131800bbab69f5873cc4c6bbab69f5df751873cdc00bbacd935df4d4696002b6849df61c2a08d800ada4d8158759d356
  | 6, 5, 8 => 0x2b6a464d8153534d800b524d77d87494d36002b69360b77d874d5adaada4d849df61d357002cdada919f64d77d800b424d77d87494f36002b6935df5b5353cd800b364f935df61d356002b693621460f31a5800b364d77d874d4ef6002b69ca4d921df61d800ada4d77d8734c236002b6a466e77d353cd800ada4d6c5874d44c6002b6935df61d6034dab69f64d77d8734ca17
  | 6, 5, 9 => 0x2b6a45df5c935389ab6935df61d353cc5b7002b6935df6fd353cd800ada4d8d5804d4f36002b6935df61d48261800ada91935df691356002b6935e777d353cd800b364d77d874d40d6002b6935df61d4d4d5800ada1377d874d42a6002c0ada7d935df61d800ada4d77d874a8f3600000bba4877d874d5400ada4d77d994d4f36002e39361277d874d5800ad9353cc691302a6
  | 6, 5, 10 => 0x2dd935df5dd35285ab6935df61d3534cb37ada4d77db161d35161c00ada4d815d661d356002eeb264d77d874d5800ada4d77d874d4a26002b6a467d77d8734d800ada7d935df284696002b6936054d4f31a5ab69f64d77d873cc9c7002b69361e61d183cd800ada9d61d353cc2a6002c9ada4d77daf4d5800ada55935df4d4d36001df61d352842a04d800ada4d77d874b8a16
  | 6, 5, 11 => 0x2a077d874d4f304d800ada4d77daf34c866002b677d874d4af0a9ab6936127c5df61d35700000ada9f935874d56b6935df61d353cc1f7002b693587460f30cd800b36b6935df61d356ada4d77d874d4ef289c00ada4d8b1df3cc8660024d8c1df4d4f304d800a45df4d4f30a8136002b6a464d77d2e3cd800ada4d639353cc4c6ada7d935df61d4a3cdc00b35df61d353a42a6
  | 6, 5, 12 => 0x2b69f64d77d87591800ada4d7c5874d4966002baada4d77d874d5800ada4d77d874d49b6002b69360561d35495800ada4d77d874d4776002b6a821277d874d5800ada4d8b1fd77d356002b6935df588d31a5800ada7d935871303f6002d49361e61d253cd800ada8d77d874d4f36ada4d77d874d4d31cdc00ada4d8c21277d356002b6a461277d350a9800935874d4a1130136
  | 6, 5, 13 => 0xada4d77dc943cf3245c00ada91936124d44c6002b677d874d4390a9800ada4d61d351304b6002b6935874d4af131800ada4d77daf4d4c36002b6a464d77d3534d800a464d4d4f3130136002b69a64d815874d5800bbab6921df61d356002cd935874d4e9131800ada4d61d353584c6b36b6a464d77d35285c00ada6961d3534c4c60024d77d8721813035800b7eb6935df61d356
  | 6, 5, 14 => 0x2b69361e61d35285800b36b6935df701356002b6a1a4d77cf3219800ada4d77d784d4f360024d77d874d4ce04d800ada8d77d3543cf36ada4d77dbe61cf3285c00b264d77d8734c866002b677d873cc2a08d800ada91849fa77d3560027d77d87480f304d800ada4d77d874c4f36002b6935df4d4f31a5800ada4d77cf3094236002b6935df61c86029800b264d77d874d4d26
  | 6, 5, 15 => 0x2b6955df4d4f30a9800ada4d8c9873cc866002b6935874d44c0e5800adddf61d353cc296002b6935df675353cd800ad9df61d002182a6002b6935df6d17b4d5800ada4d77d872183f6002b6a464d7e9df4d5800b51df61d253cc2a600000ada4d81587219400ada7d849df61d206002e6935d661d35285800ada4d8d9fa77d356b02b6a464d77d353cdc00ada4d77d353cc186
  | 6, 6, 0 => 0x2b6a124d77d874d5800b8e4d77d874d4f36ada4d77d8759135285c00002b69f5fa77d875002b6935873cc4c08d800ba24d849df61d356002e6a464d759353cd800ada6677d874d42a6ada53935df61d353cdeb6aa64d77d874d4f37002c99362177d874d5800ada919361e4d4f36002b69f64d7f5df61d800baeb6a864d61d3560024d77d8a4d4f304d800b264d77d874d4c36
  | 6, 6, 1 => 0x2b6935df4d4f31ad800b364d77d351a4136002b69f64d921df61d800b36b6935df5f5356002b677d874d4a10a9800ada55935353cc4c6002b6935df4d4f31a9800ada7d935df61c996002b6935df4d4a1095800ada7d935df61d576002b69f64d77d87401800b264d77d87589356002b6935ed77d874d5800b36b6936355a9356002d493587494f3131ab69f64d77d8737ca17
  | 6, 6, 2 => 0xada4d7c5df61d353cdc00ada649361261d356002eead9df61cf3071800baeb6935df4d4696b4ab6a464d77d353cdc00adaa1936124d4696ada4d77d874d4f31e1c00ada4d77d873cc246002b677d874d4f3125800b264d77daf4d4d36002b6935df715644d5800b3ab6935df61d356002b6a164d77d353cd800ada66935874d44c6002b69464d61d353cd800ada4d77d803cc866
  | 6, 6, 3 => 0xb26b69362177d874d5c00ada4d77d873bc866002b6935874d4a1131800adaa077d874d4f36002eea1a4577d353cdaeeada4d77dc943cf37bbab69f5df61d6a3cdc00ada7d935df6bcf36002f29be4d77d873cd800ada4d8c1df4d4f36002b6a45df4d4f30a9800ada4d8d5d54d4f3600000ada4d815af4d5400bba4d77d874d40a6ada4d77d874d4f322dc00b2eb6a464d77d356
  | 6, 6, 4 => 0x2b6a467d77d3534dab6935df61d35400a17002b6a464d4d4f3131800ada4d77d353ccc76002b6935df714f3219ab6935df61d67528f37ada5d77d874d4f3261eb6936127c5874d4f37002b6935df61c86035800ada9177dbe5c8f36002b6935df61d353a1800ada91935df284866002ee9f64577d873cd800b2ab6935df61d356002b6a464d7c5df4d5ab6935fd77d874d4a17
  | 6, 6, 5 => 0x2b6a464d77d3537d800935df70d873cc136ada4d921df61d35285c00b524d77dc161cf3600000b264d815874d5400ada6977d87588d36002b677d874d4e20a9800b2691935df61d356b36c0935df61d353cdc00ada917e9df4d4f36002e9ada4d77d874d5800b264d77d874d4136002b6936187f5df61d800ada7d935df61ce560024d78d874d4f3041ab6935df61d574d4a17
  | 6, 6, 6 => 0xada4d77daf4d4f3285ecdada4d77d874d41f7002ee9c64577d873cdab695a4d77d874d4f37002b6935fe77d874d5800ada7f9f64d77d876002b6935df61d350e9aeeada91849df61d357bc6b6935df61d353cdc00ada4d77dc84d4f36002b69361277dc361dab69764d849df61d357002b6935df61d622bd800ada4d77d874d4ce6002b69f5df61d203cd800b267d935df61cf36
  | 6, 6, 7 => 0x2d7b264d77d874d5800ada7d935dd61cf36002b6935874f9353cd800ada4d77d8a4d4f36b024d77d874d4f3271c00ada4d7c5874d43960027d9361277d8704d800ada4d61d353884c6002cdada8d77d874d5800ba24d77d874d4f36002eeada4d815874d5adaada4d8d5df4d4f37002b6aa24d61d353cd800ada7d935df61c986002b69360b77d351a5800935df61cd3218136
  | 6, 6, 8 => 0x2b677d35444f30a9ab69f64d77d873cc577002b69f5df701203cd800b26b69360561d356ada4d77d874d4e5285c00ada9177d723cc866002b6935df61d483cd800ada4d77d874d4226002b69e5df61d183cd800bba4577d874d4ef6002b677d87400bf0a9800ada4d77d874d4f26002b69356a4d4f30bd800ada91935df388866002b69364177d873cd800ada879364877d356
  | 6, 6, 9 => 0x2b69f5df61cd30a9800ad9df631874d4f36002b6935df61d353c5800b36b677d870a8236ada4d77d874d4d3271ec9935df61d353cca17002b6a464d801df4d5800b36b6935df4d469600000b264d77d874d5400ada4d77db661cf36002b69a9df61d353cd800ada7d9360577d876002e3a85df61d353cd800ada4d77d352bc956002c7935df61d3534d800ada91935df4d4e36
  | 6, 6, 10 => 0x24d8b1df4d4f304d800ad9df61d3a4d4f36ada4d77d875293534dc00adaada464d4d4f36002b69360561d35349800b527977d87494f360024d77dc943cf304d800ada4d77d87540f36002b6935df6f98734d800b264d77d874d4ef6002cdada4d77d35061800b264d77d874d5186002b6935874fcf3109800ada8d77d353cc696002eeb9a9177d353cd800adaa18b1d04d4f36
  | 6, 6, 11 => 0x2b6935df4d4f31a1800b8ea1935874d4f36002e3b364d77d874d5800002b6931df61d3550024d77d874acf304d800ada7d9358734c4c6002b677d8d4d4f30958009624d77d873cc136002b69362c849df4d5800ada91935df4d4f86002b6935df69187219800adaaf935df4d4f36ada4d77d874d4f3275c00935df6bd3534c136002b69361277dc943d800ada4d8158734c866
  | 6, 6, 12 => 0x2b69ca4d77d873cd800b26b6935df61d356001df61cf32182a04d800ada4d799df4d4f36002b6a464d84935335800ada4d8860561d356002b6a820b77d874d5800ada91935de4d4f36002b69361277d874ad800ada4d815874d4c36002b677cf31a42a08d800ada4d77d87588a16002d4ada4d77dc53cd800ada589361277d876002b69363082ddf4d5800ada4d77d3541c5c6
  | 6, 6, 13 => 0x2b6935df6e5353cd8000024d815874d4135b36b6935f177d874d5c00b764d77d773cc86600286935df4d4f304d800bbab69f5df61ca16ada4d849df61d3529dc00ada91935df588f36002b69360561d624d5800adaa19f5d061cf36002b6849df61c860a9800ada4d77dc361cf36ada5d935df61d353cdc00935df61d3504c0a6ada4d815df61d35285c00ada7977d874d4a16
  | 6, 6, 14 => 0x2b6935df61cd3219800935873cc86130136ada4d77d874d4f3279ee5ada4d77d874d4f37002b6a1a4d849df4d5800935df61d350fc136002bfada4d77d874d5800b8e4d77d353cc6960027d935df61cf304d800ada4d77d874d4e66002b6a467977d353cd800b36b69363077d356002b69de4d77d873cd800b36b6a45df4d42a6002b6935874d4cd0e5800935df61d3534cae6
  | 6, 6, 15 => 0x2b69f5df3cc2a095800ada91935df4d49a6002b69f64d849df61dab69361277d874d4397002eeada919f5df3cd800ada4d87987591356002b6935df731353cd8009363261d353cc136002c0ad9df61d350a9800b9a9b935874d4f36ada7d9362f77d873cdc00ada4d77d874d4a86002cdadaa077d874d5800ada4d815af4d4d36001df61d354002a04d800b364d77d874d4296
  | 6, 7, 0 => 0x2b6935df6b5353cd800ada4d77d874d45d6002cdada9193535131ab69424d849df61d357002b677dbe61cf30a9800ada91935df6c5356002b6935df70d0f3cd800ad9df4d4a11a42a6002b693632849874d5800ada92935df61d356002b6935df6e9353cd800bbacd9f64d77d876002b69361261c86131800ada4d77d864d4f36002c9935df61d774d5800bba4b77d874d4f36
  | 6, 7, 1 => 0x2c99360561d3534d800ada7d61cf31302a6002cdada7d77d87481acdada4e935df61d3570024d77d804d4f304dab6935df61d353cc74700271935df61cf304d800ada4d77da861d356002b69360461d3534d800b02b6935874d44c6002b6935df61d351e9800ada4d849874d4276002b69363d8c9874d5800ada4d7e9df61c866002b6a7666935874d5800ada4d7bddf61d356
  | 6, 7, 2 => 0x2b69f5df6f1873cd800ad9df61d644d42a6002b6a464d815874d5800ada4d849df601356002b6935be61cf3131800adaac935df4d4f36002b69c64d849df61d800b9a4d759873cc866002b69360561d3504d800ad9e561d353cc276002b69361e61cf3219800ada4d4d4a11a44c6002b6935df61d123cd800ad9874d44c0fc2a6002b6935df66d35251800adaa077d353cc696
  | 6, 7, 3 => 0xada4d849df61d35285c00ada4d77d874d4c06002b69361277d874c1800ada4d8a5df61d1d60024d77d874d4ef04daeeada9177d353cca17002b6a8618741873cd800a45df4d4f304c126002b6935df6bd3534d800ada4d77d87519356002b69362c77d353cd800adeb69f5df61cf36002b69f64d815873cd800ada7d77d8737c2a6002b6a764d61d35285800ada4d77dc943cf36
  | 6, 7, 4 => 0x2b6935df4d4f30c9800935df61d3504c0d60024d861df61cf304d800baac9935df61d356002b6935df7150f3cd800ada4d77dc35f4f36002e7ada4d77d874d5800bba4577d874d4d36002b6a7691935353cd800a464d77d35284136002b6935df61d2b3cd800bbab6a45df4d4ef6002b8ada4d77d874d5aeeb364d77d874d4a17002b69624d77d873cd800ada7c935df61cf36
  | 6, 7, 5 => 0x2b69362877d874d5800ada4d849df715356002b69f64d81ddf61d800b3691935df4d4e96002b677d873cc860a9800ada919a5df4d4d36002b693618849df61d800ad9df61d672f42a6002b6935df3cc86095800ada7d9358737c4c6002c9935df61d35131800935df715353cc136002b6935df61d350f9800ada7d77d203cc696002b69358759135131800adaaa935df61cf36
  | 6, 7, 6 => 0x2e9b8e4d77d874d58009361c77d873cc136002eeb367d77d873cd800ada4d77d3544cf36002b6a1a4d77d353cd800b364d77d8758d356002eeb369177d874d5800ada4d7c5df61c866002c9935df61d3534d800ad9fd77d874d42a6002eea0ddf61d353cd800ada91935df4d4af6002b6935df658f31f1800ada4d77d874d40a6b0ab6935df61d353cdc00b264d77d874d42a6
  | 6, 7, 7 => 0x2b69360561d35461800ad9df61d354002a6002b6935873cc86131800ada4d8721277d876002b6a823077d353cd800b264d77d874d4bd6002b6935df61d350fd800ada7d935df61cf36002b6935df4d500095800ada4d61d672f44c6ada4d815874d4f3285c00ada6077d874d4d3600000ada4d815874d5400ada4d909df4d4f36002eeadaa1849874d5800ada4d77dc95f4f36
  | 6, 7, 8 => 0x2b6935df61cdf219800ada4d7f5874d44c6002d4935df61d25285800ada4877d874d42a6002b677d874d50034d800ada4d77d8734c1c6002e69361b61d353cd800ada4d86a1261d356002b69363261d353cd800ada4d77d35314576002b69360561d35471800ada7d935df6d0c56002b677d8755d350a9ab6a864d61d353cc967002b6935df61ca108dacdada4d77d874d4967
  | 6, 7, 9 => 0x2b6935df625353cd800a45df5c9353cc136ada4d77d87588d3285c00ada4d849874d43f6002b6935df725233cd800b764d8bddf4d4f36002b69564d77d35285aefada4d77d874d4f37002b6a464d77cf308dab69f64d911df61cf37ada919f64d77cf3285c00b0e4d77d874d4d36002b6935df689874d5800002c9935df4d469500291935df4d4e204d800ada91935df4d4396
  | 6, 7, 10 => 0x2b6a461277d724d5800ada4d77d874d4206002b6935df61d67475800b36b6935df70d876002b6935df61d093cdab6935df61d3534c577b36b69764d77d874d5c00ad9df4d4fd0a8256002b6935874f4f3131800ad9df6bd353cc2a6002b69358755d35131800b5291935df494f36002cdada72935df61d800ada4d83ddf61d356002b6935874d500131800935df61d393cc0e6
  | 6, 7, 11 => 0xada4d77d874d4f3285c00ada4d77d874c0f36ada6c9362177d873cdc00b367d935df61c136002b6935df63d353cd800ada9199a4d77d356002b69f64d77dc03cd800ada8d77dc361cf36002b6936324d50f3cd800ad9df61d353fc2a6002b69364861d35131800ada4d7d9874d4f36002b6935df601353cdaeeb4a4d77d874d4f37002d4ada4d879873cd800ada71935df61cf36
  | 6, 7, 12 => 0xada4d77d9a61d353cdee6ada4d77d7d4d4f37002ebada7d935df61d800ada4d77d874d4ef6002b69f64d77d873c1aebada4d77d874d4397002b69360d77d874d5800adaa19f64d8498760024d77da461d3504d800ada4d8d5df4acf36002b6a45df4d4f3049800ad9df61d353942a6adaa19361261d350e5eb6a464d77d353ccb37002b6935af4d4f31318009360561d3534c136
  | 6, 7, 13 => 0x2b69f64d8d56a3cd800ada4d77d874d40d6002b69361877d873cd800ada4d77dc33cc696ada91935df4d4f31cdc00bba4561d353cc4c60024d77d874d413045800ada4d77d874d5046002b6a464d77d35285800b25df61d353cc2a6ada9a935df755353cdee4ada4d77d874d4f37002c9935df6bd874d5800ada7d961df61cf36002c9ada4d77d351a5800ada4d61d35404f36
  | 6, 7, 14 => 0x2b6935df34c861a5800ad9df5ad353cc2a6b36b69f64d77d87029c00ada4d849df61d2e6002b677d873cc2a071800935df61d352f8136002cd935df61d3529d8009f64d77cf31a4136002b677d874d4980a9800ada7d935df5f4f36002b6a1e4d77d353cd800ada4d61d353944c60024d77d874b8f304dab6a527d935df61cf37002b6935df715353cd800ada4d815875dd356
  | 6, 7, 15 => 0x2c9935df61d3532d800ada4d77d873cc876002ebada4d77d804d5800ad9df61cf32fc2a6002b6935df61d4c4d5ab6935df701353cca17002b6a85d061d3534d800ada7d9361277c696002c9935874d4f3131800ad9df61d3534c986002b6935df61d35379800ada4d77d353cc596002b6a464d825df4d5800ada4d77d943cc866002b6935df655873cd800849df61d350a8136
  | 6, 8, 0 => 0x2ebada4d77d874c1800ada4d61d352604c6adaa19361261d35285c00ada4d77d874d4f76002b6935df61d494d5800935df61d3534c136002b69361261ccd219800ada7b935df61cf36002dd9361277d774d5800b36b69362c77d356ada5e935df61d353cdc00ada4d90d874d4f36002b69361c77d873cd800ada4d77d87528926002b69e5df61d644d5800b36b6935df7250f6
  | 6, 8, 1 => 0xada7e935df61d353cdc00ada4d8b5874d4f36002b6935df61d664b9800b36b6935df61d2b6002b677d3534c2a095800ada4d77d8734c936002b693612769874d5800ada0577d874d42a60024d849874d44c04d800bbab6a45df4d4d36002cdada58935df61d800ada4d8ba1261d356002b6abea077d353cdab69362f77d874d4d37002b6935873cc4c071aebada4d77d874d4a17
  | 6, 8, 2 => 0x2cdad9df61c860a9800adab0935d54d4f36002b6935df61d08219800ada5261d353cc486002b6935df61d353f5800ada4d77d87468f36002b6a929d935874d5800ada91935df4d4a96ada4d77d874d4f32c1c00ada4d77d873e41c6002b6935df61cdf071800ada4d849db61d3560024d77d874d4f3141800ada7d9360b77d876002b6a464d77d35389800ada7d77d874c8f36
  | 6, 8, 3 => 0x2b6935f977d874d5800ada4d77d353cc266002b69360561d35131800ada8d77d6a4d4f36002b69d64d77d873cd800ada7d77d873cc006002b69361e61d0f3cd800ada4d88587460d36ada4d77d7d4d4f3285ec0ada4d849df61d357002eaada4d815874d5800bbab677d353cc186002b69b5df61d353cd800ada7977d873cc8660024d7e9df61d3504d800ada9177d724d4f36
  | 6, 8, 4 => 0x2b69360561d350ed800ada4d87a1261d356002b6935df6c587219800ada4d77d2b3cc696002b6a667977d353cd800ada4d815874d42a6002b69624d77cf31a5800ad9df61d263cc2a6002b6935874d4f30c1800b36b6a1a4d77d356002b661d3534c4c0a9800ada57935df61cf360024d77d874d4f302d800ada4d77d353cc6760024d879874d4f304d800ada4d77d35414f36
  | 6, 8, 5 => 0x2b6935df691874d5800b36b69363261d3560024d77d874d4d534d800ada8d9f5df61cf360024d77d874d413031800ada4d77d353cc316002b69360561d3534d800af64d77d873cc8360024d77d351a413035800b36b6935872184c6002f3a0e4d77d353cd800ada4d77d874d4096002e693612759874d5800b264d77d874d4866ada7d935df61cf307dc00b36b69f64d77d876
  | 6, 8, 6 => 0x2b6a467d935df34dab6935df65d874d4f37002b6935df6bd623cdab6935fd77d874d43c7ada4d82ddf61d35285c00ada4d77d351a40a6002b6935df61d35045800b8e4d8b1df4d4f36002c9935df61d35335800b424d77d774d4f36002b69360561d352f5800ada4d77d874d4f46002b6935df61cd9219800bba6f77d874d4f36002b6a363261d353cd800ad9df3cc861a42a6
  | 6, 8, 7 => 0x2b6935df4d4690fd800ada7d935df3cc696002b69361277d35095800baab6935df61d356b4ab69361277d874d5c00002b6936054d4695001df61d353cc2a04d800ada4d77d874b8f36002b6935df4d4f311d800ada4d815fa61d356002b6935df735874d5800ada4d77d874d45b60024d77d353cc2504dab6935df665353cca17002b6741874d4f3051800b264d77d3534c696
  | 6, 8, 8 => 0x2dd935df5dd353cd800935df61ca1218136002b69f64d77cf3061800bbacd77d874d42a6002b6936324d4f31a5800935f177d874d4136ada69975df61d353cdc00ad9df4d5001a42a6002b6849df61d350a9800ada4d3cc861a44c6002b6935df61d343cd800ad9df61d353ec2a6002e6a81df61d353cd800b36b6935df601356002b6935df61d352f9800b36b69c64d77d876
  | 6, 8, 9 => 0xb264d77d875e9356002b6935874d4f305d800b4ab69362161cf36002b6935df4d4f31f9800ada9d935873cc866
  | 7, 0, 0 => 0x2b69364577d873cc867002b6935df5c9353cc697002b6a464d77d674d4f37002b6935df61d35460d3700000ada4d849874d44c6002b69361277d874d5207002b6935df61d353cc6d7ada4d77d874d4f334ca18002b69361277d873cc86700000ada4d77d874d4d3600000935874d4f3130136002b6935df61d6f4d4f37002b6935df61d25460f370024d77d874d5203cc137ada4d77d874d4f32842a8002cdada4d77d874d4a17
  | 7, 0, 1 => 0xb9a4d759874d4f36002b6935df61d4a4d4a1700000ada4d879874d4f36002ddada4d77d774d4f37002b6935df61d353cc797002b6935df4d4f3284697002b6935df725873cc86700000ada4d7e9df61d356002b6935df61d352849c7002b69363077d874d4f37002b6a45df61d353cc2a7002b677d874d4f30a8137002c0ada4d77d874d4f37002cdada4d8d5df61d357ada4d77d874d4f32f4a18002cdada91935df4d4f37
  | 7, 0, 2 => 0x2b69a64d77d874d4a17002b69f66f935df61cf37bbab6935df61d6a4d4f38002b69f64d77d873ccdf7002b6935df4d5073cc697002b6935df61d644d4f37002b6935df61d35494a17002b6a464d77dd64d4f37002cdada4d77d874d4c57002b6935874d4f31303f7002b69363577d353cc697002b6935df741874d4f37002b6a464d61d353cc4c7002b6935874d4f3130137002b6935df61d353cc667002b6935df759874d4a17
  | 7, 0, 3 => 0xada4d7c5df61d353cca18002b6935df4d4f331469700000ada4d7c5df61d3560024d77d874d4f304c0f7002b6a4669935df4d4f37002e6ada4d759874d4f37002b677d874d5183cc2a7002b6935df61d754d4f37002b6a464d77d35494f3700000ad9df61d353cc2a6002b6935df61d774d4d37002ee9364577d874d4f37002b69624d77d873cc867002b6935df61d353cc64700000ada4d77d353cc256002d2ada4d77d874d4f37
  | 7, 0, 4 => 0xada91935df3cc866002b6935874d5183cc4c7002cdada4d77d874d4697002c8ada4d77d874d4f37002b69824d77d874d4f37002b6935fd77d874d4f370024d77d874d4f33a4137002b677d874d4f30a82370024d78ddf61d353cc137ada4d77db461d353cc57800000ada4d61d353cc4c6002b6935df751874d4f37002b6935df61d7b4d4f37002b6935df61d35480f3700000ada4d77d87284866002b6935df61d673ccbd7
  | 7, 0, 5 => 0x2b6935df61d3534c4c7002ddada4d77d873cc867bbab6935df725874d4f38002b69f64d77d873cccd7002b69364877d874d4f37002b6a864d77d873cc867002b6935df4d4f31a45f7002d4ada4d77dc961cf37002b6935df61d574d4f37002b6935df61d35400f37002b6935df61d353ccc27002b69f64d77d873cc867002b69361277d874d4e97002b6935df61d353cc2f700000ada4d77d874d4df6002b6935df61d353ccca7
  | 7, 0, 6 => 0xada4d77d874d4f3334a18002b6935875dd353cc4c7002b6935df61d353cce570024d77db461d353cc137002b6935df61d3534cbd7002b6935df61d4e4d4f37002b6935df73d874d4f37002b6a85df741874d4f37002b69361277d875a9357ada4d77d874d4f32848680024d77d875a9353cc137002b677d875dd353cc2a7002b6935df61d3534c2a7002b6935df70135480f37002b6935df61d5e4d4f37002b6935df61d3547cf37
  | 7, 0, 7 => 0x2b69f5df61d35480f37002b6935df61d353cccc70024d849df61d353cc137002eeada4d77d874d4a17ada4d77d874d4f328496800000ada4d849874d4cd6002b6a864d741874d4f37002f0ada4d77d874d4f37002cdada4d77dd061d357002b6935df61d353cc987002b6935df61d353cc0f7b9ad4ada4d77d874d4f38002b6935df61d353cc727002b6935df66d874d4f3700000ada4d77d3534c696002b69361277db461d357
  | 7, 0, 8 => 0x2b6935df4d4f30a8257002b6935df7258743cf37002b693645849df61d357002eeada91935df4d4f37002b69f64d77d873cc1c7002b6935df61d4b4d4f37002b677d874d4f31302a700000ada4d77d87588f36002b69361277d874d51d70024d915df61d353cc137002d4ada7d935df61cf37002dbada4d77d874d4f37002b69362177d87460f37002b6935df61d353cce97002b6a864d77d874d4e57002b6935e377d874d4f37
  | 7, 0, 9 => 0x2cdada4d77d873cc867002b6935df61d673cc867002b69361277dc961d35700000bbab69f5df61cf36002b6935df741353cc697002b677d874d4f334c2a7002b6935e577d874d4f37002b6935df6bd874d4d37ada5d935df61d353cca18002b6935df61d844d4f37002b6935df4d4f31a4667002b69362c77d874d4f37002b69360577d874d4f370024d77dc961d353cc13700000ada7977d874d4f3600000b36b677d874d42a6
  | 7, 0, 10 => 0x2b6935df61d3534ccb700000ad9df4d4f31a42a6b52b6935df61d353cca18002b6935df6f1874d4f37002b6935874d4f334c4c7002b6935df61d6a4d4f37002b6935df4d4f31a4647002b69364a77d874d4f37002b6a6e4d77d874d4f37002b6935874d4f31302a700000b36b6935874d44c6002cdada4d77d875ed357002cdada4d77d874d5207002b6ac24d77d874d4f3700000ada4d77db161d356002b677d874d4f32f42a7
  | 7, 0, 11 => 0x2b6935df739874d4f37002cdada4d921df61d357002b6935df61d644d5257002b6935df61d514d4f37002e6ada7d935df61cf37002b6935df61d353ccbb7002b6935df6d1874d4f37002b69362177d874d4a17002b6935df61d35454f37002b6935874d4f32f44c7002b6935eb77d874d4f37002b6a1a4d77d874d4f37002b6935df659874d4f37002e3935df741874d4f37002b6935f877d874d4f37002b7ada4d77d874d4f37
  | 7, 0, 12 => 0x2e6ada4d77d804d4f37002b69f64d77d8743cf3700000b364d77d874d4e96002b6935df61d253cc867002eeb364d77d874d4f3700000ada6977d874d4d36002b6935df61d35474f37002b69361277d874d4f37002b6935df70d874d4f3700000ada9d935874d4f3600000935df61d35284136002b6935df759873cc867002b6a464d885df4d4f37b9ab6935df61d3543cf3800000ada4d4d4f31a44c6002b6935df4d5203cc697
  | 7, 0, 13 => 0x2b69f64d77d875c8f37b9ab6935df61d353cca18002b69f64d849df61d357002b6935df6c5875dd357002b69361577d874d4f37002b6a6a91935df4d4f3700000ada919361277d356002b6935df61d353cc927002b6935df61d3534c867002b69a64d77d873cc867002e6ada4d885874d4f3700000ada4d77d874d4af60027d935df61d353cc137002b69364577d874d4f37002b6935df61d804d4f3700000a464d77d353cc136
  | 7, 0, 14 => 0x2b6935df715874d4f37002b69363577d6a4d4f37002f0b36b6935df61d357002ddada4d849df61d357002b69f64d77d873cca1700000ada4d77d874d4396002b6a464d77d874d4a17002dd935df61d353cc137002b6935df61d35284137002b6935df61d524d4f37002b6a864d849df61d357002b6935df61d3534ccd7002b6935df725874d4f37002a1935df61d353cc137002b6935df61d35488f37002b6935e877d874d4f37
  | 7, 0, 15 => 0x2b677d874d4f30a829700000ada66935df61d356002b6935df61d3545cf37002b693612829df61d357002b6935df61d623ccd37002b693629849df61d357002b69f64d8d5df61cf3700000ada55935df4d4f36002ebada4d849df61d357002b6935df7253543cf37ada4d77d874d50f3cca1800000b524d77d87494f36002b6a464d77d353cc137002b69361b77d874d4f37002cdada4d77d874d4e9700000ada4d77d873cc236
  | 7, 1, 0 => 0x2b6935df61d35460a17002b6935df6d1353ccc57002b6935df74d874d4f37002b6935df61d353cc737002bdada4d77d873cc86700000ada4d77d874d4a16002c6ada4d77d874d4f37002b677d874d4f32182a7002b6a464d77d874d4e27002b6935874d4f3130457002b6935df4d4f33a4697002b6935df61d353ccb37002b6935df61d354acf37002f3ada4d77d874d4f37002b69624d77d874d4f37ada4d77d875c9353cca18
  | 7, 1, 1 => 0x2b6a864d77d874d4f37002b6935df61d3b4d4f37002b6935df61d353cc947002cdada4d77db461d357002b6a464d77d35460f37ada4d8d5df61d353cca18002b6935874d4f32184c7002b69f64d77d874d4f37002d4ada4d77d874d4d3700000ada91935df4d4f36002d0ada4d77d874d4f37002b677d874d4f33342a7002cdada4d77d875a9357002b69f64d77d873ccc57002d4ada4d77d87494f37002b6a45df61d724d4f37
  | 7, 1, 2 => 0x2b6a864d849874d4f37002cdada4d849df61d357002e6ada4d77d874b8f37002b69c64d77d874d4f37002eeada4d77d873cc867002b6935df61d353cc007002b69361277d8759d35700000ada4d77d874d4e26002cd935df61d353cc137002ddada4d77d874d4f37002b6935df5a9353cc6970024d77d8759d353cc137002f2ada7d935df61cf37002b6935874d4f33344c7002b6935df755874d4f37002b6935df61d354c8f37
  | 7, 1, 3 => 0x2b6a4e91935df4d4f37002b6935df61d353cc217002dd935df61d774d4f37002b6935df61d774d4a17002b6a364d77d874d4f37002b69360a77d874d4f37002b6935df679874d4f37002b69362977d874d4f37002cdada4d915df61d357002b6935df6ad874d4f37002b6935df61d353cc4a7002b69f64d77d873cc697002b6935df61d353cc2e7002b6935df6d1353cc697ada4d77d874d4f3314a18002ebada4d77d874d4f37
  | 7, 1, 4 => 0x2b69362c77dd04d4f3700000ada7d935df61cd36002b6935df61cf30a8237002b69361277dd661d357002b69364577d353cc697002d4ad9df61d353cc2a70024d77dd661d353cc137002b6a464d77d774d4f37002b69361277d353cc697002b69361877d874d4f37002e2ada4d77d874d4f37b36b6935df61d353cc0a8002e6ada4d77d874d4d37002cdada4d77dc961d357002b6935df61d353ccb97002b6935df61d3534caf7
  | 7, 1, 5 => 0x2b69a24d77d874d4f37002b69362177d873cc86700269935df61d353cc137002b69361277d874d5257002d4ada4d61d353cc4c7002b69360b77d874d4f37002b6935df61d744d4f37002b6935df61d3543cd37002b6935df61d353cc047002b6935df725353cc697002b69361c77d874d4f37ada4d77d874d4f3284698002b6935e877d353cc6970024d77d874d5253cc137002b6a4683935df4d4f37002b6935df61d2543cf37
  | 7, 1, 6 => 0x2b6935df61d353cc257002b6a464d77d353cc4c7002b6935df61d3534ca17002b69f64d77dd061cf3700000ada4d849df61c866002b6935874d4f3130487002cdada4d77d874d4f37002b6935df61d352842a7002b6935df61d674d4f3700000935df61cf3218136002b6935df61d353ccc47002ddada4d8d5df4d4f37002b6935df61d352844c7002b6935df61d724d4d37002b69a64d849df61d3570024d77d874d4f304c0e7
  | 7, 1, 7 => 0xada7d77d873cc2a6002b6935df61d353cc9c7002b69363577d874d4d37b02b6935df61d353cca1800000b02b6935df61d356002b6a464d77d353ccd37002b6a824d77d874d4f37002b6935df61d3540cf37002cdada7d935df61d357002b6935df61d352f4a17002b6a464d77d353cc2a700000b36b6a464d77d356002b6935df61cf3218837002e6ad9df61d353cc2a7002b6a964d849df61d357002b6935df61d35490f37
  | 7, 1, 8 => 0x2b6935df61d354b8f37002f4ada4d77d874d4f37002b6935df759874d4f37002ddb36b6935df61d357002b6a464d77d873cc867002b677d874d50f3cc2a7002b6935df61d4a4d4f37002b69b24d77d874d4f37002b6935df61cf321813700000ada4d77dbe61cf36002b6a464d77d353ccbd7002b6935df6ed874d4f37002e6ada4d61d353cc4c7002cdadaa1935df61d357002b69f64d77d875d4f3700000ada4d77d35284696
  | 7, 1, 9 => 0x2d4ada4d885df61cf37002b6935874d50f3cc4c7002b6a864d77d353cc69700000ada7d935df61cdf6002b6935df61d35494f37002b6935df61d3534cc5700000ada4d77d87591356002b677d875c9353cc2a7002b6935df61d353cc427002ebb36b6935df61d35700000ada4d61d351303f600000ada7d935873cc4c6002b69f64d77dd461cf37ada4d77dd061d353cca18002b69f64d77d87480f37002b69f64d77d353cc697
  | 7, 1, 10 => 0xada4d77d873cc866002b6935df61d704d4f3700000ada4d77d8759cbd6002b6935f177d874d4a17002b694a4d61d353cc4c7002b6935875c9353cc4c7bbab69362177d874d4f38002b677d874d4f32842a7002ddada4d77d353cc697002b6935df61d353cc0e7002b6935df6a5874d4f37002b69361877dd061cf37002b69a64d77d874d4f37002b69964d77d874d4f37002bcada4d77d874d4f37002b69924d77d874d4f37
  | 7, 1, 11 => 0x2b69363561d353cc4c7002b6a024d77d874d4f3700000ada4d77d8755d35600000ada4d77d874d5006002b6935df61d3534c697002eeada4d849df61d357002b6935df61d353cc5c7002b698a4d77d874d4f3700000ada4d7f5df61d356002b6935874d4f32844c7002ee935df61d353cc137ada4d77d874d5203cca18002b6935df61d183cc867002b68d5df61d353cc2a7002b6a964d77d874d4f37002b6935df61cf32187f7
  | 7, 1, 12 => 0x2b6935874d4f33144c70024d77d874e5353cc137002b69360b77dd661d357002b69f64d77d873cce9700000bba4577d874d4f36002bdada4d77d874d4f3700000ada4d77daf4d4f36002cdada4d77d8759d357002b6935df61d353cc8f7002b69359161d353cc4c7002b677d874d4f33142a7ada4d8d5df61d353cc2f8002b6935df61d353cc917002b6935df61d574d5187002b677d8d61d353cc2a700000ada4d921df61d356
  | 7, 1, 13 => 0xada4d77d9b61d353cca18002cdada4d77d353cc697002b6a464d77d353cc86700000b264d77d874d4f36002d3ada4d77d874d4f37002bbada4d77d874d4f37002b693621849df61d357002b6935df61d35334a17002b6935df59d353cc697002b6935df61d353ccbc700000ada4d77d874d4e560024d885df61d353cc137002b6935df61d773cc867ada4d77d874d4f3334b38002b69362177d8743cf37002b6935df61d35284867
  | 7, 1, 14 => 0xbbab6935df61d35460f38002cdada4d77d874d5257002b69f64d77d875a8f37ada4d77d874d4f33a4a18002b6935df741874d4d37002eeada4d77d874d4f37002eeada4577d874d4f37000009361277d874d4136002b6935df61d35284967ada4d77d874d4f328498800000ada4d77d873cc1c600000ada4d77d874d4986002b6a464d77d353cccd7002cdada4d77dd661d357002b677d874d4f31a42a7002b6935874fd353cc4c7
  | 7, 1, 15 => 0x2b6935df61cf32184c7002b6935df6e1874d4f3700000ad9df61d3534c2a6002b69764d77d874d4a1700000ada4d815df61d356002c9ada4d77d874d4f37002b6935df759353cc697002b6935df61d353cc577002d8ada4d77d874d4f37002b69f64d77db461cf37ada69935df61d353cc1f8002cdada69935df61d357002b6935df61d35458f37002b6935874d4f31a44c7002b6935df61d5a4d4f37002b6935df61d35430f37
  | 7, 2, 0 => 0xada4d849df61d353cc398002b6935df61d353cc277002b6a464d849df61d357002bcada4d77d353cc697002b6935df61cf334c867002b69361277d874d4137002b6935df6c9874d4f37002b6935df61d353ccba7002b6935df4d5253cc697002b6935df61d353ccd27002b6935df61cf32182a700000b36b6935df61c86600291935df61d353cc137002b6935df61d353cc8a7002b6935df61d353ccd07002b69363277d874d4f37
  | 7, 2, 1 => 0xada4d77db461d353cca18002b69362177d874d4f37002b6935df61d353ccc37002b6935df61d354002a7002b69f64d915df61cf37002b6935df61d394d4f37002b6935df61cf32f4867002b6935df7256a4d4f37002d4ada4d77d874d4a17ada4d77d875a9353cca18b9ab6935df725874d4f3800000ada4d61d3534c4c6002b6a1a4d915df4d4f37002b6935df61d35480d37002b69f64d849df61cf37002b69a64d77d353cc697
  | 7, 2, 2 => 0x2b6935df6bd353ccd3700000bbab6a45df4d4f36002b69564d77d874d4f37002b69362f77d874d4f37002b69c64d915df61cf37002b6a81df759874d4f3700000935df61d353cc136002b6935df4d4f31a45c7002b69363077dd64d4f37ada4d77dc961d353cc528002b6935df61d624d4f3700000adaa1741874d4f36002b677dd061d353cc2a7002b69f64d77dc961cf3700000ada4d77cf3218696002d4ada91935df4d4f37
  | 7, 2, 3 => 0x2eeadaa177d874d4f370024d77d874d4f304c0d7ada4d915df61d353cca18002b6935df61d353cc837002b69361277d874d5187002b6935df61d353ccb8700000bbacd935df61d356002b6935d061d353cc4c7002eeada7d77d874d4f370024f935df61d353cc137ada4d849df61d353cca1800000ad9df4d4f30a8256002b6a6a4d77d874d4f37002b6935df61d353cc70700000ada4d849df61d3560024d77d874d5183cc137
  | 7, 2, 4 => 0x2b6935df61d353cc3f700000ada7d935df61ca1600000ada4d815874d4f36002b6a464d77d874d4f37002b6935df61d353cc4e7002e6ada91935df4d4f37002b6935df61d353cc137002c9935df61d353ccd3700000ad9874d4f31302a6002b6935df61d353cc0a7002b677d874d5203cc2a7002b69361a77d874d4f37ada4d77dc961d353cca1800000ada4d88587460f36002e6ada4d77d874d4a17ada4d77d874d4f3284928
  | 7, 2, 5 => 0x2b6935df61d724d4a17002d8b36b6935df61d357002b6935df61d714d4f3700000ada4d77d87588d36b9addada4d77d874d4f380024d77d875dd353cc137ada4d885df61d353cc338002b6935df691875a935700000ada919f64d77cf36002b6935df61d353a4d37002b6935df61d3543ca17002b6935874d5203cc4c7002ddada4d77d874acf37002eeb36b6935df61d357002b677d874d5003cc2a7002b6935df61d694d4f37
  | 7, 2, 6 => 0x2b6935df61d353ccef7002b6935df61d353cc517002b69ba4d77d874d4f37002b6935df61d35460f3700000ada4d77db44d4c56002b6935df61d353cc7f700000ada4d77d874d4f36adaa1935df61d3543cf38002b6a464d77d724d4f37002ddada7d935df61cf37002eeada4d77d353cc697002b6935df61d0b3cc867002b69360577d874d4d37002b6a867d935df61cf37002b69361277d875dd357002b6a464d77d3543cf37
  | 7, 2, 7 => 0xadaa1935df61d353cca18002b6935df61d3534cbb7002d4935df61d35494f37002b6935df6d1874d4d37ada4d77d874d4f3284948002b6935df61cf3334867002b6935df61d353cc237002cdada4d885df61d357002b69363577d874d4a17ada7d935df61d353cca18002b6935df61d353cc0d7002b69364477d874d4f37002b6a464d77d353cca17002b6935df61d6a4d4d37002b69364b77d874d4f37002b693e4d77d874d4f37
  | 7, 2, 8 => 0x2b69361277d874d42a70024d77d874d4f334c137002ddada4d77dc94d4f370024d77d874d4f30a813700000b364d77d874d4136b76b6935df61d353cca18002b69361277d874d44c7002b6935df76d874d4f37ada7d9363577d874d4f38002b677d874d4f33a42a700000ada4d77dc04d4f36002b6a464d8d5df4d4f37002b6935df769874d4f370024d77d874d4f3130137002b69362e77d874d4f37002b6935df61d35438f37
  | 7, 2, 9 => 0x2b69364577d874d4d3700000ada4d8d56a4d4f36002b6a464d77d353cce27002e6ada4d8d5874d4f37002b6795df61d353cc2a70024d77d874d4f32f4137002b6aae4d77d874d4f37002b6935874d4f33a44c7002b69361277d874d4d37002b69363e849df61d357002b69362177d353cc697002b6a464d77d3548cf37002b6a4e4d77d874d4f37002b6935df61d35314a1700000baeb6935df61d35600000adaa19361261d356
  | 7, 2, 10 => 0x2b69361677d874d4f37002cdada4d77d874d4137002b677d875a9353cc2a700000ada4d849df4d4696002b6935df61d35478f37002b69564d77d353cc697002b6935df725874d4d37002b6936127e9df61d357002cdada4d77d874d40a700000935df4d4f31a413600000ada4d77d7d4d4f36002e6935df759874d4f37002b6a464d77d353ccc57002b69361e77d874d4f37002b69361277d874d4bd7002b6935df61d774d4f37
  | 7, 2, 11 => 0xada4d82ddf61d356002b6935875a9353cc4c7002b6935df61d354a4f37002b6935df61d35284697002d4ada4d77d873cc867002b6935df691874d4f37002b6935df5dd3543cf37002b677db461d353cc2a7002b69360561d353ccd37002cdada7d935df61cf37002b6935df6d5874d4f37002b7ad9df61d353cc2a7002b69f64d77d8759cf37002cdada91935df61d357002b6935df61d353cc337002b6a0e4d77d874d4f37
  | 7, 2, 12 => 0x2b69363e77d874d4f3700000ada8d77d874d4f36b36b6935df61d353cca18002b6935df61d353cc1f7002b6935df61d353cc2a700000b36b6935df61d356002b6915df61d353cc2a7ada4d77d8759d353cca18002b69f64d77dd661cf37002b6935df61d444d4f37002b6935df61d353cc4c7002b6a464d77d353cc187002b6849df61d353cc2a7002b6935b461d353cc4c7002b6a464d77d353cc697002b6935df4d4f31a4137
  | 7, 2, 13 => 0xada4d77d353cc696002b6935fa77d874d4f37ada4d77d874d4f32849c8002b69f64d77d874d4d37002e6ada4d77d873cc867002c0ada4d77d874d4a17002b69f669935df61cf37002b69364561d353cc4c700000ada91935df4d4d36002b6935df61d353ccbd7002b6935df6f9875c8f37002b69f64d77d87494f37002b69361261d353cc4c7002b677dc961d353cc2a7002cdada4d77d874d5187002b6935df61d353ccd37
  | 7, 2, 14 => 0x2b6a464d77dd04d4f37ada4d77d874d5253cca180024d77d874d4f321813700000b8e4d77d874d4f36002b6935df61d0f3cc867002daada4d77d874d4f37002b6935df741874d4a17002ddada4d77d874d4d37ada4d77dd661d353cca18ada4d77d87529353cca18002b6935df4d5183cc69700000ada4d77d353cc186002b6a864d77d874d4d37002b6935c961d353cc4c700000ad9df61cf30a8236002b6935df61d353ccd17
  | 7, 2, 15 => 0x2b6935df61d654d4f37002b6935f177d874d4f37002b69361c77dd661cf37002b69361277d874d4cd7002b6935df71535494f37002eeb9a4d77d874d4f37002b6935df61d684d4f370024d77d874d4f3334137002b6a35df61d774d4f37002b6935df6bd874d4f3700000ad9df61d352842a6002b6a027d935df61cf37002b6935df61d723cc867002cdada4d77d875dd357ada69935df61d353cca18002b69361277d874d4867
  | 7, 3, 0 => 0x2b6935df61d353ccdf7002b6a85df61d353cc2a7002cdada4d77d874d5297002b677d874ed353cc2a7002b6935df61d353cccb7002e3ada4d77d874d4f37002b6935df5dd353cc697002b6935df6f9874d4f3700000ada4d61d352844c6002b6935df61d35480a1700000adaa077d874d4f36002b69f5df61d353cc2a7ada4d77d874d50f3cc91800000ada4d8c1df4d4f36002b6935df61cf328486700000ada9177d353cc2a6
  | 7, 3, 1 => 0x2cdada4d77d874d42a70024d77d874d4f304c107002b6935df61d3542cf37002b6935df61d353cc457002b6a864d61d353cc4c7002cdada4d77d874d44c7002b69f64d77d874d4df700000ada7d77d87480f36002ddad9df61d353cc2a7002b69f64d61d353cc4c700000ada91935353cc4c6002b69be4d77d874d4f37002b6935df61d353cc147002b6a464d77d35480f37002b69363577d873cc867002b6935df61d353cc067
  | 7, 3, 2 => 0x24d77d874d4f63cc137002ecada4d77d874d4f37002cdada4d77d874d4bd7002b6935df61d353cc867002b6935df61d674d4bd7002d4935df61d353cc137002b6935df61cf32187c7002b6935df61cf3218817002eeada7d935df61cf37002b6935df61cf3314867002b677d874d4f30a8217002cdada4d77d874d4d37002ddada4d61d353cc4c7002b6935df61d674d4d37002b69e64d77d874d4f37002b6935df61d353cc297
  | 7, 3, 3 => 0x2b6935df759874d4d37002b6935df67d874d4f37002b6935df765874d4f37002b6935df4d4f334c697002b6935df66d874d4a17002c4ada4d77d874d4f37002b6935df4d4f31a42a700000b36b6935df4d469600000002c9935df61d355002b6935df61d353cccd7002b6a764d77d874d4f37002b6935df511353cc697002b6935df4d4f31a44c7002d4ada4d849df61d357bbab6935df61d3543cf38002b6935874d4f31304a7
  | 7, 3, 4 => 0x2b677d8759d353cc2a7002b6a464d77d353cce97002e6935df61d353cc137002b69f64d885df61cf37002b6935df61d353cc8d7002b6935df61d35494d37002b6a764d915874d4f37002eeada4d77d874d4ef7002b6935df61cf3218697002b6935df61d353a4a17bbab6935df61d353cca180024d77d874d4f304c127002b69361261d353cccd7002b6935df61d353cc967002b6935df4d4f32f4697002b6935df61d35284987
  | 7, 3, 5 => 0x2b69361277d874d4397002b6935df6c5874d4f3700000ada4d77d8734c866002b69358759d353cc4c7000009f64d77d873cc136002b6935df61d353cc107002b677d874d4f30a8257002b6935df61d634d4f37002eeada9177d874d4f37002e6ada4d849df61d35700000ada4d77dc361cf36002b69764d77d874d4f37002cdad9df61d353cc2a7bbab69363577d874d4f38002b69a64d77d874d4d3700000b26b6935df61d356
  | 7, 3, 6 => 0x2b677dd661d353cc2a7002b6935df6d1874d4a17ada4d885df61d353cca18002b6935df61d353cc1c7002b6935df61d353d8f37002b6935df72587460f37002b6ac291935df4d4f37002b69361277d874d50f7002e1ada4d77d874d4f37002d4ada4d77d874d4f370024d77d874d50f3cc137002b6935df61d6a4d4a17002b6a6a7d935df61cf37002b69361e61d35494f3700000ada7d9361277d876002cdada4d61d353cc4c7
  | 7, 3, 7 => 0xada4d8b1df4d4f360024d77d874d4f3284137002b6a467d935df61cf37002b6935df61d353cc487002b699a4d915df61d357002b677d874d5253cc2a7002b6935df61d353ccec700000ada4d77dc943cf36002b69f64d77d873cc137002b6a464d77db44d4f37002b69361277d875c9357002b6935df61cf3218797002b6935df61d353cc6270024d77d875c9353cc137002b6a464d77d6a4d4f37002b6935874d5033cc4c7
  | 7, 3, 8 => 0x2b69364977d874d4f37002b69364577d874d4a17002cdada4d77d874d4867002cd935df61d353cce97002b6935874d4f313042700000ada4d77d874acf36002b6935fd77dd061d357002b69a5df61d353ccd3700000ada58935df61cf36002b6935df70d875dcf37002b6935df61d353cc127002b69361277d874d4a1700000ada4d77daf4d4d36002b69a5df61d353cc2a7002b6935df741873cc867002b6935d661d353cc4c7
  | 7, 3, 9 => 0x2cdada4d77d874d4cd7002b6935df725874d4a17002b693635849df61d357002b6935df61d353cca77002b69a64d61d353cc4c7002b6935df61d5c4d4f37002e6ada4d77d874d4f3700000ad9df61cf32182a6002b6935df771874d4f37002b6a464d849df4d4f370024d8d5df61d353cc137002b6935df61d35284927002b6935874d5253cc4c7002b6935df61d353ccaf7002b6935df61d353cc07700000935df61d3504c0d6
  | 7, 3, 10 => 0x2b6935df4d4f321869700000ada4d77d874d43f60024d77d8b61d353cc13700000ada7d935df61cf36002b6a464d77dc94d4f37002b6935df61d353cc397ada91935df61d353cca1800000002b69360561d355002d4ada4d77d7d4d4f37ada4d77d874d4f3284138002cdada4d77dd961d35700000ada86935df4d4f3600000b264d77d874d4d36002b6935df6d1874d4c57002b6a464d915df4d4f3700000ada4d77d874d40a6
  | 7, 3, 11 => 0x2b6935df61d724d4f37002b6935df61d764d4f37002b6935df701874d4f37adaa1935df725874d4f38002b6935df4d4f3334697002b69361277d874d4c57002b6935df61d3504c0d7002b6935df61d3543cf37002eeada4d77d874d4d37002b6935df61d353cc527002b69f64d77d87460f370024d77d874d4f331413700000ada4d8c9874d4f3600000ad9df61d354002a600000ada4d61cf32184c6002b6935df61d203cc867
  | 7, 3, 12 => 0xada4d77d874d5183cca1800000ada4d77d874d4ef6002b6935df5dd6a4d4f37002b6935df61d3534cd27002b69363561d6a4d4f37002f3ada91935df4d4f37002b6935df61d353cca17002b69362161d35460f37002b6935df61d35434f3700000ada4d77d804d4f36002ebb9ab6935df61d357002c9ada4d77d874d4d3700000ada71935df61cf36002b6935df705874d4f37002b694a4d77d874d4f37002b699a4d77d874d4f37
  | 7, 3, 13 => 0x2b6a0a4d77d874d4f37002b6935df61d3534cc37002b6935df61d35284947002b69f64d77d875dcf3700000ada4d77dc54d4f36002b69363577d874d4f37002b69361277d874d4697002b69f64d77d874d4a1700000ada4d77d874d40d600000ada4d861df61cf36002e1b36b6935df61d357002b6aae7d935df61cf3700000ada91935df4d4a16002d4b36b6935df61d3570024d77d874d4f31a4137002b6935df61d7d4d4f37
  | 7, 3, 14 => 0x2b6a8691935df4d4f37002d4ada4d77d353cc697002b69e5df61d35494f37002b6935df61d353ccb6700000ada4d871df61cf36002b6935df61d624d4d37002ddada4d77d874d4a17002b6935df61d3548cf37002bbada4d61d353cc4c7002eead9df61d353cc2a7002b6a467d935df4d4f37002b6935df645874d4f37002b6935df61d3541cf37002b6a864d77d874d4a17002b69363261d774d4f37002b69362177d874d4d37
  | 7, 3, 15 => 0xada91935df4d4e26002b6935df61d353cc7c7002b6935df61d353cc817002b6935df4d4f31a4627002eeada4d61d353cc4c7002ddada91935df4d4f37002b69361277d875bd357002b6935df61d353ccc57002edada4d77d874d4f37002b6935df61cf33a4867002b69363577d3543cf37002b6a464d77dd54d4f3700000935df61d3534c136002b6935df62d874d4f37002b6935df635874d4f37002b6935df61d353cce27
  | 7, 4, 0 => 0x2b6935df61d3534c137002b69f64d77d873cc2a700000b36b69f64d77d876002b6935df61d353cc5f7002f2ada4d77d874d4f37002b6935f577d874d4f37002b6935df61d351303f7002b69f64d77d873cc4c7002b6935df6c1874d4f37002b677d874d4f30a8277002b6935df61d3f4d4f37002e6adaa1935874d4f3700000ada9177d724d4f36002e6b36b6935df61d357ada4d77d875dd353cca18002b6935df61d353ccee7
  | 7, 4, 1 => 0x2b69f64d77d873ccbd7002b69360e77d874d4f37002b6935df61d353cc697002cdada4d77d874d50f7002e6ada4d77d353cc697002b69361277dd061d357002b69362a77d874d4f37002b6935df61d6a3cc86700000ada4d77da461d356002b6885df61d353cc2a7002b69f64d77d873ccd37002b6935df69d874d4f370024d77dd061d353cc13700000ada4d815874d4d36002b6935df61d353cced7002b6a464d77d874d4d37
  | 7, 4, 2 => 0x2b6935df4d50f3cc697ada4d77d8759d353cc738002b6935df61d674d4a1700000b764d77d774d4f36ada4d77d874d4f32844c800000ada1277d874d42a600000ada7d935df3cc696002b69362161d353cc4c70000077d874d4f30a8136002cdada4d77d875c935700000ada4d77d874b8f36002b6935df6d1873cc867002b6935df61d353cc187002b6935eb77d873cc867002b6935df659873cc867
  | 8, 0, 0 => 0xb76b6935df61d353cdeb6a864d77d874d4f37ada7d935df61d353cdc00ada91935df4d4f36002b6935df61d35285ab6935df725874d4f37ada4d915df61d353cdeb69361277d874d4f37ada4d77db461d353cdeb6935df61d6a4d4f37ada4d77d874d4f33a5c00ada4d61d353cc4c6ada4d77d874d5203cdc00ad9df61d353cc2a6ada4d77dd061d353cdc00ada4d77d874d4d36
  | 8, 0, 1 => 0xada4d77d874d4f3131eb6935df61d774d4f37ada4d77d874d5183cdc00ada4d77d874d4f36ada91935df61d353cdeb6935df61d353cc137002b69361277d874d5800935df61d353cc136ada4d885df61d353cdeeeada4d77d874d4f37002b6935df61cf3219ab69a64d77d874d4f37ada4d77d874d5253cdeb6935df759874d4f37b36b6935df61d353cdeb6935df61d674d4f37
  | 8, 0, 2 => 0xada4d77d874d4f31a5eb6935df61d353ccc57ada4d8d5df61d353cdeb6935df61d353cca17ada4d77d875c9353cdeb6935df61d3543cf37002b69f64d77d873cdae6ada4d77d874d4f37b52b6935df61d353cdeb6935df61d353cccd7ada4d77d874d4f3219c00ada4d77d353cc696ada4d77d874d4f32f5eb6935df61d353ccd37ada4d77d874d4f30a9c00b36b6935df61d356
  | 9, 0, 0 => 0xada4d77d874d4f36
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
  | 0, 0 => 0x1c7fc0f0710003f03ff00f00ffffffffff00fff0000fff000000000e6d00ffffffffff00fff000019200000fffffff
  | 0, 1 => 0xfc0fc00ff000e3803f0f8e00000e38ce6d00000000000000ffffffffff00fff1c7319200fff0000000000001c73000
  | 0, 2 => 0xfffff0000ffffffff0000fffff000fffffffff0000000fff00ffffffffff00fff000000000000ffffe6d00000ffff000
  | 0, 3 => 0xf0001c73192ff1c7fc0f071ff000fffffffff000fc0f0710f0001c03010ff03f03ff00fff000fffffffff00003ff00f
  | 0, 4 => 0xffff00000fc0fc00ff000000fc00ff000e3803f0f8e0000003f0f8ef0000e38ce6df0000e38ce6d0ffff1c73192
  | 0, 5 => 0xff03f000000ffffffffffffffffff0000000ffffffffffffffffffffffffff000fffffffff000000000000000ffff000
  | 0, 6 => 0xfff0000000ff1c7fc0f071ff1c7fc0f071fffff0000fffff1c70000071ff03f03ff00fff03f03ff00ffffff0000fff
  | 0, 7 => 0xf00000000e6d000000000000ffffffffffff0ffff1c73192fffff0000fff0ffff1c731920ffff00001920f0000000000
  | 0, 8 => 0xfc0fc00ff000fc0fc00ff000fc00000ff000e3803f0f8e00e3803f0f8e00e380000f8ef0000e38ce6df0000e38ce6d
  | 0, 9 => 0xfffffff000ffffffffffffff000ffff000fffff0000fffff0000000e6dff000000000000fff000000000fff0000000
  | 0, 10 => 0xf03f0073002ff007fc0f071ff00703ff00fff1c7fc0f071ff03f03ff00fff007000f001ffffffffffffff0000000000
  | 0, 11 => 0x3803f000ef0000038ce6df0000e38ce6df0000038c00d0ffff00731920f03f1c73192ff03f03ff00f0ffff1c73192
  | 0, 12 => 0xff03803f000eff000000000000fff00000000003f000000000000ffff0000000003ff0000003803f0f8e00e3803f0f8e
  | 0, 13 => 0x3ffc00ff0ff03f1fff19ffffffffffffffffc0fc00ff0ff1ffffff07ffffff03fffffff03f03ff00fff00003ff000
  | 0, 14 => 0xffff1c031920f1c71c73192ff1c7fc0f0710ffff1c731920f1c71c03010fffff03fffff00fc003ffff0ff03ffffffff
  | 0, 15 => 0xfc0f000001c0fc00ff000fc0fc00ff0001c0fc00070f0000e00ce6df0000e38ce6df0000e00c0610f1ff1c73012
  | 1, 0 => 0xffffffc0ffffff1c7fc0f071ff000fc0f000ff1c0fc00070ff000000000000fff0000000001c7000000000000ffff000
  | 1, 1 => 0xffffffc0ffff00e38fc0ff8eff1c7fffffff001c703f0f8eff1c7fc7f1f3ffffffffffffffe3803f0f8eff1ffffff07f
  | 1, 2 => 0xffff000000001c7300000fc0fc00ff000fc01c0019000e3803f0f8e00e380070182ff1ffffff07f001f8fff007e
  | 1, 3 => 0xf0001c730000ffc01c001900fe3800701820f000000000000fff1c7300000fff1c0019000fff007018200fff0000000
  | 1, 4 => 0xfffffffffff0f000e38ce6d0fffffc7f1f30ffff1fff19f0ffff1c73fff0fffffffffff0ffff1c731920ffff0000000
  | 1, 5 => 0xffffffffffffff000000000000ffffc00ff000fff03f0f8ef0fffe38ce6dffffffc7f1f3fffff1fff19ffffff1c73fff
  | 1, 6 => 0xf0e38e07c1e3fffff1fff19ff0fc01f8c19dfffff1c7f193fffff1c73ffff00001c73e6dfffff1c731f3fffff1c7319f
  | 1, 7 => 0x3f0f8e00000e38ce6d000000380e0c000000000000000000000000000000380000000000000e00ffffffc7f1f3
  | 1, 8 => 0xfc00ff000000e38ce6d00000e000e6000000000000000000000000000000e0000000f1c71f83e1cf00000380e6d
  | 1, 9 => 0xffffe38c19200000e38ce6d00000e38c00000000000000000000000000000000e380e6c0f03fe073e62f0000e000e6d
  | 1, 10 => 0xf0000038c00df00000000e6d00ffffffffff00000e38ce6d00000000000000000000000000000e38ce6000000e38ce0c
  | 1, 11 => 0x380e0c000000000000000000380000000000000e000f0001c73192ff000fc0f071f0000e00c061ff00003ff00f
  | 1, 12 => 0xe38ce0c00000e38c00000000000000000000e380e6c00000e000e6000000000000000000e000000
  | 1, 13 => 0xf00000000000f0000e38c000f0000e000e60f00000380e0cf0fff1c73192f00000000e6df0000000000000000e38ce60
  | 1, 14 => 0xff000e38cffff0fffffffffff0000ffffe6df0000ffffffff0000e38ce6df0000e38c000f0000e000e60f00000380e0c
  | 1, 15 => 0xff000e38ce6df0000ffffe6df0000ff8cffd00000fc00ff0f0000e3fcfef0000003f0f8eff000ff8fe7dff000e3ffe6f
  | 2, 0 => 0xff03fe3ffe6fff000e38ce6dff03f03ff00ff0000e3ffe6dfffffe38cfffff000e38ce6dfffff0000fffff000fffffff
  | 2, 1 => 0xe000000f8000000000000000e000000000000000000000ff1c7ff8fe7dff000e38ce6dff1c7fc0f071f0000ff8fe6d
  | 2, 2 => 0xe000380f8cffe07000ff8100fc00000ff000e380000f8e00e00fc00ff000e0003f0f8e
  | 2, 3 => 0xe0003f0f800000003f0e0c0000003f0000ff1c703f00710003803f000e0000003f0f8e0000003f0000
  | 2, 4 => 0x1c7fc0f0710000003f0f8e00000000000000e3803f000000e380000f8000e380380e0cffe38fc0f07100e380000000
  | 2, 5 => 0x3f00000000003f000000e000380f8c00e000000f8000e000000f80000000000000000000380e0c000000000000
  | 2, 6 => 0xe3f03fff8f00fff03f0fff00e3803f0f8e00e3803f000000e380000f8000e38000000000e0003f0f800000003f0e0c
  | 2, 7 => 0xfffff03f0ffffffff0000fff00fff03f0f8e00ff803f0ffeffe38fffffffff000fffffff00ffffffffff00fff03f0f8e
  | 2, 8 => 0xffff1c731920ffff1ff31920ffff1c73f92ffe3f03fff8fff03f03ff00f00e3f03f0f8effe3f03ff00f00e3803fff8e
  | 2, 9 => 0xe3803f0f8ef0e00e38cfedf0000e38ce6df0000e38ce6d00e00e000fe00ffff1ff3f9e0ffff1c7319200fff03f0f8e
  | 2, 10 => 0xf0000e3fce6df0000e38ce6d0000003f0000f0000e38ce6d00000000000000000e3fc00000e38e3f0fee00e3803f0f8e
  | 2, 11 => 0xf0e38e38ce6df0000e38ce6d00e38000000000000000000000e38e3fcf8e00e3803f0f8e00e3803f0f8e
  | 2, 12 => 0xf0e38e3fcfeff0000e3fce6df0e3803f0f8ef0000e38ce6df0000000000000e3803f0f8e0000003f000000e3803f0f8e
  | 2, 13 => 0xfc00e6000000fc00000001c0fc00070ff03ffc0000f00000fc00ff000000fc00000000000000000000000000000
  | 2, 14 => 0xfc0fc0000000fc00000f8000fc0e000e60fffc003ff00f00fc0000000000000000000000e00fc00f80
  | 2, 15 => 0xe00e000fe000e000000f8000e000000f8000000000000000000e000e600000000000000003f03ff00f00000fc00ff0
  | 3, 0 => 0xfc0fc00ff000fc0fc0000000fc00000f8000fc0000000000e00fc00f8000000fc00e6000000fc0000000000fc00000
  | 3, 1 => 0xffffc00ff000ff8fc00ffefffc0fffffffff000fffffff00ffffffffff00ffffc00ff000fc7fc0fff100ffffc00fff
  | 3, 2 => 0xfffffc73192fffc7fc0fff1ff1c7fc0f07100fc7fc00ff0fffc7fc0f07100fc0fc0fff0ffffffc00ffffffff0000fff
  | 3, 3 => 0xff8c00000fc0ff80ffc00fc0fc00ff000fc0fc00ff00fffffc73ff20ffff1c7319200ffffc00ff00ffff1c73192
  | 3, 4 => 0xfc0ff8cff000fc0fc00ff000fc0fc00ff0f0000ff8ce6df0000e38ce6d00000fc00000f0000e38ce6d000000000000
  | 3, 5 => 0xfc0fc00ff000000fc0000000fc0fc00ff0000000000000f0fc0e38ce6df0000e38ce6d00fc00000000000000000000
  | 3, 6 => 0xe3803f0f8e00e3803f0f8e00000fff0000f0fc0ff8cffdf0000ff8ce6df0fc0fc00ff0f0000e38ce6df00000000000
  | 3, 7 => 0xfc0fc00ff000ff803f0f8e00e3803f0f8e00ff8000000000fc0fff0ff000fc0fc00ff000fc0fc00ff000e38fff0f8e
  | 3, 8 => 0xff803f0f8e00fc0fc00ff000fc0fc00ff000e3803f0f8e00e3803f0f8e00e000000f8000000000000000ff8fc00ff0
  | 3, 9 => 0xf0ff8fffcffff0000e38ce6d00ff8fc00ff000ff803f0f8ef0000fffce6d00ff8fff0ffe00ff8fc00ff0
  | 3, 10 => 0xfff0000fff00000000000000000fc000000000003f000000000e38c000ff0000000fff00ffffffffff000000000000
  | 3, 11 => 0xffff00000000fc000000000003f000000000000000000000fc000000000003f000000000e38c000000000000000
  | 3, 12 => 0xff03f03ff00fff03f03ff00fff000fffffffff000fffffff00ffffffffff00000ffffe6d00000ffff00000fffffff192
  | 3, 13 => 0xffff1c7319200fffffff0000ffff1c7319200fff0000000ff1c7ffff071ff1c7fc0f071ff1c7fc0f071ff03fffff00f
  | 3, 14 => 0xffff00000000ffff00000000ffffe0c00000ffff00000000ffff000ffffffffffff0ffffffff1920f000ffff000
  | 3, 15 => 0xf0000e3fce6d0000003f0e0cf0000e38ce6df0000e38ce6d000001c7300000000000000000000000000000000ffffe60
  | 4, 0 => 0xffffe0c00000ffff00000000ffff00000000ffff000000000000000000000000000f0000ff8ce6d00000fc00e60
  | 4, 1 => 0xf00000000000f0000ffff000f0000ff8ce6df0000e3fce6df0000e38ce6df0000000000000000ffffe6000000ffff000
  | 4, 2 => 0xe3803f0f8e00e38000000000e00fffff8000000ffff000ff000ffffffff0000ffffe6df0000ffff000f0000e38ce6d
  | 4, 3 => 0xffff00000000ffff00000e3803f0f8e00e3803f0f8e00000000000000e38ffff00000000ffff00000e3803f0f8e
  | 4, 4 => 0xf0000e38ce6d00e38fffff8e00000ffff00000e3803f0f8e00000ffff00000e3803f0f8e00e38fffff8e00e3803f0f8e
  | 4, 5 => 0xfc0ffff00000000ffff00000fc0fc00ff000fc0fc00ff000fc00000000f0e38fffffeff0000ffffe6d
  | 4, 6 => 0xffff00000fc0fc00ff000fc0ffffff000fc0fc00ff000000ffff00000000ffff00000fc0fc00ff000fc0fc00ff0
  | 4, 7 => 0xff803f0f8ef0fc0ffffffdf0000ffffe6df0000e38ce6d00fc0ffffff000000ffff00000fc0fc00ff0000000000000
  | 4, 8 => 0xfff000000000000fffffff00000000000000ff8ffffffe00000ffff00000fc0fc00ff000e3803f0f8e00ff8fc00ff0
  | 4, 9 => 0xffffffffff00fff1c7319200fff000000000000000000000000000000000fc0000000000e380000000000000000000
  | 4, 10 => 0xff1c7fc0f0710ffff1c03010fffff03ff00fff03f03ff00f0ffff0073002fffff0000ffffffff0000fff0ffff0000192
  | 4, 11 => 0xfff0000000fffff1c73fff0ffff1c731920ffff00000000f00000000000ffff1c7319200fff1c73000ffffffc0f071
  | 4, 12 => 0xf0000e38ce6df0000e38ce6df0000000000000fffe38c00000fff000000000fffe000e6000fff000000000fff0380e0c
  | 4, 13 => 0xfff03f000000fff000000000fff0000f8000fff000000000fff0000000f0fffe38ce6df0fff0000000
  | 4, 14 => 0xe3803f0f8e0000003f0e0c0000003f000000ff803f0f8e00fc00000f8000e3803f0f8e00e3803f0f8e000000380e0c
  | 4, 15 => 0xf0000e38ce6d0ffff1ff3f9e00fff03f0f8e00fff03f000000fff0000f8000fff000000000fff000000000e3803f0f8e
  | 5, 0 => 0xfc0fc00ff000fc0fc00ff000e380000f8000000e000e6000000000000000ffffc0000000fff0000000f0fffe3fcfef
  | 5, 1 => 0xfff0000f8000fff000000000fff000000000fc0fc00ff000fc0fc00ff000000fc00e6000000fc0000000ff8fc00ff0
  | 5, 2 => 0xfff000000000fc0fc00ff000e3803f0f8e000000000000f0fffff8cffdf0000e38ce6d00ffffc00ff000ffffc00000
  | 5, 3 => 0xffff00000000000000000000ffff00000000e38c00000000000000000ffffff0ffe00ffffc00ff000fff03f0f8e
  | 5, 4 => 0xe3803f0f8e000000000000f0fffffffe6df0000ffffe6df0000e38ce6d0ffffffff19200fffffff00000fff0000000
  | 5, 5 => 0xffffc00ff000fff000000000000ffff00000fc0fc00ff000ffffffff8e00fff03f0f8e00fff000000000000ffff000
  | 5, 6 => 0xff000fffffffff000000000000fffffffffe00fff03f0f8e00000ffff00000fc0fc00ff000000000000000fffffffff0
  | 5, 7 => 0xfffff0000000ff0001c73000ff1c7fc0f071ff03f03ff00ffffff0000fffff0000000e6dff0000000000fffff0000192
  | 5, 8 => 0xff0000000000ff000e000e60ff0000000000ff0000380e0cff0000000000fffff1c73ffffffffffffffffffff1c73192
  | 5, 9 => 0xff0000000000ff000fffffffff000e38ce6dff000e38c000ff000e000e60ff0000380e0cff0000000000ff000e38c000
  | 5, 10 => 0xffe3803f0f8eff000e3fce6dff0000000000ffe3803f0f8effe380000000ff00003f0000ff0000000000ffe000000f80
  | 5, 11 => 0xff000ff8ce6dff0000000000fffc0fc00ff0fffc00000f80fffc00000000ff000fc00000ff0000000000ffe38e3fcfef
  | 5, 12 => 0xfffffffff192ff000ffff000ff000fc00000ff00003f0000ff0000000000ffff8fff0ffefffc0ff8cffdfffc0fc00ff0
  | 5, 13 => 0xfffff1c73192fffff0000000fffc0ffffff0ffe38fffff8eff000ffffe6dff000ffff000ff000e38ce6dff0000000000
  | 5, 14 => 0xfffffffff000ffffffc00ff0fffff03f0f8efffff0000f80fffffe38ce6d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc348050210001b01250050024924906a5002490000425002490000425000002490280000000000000000002490280
  | 0, 1 => 0x6c06c906a00061825b0684002496184625002494104425004922cb1280004920c31080004920821000004920c31080
  | 0, 2 => 0x332490000d7f33000000095a330002490bda33000000095a006db6db56a5006db4925425006db6db56a5004926db5280
  | 0, 3 => 0x70001452192660c3d80f07166000b49a2d066000900a0500600010020105501b036f00f5500026da28a55000024a00a
  | 0, 4 => 0x44000b6da280226c0fc90ff022000b490bd01161827f0f8e1100026d0b8a70249e38ce6d70000a288a48074921c73192
  | 0, 5 => 0x9902d000000f776dbfffffff776dbdb6fd7f77492befbbda77000b6dabda77000b6dabda77000924a95a44492ffff280
  | 0, 6 => 0x89240000000ee145900a071aa1c74805071aa34d0000475aa1450000071dd02d024a00f9903f012500f9926d000042f
  | 0, 7 => 0xb02490000c6d8024900004257f924b6dabda0f92414521923b924000095a0bdb60c311920b92400001120b9240000112
  | 0, 8 => 0x22b40b490ff022fc06c90ff022b400000d7011a2826d0f8e11e3825b0f8e11a280000d0ef0249a288e6db02496184e6d
  | 0, 9 => 0xccb6db6da6a5bbfff6db5fffbbdb66db5bdabbb6d0000d7fbbb6d0000d7fbb924000095a88fff492542588b6d0000425
  | 0, 10 => 0xd0360063002ee007900f051dd007024f00bcc0c7480f021cc01f012f005cc007000f001ffb6db6dafffff924924a95a
  | 0, 11 => 0x11038036000ef0249030cc6dd0249638c62dd0009030c00d0f93600631120f03614731925d036026b00a0d4b60c73082
  | 0, 12 => 0xdd03c036a00edd024024a00a886ff49254258803f0125005444926fff28044012036f0001103827f0b8e1163827f068e
  | 0, 13 => 0xaa03fb5b5bd5df03f177f19fdd6ff6fff6afdd6e46eda6aadd0ff4b6f02fdd27f036f42fdd03f036f00fdd036036f00a
  | 0, 14 => 0xf9a618031120f1861c531926e186980b0500e5961c330900e1861803010ffb7f036fd7f66b52036fd70ff03fb7ffbdf
  | 0, 15 => 0x44082d80f000221c0fc90bf0227c0fc906f0221c0d800070f0249c00cc6de0249e18c665e0041c00c0610f1b61863012
  | 1, 0 => 0xee3cfd80f475ee1c7d80f071ee186d80f050ee1c4d80a070ee104900a050887df4925425881c7480502144492fdbf280
  | 1, 1 => 0xffbefd80fd7f55aaad80fd0eff1c7fedfbfb991c76ed5babef1c7dc5f1f3ee7dffdbf6f5ee71cb5ba6d4ee1dfd92f075
  | 1, 2 => 0x44492befb280044921c7308022d80bc90bd002d801c1019011c3026f0b8a01c300470182ff1ffdb6f07f331f8db6007e
  | 1, 3 => 0xfdb61c731920fda41c521920fd3414721920f92410421120cdb61c730800adb61c3119009db60c7118208db60821000
  | 1, 4 => 0xffff7df77b70fb6d71c67370fdf75c771b30fdbf1d771970ffff1c735b70fdb63cf33920fdb61c731920fdb61863112
  | 1, 5 => 0x7fdb6befbbda7f924924a95a2adb6bcb1bd019db62ef1b8a78db6aaa9a486fdb69c7b1d25fdb61e7b19a3fdb61c739da
  | 1, 6 => 0xe1c71c47c1e3dfdbf1f7f19fd2d891f1c19dcfdb71c7f193bffff1c73dffb46db1c73cedafdf71c731f39fdbf1c7319f
  | 1, 7 => 0x1120827d0f8e102496384e2d102082380e0c100000200808002080100404000002380200002002080e00efdf7dc7f1f3
  | 1, 8 => 0x22240f490ff020249e184e6520240e080e6020000800084000240400042000000e0802001e38e3b83e1cb02492380e6d
  | 1, 9 => 0x4b924e38c31240249e38c62540000e38c20040000820800000000410400030248e380e6c2d276e0e3e62b0249e080e6d
  | 1, 10 => 0xd0249430c42db02494104c6d806db6db56a580249618462580249410442580000000000060240e38ce6050208e38ce0c
  | 1, 11 => 0x902496384e2d902494304c2d802496384625802496184e258724955565b7e6249d10e475e0249c10c465d5249434e42f
  | 1, 12 => 0xe0249c30cc65d0249e38ce2dc0249e38c625c0249c30c425b0249e384e6da0249e184e65a0249c104c6580249e184625
  | 1, 13 => 0xf0249c30cc6df0000e38ca48f0240e288e68f0208a388e4cf04928e398c8f02498208c6df00008208848e0249e38ce65
  | 1, 14 => 0xf3249e38cf7ff06dbefbdeedf06dbefbdeedf0249e79ceedf0249e38ce6df0249e38ce6df0249e38ce6df0249e38ce6d
  | 1, 15 => 0xf7249f3cef7ff4249f7deeedf2249f79cffda2249f594ff5f1249e7dcfef9124967d4faff6249f38ee7df5249e3cee6f
  | 2, 0 => 0xfd27fe3efe6ffd26de3cee6fdd27f436f42ff425be3efe6dfbb6de38cf7ffbb6de38cf7fbbb6d4104d7ff7249f7defff
  | 2, 1 => 0xe002490f8000800000090000e000000400004002490280fe3cffb8fe7dfe34df38ee7dee3cfd90f475f42cbfb8fe6d
  | 2, 2 => 0x24000000410012000010e082790f8ccce07249ff8122f402490ff011e282490f8e22e00b490fd011e0026d0f8a
  | 2, 3 => 0x820000000000e1027f0f801061827f0e8c0061827f0684aa55527f02f11143827f028e1141027f0b8a0041027f0280
  | 2, 4 => 0x118e34a4592b1182026d0b8a11820024090a00e3827f068400e3825b0f8410e3823a0e0c66e38912a45400e380120404
  | 2, 5 => 0x11e3827f0f8e11c3027f0b8a11e2827d0f8e11e2827d0f8e11e2026d0f8a11c2026d0b8a11a2823c0f0e11a280340d0e
  | 2, 6 => 0x11e3b27f5f8f11e7927f0faf11e3827f0f8e11e3827f0f8e11e3827f0f8e11e380360d0e11e3027f0f8a11e3827f0f8e
  | 2, 7 => 0xbbf7d27f0fffbbb6d0240d7f99f7d27f0faf33f7827f0ffe77e38b7fafde77820b6dabda11efb6ff5faf11efb6ff5faf
  | 2, 8 => 0xffbe1d735960fdb63ff33920ffb63cf3f92dde3f27fff8fdd83f036f90f99e3f27f5f8fdde3f036f40f55e3a27fff8e
  | 2, 9 => 0x11e7867f0faef0e49e79cfedf0a49e38cf6df0649e79ceed20e40e490fe01ffbe3ff3f9e1fdb61e7399a19fbe2ff1f8e
  | 2, 10 => 0xf0659e7fceedf0249e3cce6d8065967f46a5f0659e3ace6d80659412442540410e7fc28031e78e7f0fee31e38a7f0fce
  | 2, 11 => 0x91a694344d2ff0e79e3ace6df0a69e38ce6d80e79412442580a69410442551e38e7fcf8e51e38a7f8f8e11e3867f4f8e
  | 2, 12 => 0xf1e79e7fcfeff1e79e7fcfeff1e38a7f8fcef1a69e3ccf6ff1820824894a91e7967f4faf91e7967f4faf91e3827f0f8e
  | 2, 13 => 0x206c0fc90ee0006c0fc906a0225c0fc902f0994adfc9028f22480fc90bd000480fc90280000009000000004804800000
  | 2, 14 => 0x22900900095000fc0fc906a000fc06c90fa020fc0e880e6055fc04a4a42a00fc0480042000900000000000e80fc90f80
  | 2, 15 => 0x22f40f490ff022f40f490ff022f00b490fd022d00b490bd022b40f080f7022b40d000d702291b912595522900b490bd0
  | 3, 0 => 0x22fc0fc90ff022fc0fc90ff022fc0fc90ff022fc0d800d7022f80fc90fd022fc0fc90ff022fc0fc90ff022d80fc90bd0
  | 3, 1 => 0xaafedfc90ff533fe8fc90ffe77fc0fedaffa77900b6dabda22fdbfdb5ff522fdbfdb5ff522fc3fc95ff122fc9fc90ff5
  | 3, 2 => 0xfdb6fcf3392eefc7fc9fff1ee9c7d80f971aafc7fc95ff1eefc7d80f47166fc2fc9fff0bbfedfc90fffbbb6d9000d7f
  | 3, 3 => 0x40480ff9c28032fc8ff90ffc32fc0fe90ff822fc8fd90ff42fff6fcf3ff22fdb69c739d22aff6fcb1ff00fff65c735b2
  | 3, 4 => 0x62fc0ff9cff062fc0fe98ff022fc0fd94ff0f06c9ff9ceedf0249f38ce6d806c9fd946a5f06c9eb8ce6d806c94904425
  | 3, 5 => 0xa2fc9fd94ff5a2fc9fd94ff5a2fc0fc90ff0a2b49d104d75f0fc9eb8ce6df0b49e38ce6d80fc9490442580b494104425
  | 3, 6 => 0x11e38b7f0f8e11eb86ff0f8e00490fff0280f2fc9ff9cffdf2fc9ff9cffdf2fc0fe98ff8f2b49f38cf7df29009208958
  | 3, 7 => 0x22fe0fc90ff011ff86ff0fae11f3827f0f8e00ff8492042422fd0fff0ff022fc0fed0ff022fd0fdb0ff011eb8fff0f8e
  | 3, 8 => 0x33ff8fff0ffe33fe8ffd0ffe33fe0fed0ffa33f78f7f0ffe33f38b7f0fde33f20b6d0fda33920924095a22ff8fdb0ff4
  | 3, 9 => 0xf3ff9fffcffff3b69f3ccf7fa2ff9fdb4ff591ff96ff4faff06d9fffceed33ff8fff0ffe33ff8fff0ffe
  | 3, 10 => 0x44249924a42544000924a00000492fdb5280004926ff528040492ebad20033492492595a006db6db56a5004924925000
  | 3, 11 => 0x44492ffff28044492ffff28044492ffff28044492db6f00044480feda28044410b7fa28044000f3ce20044000d34e000
  | 3, 12 => 0xdd03f936f00fdd4bf4b6f00f77492ffffbda77000b6dabda446dbffff6a5446dbffff6a5446dbffff6a544492ffff280
  | 3, 13 => 0x4fdb69e7b1924cdb6ffff2800fdb65d7719208db64925000ee5d7ffff2f1ee1c7da4f071ee5d7d92f071dd4bfffff28f
  | 3, 14 => 0x64492ffffac0446d2ffff6a05469affffe8c54492ffffa884469affff6847fdb6ffffbda4fdb6ffff3924fdb6ffff392
  | 3, 15 => 0xf06dbeffdeed906db6ff5eadf06dbebade6df0249e38ce6d846db5d774a5806db4925425802494104425646d2ffffee0
  | 4, 0 => 0xd46dbffffeadd46dbffffeadc46dbffff6a5c4492ffff280c4249d34e425c4000924a000f06dbffbdeeda06dbfdb5ee5
  | 4, 1 => 0xf46dbdb6fc6df4492ffffac8f46c9ffdeeedf4659f7feeedf4249f3cee6df4000924a848e46dbffffee5e46dbffffee5
  | 4, 2 => 0x11e3827f0f8e00eba492540444e92fffff8044c92ffffb80f76dbffffffff46dbffffeedf46dbffffeedf46dbfbefe6d
  | 4, 3 => 0x55ebafffff8e55cb2ffffb8a55e38f7fef8e55e38b7faf8e55820924a90a44ebaffff68444cb2ffff28011eba6ff5f8e
  | 4, 4 => 0xf5a69f3cef6fd5efbfffffafd5efbfffffafd5e38b7faf8ec4efbffff6a591efb6ff5faf55ebafffff8e55ebafffff8e
  | 4, 5 => 0x66900924a95044fd2ffff6a044d92ffff28022fd2fdb5ff022fc0fc90ff000fd24925420f5efbfffffeff5efbfffffef
  | 4, 6 => 0xc4fdbffff6a5a2fdbfdb5ff566fd2ffffff066fd2ffffff066fd2ffffff066d92ffffbd066fc0ffdeff066fc0fedaff0
  | 4, 7 => 0x11ffa6ff5faef6fdbffffffdf6fdbffffffdf6b49f3cef7de6fdbffffff5e6fdbffffff5e6fc0fedaff0e6b49d34ed75
  | 4, 8 => 0x88db6082100088924249028088924000000077ffaffffffe77db2ffffbda77fe0fedaffa77f38b7fafde22ffafdb5ff4
  | 4, 9 => 0x88fff6db56a588fff4d354a588fff492542588fff492542588db6492500088fe4480042088f3c012040488b6d4104425
  | 4, 10 => 0xee9e7d80f0718efff5927435ddfff4b6f42fdd93f036f00f8dfff4967427bbfff4925d7fbbb6d0000d7f8bfff4925537
  | 4, 11 => 0x98fff4b25c2dbffff5d77dff8ffff5d775b78ffff59675378fb6d51465378fdb61c731928cfff5d774a5eefffd92f475
  | 4, 12 => 0xf8fffebade6df8b6de38ce6df89248208848c8fffebad625c8fffcb2d425a8fffe9a5e65a8fffc925c6598fff6ba5e2d
  | 4, 13 => 0x99924024090a88fff6ff56a588fff4b6542588fff6db5fa588fff4925d2588fff6db56a5f8fffebade6df8fffcb2dc6d
  | 4, 14 => 0x99fbe6ff5f8e99fff6ff5faf99db66ff5b8a99ffc6ff0fae99fe46ed0faa99f7d67f4faf99f3c27f0f8e99b6d63c4f2f
  | 4, 15 => 0xf9b6de3ccf6f9ffff7ff7fbf99fff6ff5faf99fff6ff5faf99fff6ff5faf99fff6ff5faf99fff4b65d2f99fff6ff5faf
  | 5, 0 => 0xaafedfd94ff5aafe4fc90ff0aaf3cb5b0fd4aab6df184f75aa924900095088ffffdb56a588fffd925425f9fffeffdfef
  | 5, 1 => 0xaaffffdb5ff5aaffffdb5ff5aafffd925d75aaffffdb5ff5aaff6fdb5ff0aaffffdb5ff5aadb6fdb5bd0aaffcfdb0ff4
  | 5, 2 => 0xbbfffdb65d7fbbfe4fed0ffabbf3cb7f0fdebb924924095afafffffbdffdfab6df38cf7daaffffdb5ff5aaffffdb5ff5
  | 5, 3 => 0xccfffffff6a5ccfffdb6f425ccdb6ffff280ccb6df3ce625cc924924a000bbffffff5fffbbffffff5fffbbffffff5fff
  | 5, 4 => 0xddf3cb7faf8edd924924a90afcfffffffeedfcfffffffeedfcb6df3cee6dcffffffff7b7ccfffffff6a5ccfffdb6f425
  | 5, 5 => 0xeefffffffff5eefffdb6fd75eedb6ffffbd0eefe4fedaff0ddffffffffafddffffffffafddfffdb6fd2fdddb6ffffb8a
  | 5, 6 => 0xff924b6dabdaff924924a95affffffffffffffffffffffffffdb6ffffbdafffe4fedaffaff924924a95aeefffffffff5
  | 5, 7 => 0xffdb69a6b95affdb69e7b9daff9e7da4f97bff93f936f95fffb6d924ad7fffb6d924ad7fffb6d924ad7fff924924a95a
  | 5, 8 => 0xff924d34e95affb64f2caf7affb64d24ad7affb2cb3caf5effb2c934ad5efffff9e7bdffffdb6befbbdaffdb69e7b9da
  | 5, 9 => 0xffd24b6dabdaffb6df7defffffb6df3cef7fffb6df3cef7fffb6df3cef7fffb6df3cef7fffb6dd34ed7fff924f3ceb5a
  | 5, 10 => 0xfff7df7feffffff7df7feffffff7dd36ed7ffff3cb7fafdefff3c936ad5effd34b7fabdaffd34936a95afff24b6dafda
  | 5, 11 => 0xfffedffdeffffffeddb4ed7ffffe4fedaffafffe4fedaffafffe4da4ad7affda4fedabdaffda4da4a95afff7df7fefff
  | 5, 12 => 0xffdb6ffffbdaffdb6ffffbdaffdb6ffffbdaffdb6ffffbdaffdb6db6f95affffcfffaffefffedffdeffffffedffdefff
  | 5, 13 => 0xfffffdf7fdfffffffdb6fd7fffff6ffffffafffbefffffdeffffffffffffffffffffffffffffffbeff7ffffffdb6fd7f
  | 5, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffbeff7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 757 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 757 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 744 = true)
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
private theorem wjoin_720_757 : ∀ i, 720 ≤ i → i < 757 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_757 : ∀ i, 672 ≤ i → i < 757 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_757
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_757 : ∀ i, 576 ≤ i → i < 757 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_757
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_757 : ∀ i, 384 ≤ i → i < 757 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_757
private theorem wjoin_0_757 : ∀ i, 0 ≤ i → i < 757 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_757
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 757 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_757 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 757 then wireAt i else 0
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
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 19 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 83 → Z 4 i = true := span_ok z4_c2
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 83 → Z 4 i = true := range_split z4_m0_0 z4_b2
private theorem z4 : ∀ i, 0 ≤ i → i < 83 → Z 4 i = true := z4_m1_0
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
private theorem z5_c21 : span (Z 5) 3 672 = true := by decide +kernel
private theorem z5_b21 : ∀ i, 672 ≤ i → i < 675 → Z 5 i = true := span_ok z5_c21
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
private theorem z5_m0_10 : ∀ i, 640 ≤ i → i < 675 → Z 5 i = true := range_split z5_b20 z5_b21
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 675 → Z 5 i = true := range_split z5_m1_4 z5_m0_10
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 675 → Z 5 i = true := range_split z5_m3_0 z5_m2_2
private theorem z5 : ∀ i, 0 ≤ i → i < 675 → Z 5 i = true := z5_m4_0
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
private theorem z6_c68 : span (Z 6) 21 2176 = true := by decide +kernel
private theorem z6_b68 : ∀ i, 2176 ≤ i → i < 2197 → Z 6 i = true := span_ok z6_c68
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
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2197 → Z 6 i = true := range_split z6_m1_16 z6_b68
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2197 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2197 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 15 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1071 → Z 7 i = true := span_ok z7_c33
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1071 → Z 7 i = true := range_split z7_b32 z7_b33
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
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1071 → Z 7 i = true := range_split z7_m4_0 z7_m0_16
private theorem z7 : ∀ i, 0 ≤ i → i < 1071 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060819062784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060819062784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060819062784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113054__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113054__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744060819062784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744060819062784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113054__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113054__k11

theorem PEqualNP.Outside.V_meta_113054__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113054__k11.Seven.upper, PEqualNP.Outside.V_meta_113054__k11.Seven.lower⟩
