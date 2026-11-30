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

namespace PEqualNP.Outside.V_meta_113791__k11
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
def goal_63 : Nat := 0xfffffe00f8000000fffffe00f8000000fffffe00f8000000fffffe00f8000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(9, 41), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [9, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 40]
def r2sG : List Nat := [41, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 49, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 27, 29, 57, 27, 30, 58, 48, 41, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 41, 42, 44, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [25456524667440, 27660027375657, 44045312203562, 28652401076507, 16664912075561, 16660565864492, 28759523142186, 16600722844700, 25353849415964, 42993011661610, 28759523138602, 28755060857898, 28695350487323, 25353849415963, 27552889188379, 16600722452508, 16664912075564, 28759355366448, 28695350357019, 27655968272411, 27659843803945, 25401110835228, 42988765653552, 44088093842480, 27600133630492, 42992876985136, 27659842824752, 16664895233066, 28755059550512, 16660565864489]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 55
  | 5 => 497
  | 6 => 1966
  | 7 => 1055
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7950896
  | 4, 0 => 0xf268b7aaeb14a497ea7fbd3ae39cc700e0b3d991deb04f51db4de385dac51e01d9cdece3d9623bead69ea983d25d47b6cf635752befe4ab7b2e9e6e7b0ceb8e7ae7ec964a303eafaa21247039fb1777595c817a39542a982939ee28b9257a7ca8d893df489efd17f88040c4687e8281b849d47c3805e7cf47e6469bf67bd2b3d63dd633963aa38ea597490e656154f4f41741bff3fc77169389fdb0238386b153555c1b01fac43631ecae8ed1b3cc2b31a7466db0eec98a90ea4f8f20e33eb7a0d087e2e0cd6b9040ab9c7a208594efe05af229d037b2510022db728
  | 5, 0 => 0x210111c11fcacef91f7d7ff01f44884e1f139f521e84bda51c06801d1ba982931b2dcfb81a7466db19de6c5919cd2ab919a745ef1845a112178391821711577c16e2ba9b166f3d0d1632982d15f22b81159e3f2514bcbe951486c70814064c9913c0882312df0807122ea07511ca31b510a905290fef8ad40e7ae4500e7033040e00de190db4fa890d1b3ecf0cdd91e90c148b9c0c0a7b060c0502460b5155f10aac0aa70a54116709f5515109c1d9630802197507bde6fc0766f8f607163e0b06afca19067fab54062e8bfb05dcd2d20524cb040405e8ea03796e8f0336cd9b030eb7cc0300865902a306d302556b5c0250cdd80208b0e30035837b00191b7e
  | 5, 1 => 0x3e400e993ddb701d3dc192583d6a6bde3d152c4b3cd7e16d3cb17c243c753dcd3ba79cb73b45ff923b0594c43ac06daf3abe6d5c3aacdafb39bcdfc139baadbf394f41c9393d965d393a2d13388236b83848fdfd383624143823a9ff37957f7935a303d135629725354a5473350ee05e33fa928b33271201331874b432f25be431caf740315992d33133354230e7229a30975fd630380ba0301c8a5b300b2a7e2f84e3512e4552cf2deff8082bf108ba2b7ae6aa2b0c4bb32b07417b2a31fc6c296fc96f294c910b27d74021274906cb2726855e26e9529226a674c6269d59d425fe81c325e86498249f9d0224775dce235dd57b2345b60721394d8b21353584
  | 5, 2 => 0x623aa0f06142b7a66132a06c61289c706112f0645ff1cbad5fd9e9c25f8ba4e75f32447a5ee81a295eb419c95ea00e645e5fa1b85e56b7345e4d8b0d5ddf244e5dbce25c5d9ff92d5d810bf85d4d9d385b87f2535ae885875a2ed90059f2b0ab592c470b58344f8957bccbeb5725f4a6559e1a2a5543ee03549a9dba53bf8522533afa10515079bc50c2624450a9d2b64ffaa5d14fa380e84fa0b9814f29cdb14e1d1f784d5b6c734cf31d314bf9d5084b3741274ac018ca4abe440f4980a02748ea7d8248e9e1cc48687504485283d0480bb3d6474f32214655a1e145483de0449202454429a14043b531c443259ea1423bbc6a41d0400b4197a322408c7b5c
  | 5, 3 => 0x804ebadb8031b84c7f561a387f1313787e8813f57db7caaa7dade5d97d73d5f97c5627a07bcffc4d7bba89477b2cee8d7b13e5c27aed95b07ad1ea9e7ab2edb07a7f86337a647be577607d8e76e4f3a776a486fb7659f05b7617803a75c9ca987477ff1073c34ee5738dd8fd726a278872558f15723493aa7230660b713cafca709c90b3705d90cf6fac6ae66f4644206e7b929f6e631c426e339a646d8b0a1a6d5a98666ceb03f76c3a2ddc6bf9c1306bd8a3816ab316fd6a1da23d69b67a856954938f6935fa68685f2ea46725e9c466f233dc669c8a4d660f2b5f65d6d8556558b963650a376f650389ff64be07b664544cfd64220e7c62531cc8624d6b2f
  | 5, 4 => 0x9cc7afd19c02e7819bbb1c439babdd779b70c8d69b22bbf19b0052de9aca66339aa4accb9a5c410299a94aed97adf12695d019ab95609368951c01e2944f263293fb258a933a69fc92ea0fec925f668f91157889910b6da090c6030b90865abf8fe9e4878f31583b8ec0d4ad8eb2b6718de126228d278fcb8d0d10988ceb03d38c6152e58c569e9c8c54094c8c52aac48afc9e8d8ad3b3638ac7ae2a8a88da658a2382a189e3d739898a0a428988289688443310883ea6c28809c1d487c7e36c87b14a4b87938b98878578998686272b862b76ee8616ff1b854a8fd98540a2ec849b6c6083ac1cfc8382800a832f70b3832be393822823f681670ef180be70fd
  | 5, 5 => 0xbef7fa20be99a0debe326165bd6f9ff0bcdfad74bc506f0ebc381b75bb17ce42bafabbbbbae07b2dbabc57cbba86911db9e7f525b7d063b9b70acafeb4c57c58b3ed1244b3e89be4b3cc613bb3208d34b2a87eb9b1d983c0b144d72fb128f304b0b68054b055122aaffe7c35af500badaee44ce9aecd7f81ad7c861fac7d7c3cac42f064ac1a23c3abc70a40ab732be0aab4a7e2aa37307eaa012ffaa9d19a70a905a175a86f1e30a84ab352a7a534a8a6ff3ec9a5885d89a50add1fa439890aa36a4566a3540cd9a2645d4ba21a05c8a2124703a1a517eaa17cd8b6a15a59d5a131596b9fc7d5849f3bae959e10bf209e044fdb9de2462a9db953c89da1d97e
  | 5, 6 => 0xe4ca4972e49ced9ce4232188e314a647e2bf7bebe2b4f8a8e264da59e25e344be1528627df7a13bbdf39a70fde833513de6daadfdc4d3967dc26cc23db69425fdb3cddbddad83f51da39a25ada0f83d0d99bf005d965b81fd95860c9d769ce4bd75bc975d70cc2b5d6034c53d5ddc246d57a86cfd4c414d3d468824fd413bfa4d0eab216d0d09b35cd59e4b4ccf0a93fcbc8e274cb657277cb4bdb2aca18c020c90aad24c8b33b84c8392a88c7746716c67ec6bbc64038d5c6324e4dc5553d09c50eb80fc47af76cc43c277fc3c15b04c3870074c3158424c2b41934c26e1b59c23c8c8cc222749dc203205bc1ef84edc17d99d9c0eb8c6ec0baacacc00fb163
  | 5, 7 => 0xfdacb795fd7a0b4bfced6866fced048afce31ff6fcbe428afc7bdf60fb9e129ffafc2aa9faa65650f64d4a77f628fe3cf510aa43f4c8b208f2f2f485f2f2dc26f2cf4580f262c4faf23f14b1f1daad20f12a96ebf10dc17eef3d5b50ef34b2f4eef44648ee848075ee6244c6edbf6c12eca16a27ec9091b0ebf1dfd9eb8abd9dea84e5adea7fbd3aea60134ee99f031de93ddfd0e88a4af6e870bfd0e7fa26e9e7fa00c7e727e803e717e69be6c580c2e6851416e682ed6de5954146e5352608e50c95cd
  | 6, 0 => 0x9db0d9209643866094735c209371a2608d010fd08cea77508a13901088fc13e0846951a0809d43707f26a79077d9260076544d306fc084b06ea4ac406c73e9906b759aa06b19df906aa428206a973f706a0f18c065d3d590623cba805d132ca05bc58da0578b830053de0eb053c454504fcf78404c639c904acf974045f910d045dd3cc041ed5b40411e61803fd101d03f7a40b03e63308038203d6034ff01f033acba0032c26c1030645f902eb946e02e750dd0291f5960276de4e0268e32c025e508402373b6201f3d2b401e159a201d1a7a201cfc98501b0da2c019954f701915bcb016264f8015e878b0121f84c00d2cec20083fc0b00668cc10050767f
  | 6, 1 => 0x1145ac691108cd9a10f0018d10e4d0ef10e1b16d10c1541c10b4450410b0d6d4108d6dfb106ecc291058b18410583fa810398f9110306e6210130d2d0f6b3a320f4cb4460f3e842d0f2e98ea0f2ba48d0f25242b0f1d4f220f1a6ba10ebc62820eb3078d0eb2e30e0eabf9e60e8ba1f30e7613eb0e62efad0e38b01a0e1623980dff27980dd920b80dc9ed240dbcba830dbc86a40d9470d50d8c2bd40d8afd610d8980780d28bfdc0d2852330d1c1bd70d024bcf0ce0e7820cb26ec30c9536490c48f4010bed97cd0b9a8fd50b4418b50b3bc1bf0b38ebe60b06d2d30af843b20ad7c9680ad559dc0ad0faae0aa819660aa33f170a9ed4870a450ed209dde175
  | 6, 2 => 0x19c2bfe61995accb19801457195fc4ba195bbb35190f85b218f7901a18dca3b618ac0f7318a57000183b6e9417febdff17e82fef17a4fc3a17634af217616bc0173201d6172c9edc1717873416fa81f516dd984f16c82cb9169a44a51692d099168abb4f1642b0ca1602441e15c7d8c515c180f215ad4233155f891915231f5a1504032d14fb1e5b14d9ca7014d0d13114b67c2e149c5354148964fb14800fa2147ca2171463a08814390a6913c0882313ba07fc13b8f16113a0d2411388ab8e1357029e133ebc0113252d4a1300680312f56ad912d6b71012ab0920127fcc1a12572066125299281238fa5011ce2b6711bb7c1b11982369116d304411647fb0
  | 6, 3 => 0x22a98a4322a8c3ab227d7602227b16532253b8b02244764d2226ea7e22094a8b21c625b821a7a70621971085215bed4a2152c2a221394d8b210d76f620f75b5a20f4f61620cce04720c36cd320aaa0c6209e212c20616e41205ebadb20548b49203aeaa32028fd992012dee1200ac8891ffca32d1fea49071fcdac661fa9db7a1f87832b1f40b1f31f1d5d6b1eb7d2601eac8e6b1ea91a451e46412c1e30b3241e19118e1dbe9c651d9d3f6a1d5b138f1cef6f2c1ce86d9b1cab25791c76a24a1c62aff41c6133741c4fd5821b2ebe321b2e92191aee9d5f1acb740e1ab036231a904e911a7543dd1a271a4e1a1d9bb019ffae0b19dd435619db805519d30e4c
  | 6, 4 => 0x2b51c90e2b2d316e2b1a8a432ae931522abb28ac2a9a325f2a5da1ce2a2216da29e98c4a29ba1cf329b13d062986c81e29541ea329427218293ab390293028fc291d7b1629136dc028fabb9d287524372860e3f228578bdf2822d4a227e052b6279cba0a2771742227651b752761067a27600e3527552c0a274262f927268d8f271c0af9270e321a26d00eb326af1992269d59d4269a6d5e2686b2d4264d853d262f3b9c262c23dc260614fc2600bd1e25ee3a2725cfdd7625bcaa49254d6443254a09ad24f23b8224d092db247d35e924775dce2468e73023df3e7a23c5874923b7c92e23ad9a93239759de23844d18232b69b122f4695d22e375f822cbf1f5
  | 6, 5 => 0x33a554dc3399ddb3334219653335b1f23334e2be332e5508331d4d4f331874b432a9bdff32931cd8328f0b853255c253321213ce31e189b731d106d031cb3db9316f0b9b315a4b0831445117314337ea312ed1bd3124982130cbe07c30acd89e3098a7a130843acc306914e6305a5ddd3058c0653020e8262fc4492c2fbb95322f7dafa62f5ab2ba2f25560b2ec403f42ebc4c382eb244ac2e672da42e63948d2e5ce8c32e488faa2de46cf62ddc7acf2dd3b0c72d51f37c2d512e302d4998e92d378a2f2d15b2c82d06d4eb2cd4fb9f2cce854d2ca2a8022c9efd1a2c85d45a2c6fcbe02c462fae2c328b172c1706cb2c07d9562be968962bdc6d1a2ba593ef
  | 6, 6 => 0x3b5429933b2fc5ef3b1f302a3b1828e53ae911df3ae7d0a73ae393553ad5297c3ace85f93aa243643a8e6cb13a588f6b3a31a4cc3a14cbfd39efcfc439ee5eb939d5d0ac39c3d6183983696c3967cad0396315143958205139506fb63930d4f539084ce838f2d42038d81a4f3882791f38518c2f381b1671380134f037f4f29e37d9a93537866f11377d3aa73763829b3758db663738c8fc372dd58e372d4ab5372947ae36a75b3736a04e4a3687f2d8367ff6ad367d90333649c639362b530235bd609135a303d1358cfa843575707e356243c9355085cb354ed709353ea5f8350a92f034ecdbd434cd8b4b34b802b5349f22ba348b321434477e9433cadee9
  | 6, 7 => 0x444ca6ac4419554743f18ef843d99d0543ce69ec43bb798643b531c443a44fc6438696ef437d7be6435bf6eb4337495742fcb89e42bb22d8429720cb42266d5541e9a8c441d0b38c419aab8e41676f024158d7a8411f39114117792c4114ea4140e4399240dc38dd40af2504407f84da40174a3b3fa6ae2d3f7dbf8b3f6dc2573f6d5bb43f658c073f5b54e33f4d2ac13ef819793edf0a0e3e8a38803e804b943e7307f63e5889e93e34a48a3e2197f13e1787fc3e13f52c3ddb076f3dcae61a3d6a6bde3d5e68a43d5525143d0964093d03a79b3d0139a53cf125383ce6ffa83ca6a8643c9b23ae3c998df33c88317d3c55f1333c0eb80e3b9222443b6cdba3
  | 6, 8 => 0x4c5fcd964c41a5474c29d75c4c26178b4c0777b84b9a13a24b9538944b8ffcad4b86fea84b7224b84b3cfb964b367c5a4b1234654aef72714ae52d904aa4b1994a5bf5944a3793cc4a245d9149d4a19249c2f1f649aa6efd4979c31949363034491b744b49109226490a157348e048ae48dc2ce348cbcb904866a60f4827a5e4481a67fe48092e6f47f4547f47a885ff479725804776d5e34771761f476695b34737352d4736f6234718c65f4705726646ffbc1f46c276fb468818e7466710ac4656d159462eaf2545c077464573acdd455665ca45474b06452e985d4509764244c130ec44bc1bd744a77b0d44a080a4449202454461a85d445a1ada4459c1f3
  | 6, 9 => 0x54d31b00546fa0ed5463d1d95448f6175415a57f53f1397c53ea0d6b53d9e845535b9afd5346aa80532f1734530dcc5552f95daa52f41fe152e5fe1d52d83cd952916cdf5290449e5205b3f851fdb54b51d9883e51b63498519b5e41519647f4518c9852517e93ff5166948f51554ac75154fe9d511376e151042cd050a658f45096d816503accce50222280501631724fdd36e14fbb12c84fb1276a4fa8ae874f7339c94f6cd6a04f32cd1d4ee6f56b4ed554144eaf5a494ea54b154ea3d3374e4d86d44e3aeacd4e24dc4f4dedbc274d9404604d54c2514d5425494d4ed8184d4e38404d0522bd4cf673834ce105324cc978274cbbd8de4c9ea0644c90df3d
  | 6, 10 => 0x5db892205d9d2f0e5d94c0cf5d4e33cf5d06d9565ca1853f5c7be4695c6f92b05c593f9d5c2041e55bfd34555bd7ace95b8cab0a5b8583c25b419de15b2f8bbf5b2f67305b2cc3f15b24c7405abdb0d15aaab28c5a9fccc95a82c9205a4a35135a4371f65a3b32325a3ab9d05a28a16759bca51859ad0cde599f16e6598f40cb5951222e592bda1e58fd43c258ddcaff58c3bd3f58b8db0a584542ad583ed11158040cce57e6e1e5577015745751c4b957348c3f5733760b5722f9d856d0823d56cf1f1956bf066156b8adc256b5eb58566ef9fc565d01215639e5cb55e2e3c855d8b48355d3cf2355b487765545d1d3550abdec54e464c854dbb4e454da6335
  | 6, 11 => 0x662e14cb660f2b5f65c3b99765acf129658579926581a1616564cbee6558b96365382343652973c364cf1649649f04016498cad7648dba39640395506401389863cc1f8063b5c28c63a95cdc6343286f62fb132762d7517862d0424562ac4624629186a062900cb262697a5462572226624a6bf461d30eb56191bb0f6176eefd615ffae8614757af61313ef8612fbfda61262b9961104d2d60fe384b60d64a6260ccd6ee60bfcbf360bdcb9f60970308604a91e86023d333601c48fc5ff46bb55ff120485fd716815fce5da45fc9a70c5fb4ab965fa652865f8acd8e5f84fd6b5f634dc05f6056255f32447a5f23304a5f052f675eaeb2225e4fab475dc0b319
  | 6, 12 => 0x6f4644206f0ff87e6f0680f26eab58dc6ea7c7856e75901b6e7097bf6e67fb316e67d6a26e6652de6e3f9ba66ddd8f946ddd1ae26db1567c6da0bd8b6d5a98666d36c1c66d1f1ce36cd331616c9066906c6352d66c0cf96f6c08eb346bf218986b748c796b6c363d6b6be00d6b50fa1b6b324e146af29b6d6af087916aed17256ae2d1656ac32f9a6ab234d76a937e0a6a7784b66a6d025c6a6225bc6a5b304c6a5b179069d1a486699eb8cf695fe4d269441dab692d3cc668e5972268d60ea468c940dd681424566806c50167e98e89679aee0e67961ed3677550d367257514671e27a76718f1a366f9818866ef2b78668018586659dae1664c1a9c6632b3ca
  | 6, 13 => 0x770b906e76f8f5e076e3448f76bfe6e576921639767f7a3976603bd6761b0bdd76178598760d33a87601fb9d75f1962675ebc90875c9ca9875b1bfe5758f919875888748756cde637561205675464425750ac3d874fd45bd74c3b91174c11024749da263749bc67a743890e773ff0ef873b9be1773aa2f2d73980f1d737d9e1e737be1037365d1bb733edaf172e4e7ad72b5b2607284512b724e599e722597be7206a3bd71eaf3d271bb60ef715b5fcd7152866a70e8ab1970d54a9770caec6670be493a7094e4687094df4c70778bd670622a80705b80cb704b95256ff6330b6fde726c6fbb97076fa29ee66f9c06236f8e87076f8047b06f6fe8d16f6bc463
  | 6, 14 => 0x7f2a880a7f25be987f0bc3167ee97d907e9d8cbd7e685c9b7e3933a97e35e4d07e20f2177dc90b447dc4e6cf7d92c6597d36d36a7d2c19b77c7ba70d7c696c817c0129ff7beb928d7be11ee07b86494d7b78f9ed7b6b36727b1353157af8165b7af13ac27aecbf2a7ae098ff7acce3327a9705977a808d847a3223ef7a2ddffc79fd4a7279dcfad579d6789c79cbbf4879baccb27928344579134aa07911b7037906839a78fc3eb978ef740f78eaae9c78e44bd178e1846a788e6d497875334a787306bd78634ea77852b703785033aa7848c61c783cdd637810c32377c9e2ae77c33c6177ab4a157794bd4f776f8041775dea617730f7cf771adf507713dfa7
  | 6, 15 => 0x8748b0d48735fe3086f4177c86ee53f286dbe0a986a9da7986707ac7864adbad863550b885d58be585c8eb1285bfb1f985b2a79685a6dfa2859f625c85982d0d85972e5d858a0d7a8587a68e8587269d857d16f884f91ec584d4a58184c50b8584bd147584b5e4a384b0e52884a4658f846abfbb84632c0e845e68fa8459391a83cd53da83c2ec5183bd106a83b2c97183a7a2de835724d6833ea177833ccb088321cf1582e5648582b7807f82435bd3823ef06481ebdfc581e036f7818f83b58189933781831c8581437a598115ff0681049d6f81029ce380bfad44808bda1d804f83a1803eebfd803226f5802683fb801533007faddf877f8d50a47f4005a5
  | 6, 16 => 0x8f3df72d8ef934e88ee7445a8ebfe1518eaeb5308e5fd7478e4454e88e13a5858e03bf888defd2ca8dd4abe98dd2bd148db529bc8d9c7ce88d9c0e948d8b155c8d5331338d50bbf48d4163338d1d29358cf9fc748c66b7398c22ca0a8c1fe6898bcca44d8bb440378b9bbe198b7b6bd98b4211188b1bebc08af03ffe8ae92c2b8ad473e48a90f3578a897b4b8a71e7b589e6e95f89dbd34189b7e9ab89b3d918899ab1318931e2d48921a23c88f8e66888b6ddf288a54dd588a00abd88968ef08884cad2885b0c5a8847cad2882bd408881e10da8808ea2387f77c9c87dc393387d5f9cb87c9e399878245b787613c02875f26c0875c9fc48759805b8751f4ce
  | 6, 17 => 0x9728d2d09716d45f970528f3969b27b3969ade5896714162965db8e5960467d69601fc7395efeff195e18aa695dd3157957a51329569885d952d84f895284da59517053294e88503949861fc94649efa94627244945f04c8945ed843944c28d99449c4f3940352b293e0a13b93a3241d938e4bc9938889679387f3139356fb89932a29bb931e7851930eec5892f8097f92ea0fec92e3794a92d7056692c49f5a92c0287b924d9c75923b4d439223c711920b31a29206d98e91d02bb991c45f6691a67efe9193c3f391563981913376dd90958dd7908582799067e28e90571a8c9032fec59015fc369000bee28fd048e28fc3eaba8faaa3728fa8cc388f46d103
  | 6, 18 => 0x9ec735319eb5cfe19e7a808a9e687bc49e583d8a9e2917319e0975a79dfb0e8b9dd25b2f9dc023059db01bae9d7792cf9d6fc8f59d2f9a949d07c8ca9ce920829cd7c86e9cd3274e9ccb56669cc7afd19cc730ca9c79a0d59c710bc99c64f7779c3e1d799c2f7d309bf4a0bd9bbd4d489b6f75cd9b4bbc149b45aeea9b3834b99b362e0c9b0878569ae784289abdaafe9aa936e49a9f74039a9475c89a7d3e529a79e1599a6f9d909a2c86ee9a15892299f75bf799ede88399d51c7699b5081e996f2f4d9955506a9941429c993d5a9198fb09d698f8281698da40c398cd275a9838bfd698335a569796d86c9770bcdc975b2ed49758a7fa97584495972b49bc
  | 6, 19 => 0xa76714d6a74832bda7402b2ea70e1893a6fe2c77a6f89593a6d91a4fa6cf8c91a691ab5ca688a08aa67597d1a6411feca640d54ca6402e78a6330025a6319680a625eec9a5e0f3d7a5a348c3a5860be7a55a74b0a52d92a2a51ed750a4647e00a43b190ca42e96c1a42185e1a413ad02a3f3b899a3bdf1eba34e9104a30fd076a2f7c798a2c7907aa2875fbea2822732a25d8f3aa258083ca252df2ba210f606a1ff3898a1d60dc3a1550e8fa137a7d3a137312ea107b81fa0e6adc7a0c89a53a074ef02a067309aa05598a7a04686a9a04044aca00d67c39fc4c4d59f90bdbe9f900f289f840d669f7270f69f6cb7db9f5d440c9f5933989f4a8e769f1280a3
  | 6, 20 => 0xb075012cb04bb348b04949e8b043c4f8b01037e0afe7dc87afb9216aaf93a127af3504c1af2d102faeffabe2aee7049faebf4213aea2eb46ae71654cae577b6aae2ec3cbae1a46bfade3b66aadd15b64adb5adc4ad98754aad6b137ead6a7af4ad5e3b4dacf202e9accb79afacc5852facc45963acb904a5ac905595ac2ad0f3ab68eedfab6263abab455871ab3a9b2aab22ff09ab0c0567aad92bafaacf6b57aabbbd70aa594d6daa4084ecaa0c4fd3aa02a3b6a9f65c2ca9f38682a9d900c1a9b0d389a994c2b6a98b4f42a9728335a93f0c6fa9169de4a910634ea8b72938a88a08e4a8860ce2a860090fa85ae179a7ff474ca7af5e17a791a954a7876473
  | 6, 21 => 0xb9075127b8d98466b8ad7f39b8991715b8749894b7ed4b8fb7e9bb8ab7daa464b7d870d8b7cc6bbeb755253db74203acb72f1013b709cdf7b6f90bc9b6f3d9a1b6e20e49b6d032a5b630370ab62a24beb60a8fb4b5dd9537b5a724e5b598fbb3b587f407b57eb71bb57af67cb55163dcb53933beb5058be7b4de47eeb4c57c58b4a9ac4fb47a33c7b45ebfd4b429f758b41f1d39b4124c57b3ffa52cb3487eb5b2feb76db2f9fbd7b2e55436b2d771ebb2cad819b2bf1c7bb2ac420db2a22fb2b27834beb22aedb1b20295ffb1fb0419b1acf4cfb1911e6fb190acfcb18b9d34b184f7d2b1072594b0f21534b0d45681b0c28d96b0a4597bb09f589bb09e4e83
  | 6, 22 => 0xc0023386bffce274bffc5d1abfd040cabfcef5f8bf818b26bf49802dbf3f03b7bf2582a5befa3302bea96116bea15e51be521a44be4b7f02be47da2dbe45c090be33f1f2be251f1ebe1a6529be19b542bde87088bdd1f6bdbd9f050dbd84ffc2bd843da3bd550856bd531483bd50df20bd1e8435bcbad3a3bcb88929bca2df68bc61c022bc60cfcbbc526b07bc51f8d3bc4af4cebc381b75bc27344ebc05de55bc03baedbbd142b6bbca9038bbaeac0dbbac1ad8bb77577ebb6a425cbb678bc3bb343a5ebb1e73e5bb1d02e4bae1668cbaca3eaabaa96c26ba98ebccba7dc862ba76dc02ba3f65f1b9f80dc2b9e573e4b9d56744b9be2bf9b9740067b96a05f2
  | 6, 23 => 0xc8ab8079c88cb24ac861adecc83637e1c81f49fac800e6b7c7c2dff7c7af3e81c765667dc7343decc729d879c71c2625c6f8458ac6afe9e5c69134bfc6669a1ec64db234c606effbc5de68a4c5cbebe2c59ec6ddc5974038c5938cacc5769d1cc56ca22bc54cb585c54c2219c4f8b4ddc4bf4ebec4bce472c48f42f4c4573584c444b9b7c42541b4c413ad8fc3d6bdf5c3b2a096c3a02d64c39d0bebc39bbec2c3870074c37ab2adc2d4eaadc20ef12ac208fcf3c1e9a112c1d02f57c1d01f48c1c6abd4c183ea12c15f3cdbc14a5b8ec1161de2c0fb0f87c0d0eb67c094a830c07d2ccfc05ef8b4c059da27c058edbcc0365962c02ee78ec00fb163c003e921
  | 6, 24 => 0xcf6a6ca5cf6027c4cf5833fccf3c2a5fcf257720cefc70a2ced6efc8cec92872ce97dc3dce6ca9d0ce5ac5afce1e4839ce18f1c9ce0cb97dcdfd96b0cdd158b1cdc5c0efcd991f3bcd7e04c3cd6f5d7ccd391f2ccce1b1b3ccde465accc8eefccc9b7c2ecc7f8cedcc5fb16fcc5a1f5acc204b44cbf93cb1cbec7053cbc49b0dcba52834cb7eb6f0cb77e232cb6d6a53cb5c7530cb5301bccb4065b5cb3a35afcb3257a4cb222afccaeed997cad17cebcac03323caaf2155ca7fc677ca7cc2d8ca6bfb37ca3df291ca317b3bca30b0e2ca1a7dbbca0f04f8c9dcccb0c9c153c6c9189a62c8fd91fbc8f46d55c8e55ee7c8db2667c8d6c0e0c8ce6585c8c0480d
  | 6, 25 => 0xd7b0afd5d7a547b1d7884408d7766248d775e161d70c055fd6e942bbd6e4235ad6c76f17d694bbb3d643a811d62dfe99d6169237d608516dd5c70b38d5b4b278d583bb4dd5620d4dd5218509d5023fe6d4fd6b31d48eede0d46c1991d4686ee3d4573fa1d3dd6a0ad3ca4879d3bb1c89d3b30d2cd3988779d39389c3d3915d2ed38e3526d38a77c7d36b7282d36065a4d344a3cbd33551e6d3011eefd2e4c8b8d2ce36d3d2b9bc7bd2a19f05d2534c70d24421bfd1d895e8d1cf1f7dd1afe919d17e3002d15bff66d15bca1bd123383dd069b8bfd04f4769d046bf35d031ba1ed01d21abd00ca78ecff0f89bcfd9e258cfd1c71bcf86958bcf84caf5cf7e45ba
  | 6, 26 => 0xe05f02c2e0580566e03dd0ede019a728e0015e6edfccdaeedfb2d70adf1ac6fddf0a453fdec2fc49dea24debde9978adde83eaa5de29729cde274909de0dba0fddf94ae2ddc97fb1ddb835e9dd9afd6fdd793310dd3e289edd2e1100dce21ef4dce13289dcde9eaedca9a128dc8c2deedc711ea0dc68c8a8dc45d4f4dbeb0fa8db9a336ddb8daeccdb70220adb6c606cdb58270ddb395629da80909dda5e0d86da35f109da0b8be9d9fc28ebd9db5950d9c9a431d9869a50d960ce75d95eba85d91ad608d8f6c28dd8e4a7ffd8db7858d8da3da0d8d3399bd8af0c8ed8997d34d88dc970d884918bd86e62a1d84718c9d8074de5d801cf71d7ecf578d7d8b0b6
  | 6, 27 => 0xe832a85be80f1eebe7aa6fc9e7934fefe788c630e77744a5e756d2f5e7519cd8e74fbb2ce735b330e6ea679ae6c6a498e6bd83fde6b9c008e6a3e1f4e689cb6ce66051dee65ca490e657c105e64b72b9e632b7aee6063958e5c296c6e5aaba0ee598f35be572c578e564be65e55d00f4e55cd9d3e546899ce5352608e5212c0be50916fee4d0671ae4bf5b63e4953cd9e47faa4ae4232188e4098050e3f4a660e3c75c06e3a619cfe3918820e3451700e33fb3c4e3120e08e2f9b3a6e2e12118e297b871e257233ae24d63abe2362e62e21c3aa4e1c8b963e1a47ee9e19ee6d7e1933521e14a12a0e11ef245e1091038e0dc7398e08f45e7e083d9ffe07e4a0c
  | 6, 28 => 0xf0354225f026f925f01f2466f019a1fbefeea7d8efd04255efcc3f19efbc91e9efbb2d48ef990b2bef924ed6ef4c0852ef3e29ceef370ff6ef34b2f4eef44648eec62f2ceec1b166ee9607f2ee70bfd5ee3f258fee086729eded2085eddcaf22edd0674eed9a5f50ed8c4d87ed66e670ed559ca8ed4fa638ed259773ed1ce0b4ecf0a546ece3ed54ecd78c36ec993de7ec793d68ec696376ec2b8227ebf5631aebe02e10ebc46f2ceba47f2aeb735b7feb6d7619eb485ef3eae10b50ead4a32eeaadadfeea9b73f1ea94fe4aea58f01aea18acbfe9ffccc4e9f56816e9bf6018e99f107be982bcb2e9554fb3e939e943e908ee1ce8ee5800e8ac5fd4e83d2b9c
  | 6, 29 => 0xfab7042cfa8f4267fa407ab6fa11661ef9ba6bfdf9903077f979ff51f8ce71c0f8830c60f8622063f85503baf821d21ff7f7cad5f7e8d76ff7de6ad3f77f7e2ff74b6dc7f72fdda0f719df12f6f43cdcf6d32e34f6cbef38f6846db8f67a6a7ff6782336f6561caff6470b69f639a125f5e32b8cf58341b2f582fd0ff55a79e4f503743ff50128d5f500f331f48d1ed8f486daccf4336173f4289207f3dafe7ff3d8cbd1f3c398d9f3521ca4f32896c1f308f2f9f2ef1263f2ecd598f2cf4580f2a62dacf2993c92f219efbff1d2a76df1c933f9f19d343af16f0b5cf15b797df14dbb52f148371cf14485cff118a607f0d3738cf0b170f8f0afaa15f054d6b3
  | 6, 30 => 0xffe65423ffe1985effcd5bcdffc422c2ffbed04cffbcfb67ffacf1c7ff6cf4caff63f199ff62afe9ff549f7cff446b4cfee8feb7fed977edfe94fe9dfe858f6efe80ce65fe577407fe1b79eefe0fd99afe08e54afdff2131fd7a0b4bfd54fe89fd538b24fd47ac96fd37faa6fd1cb711fd0636a6fcf7cf8afcd77fedfc9d3e49fc7258b5fc606629fc545ee9fc3002f2fc194883fbeef878fbdff09cfbb00253fba30bcafb80e65efb7326b3fb696c14fb266cfffac1ce00
  | 7, 0 => 0x1073d4a3106456271050fc450f6b97040f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cdc55ab0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ab417a50a8102840a4423ee0a3766280a0eeda6092efea20916179c090f95ba089f33cb0889bb03086460ee07fa652907ca88f7073a15cb072cc772071954df06fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274028f89f3027df79d024753ff01f8b0d30143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x20349f492012dee11fe5ed231fd30aa21fcdac661face0891e680e251e46412c1e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1d919b581d51ade61cbeb3591ca116c71c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d5019ffae0b19a03eb41995accb19421b8b18fbccf418cba8c418b7c2af1872376218195e9a17a1d4e016be2ba416a993be16a849611660a9ab157dfcbb14ba5037148099ea145da40e1426c87513d2224a13bcccb013b45aae139547c4137a88fd1318f67212f56ad912718a3412518a1a11f189ee11d001a611cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd9
  | 7, 2 => 0x2b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a7002102a0ab14829c0cf4729a703d029999734293ab3902901c84528f9ea3a28d748e828b66c2d28a752cd2859db8b2844556e280f9e2127f476ae27bd9fd72783a8672777f9d2271c0af926e9630d26c4925a269d98d6265444e025f1c52f25c8794d2527789824fc49b024de895924d092db2458c7552452cdc42427675d241d4e53241544ca23625cbf233e2fb222d628152286e15422847708226410042208833d21bd913e216e0155216351582152c2a22151742e20cce04720c46e7420c36cd320bdcc1720aaa0c6209774912061d50f20426ff6203d2ca4203c8392
  | 7, 3 => 0x3aca590b3aa8c51f39084ce838ed936338d81a4f3882791f38200cff3800e7bd37f376e337b4e8fd3728610b3726a6e33686c9cc35f3c47c35ee7aef35a0434c35847f2a3542839334ee3c503499b06f348b321433cfe40333c0338b33ab47e93399ddb33397b4203380075e337bd49d32dbd39832d852ca328c7aad3237c4543230017932227313320176c331fb38f831e189b731b123d5317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2dd41b8d2dd3b0c72da2f9af2d15b2c82cec9af42c90bb082c7a8afd2c6225072bf829422be3a8ff2b832bec2b60b1d1
  | 7, 4 => 0x49aa6efd49a63be64964c3174926913c490ff18948f3301948a89de648a8625348509f2348476cbe47cd49bb47b89e9c4769b008470a126f46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed04509764244f5657844a77b0d4459c1f3443626984421c37643839dd5437ad2c44318d0d442fcb89e42d74538425f623e422a5d5741d1bbf641b38e9741a8a422416bc30e4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f08f0b43eba49d63e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413cc5ed543c87552c3bca0a203bb48dc83b77dcfe3b4b41b53b2b78583ae7d0a73ad5297c
  | 7, 5 => 0x5ac0007d5a9fccc95a2630c3598f40cb58f343c758c48c98584e7c465795b1c45751c4b956e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b005474257c5473ca4553d9c15753c9293d533e89c1529f66c251faf40951f3fa1b51940cc751554ac75153fc53513ad299511376e150ce331750c8629350b4682e5096d816507949fc506dc042505828d05040efe95004196a4fed32064ec2265e4e3aeacd4e0334ef4e0075444dbd02604d94237d4cf333df4ce293504cd50d014cbbd8de4c7f67984c6f61cd4c2c42b44c06b8254bbb63f04baf24c14a3cd3554a3abaf44a1f669f49f6935349f314bd49d7509b49c20b64
  | 7, 6 => 0x6b51130e6b39c3ea6a7a24be6a108697698ccbd569312ed56903545568bfd6486863cb006833eab1672bcafc66ef2b78668268046645b3a565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea6520e91464de2bae649f0401648dba396424cfef6403955063e804d862ec02f962c48a1a62bc7e72626c9aee6222d9da61e3275261ae9954613ba46160f571d260cdd88f608d6d446059882c6058469f603a407f600317915fa7d13f5f634dc05ee98ae25ea5d7675e3d3ec55e099f4d5df407db5db84c685d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c593f9d5c49674a5bfab1675b419de15b2cc3f15b03ac1d5acdc93c
  | 7, 7 => 0x7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a9678c17a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf77826769478247a4177c869c377bc7acf77a4d5ec7733446677161f997634d98b75cfafc575c9ca9875a50a60758f9198754f335c753e177d74cbf73073c9d6b47333f1ae72b5b26072b01109724ed3ca7220167d720dae277202970771c040997189da4871819a92717442d67147ddb070caec667094e468709395f4704d82d870008ce66fde726c6f5bd5f76f2c12466f1dcb1d6e86f1a16e67fb316e1475e36d2c97716d15c5bb6c83f5186c6028536c1b06786bfca8066bd916aa6b63c46a6b528ff7
  | 7, 8 => 0x8c0b19048b9bbe198b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d89917c1f898ed1d7896d46be88b6ddf288a54dd5884a1a7e87f77c9c871cce6686c24e33868fea9e8654e00085a4aeb3856bdd2585644ca08533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b8e43983b40fc983843cdf83673d7382859975823ef06481e3a36a81e036f781c9af7b8191497781752d298115ff0680e9279b80a0c4e6804f83a1804e352d800c08e37f2a880a7ed86a567ec4ae837ebdc4967e6f39f97e584d187e20f2177df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c17866d
  | 7, 9 => 0x9b13b0519afd85b69ab8b7ce9a8677eb9a8478e99a2c86ee9a14481b99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff498995e8e988f986898758bd3983672d69796d86c978f8c23977fb57d9716e5d696d76d9f96a2744c960124e295fd810195efeff195a13bcb957a513295267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893dd017f93d864889387f3139329d65f9306df019274261d922d4f2d9224dfdb91a67efe9167163a904ea41b901a8c90900c538b8ffa387b8f8d1c798ee8e5178e2d73338e1a28ba8dc45a808d8a8fee8d69d10f8cd53c3c8ca504ad8c2ce74c8c2983ba8c1022408c0f4c40
  | 7, 10 => 0xacc109e7ac724a76abd1ce00abadfb45aba19132ab94c7c8ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa472735a9a272cca98c50e3a9578f43a94dc2fda9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea73c887fa6efb4ada6e9585ba66b02e7a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3bdf1eba33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0fedbeda08bd44aa05598a7a03727a69fb13b5a9fa82ea49f8b53ff9f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd7c86e9cd679fa9cc9eb919cb62c479ca69ca49c172ec79be0d8e19ba29a05
  | 7, 11 => 0xbe713df6bdc03678bdb3e450bd8d1813bd531483bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba72233dba4012e6b9fe2550b9cdc7a0b96f932cb9586fefb8bf053ab8b91c13b7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b630370ab5eea7e8b5ae747bb511a1d5b4b799afb43a8cbdb4368c92b41f1d39b3f83c3eb32ec8b4b193d19cb190acfcb17e4e9cb1679528b151fdb6b0d55eebb01eb719b01037e0afa94676af2e2725af2d102faec04cbbae9f33ceae7dab5fade3b66aadbee75dadb5adc4ad78ba00acfc9db3acfa5fb3
  | 7, 12 => 0xcb685021cb54035dcb222afccafe545ccafd6bbdcaf3b50fcaeed997caed8b23caae8294ca821623ca472c2aca3c7572ca33a57dca317b3bca033ec1c9b9ab2ec927175ac9209733c9202378c85a12cdc8261d77c80cd9c3c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc53ce369c4dd8ad6c4cc410ec4421c25c40e18f6c3f5a761c3d6bdf5c3c4d2fec39557abc32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c1c7ad75c1b5758fc18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc058edbcc0579f48c0446056c003e921bf8b44f0bf1e0518beb4abd8be855e35
  | 7, 13 => 0xda86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed70322bed6cc3d42d6abde67d62ae13dd608516dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5944037d541c232d5067746d4d32304d4a036c4d3c8b82fd3915d2ed37a265ed3460116d33551e6d29d4c98d2869fc0d27b6f78d1fce127d1f178f1d1b47341d14559c6d0fa61ccd0bfbff8d04f4769d04b8feecffc5625cff0f89bcfcea77fcfab6502cf3c2a5fcf14380ccec24d60ce6ca9d0ce5e7691ce22c4f4ce1679b9ce0cb97dcdffe65ccd974070cc576b08cc42b533cc35c40ccc3398d0cba5222a
  | 7, 14 => 0xe942fe6fe920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee7934fefe766eb92e6cbbc2ce6c6a498e6a3e1f4e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e47e11c5e4716d0fe3b8f07de36a6108e34b1fe9e3451700e344a98ee334c597e27d7739e26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0015e6edf690edfdf5125cddf1ac6fddeee27ecde5fb41fde5f78ecde274909de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb399693db395629dafbf2fedab80af6
  | 7, 15 => 0xf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf85e3d53f7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af69b10b1f6782336f672b767f67123f6f62e76c6f5ef3d0af566c459f5577ae5f5013eedf50128d5f48b452bf4459945f3d8ea4af3880f14f365d986f2efe03bf2dc3b6df2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf019a1fbf002dfd9efea776eefa6e514ef860791ef3a9821ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedc85178ed80b709ed66da21ed559ca8ec993de7ec8750edebfb57f7ebdb381beae4bbcbeaddbe6feac18f0aea18acbfe9e711a8e9bd5441
  | 7, 16 => 0xfffb26d5ffbd0a64ff9b4bc7ff7b92f2ff63f199fee5af36fed5e288feae405dfe80ce65fe6ceccffda0718afd980ea3fd54fe89fd53b015fd2be6b5fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb643083fb579f69fa9f5b04fa8f4267fa8d6fedfa42ca62fa0265aef9bc3353f9ba6bfd
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597de274909ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffff000000000000ff00ff00
  | 0, 2 => 0xcccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0f0f0f0f0f
  | 0, 3 => 0xffff0000ffff0000ffff0000ff000000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc
  | 0, 4 => 0xcc00cc00cc00cc00aa00aa00aa00aa00550055005500550033003300330033000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff
  | 0, 5 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff000000ff000000f000f000f000f0
  | 0, 6 => 0x3033333030333330303030333333333030303030f0f0f0f03030303070707070303030303030303030003000300030000ffffff00ffffff00ffff0000ffff00
  | 0, 7 => 0x505050555555555050505050f0f0f0f05050505070707070505050505050505050005000500050003ff03ff03ff03ff0333033303330333030f030f030f030f
  | 0, 8 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a000a000a000a00070707070707070705ff05ff05ff05ff0555055505550555050f050f050f050f0505555505055555
  | 0, 9 => 0xf000f000f000f000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c000c000c000c000aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a
  | 0, 11 => 0xf3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff
  | 0, 12 => 0x151515151515151513131313131313131111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f0f5f0f5f
  | 0, 13 => 0x33303330333033303322332233223322330033003300330030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22222222aaaaaaaa2222222222222222
  | 0, 14 => 0x333333333333ffff3333333333333333333333333333000033333333330033003333333322222222333333330000000033333300333333003333000033330000
  | 0, 15 => 0x333f333f333f333f3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc33333333777777773333333333ff33ff
  | 1, 0 => 0x4c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377
  | 1, 1 => 0x55555555000000005555550055555500555500005555000055505550555055505544554455445544550055005500550050505050f0f0f0f05050505050505050
  | 1, 2 => 0x55555555aaaaaaaa55555555777777775555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555544444444
  | 1, 3 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555555ff555555ff55555555ffffffff
  | 1, 4 => 0x8888000088880000880088008800880080808080808080807777777777777777707070707070707066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 5 => 0x99999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888cccc8888cccc8888aaaa8888aaaa88888888888888888888888800000000
  | 1, 6 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 7 => 0xaa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0088008800
  | 1, 8 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa00aa88aa00aa80aa80aa80aa80
  | 1, 9 => 0xaaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8
  | 1, 10 => 0xaaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00
  | 1, 11 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800
  | 1, 12 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 1, 13 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaabbbbbbbb
  | 1, 14 => 0xafafafafafafafafafafafaf0f0f0f0faaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabb
  | 1, 15 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaababababababababab3b3b3b3b3b3b3b3
  | 2, 0 => 0xcc00cc00cc00cc00cc00cc00cc000000cc00cc0088008800cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0
  | 2, 1 => 0xcc88cc8888888888cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc00cccccccc
  | 2, 2 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00cc88cc88cc88cc88cc88cc88cc00cc00
  | 2, 3 => 0xcccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0c
  | 2, 4 => 0xcccccccc88888888cccccccc88880000cccccccc88008800cccccccc33333333cccccccc0c0c0c0ccccccccc00000000ccccccc0ccccccc0cccccc88cccccc88
  | 2, 5 => 0xcccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0
  | 2, 6 => 0xccccccccffffffffccccccccfcfcfcfcccccccccddddddddccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 7 => 0xccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccfcfcccccfcfccccceeeecccceeeeccccccffccccccff
  | 2, 8 => 0xddddccccddddccccdcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fccffccffccffccffccffccffccccccccccffccccccffcccc
  | 2, 9 => 0xeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555
  | 2, 10 => 0xee00ee00aa00aa00ececececececececececececccccccccececccccececcccceccceccceccceccceca0eca0eca0eca0ec00ec00ec00ec00eaeaeaeaeaeaeaea
  | 2, 11 => 0xeecceecceecceecceecceecccccccccceecceeccaa00aa00eeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00cc00cc00
  | 2, 12 => 0xeeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 13 => 0xf000f000f000f000f000f000f0000000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeecccccccc
  | 2, 14 => 0xf0a0f0a0f000f000f0a0f000f0a0f000f080f080f080f080f050f050f050f050f030f030f030f030f00ff00ff00ff00ff000f0f0f000f0f0f000f000f0f0f0f0
  | 2, 15 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f000f0c0f000f0a0f0a0f0a0f0a0
  | 3, 0 => 0xf0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f05050f0f05050f0f03030f0f03030
  | 3, 1 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0
  | 3, 2 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 3, 3 => 0xf0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f0fff0f0f0fff0f0f0f0ffffffff
  | 3, 4 => 0xf3f33333f3f33333f3f0f3f0f3f0f3f0f333f333f333f333f300f300f300f300f0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fcf0fcf0fcf0fc
  | 3, 5 => 0xf5f5f5f555555555f5f55555f5f55555f5f0f5f0f5f0f5f0f555f555f555f555f500f500f500f500f3fff3fff3fff3fff3f3f3f3f3f3f3f3f3f3f3f333333333
  | 3, 6 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f888f888f888f888f800f800f800f800f5fff5fff5fff5fff5f5f5f5f5f5f5f5
  | 3, 7 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00f800f800fa00fa00f000f000fa00fa00aa00aa00fa00aa00fa00aa00f8f8fcfcf8f8fcfcf8f8fafaf8f8fafa
  | 3, 8 => 0xfaf0faf0aa00aa00faf0aa00faf0aa00faeafaeafaeafaeafac8fac8fac8fac8faaafaaafaaafaaafaaafaaaf888f888faaafaaaf000f000faaafaaaaaaaaaaa
  | 3, 9 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf8faf8faf8faf8faf8faf8f8f8f8f8faf0faf0faf0faf0faf0faf0f8f0f8f0faf0faf0f0f0f0f0
  | 3, 10 => 0xfafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaaafafafaaafafafa00fafafa00fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaea
  | 3, 11 => 0xfafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf8f8f0f0fafafafaf8f0f8f0fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8
  | 3, 12 => 0xfc00fc00cc00cc00fc00cc00fc00cc00fafffafffafffafffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0
  | 3, 13 => 0xfcccfcccf888f888fcccfcccf000f000fcccfcccccccccccfcccccccfcccccccfca8fca8fca8fca8fc00fc00fc00fc00fc00fc00f800f800fc00fc00f000f000
  | 3, 14 => 0xfcf8fcf8f8f8f8f8fcf0fcf0fcf0fcf0fcf0fcf0f8f0f8f0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0cc00fcf0cc00fcecfcecfcecfcecfcccfcccfcccfccc
  | 3, 15 => 0xfcfcfc00fcfcfc00fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf8fcf8fcf8fcf8
  | 4, 0 => 0xfcfcfcfcf8f0f8f0fcfcfcfcf0f0f0f0fcfcfcfcececececfcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcfcf0fcfcfcf0fcfcfcccfcfcfccc
  | 4, 1 => 0xfcfcfcfcfcfcf0f0fcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcfcf0fcf0fcfcfcfcfcccfcccfcfcfcfcfc00fc00fcfcfcfcf8f8f8f8fcfcfcfcf8f8f0f0
  | 4, 2 => 0xfefefefeccccccccfefefefeaaaaaaaafe00fe00fe00fe00fe00fe00fc00fc00fe00fe00fa00fa00fe00fe00f800f800fcfffcfffcfffcfffcfcfcfcfcfcfcfc
  | 4, 3 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefefafafafafefefefef8f8f8f8fefefefef0f0f0f0
  | 4, 4 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00f000f000f000ff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00ff00aa00aa00aa00
  | 4, 5 => 0xff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00fa000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 4, 6 => 0xff33ff33ff33ff33ff0fff0fff0fff0fff00ffffff00ffffff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00
  | 4, 7 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55
  | 4, 8 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 4, 9 => 0xfff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00
  | 4, 10 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 4, 11 => 0xffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffa
  | 4, 12 => 0xffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000
  | 4, 13 => 0xffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ff
  | 4, 14 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffaa0000000000ffffa0a0ffffa0a0ffff8888ffff8888
  | 4, 15 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffcc00cc00cc00ffffcc0000000000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaa
  | 5, 0 => 0xffffeeeeffffeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccfcfcccccffffccccccccccccffffcccc00000000
  | 5, 1 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000fffff000f0000000
  | 5, 2 => 0xfffffcfcfffffcfcfffffcfcfcfcfcfcfffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaa
  | 5, 3 => 0xffffffcc00000000ffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff00ff000000ffffff0000000000
  | 5, 4 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffcc
  | 5, 5 => 0xffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333
  | 5, 6 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00
  | 5, 7 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafa0000
  | 5, 8 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2a3996123
  | 4, 0, 0 => 0x2898b932395000a8e657fdbe40025a8ba10791000a8e657a9c44002a37d9be07d000a8e657a9ca4002a399614775000a8e657283a4002a3995bd41d000a8e657e1be4a8e99a3532395400995ea7280b400298996106f9000a668d4c8e540026189a10791000a8e65799be4
  | 4, 0, 1 => 0x2657d9be02d000a8e657c9be4002a3995f610d000a8e657a94b4002a3995ea731000a8e65851e44002a3995be0e1000a8e657a9ba4a8e999dd954c9400a8e6584e104002a37a9be07d000a8e656c9594002a3995ea74d000a621e841e44a8e888b932395400a222e4c8e54
  | 4, 0, 2 => 0x2657a9be02d000a62657a9e44002a3995ea755000a8e657a4ba4002a3995ea10d000a8e656f9524002a3996138252a39962b840e55002a3995ea535000a8e65855b74002a3996016f9000a8e657d9be4a8e658ae10791400a8e658ca194a8e658ba09395400a8dea7281f4
  | 4, 0, 3 => 0xa8e657a9c64002a3995b3565000a8e657a9be4002a3995ea105000a8e657adbe4002a3995be0e9000a8e656f9514
  | 5, 0, 0 => 0x2a39ea658ca09596a2e899954c8e56002a3996328414e5002a3996326f5325002a3996324c8b45002658ca106f80b5002a399632840675002a397e32841e450029899632841e45002a3996324c8a05002a399632841d55002a3996327a9cf5002a3995f66f93250026589d954c8e55002988799541ce55002a399632841dd5
  | 5, 0, 1 => 0x261899e4655325002a3a12658c9dd5002a3996327c5e45002a399632840415002a38ca1073c1f5002a3996327d94c5002a39963286a105002a3996326f9565002a39956f444ba5002a399632841c55002a3996327c03c500298879954c8935002a3996117942c5002a3996327e1e45a8e9ba36324c8e56002a3995e84c8ba5
  | 5, 0, 2 => 0x2656f99541c0b5002a397e32840e55002a3996327d9c35002a38c9f67901f5002a3996267a9e45002658c9e40cc0b5002a399632829e45002a399632540335002a399632841be500298995be655325002a399632815e45002a3996326c96b5002a3a6a65841e45002a39961073c2c5002a39959541c4350025a8b995394765
  | 5, 0, 3 => 0x2a38c9954c8cd5002a399632654a25002a399632839e25002a3995724c8e55002a399632654af5002a39962a7d8e55002a3995ea654c75002a399632841c65002a3995bc41ce5500000a8e657a9ca4b02a3a6a77655326002a3995f67902c5002a3996326dd685002a399632790375002a399643841be5002a3a4e32841cd5
  | 5, 0, 4 => 0x25a8b9954c8b95002a3995eb654ba5002a399595394815002a3995952e83a50025a655323942d5002a39962e841e45002a399632818da5002a3995be655075002a399632841df5002658c9f070c0b5002a399632841e55002a399632790335002657a9952e80b5002a39956f41cc4500261899954c8e55002a3996327756b5
  | 5, 0, 5 => 0x2a3995b75ac2c5a8e5a8b9e4655326002a39956f47cba5002a399615841e45a8e5a8b9954c8b960029887995394765002a399632841e35002a3996327fde45002a3996326dd655002a3995be5f9075002a38c9b75ac1f5002a399632775225002a3996327c14c5002a399632771325002a3a7265841be50025a8b9e4655325
  | 5, 0, 6 => 0x2a39964d7a9e45002a3995f07902c5002a38c9dd4c81f5002a399632769275002a3996327c0425002a3995ea400ba5002a39963281ce5500298995ea654e55002a3996327c1c35002a38c9f07901f5002a3995f65bcba5002a3995ea6f9955002658ca107280b5002a3995be655145002a3995ea654ba5002a3996327a83c5
  | 5, 0, 7 => 0x2a38c9954c89a5002a3996326d15c500261899323945750025a8b9954c8e55002a3995dd4c82c5002a39963280de45002a38ca100f01f500298879954c8d25002a399632791545002a399632729565002a39962d841e45002a3995ea5f8ba5002a3996327d9be5002a3995be41cb35002a39963282ddf5002a3995f6791be5
  | 5, 0, 8 => 0x2a399532394615002a399632801d45002a3996325ac445002b499632840e55002a399632841c45002a39957841cba5002a39956f2e8825002a39962a791075a8e5a8b9954c8e56002a399626841be5002a399632841ca5002a3995be41c575002a39962a6f9325002a3996326e1325002a39963273c335002a3996100f02c5
  | 5, 0, 9 => 0x2a399632841bf5002a387d954c8e55002a3996327c1c55002c096a32841e4500261655323942f5002a3996597a9e45002a3995ea2e8575002a38c9953947d5002a3995ea728ba5002a39963283de45002a3995f66f8e5500298879e4655325002a3996327ec3c5002a399632841d05002a3995ea6f9325002a398232791325
  | 5, 0, 10 => 0x2a399615654a95002658c9e45580b5002a399632841d45002a38ca093941f5002989956f4c8ba5002a3995c4655075002a3996327c1be50025a8b932394575002a3996117902c5002a39956f41cc75002a36553239430500299969954c8e55002658ca105400b5002a39963284040596a2e655323941f60022e65532394225
  | 5, 0, 11 => 0x2a3995ea7902c50026189a10654e55002a399632801e45002a3996093942c5002a399632775075002658ca103a40b5002658c9953947a5002655bd072e80b500298879954c8e55002a3996324c83d5002a39957b41cc45002a3996327a9c35002a38c9ea7901f50023265532394215a8e99969954c8e56002b5a2a324c8e55
  | 5, 0, 12 => 0x2a3996327b1e45002c0a26324c8e55002a38ca1070c1f5002a39963286a095002a39962a7a8e55002a39963286ddd5002658ca107900b500298879864c8e55002a399632841505002b299632775225002a3995ea729955002a39956f450c75002a3995072e8625002a3a721e841e45002a38c97f4c8e55a8e9b9de32655326
  | 5, 0, 13 => 0x2a39956f560e55b02a3a26324c8e56002a399632840e95002a39956f41cba5002b49963270d325002a399613655325002a39963270d535002a399632841de5002a399632791565002a399632824ba5002a39961070c2c5002a3841e40b01f5002618996f4c8e55002a3996327d9ca5002a3996326dd675002a39963276d075
  | 5, 0, 14 => 0x2a3995fb7902c5002a3996327093250025a8b995418e55002a3996327edc35002a38c9fb7901f5002658c9954c8975002a38c9b93941f5002a399632841e45002618998e4c8e55002989956f41ce55002a3996326dd5c5002a3a5a658c9e45002a3996327f1e45002a3996320f0335002a39962a729325002a3995be5bd075
  | 5, 0, 15 => 0x2a39962a840ba5002a3995ea790ba5002a399632841d35002a3996326d16b5a8e5a8b995418e56002a3995ea5bcba5002a3995be4c84f50025a8ba10654e55002a3996106f9075002a39956f450ba50029887932394575002b999632841d65002a3996327903850021e655323940e5002a3a12327e5e45002a3995ea729325
  | 5, 1, 0 => 0x2a3995ea654c85002a3995ea654d25002a3996328403b5002a3996327c5c35002a399632860a95002a399632775685002a399632841e05002a3996327dce55a8e5a8ba10654e560025a8b9914c8e55002a399632790395002658ca1073c0b5002a3996327a9be5002a3995ea791be5002ae99632824d55002a399614768e55
  | 5, 1, 1 => 0x2a399632394345002a3996327d9505002a399632871b75002a39963272d325002a399632845e55a8e5a8b9914c8e56002a3996107a9be500261899954ace55002a3996327c1ca50028d96a2e4c8e55002a398232841e45002a39963282de45002a3996327d4e55002a3996327c9e450025a8b96f4c8e55002a39962c841e45
  | 5, 1, 2 => 0x25a8b9954c8e15002a399658841be5002a399632841cf5002658c9e44d80b5002a399632774765a8e8d96a2e4c8e56002a3996106f82c50028196a2e654e55002a399632841695a8e5a8b96f4c8e56002b4996327c0e55002a399632824935002b7a8e656f90750025a8b9954b8e55002658c9f67900b5002a38ca106f81f5
  | 5, 1, 3 => 0x2a3996327d9e45002a399632841d95002a399632841d85ae2a399632841e46002a3996327edbe5a8e5a8b9954c8e16002a39962c840e55002a399632655665002a3a5a92996325002b7a8e657a8ba5002a3996327c1bf5a8e8196a2e654e56002a3995be68d325002a3995ea6f8e55002a3996326dd595a8e5a8b9954b8e56
  | 5, 1, 4 => 0x2a3996326cd6b5002a3995f66f9075002a3995ea3944f5002a39963279136500000a8e657d9be4002a3996107942c5002a3995e40cc2c5002a3996326d15f5002a3995ca5bd075002a36f99541c1f50029887a10654e55002a3996326dc635002a3a4a658ca105002a39963270c335002a399632805e45002a38c9e40cc1f5
  | 5, 1, 5 => 0x2a37a9952e81f5002a3996556f9325002a3996327c15050025b8c9954c8e55002a39957b41cba5a8e658ade465532600261899954c8ba5002988796f4c8e55002a39959542ce55002a3995ea6549f5002a399632404e55002a399632841ba5002a39e2658ca105002a3996577a9e45002658c9b75ac0b5002a399632841e25
  | 5, 1, 6 => 0xa8e748b9954c8b96002a399632725325002658ca100f00b5002a3996327a9ca5002a3995f070c2c5002a39956f55d325002a3996328414b5002a399632841cc500265655323942e5002658c9dd4c80b5002a399632825675002658c995490e55ae2a399632840e56002a38c9f070c1f5002a399632835e45002658c9f07900b5
  | 5, 1, 7 => 0xb02a3a6a8d4c8e56002a3a5e327e5e45a8e5a8b96e4c8e56a8e658ad954c8e56002a38ca107281f50022665532394205002a3996327c1e45002a3996325583c5002a38c9b84c81f5002a399632820e55002a3996107a9ca5002a3995ea68ce55002a3996327d9cf5002c0a6a8d4c8e550025a8b96e4c8e55002a3996326dd6b5
  | 5, 1, 8 => 0x2a399632394835002a3996327bce55002b4a2e324c8e55002a39956f41cd25002a3996328403c5002658c9954c8d75002a399632729535002a3996326f8335002618999541ce55002988799547ce55002a3995be655115002a399615654b55002a3996326d56b5002a39963281cba5002a3996107282c5002a399632775325
  | 5, 1, 9 => 0x2a399632825e45002a3996557a8e55a8e5a8b9954c8ba6002a399632841e1500261899954c8935002a3996327edca5002a3996327916a5002a399632791525002a3a1e658c9b75002a39963276d325002a399632790325002a399613819325002a399632824d55b02a399632824e560025a8b9954c8ba5002a3995ea728e55
  | 5, 1, 10 => 0x2a39ea32841cd5002a399615655025002a398632841e45002a3996328414d5002ba99632809e45002a3996327903a5002a3996327c1cf5002a38c9323945d500261899954c8de5002a3996326dd5f5002a399632791515002a399632790665002658c9ea7900b5002a3996327a9505002658ca093940b5002a399657841be5
  | 5, 1, 11 => 0x27796a2e655325002a39956f41c9f5002a399632824e5500265841e40b00b5002a3996327b1c35002a399578444ba5002a399614654e55002a3996105402c5002a3995954c8bf5002658ca1070c0b500232841e407c0b5002a38ca105401f50025a8b99541ce55002a39963286de45002a399632845e45002a3996327ade45
  | 5, 1, 12 => 0xa8e657a9be4002a3995e45582c5002a3a0a658c9e45002bc99626841e45002a3995be6551f5002a35bd072e81f500298879954c8ba50025a8b9954c8935002a38c995464e55002a3995ea654c45002a39963270d565002a38c9e45581f5002a3996327a4e55a8e5a8b99541ce56002a3996327a9e45002a3996328414c5
  | 5, 1, 13 => 0x2a3996327283350026189995394765002a399632840425002aa99632655655002a399632839e45ade5a8b9954c8e56002a399632841c35002a38ca107901f5002a3995be655155002a399632831e45002658c9fb7900b5002a3995f66f995500298985954c8e55a8e7796a2e6553260029865532394315002a3996327d83c5
  | 5, 1, 14 => 0x2a3996327ede45002a39963270c395002a3996326e4e55002a399632799e45002658c98a4c8e55002a3a72657a9e45002a399632840435002a39962d791325002a3996328256b5002a39956f564a95a8e658b99549ce56002b499632791325002a399632791535002658c9323945a5002a3995954c89e5002a3996107902c5
  | 5, 1, 15 => 0x2a3995be654825
  | 6, 0, 0 => 0x2b7a32658c932395800a8e658c9f65f8e56a8e6596a326556b2a5c00a8e325bd3224c1f6002ae99632654d51d9800a8e4d655073941f6002a39963265532319800a8e658ca10394526002a399632460e515d800a8e658c9c35f9326002a39ea32654ca1d9800a8e327917e4c81f600265655323942c02d800a8e32655093941f6002a3996326556741d800acaa399632775326
  | 6, 0, 1 => 0x2b29963265567489800a8e658c9955a0936002a399632654e5201aa39de658ca26655327002a399632655323e580099632840e502c076002a3996324c8f6395800a8e6595dea654e5600265655423942c02d800a8e8199632394576002a399632841e4355800a8e658c8e513c4a6002a399632768e51d9800a9ea399632791326002a39963284183395800a8e658c9954c8d96
  | 6, 0, 2 => 0xabaa39962e65532395c00a8e658c97c4c8e56002ae99632759954c9800a8e658c9953944c6002a3996324c8e115d800a8e658c9e45ed326002a3996326553210d800a8e658c9fb654936002a39956f4c8930b1800a8e9a879954c8e56002a3996326553231d800a8e658c9dd4c8da6002a3995e45f9320b1800a8e324c8e513c1f6002a39965770d6f4c9aa3a6265879954c8e57
  | 6, 0, 3 => 0x2658c97b4c8e502d800a8e658c9e44c8466002c0a6a5a65532395800a8e658ca0645ce56002a399632655323cd800a8e32655323941e6002a3995323944f0b1800a8e658c9ed654e56002a399632654fb395800a8e658c995394736002a3996325bd072e9800a8e658c99543ce56002a399632655323c5800af265899954c8e56002a3996325bd32119800a8e658c9f0791956
  | 6, 0, 4 => 0x2a38c9e46713207d800a8e7799632654766002a399632654e5209800a8e658ca0d654e56002a399632841f9791800a8e658c9b54c8e56002a399632654ba0cd800a8e658ca107916f6002a399632654e5129aa39963268d32394577002a38c9954c89f07d800a8e9c879954c8ba6002a3a12325bd17395800a8e658c9dd655326002658c9f0654e502d800a8e658c8ba1d8576
  | 6, 0, 5 => 0x2a3996326553219d800a8e65655323d4266002a39963270d322cdaa39962e899954c8e57002a397e32791954c9800a62658c9e4655326002a3996326c1320f1800a8e65791a34c82c6002a38c9e44c8b307d800a8e658c9d5655326002a3996325b932395800a8e658ca10791026002a3996325c132395800a8e658c995585326002a38c9954c8e507d80099632655322e80b6
  | 6, 0, 6 => 0x2a399632655323c1800a8e9c985954c8e56002a3996327c16f24d800a8e658c8e51884e60029ca621e65532395800a8e658c99524c766002a38c995508e507d800a8e658ca1c841e46002a39964d5ed07395aa3996326556b2a4637002a3995954c89f0b1800996326f9954c80b6002658ca105bce502d800a8e65942324c8e56002a3a71954c8e50c5800a8e658ca106543c6
  | 6, 0, 7 => 0xa8e8d996324c8e51d9c00995a34c8e50b00b6002658ca10790e502d800a8e658c99559d276002a3996326555041d800a8e32654e512c1f6002a3996326554e4c9800a8e658c90a394576002a3995954c8e50b1ac0a8e9a969954c8e57002a3996328419531180099643655322e80b6002a39963284150395800a8e6595d6f4c8c76002658c9954c88a02d800b025a8c99541ce56
  | 6, 0, 8 => 0x2a38c9864c8e507d800a8e658ca10394626002a3996325e532395800a8e658c91f394576002a399595508e50b1800a8e658c9bc4c8e56002a39963284195371800a8d954c8ba0b01f6002a39963265534395800a8e6f8c9954c88d6002a3996438ca10791800a8e658c99541cd26002a3996327b16f395800996327919541c0b6002a39964d655072e9800a8e65791322cc2c6
  | 6, 0, 9 => 0x2a3996326dd6b4c9aa399632655323d4577002a399632715954c9800a8e658c9a95bce56002a39ae324c8e5149800a8e65654e512c2c6a8e658c9954b8e51d9c00a8e618c932394576002a39963265532121800a8e658c9322e84f6002a39963f655322e9800002a399632841be5002a39965a8ca10791800a8e658c9b0655076002a399632840e501d800a8e7f8c99545ce56
  | 6, 0, 10 => 0x2a3995864c8e50b1800a8e658c9954c8aa6002a3996327d8e515d800a8e658c9e84c8e56002b6a8e658ca10395800a8e748c9954c8e56002a38c9cf6553207dac0a8e5a8c99541ce57002a399632869954c9800a8e658c9c34c8576002a38c9e44c85707d800b027796a32655326002a3996325bd56395800a8e658b995394766002a39963270d6f1d9800a8e658bd954c8e56
  | 6, 0, 11 => 0x2a39963a655322e9800a8e658c97b4c8e56002324c8e515c1f02d800a8e658c92b394576002a399632655672a5800a8e658c995478e56002c096a326553224d800a8e658ca1015c466002a3996325bd320f1800aa6658c9954c88f6002a39963279156395800a8e658ca10528e56a8e8199632654e51d9c00a8e575bd323941f6002a399632655321058009963275d954c80b6
  | 6, 0, 12 => 0x2a39963270d784c9800a8e978c9f9654e56002a399632655322e9800a8e9a995e465532600265655323d42c02d800a8e658c96f4c8c46a6e5a8ca2665532395c00a8e658c995378766002a3996325bd11395800a8e6573d954c82c6002a39956f41ce52e9800a8e658c96f3944e6002a3996327c195395800a8e657913215c2c6002a3996328116f395800a8e658ca10644e56
  | 6, 0, 13 => 0x2c096a2e65532395800a8e658c9ca654766002a3996327c100395800a8e658c995508ba60029a995954c8e502d800a8e658c9e4769326002a3996326f9954c9800a8e658ca105bce56002658c9954c8da02d800a8e6597a32840e56002a399632654e51e580099532394570b00b6b02a39de5a8c9954c9c00a8e3268d323941f6002a3a5a8d99632395800a8e658c9f0791326
  | 6, 0, 14 => 0x2a397e3265532395800a62658c9954c8e56002a3995a34c8e50b1800a8e658ca10790e560027a8c9954c8ca02d800a8e658c9e46546d6002a399632654ba12d800a8e658ca10408e56b02b796a3265532395ea39f2658c99541ce57002a399643655322e9800a8e8d99632840e56002a39963165532395800a8e658ca106a4e56002a39963265532229800a8e658c9954c8906
  | 6, 0, 15 => 0x2a3996325d132395800a8e65689323942c6002a39963272132395a7699632899954c8e57002a3996326553f395800a8e658c9e44c8b16002658c9da4c8e502d800a8e6590dbe655326002a3996324c8c715d800a8e658c9f05f8e56002a3a4e32735954c9800a8e658c9934c8e56002a3996327919541d80000261899954c8e55002a39ea658c9b74c9800a8e798c9954c8ca6
  | 6, 1, 0 => 0x2b29963279195489800a8e6595df05bce56002658c99541ce502d800a8e658c9954c8fa600000a8e658c9e40cd400a8e658c9bb655326002658c9953946d02d800a8e658ca104c83c6002a3996326551a24d800a8e8499632841e46002a39963265532309800af26589932394576002a3995a3508e50b1800a8e658c9864c8ba6002a3a721e65507395800a8e658c995570a96
  | 6, 1, 1 => 0x2a39963275d954c9800a8e32655323d41f6002a3996328418e395ac0a8e5a8b9954c8e5700000a8e656f99541d400a8e658c995569076002a3996326553223180099632655323a8056002a399632719954c9800a8e658c9954c8e06002a3996326c5954c9800a8e658c995394326002a3996326f97e4c9aa399626879e4655327002a3a72658ca10791800a8e658c9954c8f46
  | 6, 1, 2 => 0x2658c9322e85702d800a8e658c9955a8e56002a3996327917e41d800a8e658c9953f0686002a39862665532395800a8e325bce51d81f6002a3996323948215d800a8e658c995548e56002b7a8e658ca10791800a62658c9864c8e56002a39963265527355800a8e658ca20655326002a39963239457129800a8e658c9e44c85e6002a3996575bd322e9ac0a8e658c99549ce57
  | 6, 1, 3 => 0x2a399632841e46dd8009de658c9954c80b6002b799632840e502d800a8e65655323d42c6002a3655073942c07d800a8e658c9aa654e56002a399632654e50d9800a8e658ca10654e16002658c9984c8e501d800a8e658c96f41c936002a39963265532331800a8e658c9914b8e56002a3a2e325b132395800a8e658c9323945f6002a38c9323945707d800a8e658c995414e56
  | 6, 1, 4 => 0xb02a39d632655322e9c00a8e654c8e515c2c6002a39963268132395800a8e659596f4c8e56002a399632654930cd800a8e658ca10818e56002a39963241ce513d800a8e658c9a34c8ba6002a3a721e6553224d800a8e89996324c8e56002a39956f394760b1800a8e658c9954c8656002aa9963265522395800a8e658c96f394396002a39963263d32395800a8e658c8931d8576
  | 6, 1, 5 => 0x2a399542394570b1800a8e325e1323941f6002a399632795954c9800a8e658c9d75f9326002a39963270d322c1800a8e658ca09654e56002a3a6a6565532395800a8e65655323942d6002658c9954c89302d800aeaa399632841e46002a3996325bd2e395800a8e658c9e4655146002a39963265532369800a8e658c9ee4c8e56002a399595508f50b1800a8e323945712c1f6
  | 6, 1, 6 => 0x2a39962e791954c980099632655143940b6002a39963284128395800a8e81996325bce56002a39963266932395800a8e653945712c2c6002ae9963265532355800a8e658b9954c8b96002a39963261132395800a8e658c9df655326002a399632655671d9800a8e658c9914c8e16002a39ea3265532329800a8e656553227c8a6002a3996327a9e4655800a8e758c9954c8ca6
  | 6, 1, 7 => 0x2a399632654e5199800a8e658c9953946d6002658c9ea654e502d800a8e655e1323942c6002a39964d6550724d800a8e658c995394776002a3a368199632395800002a3995ea654ba5002a3996326550727d800a8e658c9955aca66002a399632655322e1800a8e658c9be4c8b36002a399637654e51b5800a8e658c9da4c8e56002a3996327919549d80096a26879954c8e56
  | 6, 1, 8 => 0x2bc995954c8e50bd800002a3996327c1c35002a3a72656f9954c9800a8e32655321181f6002a399632791072cd800adea3996324c83c6002658c99549ce502d800a8e6a996324c8e56002a3a3e328417e3958009962e655323940b6002a3996326550e395800a8e658c96f4c8e16002658c9c35bd3202d800a8e658c99541ce56002a36553224c2c07d800a8e658c995544e56
  | 6, 1, 9 => 0x2aea8e658ca10791800a8e8f97a324c8e56b025a8ca2665532395c00aea658ca02654e56002a3a6a6565532341800a8e658c995434e56002a399632841e45ad800a8e658c9953943a6002678c9954c8e5025800a8e658c99558ce56002a3996324c8e5181800a8e658c9f0394576002b7a8e658ca04395800a8e32655072e81f6002afa8e658ca10395800a8e658c93224c4f6
  | 6, 1, 10 => 0x2a3996326552e385800a8e658ca1070d956002a38ca107919507d800a8e658c9c34c8626002a3a56658c932395800a8e7399632655326002a3995954c8460b1800a8e658c9eb654e56a8e6589a1e65532395ea396a26879954c8e57002a3996324c8ba15d800aca658c995488e56002a399632840e5221800a8e6568d32394286002a39863284195395800a8e658c96f2e8766
  | 6, 1, 11 => 0x2a3a6a656551d395800a8e658c98641ce56002a3995a34c8f50b1800ade658ca04624e56002a39963c8c9954c9800a8e7799632655326002a39964465507395800adea399632840e56002a3996326f93215d800a8e658c9e3655326002a39963282d8e395800a8e65655072e82c6002a3996325bd4c4c9800a8e658ca1b654e56002658c9954c8de02d800a8e658ca11654e56
  | 6, 1, 12 => 0x96a2e65532395400a8e65841e46542c600298996324c8e515d800a8e84655173942c6002a399632615323958008ca10654e507c0b6002a3996328a9e44c9800a8e658c8ba15c4b6002a39963285a10655800a8e6590d322e8576002a3996326556b29180099632655323940e6002a3996324c88a15d800a8e658c9954e4e56002a399632871952a5800a8e65855e4655326
  | 6, 1, 13 => 0x2b79963284189395800acaa399632655676002a399632795a34c980096a3265532394006002a3996325e1322e9800a8e658ca26841e46002a399632841b739580099632729954c80b6002a39963273d9541d800a8e658c9953944d6002a49963265532395800a8e658c995394126002a3996326553224d800a8e658c9954c8c16002a3996327910715d800a8e658ca1073ce56
  | 6, 1, 14 => 0x2a399632841e4489800a8e658c995348766002658c9e46547602d800a76658c9954c8e56002658c9073945702d8009963265522394036002a3996325bd1f395800a8e658c995450e56002a399632655501d980099610654e50b00b6002a3a0e3265517395800a8e658c995508936002a39d632655322d9800a8e658c9af655326002a3996575bd07395800b025a8c995394766
  | 6, 1, 15 => 0x2a38c995558e507d800a8e327916f4c81f6002a39963263532395800a8e3266d323941f6002a39963250d32395800a8e658c9b065476600000a8e658ca10729400a8e658c9d74c8576002b799632791d64c9800a8e658ca10791cd6002a38c9a9654e507d800a8e7a99632841e46002a3996327a995395800a8e6590d784c8ba6002a3986325bd32395800a8e658c99524c4b6
  | 6, 2, 0 => 0x2a399632791955a1800a8e658ca10608e56002a399632654f8395800a8e658c9ea791326002a3996326555e395800a8e658ca10654c76002a3996327d96f395800a8e658c99549ce56002a39963268d07395800a8e658c9864c8936002a39962e65532395800a8e658c99e4c8e56002a396a2e65532395800a8e658ca094c8e56002a399632655592a5800a8e658c9c35bd326
  | 6, 2, 1 => 0x2a3996327a900395800a8e658c9fb791956002a3995e45bd320b1800a8e658c9f6790e56002325bd323941f02d800a8e658c96f4ace56002a3995323d4570b1800a8e8299632654e56002a38c9954c83c07d800a8e656a5953942c6a8e8d996324c8e515dc00af26589a10654e56002a3996325bd32109800a8e648c9954c8e56a8e8099632655322e9c00ade658ca024c8e56
  | 6, 2, 2 => 0x2a3996324c8da15d800a8e658c9323943e6002a399632845a339580099632655683940b6002a399632655252e9800a8e658c9954c8de6002a38c9954c8c407d800a8e658c9954c89c6002a38c995444e507d800abaa399632769326002a3996575bd3224d800a8e65655323d4ba6002a38c9954ece505d800a8e848c99545cba6002a38ca04654e507d800a8e65655563942c6
  | 6, 2, 3 => 0x2a38c9323946207d800a8e65811953942c6002a39963283195395800a8e84996326dce56002a3996575bd14395800ac2658c995410e56002a3996295bd32395800a8e658c9e4511326002658c9fb654e502d8009956f4c8e50b00b6002a3996535bd32395800a8e618c98e4c8e56002a3995954c83c0b1800a8e9a99532394576002658c93224c5702d800a8e658c9ea5f8e56
  | 6, 2, 4 => 0x2a39963268d3224d800a8e658c9ca655326002a3996326552a395aa396a32791cd655327002a39963265532125800a8e65655323102c6002ae996324c8d515d800a8e658c9952a4636002a39963265532345800a8e658c9974c8e56002a399595444e50b1800a8e7a8c9323285760029f9963265532395800a8e32841953941f6002658ca10654ba02d800a8e658c9954cce56
  | 6, 2, 5 => 0x2a399610654e50b1800a8e654c8e51882c6002a3996323946d15d800a8e658c98e4ace56002a3996325bd3231d800a8e658c9954c8ef6002a3996327ede45f980099632655674c80b6002a399632841c34c9800a8e658c9954c8df6002a38ca107913207d800a8e658c99541cf56002a39963283995395800a8e65899be655326002a39961565532395800a8e658c9954c8c06
  | 6, 2, 6 => 0x2a399632711954c9800a8e658c99554ce56002a39963265532361800a8e324c8571181f6002a38ca10400e507d800a6e5a8c9954c8e56002bc996265bd32395800a8e658c9b44c8ba6002a399632655321a9aa39e65a8c9954c8e57002a3996327c1e45bd800a8e658c9e4654766002a39963269995395800a8e658c907394576002a398e3265532395800a8e658c9ac655326
  | 6, 2, 7 => 0x2658c9953947602d800ab6658c9954c8d56002a38ca105f8e507d800996326556b2a40b6002b299632654e51edaa3996326dd32394937002a399632655562e9800a8e3265517394116002a39963271d954c9800a8e658c9884c8e56002a3996327b56f395800a8e65841e44c82c6002a3996326a5952e9800a8e32645323941f6002a3a721e654e51d9800ad2658c9954c8e56
  | 6, 2, 8 => 0x2a3995914c8e50b1800ade658c9d64c8e56002a39963269d95395800a8e658ca10734e56002b5a8e658c9e44c9800a8e658c97b4c8c46002a3996325bce5209800a8e658c9ca5f9326002a39953215c460b1800a9ea399632840e56002a399610400e50b1800a8e658c9d0655326002b299632488e515d800996327c16f3940b6002a399632791954a5800a8e658c99557ca66
  | 6, 2, 9 => 0x2a3996326553222d800a8e8d8c9323941f6002a3996327917e1d9aa3a6e5a8c9954c8e57002a39962d65532395800a8e658c995444ba6002a38c99541c9307d800a8e658417e3942c6002a399632811952e9800b02a399632841e46002a39de658c93215d800a8e325bd323941f6002658c96f4c8ba02d800a8e658c97841ce56002a3a2e325f932395aa3996326556b2a4a47
  | 6, 2, 10 => 0x2a399632841e40f1800a8e655bd323942c6002b5996325b532395800a8d95394760b01f6002a39963279995395800a8e658c93224c576002a399632655323c9800a8e658c995480e56002a3a72657a995395aa39965a8c9954c8467002bc9962663932395800a8e658c9e45b1326002a3996325bc931d9800a8e658c9f0394626002a3996328417b395800a8e658c9955a0e56
  | 6, 2, 11 => 0x2a3996327ede44c9800a8e658c914394576002a39956f508e50b1800a8e658c99541c466002a3a36654c8e50b1800a8e658c8e51d84f6002a399643655112e9800a8e326552e3941f6002a399632841952e9800a8e656550724c2c6002a3996324c8ba189aa39962e655323941f7002a3996326556b49d800a8e658c9b24c8e56002a3996327ed95395800b025a8c9e4655326
  | 6, 2, 12 => 0x2a38c98e4c8e507d800a8e658ca106548a6002a3a0632654e507d800a8e658c9954c8406002a39964d654e5209800a8e658c9b75ace56002a38ca10670e507d800a8e658c9ea394576002a399632655674c9800a8e658c9e44c802600000a621e65532395400a8e9c879954c8d26a8e658ca2665542395c00a8e658c89315c4b6002a399632841be655800a8e658c9bf655326
  | 6, 2, 13 => 0x2b7996324c8e516d800a8e618c9954ace56002a39ea326553226d800a8e658b932394576a8e5a8c9cd65532395c0099632655323480b6002b7a8e658c9c34c9800a62658ca10654e56002a39961068ce50b1800a8e658c9784c8936002b7a8e327913207d800a8e6567d323942c6002a3995954b8e50b180099632655504c80b6002a399643841952e9800a8e658ca10394846
  | 6, 2, 14 => 0x2a39958e4c8e50b1800a8e7d99632654e56002a3a0665654e50b1800a8e32655323841f6002658c9b06553202d800a8e658c9443944b6002a399632811d7655800a8e658c99527c766002a399632645322e9800a8e6593632841e46002a3a1a658c995395ac0a8e5a8c9e4655327002a399632729322cd800adea3996327d8e56002a39963249ce515d800a8e658ca10400ba6
  | 6, 2, 15 => 0x2a399632790761ad800002658ca107900b5002a38ca064c8e507d800a8e658c995394746002a3996327e195395800a8e325f9323940f6002a399632790b31d9800002a399632841505002a3995a14c8e50b1800a8e658c9fb73d956002658c9954c8d5011800a8e658c9f05bce56002b7a8e65791320b1800a8e658c995394766002a3996326556b2a5800a8e658ca105f8ba6
  | 6, 3, 0 => 0x2a3a36658c9322e9800a8e658c9954a4e56002a399632751954c9aa39ca658c9954c8e57002a39963265530395800a8e7a99632655276002a3a5e658ca10791800a8e658ca1075d956002a3995954c8e10b1800a8e658c9f0790e56002a3996326b5954c9800a8e658c96f4c8ba6002a38c9952e87607d800a8e98879954c8e56002a39963265532259800a8e658c932378576
  | 6, 3, 1 => 0x2a3996327c595395800a8e658c9ca4c8576002a3996435bd322e9800a8e848c99545c936002658c9954c8e902d800a8e658c96f4c88a6002a3996326dd22395800a8e658c9904c8e56002a3995952e8760b1800a8e658c9b441ce56002a3996064c8e50b1800a8e658c9954c8926002a38ca103945707d800a8e658c995500e56002a3996326f96f4c9800a8e658f9954c8e56
  | 6, 3, 2 => 0x2a399632841e402d800a8e65840e515c2c6a8e658ca2668d32395c00a8e658ca103f4e56002a39ba658c9954c9800a8e658c9954b8ba6002a3995954c8e50ad800a8e658c9e45bd076002a3996324c8e514d800a62658c96f4c8e56002bc9862665532395800a8e658c9954c83f6002a399632618e51d9800a8e65841953d42c6002a39963277532395800a8e658c932394356
  | 6, 3, 3 => 0xa8e655bd072e9400a8e658c99541c3c6002a399632791950cd800a8e658c9d4619326002a3a721e791954c9800a8e658c9cf654766002a3a6a6584195395800b025a8c9954c8e56002a399632840e50f1800996328419524c0b6002b59963262532395800a8e658c9e41d8576002a39963284195369800a8e32655323b41f6002a3a3e658ca10791800002a399632791565
  | 6, 3, 4 => 0x2aea8e658c9955a180099632791954c80b6002ae9da658c9954c9800ac2658c995488e56002a39ea3284195329800a8e658c99551c936002bc996266552b395800a8e658ca05654e56002a399632655504c9800a8e658c9952f8766002a38c99547ce507d800a8e658ca1a819326002a399632639322e9800a8e6595d6f394766002658c96f41ce502d800a8e8199632654ba6
  | 6, 3, 5 => 0x2a3a16658c9954c9800a8e65899ea654e56002a399595394821b5800a8e3270d954c81f6002a3996326c1954c980099632654e50cc0b6002a39963282995395800a721e655323940b6002a3a3d7e4c8e50b1800a8e658ca10768e56002a39963275d6f4c9800996323947615c0b6002a39963265507311800a8e658c9954c8c86002ae9963284195355800a8e658c9954c8d26
  | 6, 3, 6 => 0x2a39956f4c8f50b1800a8e65935e4655076002a399632819322e9800a8e658c9714c8e56002a3a52658c995395800a8e61655323942c6002a39963268ce51d9800a8e658c9a9654936002a38c9954c8bc07d800a8e658c9f441ce56002a39963241ce5189800a8e658ca106f9326002a38c9f6654e507d800a8e658c995504e56a8e658ca1e6dd32395c00a8e656551f3942c6
  | 6, 3, 7 => 0x2a399632841e441daa399632899954c8f57002a398a3265532395800a8e6570d954c82c6002a399632654e52ad800a8de4655320b01f6002a3996325cce51d9aa399632841e4394937002a3996325a0e515d800a8e658c995394376002a38c9954ace507d800a8e658c1954c8e56a8e658b9954c8e51d9c00002a399632841e45002a3996326555624dac0a8e5a8c9954c8e57
  | 6, 3, 8 => 0x2a3996325bd32369800a8e658c9e44c84f6002a3996324c84f115aa39962e65532394ba7002a3a1e658c9952a5800996327917e4c80b6002a399632779954c9800a8e658c9fb394576002a39963265532375800a8e326dd323941f6002a3995f6654e50b1800a8e658c9864c8d26002a399632841ca2e98009963262532394026002a3996326553232d800a8e658ca184c8e56
  | 6, 3, 9 => 0x1954c8e50b01f02d800a8e656552b3942c6002a39963241c57119800a8e658ca0465493600265899954c8e5005800a8e658c995468e56002a39963269595395aa39962687a10654e57002a3a6a655bd32395800996325bd3224c0b6002a3996326553a3958009964d655073940b6002a3996598ca10791800a8e658ca102e8576002b78c9894c8e507d800a8e658c9323946c6
  | 6, 3, 10 => 0x2a3996326556745d800a8e658c9674c8576002658c9323944f02d800a8e656dd323942c6002a3a12658c995369800aba658c96f4c8d56002a3996285bd32395800a8e7a8c96f4c8ca6002a39de658ca10655800a8e7f8c99540ce56002a3a6a8d99532395800a8e658c99141ce56002a399632840e5179800a8e658c995444936002a399632655323a5800a8e3265532328136
  | 6, 3, 11 => 0x2a3996325bd07395aa39f2658c9954c8e57002a3a4e658ca10791800a8e658c9953d4766002a39962e65506395800a8e326553231c1f6002a3996325bce51b5800a8e9c9956f4c8ba6002a3996328419524d800a8e8f8c97e4c8ba6002a3996324c893189800aaaa3996326556b6002a3a1232654e51f9800a8e654c8e51884f6002a3996324c8e528d800ade65625323942c6
  | 6, 3, 12 => 0x2a399632841e4625800a8e9aa0665654e56002b7a8e658c9f0395800a8e658c8e51d8576002a3a36658c907395800a8e32655323b8156002a398632655322e9800a8e658c96b2a4576002a399632791954c9800a8e658c9954c8456002a3996327c1c3655800af226655323941f6002a3996324c8e5141a8099632899954c8e57002a399632655322e5800a8e658c99547cba6
  | 6, 3, 13 => 0x2658c9954c8e502d800a8e658c9df63932600298996326551f395800a8e658c995394876a8e6589a1e5bd32395c00a8e658c9f6654ba6002a3996328410024d800a8e658c9ca4c8b06002b2996325bd22395800a9e658c932394546002a39963279195509800a8e656553231c2c6002a399632654e50cd800996326553227c0b6002a3a721e65532395800a8e658c9954f8e56
  | 6, 3, 14 => 0x2a3996326555a4c9800adea3996326f9326002a3996327e995395800a8e77996325bd326002a399632841ea791800a8e658c995394716002a399632655323b1800a8e32654e52081f6002c08c9954c8e5089800a8e658c9e44c8336002a39962e8419539580099632791322cc0b6002a3995954c8f10b1800a8e658ca1070d6f6002a3996327919512d800a8e658c9914c8936
  | 6, 3, 15 => 0x2a3996326dd322e9800a8e658c978394766002a399632791864c9800a9a65655323942a6002a3995be6553241d800a8e658c9fe791326002b79963284202395800a8e658c99557ca96002658c995508e502d800a8e65655323cc2c6002a3996328417e24d8008c9954c8ba07c0b6002b999632759954c9800a8e658c9ce655326002a3996326552b2e9ac096a32655323941f7
  | 6, 4, 0 => 0x2a3a721e61932395aa3a6e7a8c9954c8e57002a38c99524c7607d800ade658c9894c8ba6002a39956f4c8e513daa39965a8c9954c8e17002a3996327917e4c980099632654e512c0b6002a399632600e51d9800a8e658c98e41ce56002a39963265532245800a8e8d9de658c9326002a3996324c8e5159800a8e658c900394336002a39963265509395aa39963276932394937
  | 6, 4, 1 => 0x2a39962a655322e9800a8e8d996324c8936a8e6596a3281932395c0099632619323940b6002a3996325f8e50cd800a8e658c9d3655326002a3655323942c07d800a8e658ca10654de600265655322e82c02d800a8e658c9814c8936002a3996326553239d800a8e658c9954f4e56002a3996325bd3224d800a8e659359541ce56002a399595394820b1800adea399632791076
  | 6, 4, 2 => 0x2a3996324c8d215d800a8e658c9951d8466002a3996324c862125800996327913215c0b6002a399632841e407d800a8e658c9504c8576002a39959524c760b1800a8d95508e50b01f6002a3a125d8c995395800a8e658c96f450e56002a3996324c8e513d800a8e658ca107902c6002a3996577916f4c9800a8e658c99541ce16002c096a324c8e515d800a8e658b9914c8e56
  | 6, 4, 3 => 0x2a3996326c13215d800a8e658c9955acda6002a3a2a3265532395800996575bd323940b6002a39961584195395800adea39963275d326002a399632841ca655800a8e658ca10790ca6002a3a067799632655800a8e6596232841e46002a3996326552e24d800a8e658c9ff654e56002658c9cf6553202d800a8e658ca0641ce56002a3996327a96f395800a8e658c9f15e0e56
  | 6, 4, 4 => 0x2a3996326553227d800aca658ca06488e56002a3996326393224d800a8e8199632654936002a3996326554c41d800a8e658c9e468d326002a39963267532395800a8e32655322a81f6002a3996328aa10395800a8e658c9ea790e56002a399632841e42a5800a8e658c9e0655326002bc99626655322e9800a8e658c8e513c4b6002a3996325bd27395800a8e658b96f4c8e56
  | 6, 4, 5 => 0x2a38c9f0654e507d800a8e658c9e4671326002a38c9954c8e5081800ade658c9d762532600000a8e658ca1073d400a8e658d9323944f6002a3a6a6165532395800a8e658c995575326002a38c97b4c8e507d800a8e658b1e4655326002a39963279132285800a8e658c932394446002a399632655320ed800a8e658c995518936002a3995954c8e5071800a8e659259541ce56
  | 6, 4, 6 => 0x2a39963283991395800a8e658c995430936002a3996468c995395800a8e658b9954b8e56002a399632654ba209800a8e658c9e44c8b36002a3a3e324c8e5179800a8e658c9ae655326002a3996325bd323798009963268d323940b6002a3996324c8e52b9800a8e658c93232c576002a3996327d8fd395800a8e6595d32394626002a39963265532395800a8e657a9954c8ba6
  | 6, 4, 7 => 0x2a3996328193224d800a8e65935ea654e56002a3995f0654e50b1800a8e655ed323942c6002b2a02658c995395800a8e9c9956f41ce56002a39fa3265507395800a8e8f8c97e41ce56002a39963265538395800a8e658c995508e56002a3996327c1c34c9800a8e658ca244c8e56002a38c9954c8ba07d800a8e6590d954c89f6002a399632701954c9800a8e658c9e44c86b6
  | 6, 4, 8 => 0x2a39963265554395800a8e65655322e82c6002a39ea5c8c9954c9800a8e43655322e81f6002a39863265507395800a8e32655322281f6002a3996327296f4c9800a8e658b610654e56002a3996324c8e5041800a8e658c96f4c8496002a399632654e512d800a8e326f9954c81f6002a38ca105bce507d800a8e9b879954c8e56002a3996265bd322e9800a8e668c9954c8e56
  | 6, 4, 9 => 0x2a3996105bce50b1800a8e658c9e44c8db6002a3996327157b4c9800a8e658c9c3655076002a3996328409315d800a8e658ca03654e56002a399632654e51f1800a8e327919541c1f6a8e658c99549ce524dc00a8e658c9955a5326002a39963261932395800a8e658ca1070ce56002988c9954c8e507d800a8da34c8e50b01f6002a38ca10790e507d800a8e658c995488da6
  | 6, 4, 10 => 0x2a3996327913215d800a8e65655322282c6002a399632654e5191800002a3996327d9e45002a3996324c857115800a8e658c9954c8d06a8e6596a326dd32395c00a8e658c9954c8e26002a39b632654e51c1800a8e65655073946d6002a3996327916f1d9800a8e65655422e82c6002a39963265512395800a8e656f9954c82c6002a3996326b16f4c9800a8e658b9954c8e16
  | 6, 4, 11 => 0x2a399632394570cd800a8e658c9954c8be6002a3996575bd32395800a8e9c87932394576002a3995e4655070b180099632655323d40b6002a3996327d9e441d8008c99541ce507c0b600298995954c8e50b1800a8e65961be655326002a399610790e50b1800ad2658c96f4c8e56002a39963273d954c9800a8e658c96f54ce56002a39963265532315800a8e658c98e4c8de6
  | 6, 4, 12 => 0x2a3996326551d395800ade658c98941ce56002658c9323945702d800a8e3275d954c81f6002a3995a35bd32395800a8e658c9f05ece56002a399632871952d5800a8e8f8c97e4c8936002a39d232655322e9800a8e658c9b741ce56002658c96f3947602d800a8e658ca10655676002a39964865532395800a8e656553f3942c6002a39963276932329800a8e658c9951d83c6
  | 6, 4, 13 => 0x2a399632791784c9800a8e658c9f0654ba6002a3986326553224d800aaa658c9954c8d56002a3996325ed322e9800a8e658c9924c8e56002a3995954c8f40b1800a8e658cd954c8e56a8e77996326553215dc009959541ce50b00b6002a399632654c41d9800a8e658c9da4c8a96002a39963265532255800a8e658c99547c936002a3996327905712d800a8e658c9954c8d66
  | 6, 4, 14 => 0x2a39963268d42395800a8e658c9fb5bce56002a39963268932395800a8e658b1954c8e56002a3996325cd32395800a8e6593507394576002a3996327d99524d800996323945712c0b6002a39963239476189800a8e658c96f5a0e56002a3995d7655320b1800a8d954c8f50b01f6002a399632841ca4c9800a8e658c9a34c8e56002a399632655454c9800a8e658a99541ce56
  | 6, 4, 15 => 0x2a3996326552b24d800a8e608c9954c8e56002a3996327f532395800a8e658ca10790766002a38c9954c8da07d800a8e658ca105bcba6002a3996326554f4c9800a8e6595632791326002a399632818e52a5800a8e658c9d9655326002658c9784c8e502d800a8e658c99541cc76002a399632761954c9800a8d32394570b01f6002aea8e658ca09395ab8a8e658c9e4655327
  | 6, 5, 0 => 0x2b5a8e658ca10395800a62658c9954c8ba6002a3995a34c8ba0b1800a8e658ca10790ba6002a39963265532251aa3a36658ca264c8e57002a3996326dd3224d800a8e658c932394586002a3a4a658c9954c9800aca658c995594e56002a3996326fd6f4c9800a8e658c9fb790e56002bc9962665507395800a8e659319541ce56002a3a69954c8e507d8008c9954c89307c0b6
  | 6, 5, 1 => 0x2a399632841e46f9800995954c8930b00b6002a399632721322e9800a8e658c995394ad6002a39963283d95395800a8e32769323941f6002a3995954c8da0b1800a8e658c991394766002a39959541ce5091800a8e32669323941f6002b7a8e658c9ea395800a8e65681323942c6002a3996325bd674c9800aba32655323541f6002b7996326253224d800a8e658c87615c466
  | 6, 5, 2 => 0x2a3996324c89f15d800a8e618c9954c8de6002a399632655323d5800aba65655323542c6002a38c99541ce507d80099632655072e80b6002a3996597a995395800a8e658ca105b0e56002a39e9954c8ca0b1800a8e658e1954c88a6002a3a12327919545d800a8e658ca10748e56002a38c9953946d07d800a8e658c9954c88e6002658c9954c84602d800a8e65795954c82c6
  | 6, 5, 3 => 0x2a39963261d32395800a8e658c995508f56002848c99545ce502d800a8e658c9954b4e56002a3996324c8e515d800a8e658ca10655506a8e819963289995395c00a8e658996f41ce56002a399632791834c9800a8e658c96f394766a8e658c9955a0e524dc00a8e65769323942c6002a399632789954c9800a8e658c96f5aca96002c096a3284195395800a8e658c9e44c8526
  | 6, 5, 4 => 0x2a399632508e515d800a8e658c9ba655326002a38c9322e85707d800a8e658c9774c8e56002b28c995488e507d800a8e658c9754c8e56002a39959541ce50b1800af265899954c8936002a39e2658c9954c9800a8e8d99632394766002a39963284195321800a8e658ca10654d26002658c9954c8bb02d800996327913202c076002a3995953946d0b180099632841e46540b6
  | 6, 5, 5 => 0x2c096a3264532395800a8e658c9994c8e56002a3996324c84f119800a8e658c9e44c8b56002a3996323945712d800a8e778c9954c81f6002b7a8e32840e507d800a8e8e8c97e4c8e56002a3996327c0fd395800a8e658c9954acde6002a58c9954c8e5075800a8e658c9b64c8e56002a3996326551431d800a8e658ca106c1956002a3996327918b4c9800a8e658ca10394026
  | 6, 5, 6 => 0x2b9a8e658ca10791800a8e658c9804c8e56002a3996325e132395800a8e658c99524c826002b2a8e658ca10791800a8e654c8ba15c2c6002a19963265532395ac0a8e5a8ca10654e57002b299595488e50b1800adea399632729326002a39963288995395800a8e658c9e44c8b06002a38c9954e4e507d800a8e658ca10541006002bb96a3265532395800002a3996326dd6b5
  | 6, 5, 7 => 0x2c096a325bd32395800a8e658c995394186002a39963287195409800adea399632790766002a399632819674c9800a8e77995954c82c6002a39963279195559800adea3996103942c6002a39a26565532395800a8e658c98e394766002a399632655322b1800a8e326553224c1f6002a3a6a65655322e9800a8e658c932394596002a399632791a9655800a8e65845953942c6
  | 6, 5, 8 => 0x2658c9e45bd3202d800a8e658c995384766002a3995954c8930b1800b028d96a324c8e56002a3995954c8ba229800a8e658c9da4c8ba6002a3996325ed07395800a8e658c96f541326002658c9a9654e502d800a8e32655143941f6002a39963273d3215d80098632899954c8e56002a3995955bd072e9800a8e658c9ab655326a8e658c9955aca924deb8a8e658c9954c8e57
  | 6, 5, 9 => 0x2a399632654ba1b5800a8e65795a34c82c6002a399632654e51b9800a8e658c99548ce56002a39963265532119800002a3996327c1e45002a38c9ea654e507dabba8e5a8c9954c8e57002a399632811e4655ac0a8e5a8c9914c8e57002a3996326554b4c9800a8e658c9cc6553260029aa62656553239580099632655323940a6002a3996325bd3234980099632655563940b6
  | 6, 5, 10 => 0x2a38c99549ce507d800b025a8c9954b8e56002a399595450e50b1800a8e658c9a34c8f56002a3996326553230d800a8e2e655323941f6002a399632818e51d9800a8e656554224c2c6002a38c9c35bd3207d800a8e658c9b05bd326002a399632655072e9800a8e658c932358576002bc9962665532379800a8e8f8c9fb5f8e56002a39963279195445800a8e658c9954c8d46
  | 6, 5, 11 => 0x2a3995ea654e50b1800a8e658c9e44c8626002bca8e658ca10791800a8e658c995394866002a399632791b04c980099632811953940b6002a3996326f99541d80099661899954c8e56002b29963280995395800a8e658ca00654e56002a39963265558395800a8e658ca106f8e56002658c9954c83c02d8009963465532394086002a39962e5b932395800a8e65791be655076
  | 6, 5, 12 => 0x2a3995a341ce50b1800b028196a32654e56002a3995c35bd320b1800aca658c995488ba6002a399643655072e9800a8e658c995494e56002a3996326550722980099632655323100b6002a399632655322ed800a8e658c9e44c8076002a3996326544b119800a8e658ca10791956002658c995444e502dac0a8e5a8c96f4c8e5700000a8e658c9dd4c9400a8e848c99545ce56
  | 6, 5, 13 => 0x2a39956f4c8e508d800a8e658c97b4c8936002a3996326555b39580099632841953940b6002a3996326956f395ab5a8e8b996324c8e57002b7a8e658ca102e9800adaa39963279132600000a8e658ca100f1400996324c8e51880b6002a38c9954c8de07d800a8e65655273942c6b02a3a365a8c932395c00a8e9c87a10654e56a8e6589a1e655322e9c00a62658c99541ce56
  | 6, 5, 14 => 0x2658ca107913202d800a8e8f8c97e394766002a3996324c8e5171800a8e658c99551ce56002a39963280186395800a8e658ca10541326002a39963265532059800a8e658ca10791006002a39964d65507311ac0a8e5a8c9954b8e57002a39963285de4655800b025a8c9954c8e16002a399632841e40cd800a8e658c9e4529326002a3996327c19524d800a8e658c9954c8e46
  | 6, 5, 15 => 0xb02a3a065a8c995395c00a8e658ca10809e46002a399595508e509d800a8e658c9955acb56002a39963275d9541d800a8e658ca107917e6002a399632394ad15d800a8e658c9954c8e36002a38c9ca6553207daa39963265542394767002a39961168ce50b1800a8e658c9ec654e56002a39963265568329800a8e65655323782c6002a399632791914c9aa399661899954c8e57
  | 6, 6, 0 => 0x2a3996324c8f515d800a8e3241ce515c1f6002a3996326a595395800a8e658c9953946f6002b9a8e658ca1039580099632645323940b6002a399632655142e9800a8e10654e50b01f6002658c93215c4602d800a8e618c995394766002658ca10400e502d800a8e658c9955a0a96a8e658c9953947612dc00a8e658c995554e56002a3996326d132395800a8e658ca105bc936
  | 6, 6, 1 => 0x2a399632840e513d800996328417e3940b6002a3a6a6561132395800a8e326713239419600298996326553224d800a8e6568d3224c2c6002a3995ca655320b1800a8e658ca10790936002a3996327e5e44c9800a8e658c995558e56002a3996327916f4c9800a8e658c9f070d6f6002a39963270d951d9800a8e658c99b4c8e56002a38c9e46547607d800a8e6597a32791326
  | 6, 6, 2 => 0x2a39963265535395800a8e658c9e4559326002a39963265506395800a8e658b9954c8ba6002a3996325d13224d800a8e658c932394516002a3996325bce50cd800a8e8d99632791326002b2a8e658ca06395800a8e9c8796f4c8e56002a3996324c8f7119800a8e658c932394556b02a396a3265532385c00a8e658c9e4558b36002a39959541cf50b1800a8e658c9ea654ba6
  | 6, 6, 3 => 0x2a3a6a6565507395800996326550724c0b6002a399632790e50cd800a8e658ca04654e56002ae9963276932355800a8e658c9b75aca96002a39963265507369800a8e6595e32841e46002a3996326a4e50cd800996325bd323940b6002a3995e4654760b1800a8e658c995578ba6002a399507394570b1800a8e658c9954c83c600232654e51d81f02d800a8e658c99549cba6
  | 6, 6, 4 => 0x2a3995be65507395800a8e7a8c99541cca6002a3996326553234d800a8e65655322e8256002b799632624e51d9800a8e658c9954c8c460028d996324c8e502d800a8e9699632654e56002a3996327f195395800a8e658c9e46552e6002a39963265511395800ad6a39963270d326a8e6596a3276932395c00a8e658c9b7394766002a39956f4c9072e9800a8e658c9953944e6
  | 6, 6, 5 => 0x2a3996327918e4c9800996326552e3940b6002a3a06658c9e4655800a8e65841ea654ba6002a39964d5bd07395800a8e658c932394626002a39963265132395800a8e658c9da41ce56002b29963265522369800a8e32655683941f6002a39963265532371800af298995954c8e56002a3996326553226580099595394760b00b6002ae9963265507355800a8e658ca106549f6
  | 6, 6, 6 => 0x2a38ca10654ba07d800a8e658c9d14c8e56002a3996326553211daa39963268d32394767002a399632654f91d9800a8e658c9954bce56002a38c9fb654e507d800a8e658ca10790b36002a35bd323942c07d800a8e658c9322b0576002a38c93224c5707d800a8e658c99547cd26002a3a42658c9954c9800a8e658c9f44c8e56002a39963270d6c4c9800a8e658ca10654e56
  | 6, 6, 7 => 0x2a399632655323a1800a8e654c89315c2c6002a3995954c8f20b1800a8e658c9e1655326002a3996326c13222180099632639323940b60028199632654e502d800a8e658ca045f8e56002b19963265522395800a8e65655683942c6002a399632654c71d9800a8e658c9954c86960025a8ca2e65532395800a8e658ca10791326002a3a6a77995954c9800a8e658c97e4c83c6
  | 6, 6, 8 => 0xa8e658ca1e6556b2a5c00a8e9a995954c8936002a399632841e4759800a8e658c995394386002a39963248ce515d800a8e658c93215c466002a39963284100395800a8e848c9f9654e56002a38c99559d3207d800a8e658ca17654e56002a39963286dda395800a8e657ed953942c6002a39963269195395800af26589995394766002a38d5954c8e506d800ade658c9e44c80b6
  | 6, 6, 9 => 0x2a39963a5bd32395aa39962e65532394b970026596a2e65532395800ada658c9894c8e56002a399632655532e9800a8e658ca105f8e56002a3996326553c39580099632655323840b6002a39963284186395aa3996268799541ce57002a399632655322f5800a8e658c9072e8576002a39963264532395800a8e8a8c96f4c8e56002a399632819e44c9800a8e65841952e82c6
  | 6, 6, 10 => 0x2a3995ea654e52e9800a8e327c16f3941f6002a38c9953947607d80099632654ba1d80b6002a399632841cf655aa396a328b9954c8e57002a38c9955aca907d800a8e658c85712c466002a399632841e415d80099632819323940b6002a399632654e51fd800a8e848c917394576002a3996327693224d800a8e65655674c82c6002a3996325bd3227d800a8e7799632655076
  | 6, 6, 11 => 0x2658ca103945702d800a8e658ca10630e56002aba8e658c9e44c9800a8e325bd322e81f6002a3a36658c932395800a8e658c9c05bd326002ae99632655654c9800a8e658c99541c936002a3996326a4e51ad800a8e658c995594a96002a39963260532395800a8e6595dbe655326002a3996578416f395800a8e658c99524c6d6002a3996325bd32395800a8e658ca103f8e56
  | 6, 6, 12 => 0xa8e6596a2e65532395c00a8e658c9955a0ba6002ae9963265527355800a8e658c96f3944b6002a3996324c8b30f1800a8e8f8c9e45f9326002a3995f05bce50b1800a8e658c9955aca76002a399595394760b1800a8e658c995394396002a3996326556b409800a8e656556b2a42c6002a3996326dd32355800a8e658c96f508e56002a3996327c1c3395800a8e658c995394756
  | 6, 6, 13 => 0x2a39963265518395800a8e9c8799547ce56002a398632791954c9800a8e658c995535326002a3996445bd32395800002a399632824e55002a3996327ed952e9800a8e655bd322e82c6002a399632841a3395800a8e658ca103dce56002a39963267d32395800a8e658c9954b8e56002a3996327919547d800aca658c995488936a8e6596a3265527395c00a8e658ca1024c886
  | 6, 6, 14 => 0x2a3996328419c395800a8e658c995498e56a8e65899e46f9954c9c00a8e658c9f3654e56002a399595500e50b1800a8e658c9f2654e56002a39ea32735954c9800a8e658b99541ce56002658c9954dce5019800a8e658c9954c89d6002b7a8e658ca1024d800a8e658c9c35bd076002bb9962665532395800a3e325f9323940b600000a8e658c9ea791400a8e658ca1073d7e6
  | 6, 6, 15 => 0x2a39963268532395800a8e658c9cf5bd326002a399632558e515d800adea399632791326002a399639655322e9800a8e658c995518e56002a3996327d9e4655800a8e608ca10654e56002a39963282d95395800a8e655bd594c8e56002a3996325e932395800a8e658c98e4c8e56002658c99547ce502d800a8e658c9a9394576002a3a06658c995395800a8e658c9954c8146
  | 6, 7, 0 => 0x2a39963265507379800a8e658c97b394766002a3996324c8570f1800a8e658c995430e56002a399632655323858009963270d954c80b6002a38c9954c8d207d8008c9e46553207c0b6002a399632791954ad800adea399632394336a8e7699632655322e9c00a8e658c9e4655156002a38c9955413207d800a8e658c9954b0e56002a3a46658c93239580098632655323940b6
  | 6, 7, 1 => 0x2ac9963265532355800a8e65655504c82c6002a3996324c8c415d800a8e658ca064c8e56002a399632444e515d800ab2658c9954c8b76002b799632791894c980099632655083940b6002a38c9b06553207d800a8e658ca04394576002a3996326551424d800a8e65909954c8ba6002c0969954c8e50b1800a8e658c9e46dd326002a39963287a10791800996327d9953940b6
  | 6, 7, 2 => 0x2658c9b74c8e502d800a8e658c9a8654e56002a399632841ca395800a8e325c5323941f6002baa8e658c9e44c9800aba658c9954c8986002a399632841953d5800a8e658c9764c8e56002a3995954c8d20b1800995e4655320b00b6002a3996327a99524d800a8e658c9f05bcba6002a399632654ba1d9800a8e658ca103944b6002a3996326cd32395800996326552b3940b6
  | 6, 7, 3 => 0x2a3996326551339580099632655363940b6002b5a8e658c9f0395800a8e658ca10394576002a39963265549215800a8e658c995394786002a3996324c8e5225800a8e32654e52ac1f6002a3995b0655320b1800a8e658c99549c936002a3996326554c4c9800a8e658c9be654766002a3996327299541d800a8e658b9954c893600000a8e658ca1070d400002a38ca107901f5
  | 6, 7, 4 => 0x2a399632841e445d800a8e658c978444e56002a38c9954e8e507d800a62658c995394766002a3995a3394760b1800a8e658c9954c8eb6002a399632655484c9800a8e658c995570a66a8e658c9b74c8e5291ea3a123265517394767002a39963265510395800a8e6590d952e8766002a3996326548a1d9aa39ca658c9954c8ba7002a399595504e50b1800a6a65899954c8e56
  | 6, 7, 5 => 0x2a3a4a8d996324c9800a8e8f8c97e4c8e56002a399632789914c9800a8e6965532394296002a399632655323b5800a8e658ca10790b56002a3996326550a395800a8e658c9955a0da6002a3996327c16c395800af265899e4655326002a39963265521395800a8e658ca1073d326002a39963265507361800a8e65949954c8e56002a399632791824c9800002a3996107902c5
  | 6, 7, 6 => 0x2a38ca106549307d800b025a8c9954c8ba6002a39b2658c995395800a8e658c9e7654e56002ae9963265568355800a8e658c9964c8e56002a3996324c8bd15dab7a8e658b9954c8e57002a3996326551f395800a8e658c9323941a6002a39963270532395800a8e658ca105e0e56002a39963282527395800996326553231c0b6002a399632654fa1d9800a8e7e8c9954c8e56
  | 6, 7, 7 => 0x2a399632654cc1d9800a8e658c9f6654e56002a38c8e51d85707d800a8e6595632840e56002a39963270d954c9aa3996266f9954c8e57002a38c9e46553207d800aa2658c995394726002a3996325bd323d5800a8e658c9e4654826002a38c96f41ce507d800a8e658c9d7654766002a39863265532395800a8e658c9da5a0e56002988ca1e65532395aa39965a8c9955a0e57
  | 6, 7, 8 => 0x2a3996326552b395800a8e658ca16655326002a39963265515395800a8e658c9954c8426002a39963284195119800a8e655bd073942c6002a3879954c8e5031800a8e65654f51d82c6002658c9953948202d800a8e658c995420e56002a39963241c9315d800a8e658ca01654e56002a399632655322f1800a8e32654e50cc1f6002a399610654930b1800a8e658c9954c8e66
  | 6, 7, 9 => 0x2a3995954f8e50b1800a8e656554241ce56002a3996326dd32395ac0a8e5a8c9954c8ba7002a3994e51d8570b1800a62658c9954c8d26002a39963265531395800a8e32655323b01f600000a8e658c9fb791400a8e65791954c82c6a8e6596a32655674c9c00996325c1323940b6002989961e65532395800a8e658c98647ce56002a3996327d9e44c98008c9954c8e507c0b6
  | 6, 7, 10 => 0x2a399632655574c9800a8e658c9954d8e56002a3996324b8e515d800a8e658e59541ce56002a3995954c8e5035800a8e65791955082c6002a3996327d900395800a8e9a99595394766002b7996326253239580099632654931d80b6002a3996326dd955ad800a8e65654e50cc2c6002a3a3e3273d7e4c9800a8e658c995368766
  | 7, 0, 0 => 0x2a3a3e32655323941f7002a38c9954c8e507c0b7002a9a8e658c9954c8e57a8e658c9954c8e52a4938002a3996325bd6c4c8e57002a39965a8c995394767002a3996325f932394577002a39ea658c99541ce57002a399632655323945b7a8e658c9954c8e5328938002a3996438c99539476700000995954c8e50b00b6002a399632655784c8e57002a3996326552241ce57002658c9954c9173940b7002aea8e658c9954c8937
  | 7, 0, 1 => 0x2a3995954c8e50b00b7002a39963265532394547002a39963284195394ba7002a399632899954c8937002aea8e658c99549ce5700000af265899954c8e56002a399632655494c8937002b7a8e658c9894c8e57002a39964d8c97b4c8e57002a39963265532394687002a3996324c8e524c57700000a8e658c9954c8c76002a399632655322e8a67002a39963284195394767002a3996326553224c8f7002a3996558c9954c8e57
  | 7, 0, 2 => 0x2a39b6658c995394767002a39963265532394527002b0a8e658c9954c8e5700000a8e658c995394826002a39ea658c9954c8937002a3996324c8f7394577a8e8499632899954c8e58002a399632655674c8e57002a39963265532488937a8e658ca1e65532394318002a3995954c8e50b0267002a39964d8c9954c8ba7002a3996578c932394577002a399632879954c8e57002a396a32879954c8e57002a3a3e65655323942c7
  | 7, 0, 3 => 0x2a3996326558b4c8e57002a3996326553245ce57a8e658c9954c8e515c2c8002a3996325bd3239476700000a8e658c99524c766002a3996326556b394a97002a3996324c8e52cc577002658c9954c8e502c077002bca8e65899954c8e57002a38c9954c9073941f7002a399632791954c8d57002a399632655834c8e57002a3996326550739482700000a8e32655323941f60000099632655322e80b6002c09965a8c9954c8e57
  | 7, 0, 4 => 0x2a399632655323b8e57002a39963265532394b0700000a8e65655423942c6002a3a12658c995394767002a39963265532394237002a39963265532394b57002a3996325bd32394ba7002a3995954c9073942c7002aca8e658c9954c8e57002a39c2658c9954c8e57002a39963d8c9954c8e57002658c9954c8e53540b7002a38c9954c8e507c177002658d232655323940b700000a8e65655323942c6002a39963288d954c8e57
  | 7, 0, 5 => 0x2a38c995625323941f7002a399632655073f4e57002a399632791954c9027002a399632655624c8e57002a39963265532458e57002c0a8e658c99541ce57002b7a8e658c995394767002a399632791955bd327002a39965c8c9954c8e57002a3a72658c995394767002a3996324c8e515c4b7002a3a3e658c9954c8ba7002b2a8e658ca10654e57002a399632655322e80b7002a3996326555c4c8e57b02a39965a8c9954c8e58
  | 7, 0, 6 => 0x2a3996438c9e4655327a8e658c9954c8e52e893800000a8e658c9954c8ba6002a399595625323942c7002a39963265532394d27002658c9e4655323940b7002a399632655504c8e57002a399632875954c8e57002a3a7232879954c8e5700000a8e658c9f0654e56002a39963265522394a9700000a8e658c97b4c8e56002a399632871e4655327002658c9955bd323940b7002a3996326550740ce57002a3996326dd32394a97
  | 7, 0, 7 => 0x2c0a8e658c9954c893700000a8e6590d954c8ba6002a3a7265879954c8e57002c1a8e658c9954c8e5700000a8e658c9954c88a6002a399632655323948d7002b2a8e658c96f4c8e5700000a8e658c9be655326002a39965a8c9e465532700000a8e658ca105bce56002a39963265532394077002a39963265532394627002bca8e658ca10654e57002a3996326c1954c8e57002a3996326553241cba7002a39963265507394a67
  | 7, 0, 8 => 0xa8e9b99632899954c8e580026596a32655323940b7002b2a8e8499632654e57002b6a8e658c9954c8e5700000a8e658c9e4655076002a39964d8c99541ce5700000a62658c9954c8e56002a39963265532394d5700000a8e6568d323942c6002a3a72658c9954c8d2700000a8e658ca10790e56002a399632841e4655327002a3996348c9954c8e57002a3a12326553245ce57002a39963265532394b770026590e32655323940b7
  | 7, 0, 9 => 0x2a399632841955f8e57002a39963287932394577002a38c9954c8e53281f7002a3996358c9954c8e570000099632655073940b6002a399632655914c8e57002a3996324c8e515c547002a3996518c9954c8e57002a39963f8c9954c8e57002658ca10655323940b7002a3996326553215c467002a39963284195400e57a8e658ca1e65532394a98002a39963284195394337002a3996326554a4c8e57002a38c9954c8e50b01f7
  | 7, 0, 10 => 0x2a3995954c8e53282c7002a3996326556f4c8e57002a3996324c8e515c527002bca8e658c96f4c8e57002a39965e8c9954c8e57002a399632655894c8ba7002a3a62658c9954c8e57002a3995954c8e50b01f7002a3a8a658c9954c8e57b02b7a8e658c9954c8e5800000a8e658c9d7655326002a38c9954c8e52a41f7002c0a8e658b9954c8e57002aea8e658c995394767002a39963284202654e57002a3996326556b394767
  | 7, 0, 11 => 0x2a39963265532394a77002a399632791954c8e5700000a8e65655323d42c6002a39964d8c9954c8937002a39963265532408e57002a3995954c8e52a42c7002a3996378c9954c8e57002a3a36658c9954c8e57002a3996326a5954c8e57a8e7a99632899954c8e58002a39963265556394b37002a39963a8c9954c8e57002a5a8e658c9954c8e5700000a8e324c8e515c1f6002a39963284195394937002a3996327e5954c8e57
  | 7, 0, 12 => 0x2a399632811954c8e5700000a8e9a995954c8e5600000996326553224c0b6002a3a12658c9e4655327002a3996325bd32400e5700000a8e658c9954c8da6002a3996328999539476700000a8e654c8e515c2c6002a3996324c917394577002a3996578ca10654e57002a399632871954c8e57002a3a3e658c99541ce57002a399632655073940b7a8e658c9954c8e51d8578002a399632655674c9227002a399632655564c8e57
  | 7, 0, 13 => 0x2a39963284195394b37002b7a8e658c9e4655327002a399632655322e82c7002a39ea658c99539476700000a8e658c9da4c8e560028499632655323940b7002a39965a8c9954c8e57002a3996326558e4c8e57002bca8e658c98e4c8e5700000aba658c9954c8d56002a39963265522394767002a3996325f96f4c8e5700000a8e7a8c9954c8ca6002a3a72658c9e4655327002a39963265532444e57002a3996438c9954c8e57
  | 7, 0, 14 => 0x2a3996326553224c0b7002a399632655594c8e57002b2a8e658c9955ace57002a39963265532328ba700000a8e658c99541ce56002a399632841954c8e570029c99632655323940b7002a3996326553246ce5700000a8e658c9953946d6002a3996325bd32394937002a399632655322e81f7002a3996368c9954c8e57002a39963275d95625327002a3996327917e4c8e57002a3996448c9954c8e57002a39963265532394857
  | 7, 0, 15 => 0x2a39963265532410e57002a39963284195394577002a399626879954c8e57002a39963284132400e5700000a8e658c9322e857600000aca658c995488e56002a3a2e658c96f4c8e57002a39964a8c9954c8e57002aea8e658c9954c8d57b02aea8e658c9954c8e58002a399632819954c8e57002a3996578c96f4c8e57002a399632655322e8a97002a39fe658c99541ce57002a3a3e658c9954c8937002b799632655323940b7
  | 7, 1, 0 => 0x2a39963265532394637002a8a8e658c99539476700000a8e658c9954c8936002aba8e658c9954c8e57002a38c9954c8e51d81f7002a3995954c8e50b0287002a3996324c8e5354577002a3996325bd32394b37002a399632655323949f7002a399632655324a0e57002c3a8e658c9954c8e57002a3996328417e4c8e57002a39b6658c9954c8e57002a38c9954c8e507c1d700000a8e779963265532600000adea399632840e56
  | 7, 1, 1 => 0x2aea8e658c9e4655327002bca8e618c9954c8e57002a3995954c8e51d82c7002a399632791955ad327a8e658c9954c917394768002a3a12658c9954c8e5700000a8e658c995450e56002afa8e658c9954c8e57002a38c9954c8e52e81f7002a3996326558941ce57002b2a8e658c995488e57002a3a3e326557e4c8e57002a3996326553241c937002a39963279132394b37002a399632885954c8e57b02a399632899954c8e58
  | 7, 1, 2 => 0x2a39963265532394007002ae99632655323940b7002b7a8e658c9954c8e57002a3996325bd32394577002658c9955ad323940b700000a8e658c99549ce56002a399632655322e8b6700000a8e658b9954c8e5600000a8e658c9c35bd326002a3995954c8e52e82c7002a399632895954c8e57002a399632655324b8e57002a3a72658c9954c8e57002a3996326553b4c8e5700000a8e658c9ea654e56002a39963265532394887
  | 7, 1, 3 => 0xa8e658c9954c8de6002a3a3a658c9954c8e57002a399632899e4655327002a3996408c9954c8e57002a3996326dd954c8e57002a39964e8c9954c8e57002a39963287a10654e57a8e6596a32655323941f8002a39963273d954c8e57002a399632655323942a7002a39963265532394227002a39963279132394577002bda8e658c9954c8e57002bca8e658c9954ace57002a3a06658c9954c8e57002c0a8e658c995394767
  | 7, 1, 4 => 0x2658ca26655323940b7002a39963265507394ca700000a8e32841953941f6002a3996438c932394577002a399632791954c9227002a3996478c9954c8e57002baa8e658c9954c8e57002a399632655073941f7a8e6596a3265532394a98002a399632655073942c7002a39963265532394a57002a3a72658c9864c8e57002a39963265532394157002b799632655894c8e57002a399632655894c8937a8e6596a3265532394ca8
  | 7, 1, 5 => 0x2a3996418c9954c8e57002a399632655824c8e5700000a8e65841953942c6002a39963265532394017002a3996328419545ce57002a39963284132394577002a39964b8c9954c8e57002a3996368c932394577002658c9954c9223940b7002a39963265507394a9700000a8e658c9ca655326002a399632791cd655327002a39965a8c932394577002a39ea658c9e4655327002a399632655322e8767002b2a8e32655323941f7
  | 7, 1, 6 => 0x2a3996326556b4c8e570000099632654e51d80b6a8e8f99632899954c8e58a8e658ca26655323942f8002a39963265532394b27002a3996326553224c2c7002a3996328796f4c8e57002a3996438c9784c8e57002a39963284195394b57002658c9954c8e502c067002a39e6658c9954c8e5700000a8e658c9e4654766002a39964d8c9953947670027a99632655323940b700000a8e658c907394576002b2a8e65655323942c7
  | 7, 1, 7 => 0x2bca8e65655323942c700000a8e658c93224c576002a399632655323948f700000a8e658c9955a0e56002a3a6e658c9954c8e57002a399632655323d4e57002a399632655322a4937002a399632654e51d872700000a8e325bd323941f6002bca8e32655323941f7002a3996326553247ce57002a39963265532394197002a39963265532328937002a3995954c8e50b0297002aea8e658c9954c8e57002a3996326553224c1f7
  | 7, 1, 8 => 0x2a3a12658c932394577002a3996325bd32394b07002a399632655324ace57002c4a8e658c9954c8e57002a399632899954c8e57002b2a8e658c9954c8ba7002a3a3e658c995394767002a38c9954c9003941f7002a399632655494c8e5700000a8e658ca10654ba6002a39ee658c9954c8e57002a399632654e51d80b700000a8e658c9fb654e5600000a8e655bd323942c6002a3996325bd3245ce57002a3996327d9954c8e57
  | 7, 1, 9 => 0x2b7a8e658c932394577002a39963265532394067002a399632735954c8e57002a39ea658c9954c8e57002a39963284195394d57002a39da658c9954c8e57002a7a8e658c9954c8e57002a39d6658c9954c8e57002a3995954c9003942c7002a3a72658c932394577002a39963265532488e5700000a8e658c99559d326002a38c9955f9323941f7002a39963265532394277002a3996578c9954c8c77002a3a12658c99545ce57
  | 7, 1, 10 => 0x2a39963265507394767002a399632791954c83c7002a395e32655323941f7002a3a7a658c9954c8e57a8e6596a3265532394ba8002a399632654e51d86d700000a8e658c9f05bce5600000a8e658c995394766002a3996326557b4c8e5700000a8e658c9955aca96002a3996388c9954c8937002a39a665655323942c7002a3995955f9323942c7a8e6596a3265532394768002c0a8e658c9e4655327002a38c9954c8e524c1f7
  | 7, 1, 11 => 0x2a38c9954c8e52cc1f7002a399632841e4654e57002a39963265532394847002a38c99c655323941f7002a399657655323942c7002a3a1e658c9954c8e57002a399632841f9654e57002a399632841955bce57002a3996325bd32394627002a39963265507394ba7002a3996326553239446700000a8e658c96f4c8ba6002bca8e658c9954c8ba7002a39c6658c9954c8e57002a3995954c8e524c2c7002c099632655323940b7
  | 7, 1, 12 => 0xa8e658c995541326002a3996326553224c767002a3995954c8e52cc2c7002658c9954dd323940b7002a3996326557e4c8ba700000b025a8c9954c8e56002b2a8e658c9954c8da7002a8a8e658c9954c8e57002a39964d8c9e4655327002a39963287210654e57002a3996438c995444e57002aea8e658c9955ad327002a39963265532400ba7002a39963265532394827002a3996325bd32394d57002a3995a3655323942c7
  | 7, 1, 13 => 0xa8e658c9b0655326a8e849963265532394768a8e658ca26655323942c8002aea8e658c932394577002b1a8e658c9954c8e57002a6a8e658c9954c8e57002a399632655322e8937002a3996326556b45ce57002a39965a8ca10654e57002a3996325ad32394577002a39963265532394a8700000a8e658c9954c8d260000099632791954c80b60026593632655323940b7002a39963265589394767002a3996438ca10654e57
  | 7, 1, 14 => 0x2aea8e7a99632655327002a3996326553240ce57002a399632791954c80b7002a3995954c8e515c2c7002a3996326555f4c8e57002a399632655323f4e57a8e658c9954c8e5354938002a3996327916f4c8e5700000002a399632841e45002c0a8e658c9954c8e57002c0a8e5a8c9954c8e57002a3996578c9954c8ba7002a3996326553224c8a7002b2a8e658c99541ce57002a38c9954c8e515c1f7002a399595509323942c7
  | 7, 1, 15 => 0x2a39963265532394c97002a399632654e51d81f70028f99632655323940b7002a399632655323947b7002a39963265532394c47002a399632655322e8b37002a3996568c9954c8e57002a3996438c96f4c8e57002a399632654e51d82c7002a3996327c1954c8e57002a39be658c9954c8937002ada8e658c9954c8e57002a39963289932394577002a399632655323943c7002b3a8e658c9954c8e57002a3a3e658c9e4655327
  | 7, 2, 0 => 0x2a399632655374c8e57002a399632654e52a4767002bca8e658c99541ce57002a3996328416f4c8e57002b2a8e658c9954c893700000a8e658ca10654936002a3a366596a324c8e57002a39ea658c932394577002a399632655323941b7002a7a8e658c932394577002a399632654e5328767002a399632769954c8e57002a39963265532394a67002a3996326552245ce57002a3996324c922394577002a39965a8c96f4c8e57
  | 7, 2, 1 => 0x2a3a72658ca10654e57002a399632655322e8577002a399632655644c8e5700000a8e658c995394336002a399632729954c8ba700000a8e9c879954c8e56002a38ca1e655323941f7002a399632791954c9077002a3a12658ca10654e5700000a8e658c8e51d8576002a399632841e44c8e57a8e658c9e46553239493800000a8e658c9e4655326002a39964d8c9954c8e57002a39963265532394b1700000a8e658c96f41ce56
  | 7, 2, 2 => 0x2a3996326557e41ce57002a39963265532394727002a39963265532394a47002a39961e655323942c70026799632655323940b7002b7a8e658ca10654e57002a3a5e658c9954c8e57002a399632655323945e7002658c9954c9073940b7002a39ae658c9954c8e57002a3996548c9954c8e57002a3a066596a32654e57002a39963265507400e570000099632655323940b6a8e779965a8c9954c8e58002a3996324c8e515c467
  | 7, 2, 3 => 0x2a3a12658c96f4c8e5700000a8e658c9323944f6002a3a3e658c9954c8e57002a399632655323942f7002a399632655323940b7002a3996326550739493700000a8d954c8e50b01f6002a39963265532394047002a3a4e658c9e4655327002a38c9954c9173941f7002a3996498c9954c8e5700000a8e658c96f4c893600000a8e659359541ce56002bca8e658c9954c893700000a8e658c9e45f9326002658c9954c8e502c057
  | 7, 2, 4 => 0x2a39963265532354a97002a3996326557d4c8e57002b7a8e658c96f4c8e57002658c995625323940b7002a39963270d955bd327002a39963265532354ca7002a3a72658c96f4c8e57002a39963265532400937002a3996578c99541ce57002a3995954c9173942c7b02a399632655323941f8002a38c9954c8ee3941f7002a3996326556d4c8e57002a39963265532394267002baa8e658ca10654e57002a39963279195625327
  | 7, 2, 5 => 0x2a39963265532394317002a399632841955ace57002a39fe658c9954c8e57002a3996326553241ce5700000a8e658c9e44c8b36002bca8e658c9954c8de7002a399632655323946d700000a8e658c9954c8e56002a39963265507394b37002a3a3e658c97e4c8e57002b7a8e658c9e44c8e57002c0a8e658c932394577002a399632654fc39476700000a8e658c9954c89f6002a399632879954c8ba7002a3996326557e4c8937
  | 7, 2, 6 => 0xa8e6596a3265532394578002a3996588c9e4655327002a399632654e52e876700000a8e658c9953944b6002a39963265532394177002a399632791954c81f7002a3996578c9954c8937002a39963265532394057002a3996598c9954c8e57002a399632791954c82c7002a3996618c9954c8e5700000a8e658c995508e56002aea8e658ca10654e5700000a8e32655322e81f6002a399e658c9954c8e57002a39963265532394e17
  | 7, 2, 7 => 0x2b7a8e658ca104c8e57002658c9954c8e507c0b7002a3996328a9954c8e57002a399632791954c8a97002aca8e658c9954c8ba700000a8e658c9864c8e56002a3996578c995450e57002a38c9954c8e53541f7002a3996328a5954c8e57002658c9954c8e50b00b700000a8e65655322e82c6002a3996538c9954c8e57002a399632655323fce57002a3996326553245cba7002b29963265532488e57002a399632791954c8ca7
  | 7, 2, 8 => 0x2a39964c8c9954c8e57002a399632655894c8e5700000a8e6595d6f4c8e56002a38d632655323941f7002658c9954c8e52a40b7002a3a82658c9954c8e57002a3995954c8e53542c700000a8e658c9cf65532600000a8e658c9e44c8576002a39964d8c932394577002a3a4e658c9954c8e57002a399632655322cc937002a39963289a10654e57002658c9954c8e53280b7002a399632655322e8b07002a39963265507394577
  | 7, 2, 9 => 0xa8e658c9a34c8e56002a3996327a9954c8e57002a5a8e32655323941f7002a39963265532394247002a3a32658c9954c8e57002a3996458c9954c8e57002a38c9955bd323941f7002a39963265532450e57002a39ae658c932394577002a39ea658ca10654e57a8e658c9954c8e52a4a4800000996324c8e515c0b6002aea8e658c96f4c8e57002a39963284195488e57002bc99632899954c8e57002a3996325bd6b4c8e57
  | 7, 2, 10 => 0x2a399632655323942c7002a390e32655323941f7002a399632655322e8b77002a3995e4655323942c7002a3a3e658c932394577002a3996324c8e515c0b7002a3996328996f4c8e57002a3996326257e4c8e57b02a39963265532394768002a3a72658c99547ce57002a3995955bd323942c7002a3996326553249ce57002a3996326553224c577002b2a8e658c995394767002a39963270d954c8e57002a38c9e4655323941f7
  | 7, 2, 11 => 0x2b0a8e658c99541ce57adea39963265532394578002a39963265532394ca7002a3996588c9954c8e57002a399632655423942c7002a39ea658c96f4c8e57abaa39963265532394938002a39963265532394137002a399632655323941f7002a396a32655323941f7a8e658c9955ad32394938002a3996325bd32488e57002a3996328799541ce57002a39963265532354ba7002a399632655444c8e57b02a39963265532394ba8
  | 7, 2, 12 => 0x2a3996324c907394577002a399610655323942c7002a39963265532394c7700000a8e658c932394576002a39963b8c9954c8e57002a3996327c1955bce5700000a8e658c96f394766002bca8e658c995394767002a9a8e658c9954c8937002a39965a655323942c700000a8e658c9954c8f56002a39963265532394a9700000a8e32655073941f6002a3996327ed955f8e57002a399643655323942c7002a38ca10655323941f7
  | 7, 2, 13 => 0x2a3996326557e394767a8e7a996326553239493800000a8e658c9784c8e56002a399632791be655327002c0a8e658ca10654e57002658c9954c8e51d80b7002a3996326555c41ce57002a39963265500394767002b5a8e658c9954c8e5700000a8e658c8e515c4b6002a399632791954c8ba7002a399632879954c8937002a399632791954c876700000a8e65655073942c6002a3996326556f4c8ba7002a3996326551741ce57
  | 7, 2, 14 => 0x2a3996327ed954c8e5700000a8e656553224c2c6002a3996326553245c937002a3a1232655323941f7adea399632879954c8e58002a39965a8c9954c8ba7002a399632654e524c767002a399632655684c8e57002a39963268d323942c7002a3996388c9954c8e57002a3996438c9954c8ba7002a39963281932488e57002a3996326556c4c8e57002658c9954c8e52e80b7002a399632749954c8e5700000a8e326553224c1f6
  | 7, 2, 15 => 0x2a3a1265655323942c7002a3a02658c9954c8e57002a399632655323940c7002a3996578c99539476700000a8e658c99541cba6002a39963265532394027002a39963265532394ce7002a39964d8c9954c8c47002a3a7232655323941f7002a399632841954c8ba700000a8e658c9954c8466002a38c9954ed323941f7002a39963265532394b67002bba8e658c9954c8e57002c0a8e658c9914c8e57002a39963262532394577
  | 7, 3, 0 => 0x2a39963265507394d57002a3996325bd323f4e57002658c9954c8e502c087002b9a8e658c9e4655327002a399632655323f0e57002a39963265532394287002b2a8e658c9e4655327002a3a7265655323942c700000a8e658ca10791956002a39964d8ca10654e57002c0a8e658c96f4c8e5700000a8e848c99545ce56002a399632655504c9007002a39963276932394d57a8e6596a3265532394d58002b7a8e32655323941f7
  | 7, 3, 1 => 0x2bea8e658c9954c8e57002a3a5e658ca10654e57002a3996327c16f4c8e57002a39963265532394767002a3996326556b4c8a97002b299632655323940b7002a399632654e51d86b70000099632841953940b6002a399632654e51d8707002a399632655323d42c7002a399632654e52cc767002a38c9954c8e507c157002b7a8e65655323942c7002a3996326556b4c8ca7002a3a0e658c9954c8e57002a399632655323941d7
  | 7, 3, 2 => 0x2a3996326f9954c8e57a8e6596a32791954c8e58002a3996328a1954c8e57002a3996324c8e5328577002a3996326c1954c8937a8e7a9963265532394578002aaa8e658c9954c8e57002a3996324c8e515c1f7002a39963265532394ba7002a3a6a658c9954c8e57002a39963251132394577002a3996324c8e515c2c7002c0a8e658c9954b8e57002a399632655322e89f7002a3995954c8e50b02a7002658c9954c8ea3940b7
  | 7, 3, 3 => 0x2a3a3e658ca10654e57002a3996326553235493700000a8e658c995558e56002a399632841953940b7002658c9954c8e502c097002a39964365532394ba700000a8e658c9e45bd326002a39964d8c96f4c8e57002a399632655323948a7002bca8e658c9e4655327002a3996324c8e52a4577002a3996326553224c8d7002a3a12658c9954c8ba700000a8e658c9a9654e56a8e658ca1e6556b4c8e58002a3996326556f41ce57
  | 7, 3, 4 => 0x2a399632655654c8e5700000a8e658ca04654e56002a39be658c9954c8e57002aea8e32655323941f700000996325bd323940b6002a39ea658c9954c8ca7002b7a8e658c9954c8ba7002a38c9955ad323941f700000a8e658c9954c83c6002bc99632655323940b7002a399632655323947e7002a3a6a65969954c8e57002a3a72658c9954c8ba7002c0a8e658c9954c8e17002a3996327919541ce57002a399632654e51d8577
  | 7, 3, 5 => 0x2a3996326556f4c893700000a8e658c932394626002aea8e65655323942c7002a399632791955f9327002a39965a8c99541ce57002a39963275d954c8e57002a3995955ad323942c7a8e658ca26879954c8e58002a39963265532394087002a3996438c99541ce570029ca62658c9954c8e5700000a8e658c9954c8c46002a39ea658c9954c8a97002a399632791954c900700000a8e658c995444e56002a38c9954c8e507c197
  | 7, 3, 6 => 0x2a3996598ca10654e57002a399632655323944f700000a8e658ca10791326002658c9955f9323940b7002a3a3e658c96f4c8e57002a3995954c8f53942c7002a38ca26655323941f7002a399632791954c8937002a3996325bd323940b7002a39963265532394117002a399632655323a8e57002a3996328419541ce57002b9a8e658c9954c8e57002b2a8e658c9954c8e5700000a8e658ca10654e56002658c9954c9003940b7
  | 7, 3, 7 => 0x2a3996438c9954c8937a8e658c9954c8e51d82c8002a39ea32655323941f700000a8e658c9914c8e56002a39963287995394767002a399626655323942c7002a3996578c9e4655327002658c9954c8e524c0b7002a39963265532394297002a39de6596a3265532700000a8e658c93215c466002a38c9954c9223941f7002a39963265532394da700000a8e658ca10400e56002a399632654e51d8687002a3996325bd6d4c8e57
  | 7, 3, 8 => 0x2a3996326556b4c8ba7002a3996328b9954c8e570026595e32655323940b7002a3996326553224c857002a3995954c9223942c7002a399632655323949b7002a39963265532394037002a39965d8c9954c8e57002a39965a8c9954c8937002a39963265507410e57002ae9963265532394d57002a3995954c8e50b0277002a39ea3265532394ca700000a8e658ca105f8e56002a39963281195624e57002a39963265532394097
  | 7, 3, 9 => 0x2a3996324c8e51d8577002658c998655323940b7002a3996326553239425700000a8e8d996324c8e56002a3996325bd3241ce57002a39963284195624e5700000a8e658c99541c936002a399632791954c8b37002aea8e658c9954c8ba7002a399632841954c893700000a8e658c96f4c8e56002a39963265532394987002a39ea65655323942c7002a399632655604c8e57002bca8e658c9954c8e5700000a8e32654e51d81f6
  | 7, 3, 10 => 0x2a3996326557e4c8e57002a399632899954c8ba7002a399632655864c8e57002a3a72658c99541ce57002a3996327f9954c8e57002a3996324c8e52e8577002a399632791d6655327adea39965a8c9954c8e5800000a8e658c9954b8e56002a399632841ea654e57002a39963265532400e57002a39963265532394337002a3a12658c99541ce57002658c9954c8e52cc0b700000a8e65654e51d82c6002a39963265517394767
  | 7, 3, 11 => 0x2a399632841953942c7002a39d6658c9954c8ba7002a3996576556f4c8e57002a39963265532394937002a39964d6553241ce57002a399632655323f8e57002a39963265532488ba700000adea399632791326002a399632791954c8577002a39963265568394d5700000a8e658c98e4c8e5600000a8e8199632654e56002b7a8e658c99541ce57002a399632809954c8e57002a39a6658c9954c8e57002a39de658c9954c8e57
  | 7, 3, 12 => 0x2a399632655323dce57002a3a72658c9954c8937002a39963284195394a97002a3a2e658c9954c8e57002a3996326553224c88700000a8e658c9952e876600000a8e658ca064c8e56002a3996578c9954c8e57002a3a12658c9954c8937002a39963284195394ca7002658c9954c8e515c0b7002a3996326558c4c8e57002a399632841953941f700000a8e658c9954c8e16002a3996326256f4c8e57002a39ea658c9954c8ba7
  | 7, 3, 13 => 0x2a39963265532394b37002bfa8e658c9954c8e57002a399632654e5354767002a399632661954c8e57002a399632671954c8e57002a39963265532394cf7002b2a8e658c93239457700000a8e658ca10394576002a39963265532394a17002b7a8e658c9954c8937002a39963273d955f9327002a39963265532470e57002a39963270d6f4c8e57002a6a8e65655323942c7002c0a8e32655323941f7002a39963268d954c8e57
  | 7, 3, 14 => 0x2a3996326556b41ce57002a399632879e4655327002a3996325bd323941f7002bca8e9c995954c8e5700000a8e8f8c97e4c8e56002a39963265532394de7a8e658ca26791954c8e58002a3996325bd323942c7abaa39965a8c9954c8e580026596a32899954c8e57002a399632655323946b7a8e6596a326556b4c8e58002a39963265532394707002a3996324c8e515c4f7002c0a8e65655323942c7002b7a8e8f996324c8e57
  | 7, 3, 15 => 0xa8e32791954c81f6002a393632655323941f7002a399632729954c8e57002658ca1e655323940b7002a39963265532394db7002a3996325bd32394a9700000a8e618c9954c8e56002a399632655323944b7002c2a8e658c9954c8e57002a3996398c9954c8e57002a399632759954c8e57002aea8e658c99541ce5700000a8e658c99547ce56002a38c9954c8e507c1b7002a3996325bd32394ca7002a399632655424c8e57
  | 7, 4, 0 => 0x8c9954c8e507c0b600000a8e658c9954ace56002a39963279195394767002a399632655323940f7002a3996327d99541ce57002a3996378c995394767002a3996326a595394767002a3a12658c995394a97002a3996428c9954c8e57002a3996326553239457700000a8e658c9f6654e56a8e6596a32899954c8e58002bca8e658c932394577002a39964f8c9954c8e57002a3996326556f39476700000a8e658c9c3655326
  | 7, 4, 1 => 0x2a3996326555f4c8ba7002a3996324c900394577a8e658c9955ad32394638002a3996326556b4c893700000ade658c9894c8e56a8e7a9965a8c9954c8e58002b5a8e658c96f4c8e57002a399632654e515c4b700000a8e658c9b74c8e56002c0a8e658c9954c8ba7002a3996328999541ce57a8e6596a3265532488e5800000a8e65791954c82c6002a39964d655323942c7002a399632791954c9177
  | 8, 0, 0 => 0xadea39963265532395ea3a72658c9954c8e57a8e849963265532395c00a8e658c9954c8936002a39963265507395aa399632841954c8e57a8e6596a3265532395ea3996438c9954c8e57a8e658c9e465532395ea3996326556f4c8e57a8e658c9954c8e5355c00a8e658c9954c8ba6002a3995954c8e50b1aa3996326553245ce57002a38c9954c8e507daa399632879954c8e57
  | 8, 0, 1 => 0xa8e658c9954c8e50b1ea399632655894c8e57a8e658c9954c907395c00a8e658c9954c8e56a8e8f9963265532395ea399632655323940b7002658c9954c8e502d800a8e658c9e4655326a8e659363265532395ec0a8e658c9954c8e57002a399632654e51d9aa39ea658c9954c8e57a8e658c9954c922395ea399632899954c8e57abaa39963265532395ea3996326556b4c8e57
  | 8, 0, 2 => 0xa8e658c9954c8e515dea39963265532394b37a8e6595e3265532395ea39963265532394937a8e658c9955f932395ea39963265532400e57002a3996325bd32395abca8e658c9954c8e57acaa39963265532395c00a8e658ca10654e56a8e658c9954c8e52e9ea39963265532394767002a3996324c8e515daa39963265532394a97a8e658c9954c8e5329ea399632655323941f7
  | 9, 0, 0 => 0xa8e658c9954c8e56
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
  | 0, 0 => 0x1fe0ff000001c1e1cf0e000003999accd00001c6665332000003e1e30f100001fe01f00f0000001fff0000000000000fff
  | 0, 1 => 0xf00fe0000000f0ffffffffffff0fffe01fff0000fffe0000000000001ffffffff00001ffffffff00001fffff00000001fe000fff
  | 0, 2 => 0xf0f000000f0e0cccc3999accd0cccc00000ccdf3333c6665332f333200000332f0f0e3e1e30f1f0f0e000000f1f00fffe01f00f
  | 0, 3 => 0xffffe00000fffffffe00000fffffffe00000000f0001fe000ffff000000000fff0ff0001fe0ff00ff0000000ff00f0f1c1e1cf0e
  | 0, 4 => 0xf0f001e1c0000cccc0199a000033320066500000f0e001e3000000fe0001f000fffffffffffffffffffffff000ffffe01ffffff
  | 0, 5 => 0xffffffffffff0fffffe000fff0fffe01ffffff0fffe01fff0000fffe01fff0000fffe000000000000001fff0000ff0001fe0000
  | 0, 6 => 0xf0f0e3e0030f1f000e3e1e30f1f000ffe01f00ff000ffe007003f000e3e003001f00003e000001ffffe01fffffff000001ffffff
  | 0, 7 => 0xf0033c6665332f0033fe01f00ff0033fe007003f0033c6005002f0001c6000002ffffe3ffff001f0f0e3e1e3001f00fe3e01f001
  | 0, 8 => 0xcc3999accd000cc3801a00d000003800000df003ffe007003fffffc7fff002f3333c6665002f00ffc601f002f3333c6005332
  | 0, 9 => 0xf0001fe00000f0f0f1c1e1c00e0f0f1c001cf0e000f1c1e1cf0e000f1c001c00e00001c000000e0cccc3999a00d0cccc3801accd
  | 0, 10 => 0xf00fffe01f00ff00fffe01f000f00fffe00000ff00fe00000000f0001fe01f00f00001fe01f000f00f1fe01c00ff00cdfe01a00f
  | 0, 11 => 0xf0ffffe1ff00fffffffe01ffff0ff01fe01fff0ffffffe01f00ff00fffffffffff00fe01fe0ff0f00fffffff00ff00fffe01ffff
  | 0, 12 => 0xf0333c6065032f030e3e063031f0303c6665332f03023e1e30f1f030206061030ffffffffff00ffff01fffe000ff33fffe67f00f
  | 0, 13 => 0xf0f003e1e00f1f0c0c3e1820f1f00003e0000f100f0001fe0ff000f00001e00f000ccc3819a0cd00c0c3999accd00c0c381820c1
  | 0, 14 => 0xf0f0e3e1e3ffff0f0e3e1e30f1f0f0e3e1e3000f0f0e3e0000f1f0f0e381820c1f0f0e00000000f00003e1e30f1000003e1e3000
  | 0, 15 => 0xf0ffe3e1ff0f1ffffe3e1e3fff0f0f03e1e3f0effffe3e1e30f1f0f0ffffffffff0f0fc1e1cf0ef0f0ffe7e73f3f0f0e3ffff0f1
  | 1, 0 => 0x30f1c061c30e03031c1e1cf0e03031c0604302f0ffffe1ff0ff00ff1c01fc0feffffe3ffff0f1ff0f03fe1c0f1f3f3e3e7e70f1
  | 1, 1 => 0xf333200000000f0001c666533200001c6665000f3301c6660332f3031c6604332f0001c60003320330001fe0ff00330000660330
  | 1, 2 => 0xf33323999accdf3333fe7e73f3f3333c7fff332f3333c6665ffff3333c6665332f3333c6665000f3333c6000332f3333c0604302
  | 1, 3 => 0xfffffc7fff332fcccdc799a332f3f3fc67e7332f33ffc667f332fffffc6665fff0cccdc6665ccdfffffc6665332f3333ffffffff
  | 1, 4 => 0x18180000000000000c0c0c00001800c00f3f3ffe7e73f303f00007e03f003c3df87863c3f33fffe67f33f033cc3867a33d
  | 1, 5 => 0xfc3c207879c3cfc0ffff81fc0f0c0f1c181cc0e0c0cc3981ac0d0f0f001818f0e0cccc01818ccd0c0c001818c0c0c0c000000000
  | 1, 6 => 0x380000000ccc001998cccfcc33c7985cc20cc0001980cc00cc000000000000000019800000000000000cc0
  | 1, 7 => 0x333238665ccd00c0c38182ccd000cc3801accd0cccc38000ccd000003999accd0000038000ccd00000380000000000000000c0c
  | 1, 8 => 0xcc0039980ccd0cc0038000ccd0000039980ccd0c0c039818ccd0c0c038000ccd0c0c001818c0c0000039818ccd0c00039800ccd
  | 1, 9 => 0xcc003999acc00c0c03999ac0cf33323999a33200c0c3999a0c1000cc3999a00d000003999a00000000000000000ccc039998ccd
  | 1, 10 => 0xcccdc66653320cccc3801a00d0cccc000000000cc003999accd0c0c03999accd000003999accd000003999a0000000038000ccd
  | 1, 11 => 0xcccc39818ccd0cccc38000ccd0cccc380000000cccc01998ccc0cccc01980cc00cccc01818c0c0cccc018180000cccc00000c0c
  | 1, 12 => 0xcccc39fffccd0cccc3999afff0cccc3999accd0cccc3999accd0cccc3999acc00cccc3999ac0c0cccc3999a0000cccc39980ccd
  | 1, 13 => 0xccfe3999fccdffffe3999afff0ffcc3999affd0fcfc3999afcf0fffe3999accd0cccdffffffff0cccc39ffaffd0cccc3f9fbcfd
  | 1, 14 => 0xfccffff99fccffccfffe01f00f0fffe39fffccd0fffe3999accd0cccc39fffccd0ffcc39ffaccd0fcfc39f9eccd0cfce399fbccd
  | 1, 15 => 0xf000000000000000001e000000000000000f00fcfce3f9fbcfdfcfce3e1e30f10cccc3f9fbccd0cfcc399facfdfcf0e3f9e3cf1
  | 2, 0 => 0x1c0000f0e00001c00000000000000000c0c000000000000000001c00000000f0c001e18f0cff00e3fe03f010f00001e00f00
  | 2, 1 => 0xc0c001818c0c00001c1818f0e0c001c1800f0e03031c0604f0e00f0fc01e3f0e000f1c001cf0e0f0f1c0000f0e00001c1e1cf0e
  | 2, 2 => 0x1c1e1c00000000000000000f0c1c1e18f0e0f001c1e00f0e0f001c0000f0e00001c1e00f0e0c0c1c1818f0e0c0c1c0000f0e
  | 2, 3 => 0x1c1e1cf0e00001c1e1c00000001c0000f0e0f001c1e1cf000c0c1c1e1cc0c03031c1e1c302f0f0fc1e1c0f1000f1c1e1c00e
  | 2, 4 => 0xf0f001818c0c0f0f0018180000f0f000000c0c0f0f03e1e30f10f0f1c001c00e0f0f0000000000f001c1e1cf0e0c0c1c1e1cf0e
  | 2, 5 => 0xf0f1c1e1cc0c0f0f1c1e1c0000f0f1c1e00f0e0f0f1c1818f0e0f0f1c0000f0e0f0f1c00000000f0f001e18f0c0f0f001e00f00
  | 2, 6 => 0xf0f1ffffffff0f0f1c1ffcffe0f0f1c7e7df3e0f0f1c1ffff0e0f0f1c1e1cfff0f0f1c1e1cf0e0f0f1c1e1cf0e0f0f1c1e1cf00
  | 2, 7 => 0xfff1c1ffcf0e0fcfdc1f9ef0e0f3f3c1e7df0e0f0ffc1e1ff0efffffc1e1cfff0fff1c1e1cffe0fcfdc1e1cfcf0ffffc1e1cf0e
  | 2, 8 => 0xf0f1c7e7df0e0f3f1c1e7cf3eff333c7e65f32ff0ffffe1ff0fff0fffe01f00f0ffffc1ffff0e0ffffc1e1cf0e0f0f1c1ffff0e
  | 2, 9 => 0xfccc3999accd0cccc39f9accd0f00039e00fcd0cccc3999afcd0000038000fcd0fc0001f80fc0ff3f3c7e7df3eff3f3c6665332
  | 2, 10 => 0x38000ccd0fcf1c1f9cfce0fcf1c1e1cf0e0f0f1c1f9cf0e0f0f1c1e1cfce0cc01c1980fce00001c0000fce0fccc39f9afcd
  | 2, 11 => 0xf0f1f9e1cfcf0f0f1c1e1cf0e0f0f038000ccd0cccdf999afcf0cccdc0000f0e0cccc3999accd00001f8000fcf00001c0000f0e
  | 2, 12 => 0xfcfc3999accd0fcfc01818c0c0fcfc000000000f0f1f9f9ef0e0f0f1c1e1cf0e0cccdf9f9eccd0cccc3999accd00001f9f9e000
  | 2, 13 => 0xff00000000000000000000000000000000000000000fcfdf9f9efcf0fcfdc1f9cfce0fcfc39f9afcd0fcfdc1e1cf0e
  | 2, 14 => 0xcc0000000ff00000001980ff00c00001800ff00330000660ff000f00001e0ff0000fe0001fff00ff0000000ff00000001fe0ff0
  | 2, 15 => 0xf00fe01fe000f0000001fe000000000000000000fc0001f80ff00f00001e00ff00f00000000ff00000001e00ff00cc0001980ff0
  | 3, 0 => 0xcc0001fe0ff00000001fe0ff00000001fe00000000000000ff00f00001fe0f000cc0001fe0cc00330001fe033000f0001fe00f0
  | 3, 1 => 0xff0001980ff00ff0000000ff00ff00000000000ff0001e00f000ff0001980cc00ff01fe01f00f0ff00000000000f00001fe0ff0
  | 3, 2 => 0xff0001fffff00ff0001fe0fff0ff0001fe0ff00ff0001fe0ff00ff0001fe0f000ff0001fe0cc00ff0001fe00000ff0001e00ff0
  | 3, 3 => 0xffcc01ffaff00ff3201fe5ff00ff0e01fe3ff0ffffe01fe0fff0fff001fe0ffe0ffcc01fe0ffd0fffe01fe0ff00ff01ffffffff
  | 3, 4 => 0xf0f0e3ffe30f1fff003ffe0ff1f0f0e3e1e3ff1f00003e000ff10fffe01fffff00fffe01fe0ff00ff0001fffff00fff001ffcff0
  | 3, 5 => 0xfff33c6665332f3333c7fe5332fff01c7fe0ff2f3333c6665ff2f0001c6000ff2ffffe3ffffff1fff0e3ffe3ff1fff0e3e1e30f1
  | 3, 6 => 0xffc001ff8ffc0ffc001fe0ff00ff0001ff8ff00ff0001fe0ffc0c0c001818ffc0000000000ffcfffffc7fffff2fff33c7fe5ff2
  | 3, 7 => 0xcccc3999accd0000038000ffd0000000000ffc0000000000ff00000038000ccd0000038000ccd0fff001ff8ffe0ffcc01ff8ffd
  | 3, 8 => 0xff0038000ccd0000039fe0ccd0fccc39f9affd0f0c039e18ffd0cccc3999affd0cccc01818ffc0cccc00000ff00cccc3999accd
  | 3, 9 => 0xcccc39ffaccd0cccc3999accd0000039ffa0000ffc039ff8ffd0ffc001ff8ffc0ff0039fe0ffd0ff0001fe0ffc0ff0001fe0ff0
  | 3, 10 => 0xffcc3999accd0ffcc000000000ff0039ffaffd0cccc39ffaffd0000039ffaffd0ff0039ffaff00ff0001fe0ff00fccc39ffafcd
  | 3, 11 => 0xffcc3999affd0ffcc38000ffd0ffcc01ff8ffc0ffcc01ff8ff00ffcc01fe0ffc0ffcc01fe0ff00ffcc39f9afcd0ffcc01e18f0c
  | 3, 12 => 0x1c0000f0e00001c0000f0e0fffe39fffffd0ffcc39ffaffd0ffcc39ffaff00ffcc39ffaccd0ffcc39ffa0000ffcc39fe0ffd
  | 3, 13 => 0xf0f001818ffc0f0f000000ff00f0f1c1e1cf0e0f0f1c1e1cf0e0ccc1c1998ffe00001c0000ffe0000000000ffc0000000000ff0
  | 3, 14 => 0xffc001ff8ffc0ff01c1fe0ffe0ff0001fe0ffc0ff0001fe0ff00ff01c0000f0e00001c1fe0f0e0fcf1c1f9cffe0f0f1c1e1cffe
  | 3, 15 => 0x1c1ffcffe0ff01c1ffcff00ff0001fe0ff00fcf1c1ffcfce0f0f1c1ffcf0e0f0f1c1e1cf0e00001c1ffc0000ffc1c1ff8ffe
  | 4, 0 => 0xfff001fe0ffc0fff001fe0ff00fff1c1f9cfce0fff1c1e1cf0e0fff001998ccc0fff0000000000ff01c1ffcffe0f0f1c1ffcffe
  | 4, 1 => 0xfff1c1ffcff00fff1c1ffcf0e0fff1c1ffc0000fff1c1fe0ffe0fff1c1e1cffe0fff1c0000ffe0fff001ff8ffc0fff001ff8ff0
  | 4, 2 => 0xfffdc1e1cf0e0fffc3999accd00001f8000fff00001c0000ffe0000038000ffd0000000000ffc0ffffc1fffffe0fff1c1ffcffe
  | 4, 3 => 0xfffffe00000000001fe00000000000000000000fffdf9ffefff0fffdc1ffcffe0fffc39ffaffd0fffc01ff8ffc0fffc01fe0ff0
  | 4, 4 => 0xf000001fff000f00000000000000001fe000ff00000000000ff000001fe000f0e00001c0000f0e00001fe000ccd0000038000ccd
  | 4, 5 => 0xf0001fe000ccdf0001fe000000f0001c0000ffef000038000ffdf000038000000f000000000ff0f0001c0000f0ef000038000ccd
  | 4, 6 => 0xf0f0ffe1e3ffff00fffe01ffffffffffe000ffff0001fffffffff0001fe000ffff0001fe000ffff0001fe000ff0f0001fe000f0e
  | 4, 7 => 0xf0001ff99affff0001fe000fff0cccdff99accd0cccc3999accd00001ff99a000fcc01ff980ffffc0c1ff818ffff3333fe665fff
  | 4, 8 => 0xf0f1ffe1cf0e0f0f1c1e1cf0e00001ffe1c000ff001ffe00ffffcccdff99affffcccdfe000ffffcccc3999accdfcccc00000000
  | 4, 9 => 0x1fffe0000ffcfdfff9efffff0f1ffe1cfffff0f1fe000fffff0f1c1e1cf0eff0f000000000f0001ffe1cffff0001fe000fff
  | 4, 10 => 0xfff01fffe0ffffff01fe000ffffff0001fe0ff0fff0000000000f0001fffe0ffff0001fe000fff0ff01fffe0ff00ff0001fe0ff0
  | 4, 11 => 0x39ffa0000000001fe000000001c1e1c000000003999a0000000000000fff0000000000000ffff1ffffcffffffcdffffafff
  | 4, 12 => 0x1ffffffff00001fffff00000001fffff00000001fffe000000001ffe1c00000001ff99a00000001fe00000000001c1ffc000
  | 4, 13 => 0xf3333fffff332f3333c6665332f0f0ffffff0f1f0f0e3e1e30f1f00fffffff00ff00fffe01f00f0fffffffff0000fffe01fff000
  | 4, 14 => 0xcccc3999accd0cccc0000000000001fffffccd00001fffff0000000038000ccd00000000000000cc01fffffcc00c0c1fffffc0c
  | 4, 15 => 0x1ffffff0e00001fffff00000001c0000f0e00000000000000f001ffffff000cccdfffffccd0cccdfffff0000cccc39ffaccd
  | 5, 0 => 0xfcfdffffffcf0fcfdc1e1cf0e0fcfc3999accd0f0f1ffffff0e0f0f1fffff0000f0f1c1ffcf0e0f0f1c1e1cf0e0f0f000000000
  | 5, 1 => 0xff01fffffff00ff01fffff0000ff0001fe0ff00ff000000000000001fffffff000001fffff0000000000000ff00000000000000
  | 5, 2 => 0xfff1fffffffe0fff1c1ffcffe0fff001fe0ff00fff1c1e1cf0e0ffcdfffffffd0ffcc39ffaffd0ffcc01fe0ff00ffcc3999accd
  | 5, 3 => 0xff0f000000000fcccdfffffffffcccc00000000f0001fffffffff0001fffff000f0001fe000ffff0001fe000000f000000000000
  | 5, 4 => 0xffffffe01f00fffffe01fff000ffffe00000fffffffe00000000ffffe00000000fff01fffffffffff0000000000ff0f1ffffffff
  | 5, 5 => 0xffffe01e00f00ffffe3999accdffffe3999a000ffffe38000ccdffffe01980cc0ffffe01818c0cfffffc6665332ffffe3e1e30f1
  | 5, 6 => 0xffffe01fe0ff0ffffe01fe0000ffffe00000ff0ffffe00000000ffffff9f9efcffffffc1e1cf0efffffc1e1c000fffffc0000f0e
  | 5, 7 => 0xffffffffe0ffffffffffe1cffffffffff99afffffffffe000fffffffffe000000fffffc1ffcffeffffe39ffaffdffffe39ffa000
  | 5, 8 => 0xfffffffffffffffffffffffff0fffffffffff0effffffffffccdffffffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92aa055000000c8a085040000058888444000008222011000000120a0050000004800800400000000000000000000000000
  | 0, 1 => 0x300540000000b00000daaa85540000000000000000000000000000000daaa855400000daaa855400000daaa855400000daaa8554
  | 0, 2 => 0x2505000000a0a1444458888ccd14444000008896111082220332611100000022250504120a00f150504000000a1300544800800f
  | 0, 3 => 0x7555400000aab7555400000aab7555400000aab75554daaa8fff7555400000aab4550092aa0ff04550000000aa025050c8a08f0e
  | 0, 4 => 0xa0a0014140000888801112000022220044500000a0a00143000000aa0001700075554daaa8fff75554daaa8fff7555400000aab
  | 0, 5 => 0xaaaadbfff5540aaaadbfff5540aaaa015570000aaaa015570000aaaa015570000aaaa015570000aaaa015570000aa0001540000
  | 0, 6 => 0xd050e240030a19000e360a30519000e6c00b0059000e240030019000e2400300190004240000017fffe01557aab7fffe01557aab
  | 0, 7 => 0xa003386225112a00334c00d006a003304005002a003304005002a0011040000029aaae2555700190a0e24143001900ae24017001
  | 0, 8 => 0x100cc7889a44d100cc6801a00d100446800800db003f24007003aaabb05557002a223304445002a00bb04017002e113304005222
  | 0, 9 => 0xb00556c00800f2a0f14941c00e250f14801ca0e200f1c8a1c50e200f14801c00e200514800800e188cc6911a00d144cc6801a88d
  | 0, 10 => 0xb00ff6c01f00fb00ff6c01f00fb00ff6c01f00fb00ff2401700bb00ff6c01f00f800ab6c01f004b00f56c01c00fb00dd6c01a00f
  | 0, 11 => 0xb0aff6c15f00ff55ff6c01faafc55ab6c01faa4b00ff6c01f00fb00fffeabf55fb00ffb6ab755bb00ff6c01f00fb00ff6c01f00f
  | 0, 12 => 0xe033306065032d030e26063031c030286261130c0302160e1070c030206061030baaff6d55f00fbaa556d54800fb22ff6c45f00f
  | 0, 13 => 0xd0f04361e00f1d0d0c361a20f1d0504360a00f140f0092be05f040f00121e00f010ccc7819a0cd10c0c7898a4c510c0c301820c1
  | 0, 14 => 0xd0f0e361e30f1d0f0e361e30f1d0f0e361e30f1d0f0e361e30f1d0f0e341c30e1d0f0e241430a1d0f0e361e30f180a0a361e3050
  | 0, 15 => 0xd0fae361f70f1f5f5e361e3afba5a5a361e3a5ad0f0e361e30f1d0f0efebeb5f5d0f0eecb4b5a5d0f0eb63e31f1d0f0e361e30f1
  | 1, 0 => 0x230f1c861c30e23031c8e0c7062303180604302f0fff7e1ff0ff60ff15a1fc0fedafae375f70f1da5a4374b40f1d2f2e365e70f1
  | 1, 1 => 0xe333304445222e3333866653328222386665110e331186660332e313186624332e1111862203324330092ee07704330082660330
  | 1, 2 => 0xe33335cccd666e3333966e5372e333386665332e333386665332e333386665332e333386665332e333386665332e333384645322
  | 1, 3 => 0xebbbb87777332e999987332332e3b3b86767332e33bb86677332f777786665bbb9666786665999e333386665332e3333deeed776
  | 1, 4 => 0x8080498184040404048808c0c0c00001800c00f3f3fb67e73f343f00927e03f033c3db07863c3f33ffee67f33f533ccea67a33d
  | 1, 5 => 0xcc3c24f879c3cbc0ff6d81fc0f2c0f14981cc0e1c0cc6981ac0d2d0d049818e0e1c4c449818c8d0c0c049818c0c0c0c001010808
  | 1, 6 => 0x144442000088900000788884440ccc059998cccacc3315985cc20cc0011980cc00cc000110088008800119804400440010880cc0
  | 1, 7 => 0x1666678ccdccd14c4c7898accd144cc7889accd1444478888ccd1444478888ccd1444478888ccd1444478888ccd1444468808c8d
  | 1, 8 => 0x1cc4479988ccd1cc4479988ccd1cc4479988ccd1c4c479898ccd1c4c479898ccd1c4c469818c8d1c4c479898ccd1c44479888ccd
  | 1, 9 => 0xcc887999acc40c8c87999ac4c699987999a66618c8c7999a4c5188cc7999a44d088887999a44408888211120001ccc479998ccd
  | 1, 10 => 0x1cccca33329991cccc6911a88d1cccc211128891cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd
  | 1, 11 => 0x1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc31992cc91cccc6991ac8d1cccc6991ac8d1cccc6991ac8d
  | 1, 12 => 0x1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd1cccc7999accd
  | 1, 13 => 0x1ccee7999fccd7dddc7999aeef5ddcc7999aeed3dcdc7999aecf1cccc7999accd1ccccfbbbaddd1ccccfbbbaddd1cccc7b9bacdd
  | 1, 14 => 0xbccff7d99fccfbccff6d11f88f1eeee79ddfccd1eeee79ddfccd1eeee79ddfccd1eecc79ddaccd1ecec79d9eccd1cece799dbccd
  | 1, 15 => 0xf00001400a000a00081e005000500080a00f00dcfce7f9fbcfddcfce371f38f99cece7f9fbcdd5cfcc7b9facfddcf0e379e3cf1
  | 2, 0 => 0x25051c8a08f0e25051c8a08f0e2505148808e0e2505100000a0a00001c8a085040f0c0c9e18f0c9f00ea5e03f010f00081e00f00
  | 2, 1 => 0x2d0d149818e0e2d0d1c9a18f0e2d051c9a08f0e27071c8e0cf0e25a5bc8b4bf0e250f1c8a1cf0e25051c8a08f0e25051c8a08f0e
  | 2, 2 => 0xa0a1c9e1c5040a0a1014140002f0d1c9e18f0e2f051c9e08f0e2f051c9e08f0e2f051c9e08f0e2d0d1c9a18f0e2d0d1c9a18f0e
  | 2, 3 => 0x2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e0f0a1c9e1cf040e0e1c9e1cd0c2b0b1c9e1c7065a5a5c9e1c5a52a0f1c9e1c50e
  | 2, 4 => 0x2f0f149c1ce0e2f0f149c1ce0e2f0f149c1ce0e2f0f1134b4a5a2f0f14941ca0e2f0f101414a0a2f0f1c9e1cf0e2f0f1c9e1cf0e
  | 2, 5 => 0x2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f181e14f0a
  | 2, 6 => 0x2f0f1dbebcf5e2f0f1dbebcf5e2f0f1cbe3cf1e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e2f0f1c9e1cf0e
  | 2, 7 => 0x2faf1c9f5cf0e2f8f9c9f1ef0e2f2f3c9e5df0e2f0fbc9e1ff0e7f5f5c9e1cfaf6f5f1c9e1cfae3f4f5c9e1cf8f2f0f1c9e1cf0e
  | 2, 8 => 0xaf2f3cfe7df1e6f3f1cbe7cf3eef33387e65f32bf0ffede1ff0fbf0ff6d41fa0f2fafbc9f5ff0e2fafbc9f5ff0e2fafbc9f5ff0e
  | 2, 9 => 0x1fccc79d9aecd1ecccf9f9adcd1f444f9e88fcd1dcccf9b9afcd15444f8a88fcd0fc0091f80fc0ef3f3cfe7df3eef3f387675b3a
  | 2, 10 => 0x3545578888ecf2fcf1d9f9cfce2fcf1c9f1cf8e2f8f1d9f9cf4e2f4f1d9e9cfce2dc51d9b88fce25451d8a88fce1fcccf9f9afcd
  | 2, 11 => 0x3f4f5f9e9cfcf3f4f5e9e1cf8f3f4f579c9cecf3dcddf9b9afcf3dcdde9b1af8f3dcdd7999aecf35455f8a88fcf35455e8a08f8f
  | 2, 12 => 0x3fcfd79d9eecf3fcfd69d1ee8f3fcfd21516a8b2f8f9f9f9ef4e2f8f9e9f1ef0e1ecedf9f9edcd1eced79d9eccd0a8a9f9f9e544
  | 2, 13 => 0x4550092aa0ff04550092aa0ff04550000000aa00000092aa05503fcfdf9f9efcf3fcfdf9f9efcf3fcfdf9f9efcf3fcfde9f1ef8f
  | 2, 14 => 0x4dd0093ba0ff04dd0093ba0ff04d50093aa0ff04770092ee0ff045f0092be0ff0455aa92ab7ff04550092aa0ff04550092aa0ff0
  | 2, 15 => 0x3aa5493fe055b0aa0093fe05500aa00015400004fd0093fa0ff04f50093ea0ff04f50093ea0ff04f50093ea0ff04dd0093ba0ff0
  | 3, 0 => 0x4ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff00fa0093fe0f500ee0093fe0dd04bb0093fe07704af0093fe05f0
  | 3, 1 => 0x4ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0081f40fa04ff0011dc0ee04ff0049548aa44ff0001540aa04ff0093fe0ff0
  | 3, 2 => 0x4ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff04ff0093fe0ff0
  | 3, 3 => 0x4ff8893ff2ff04ff2293fe5ff04ff0a93fe3ff07ff5493fe0ffb6ff5093fe0ffa5ff4493fe0ff94ff0093fe0ff04ff00dbfe8ff4
  | 3, 4 => 0xdaf0eb7fe35f1dff04b7fe0ff1d5f0eb6be3ff1d5504b6aa0ff14ffaa93ff7ff04ffaa93ff7ff04ffaa93ff7ff04ffa093ff4ff0
  | 3, 5 => 0xeff3387765bb2ebb3397fe5772eff1197fe0ff2e773396ee5ff2e551196aa0ff2dffaeb7ff7ff1dff0eb7fe3ff1dff0e375e3af1
  | 3, 6 => 0x4ffc0dbff8ffc4ffc093ff0ff84ff80dbff8ff44ff40dbfe8ffc4d5c0dbab8ffc45540daaa8ffceffbb97ff7ff2eff3397fe5ff2
  | 3, 7 => 0x1ccccfbbbaddd55544faaa8ffd55544faaa8ffd55544b2aa0ff95554478888eed14444faaa8ddd6ffd0dbff8ffe5ffc4dbff8ffd
  | 3, 8 => 0x5ff4479dc8eed1ee44fbfe8ddd5fdccfbfbaffd5f5c4fbeb8ffd5ddccfbbbaffd5ddccfbbbaffd5ddccb3bb2ff95ddcc7999aeed
  | 3, 9 => 0x1eeccfbffaddd1eecc79ddaccd0aa88fbffa5545ffc4fbff8ffd5ffc4fbff8ffd5ff44fbfe8ffd5ff44fbfe8ffd5ff44b3fe0ff9
  | 3, 10 => 0x5ffcc79ddaeed5ffcc21552aa95ffccfbffaffd5ffccfbffaffd5ffccfbffaffd4ff88fbffaff44ff88b3ff2ff01feccfbffafdd
  | 3, 11 => 0x5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd5ffccb3ff2ff95ffccf9fdafed5ffcce9f5afad
  | 3, 12 => 0x65551c8a08fae25051daaa8f5e5ffeefbfffffd5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd5ffccfbffaffd
  | 3, 13 => 0x6f5f1dbebcffe6f5f193eb4ffa6f5f1c9e1cfae2f0f1dbebcf5e6ddd1dbbb8ffe65551daaa8ffe65551daaa8ffe6555192aa0ffa
  | 3, 14 => 0x6ffd1dbff8ffe6ff51dbfe8ffe6ff51dbfe8ffe6ff5193fe0ffa6ff51c9f48fae2fa51dbfe8f5e6fdf1dbfbcffe6f5f1dbebcffe
  | 3, 15 => 0x6fff1dbffcffe4ffa1dbffcff44ffa193ff4ff02fef1dbffcfde2faf1dbffcf5e2faf1c9f5cf0e0aaa1dbffc5546ffd1dbff8ffe
  | 4, 0 => 0x6fff1dbffcffe6fff193ff4ffa6fff1d9fdcfee6fff1c9f5cfae6fff159ddceee6fff101554aaa6fff1dbffcffe6fff1dbffcffe
  | 4, 1 => 0x6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe6fff1dbffcffe
  | 4, 2 => 0x7fffde9f5efaf7fffd79ddeeef75555faaa8fff75555faaa8fff75555faaa8fff75555faaa8fff6fffbdbfffffe6fff1dbffcffe
  | 4, 3 => 0x80001feaa855480001feaa855480001240000007fffdfbffefff7fffdfbffefff7fffdfbffefff7fffdfbffefff7fffdb3ff6ffb
  | 4, 4 => 0xf555524000aabf555524000aabc5501feaa8ff4c5501b6aa0ff0a5051feaa8f5ea5051eca08f0e94445feaa8ddd944457c888ccd
  | 4, 5 => 0xf5555feaa8ffff5555feaa8ffff5555feaa8ffff5555feaa8ffff5555feaa8ffff5555b6aa0ffbf5555eca08faff55557c888eef
  | 4, 6 => 0xf5f5ffebebffff55fffeabfffff5555feaa8ffff5555feaa8ffff5555feaa8ffff5555feaa8ffff5555feaa8ffff5555feaa8fff
  | 4, 7 => 0xfddddffbbaffffddddffbbafff9cccdffbbaddd9cccd7d99accd88889ffbba554fdd55ffba8ffffd5d5ffab8ffff7777feeedfff
  | 4, 8 => 0xaf0f1ffebcf5eaf0f1ede1cf0e8a0a1ffebc554ff555ffea8ffffddddffbbaffffddddffbbaffffdddd7d99aeeffdddd25112aab
  | 4, 9 => 0x8aa01fffe8554ffdfdfffbefffff5f5ffebcfffff5f5ffebcfffff5f5ede1cfafff5f525414aabff5f5ffebcfffff5f5ffebcfff
  | 4, 10 => 0xfff55fffe8ffffff55fffe8ffffff55b7fe0ffbfff5525540aabfff55fffe8ffffff55fffe8fffcff01fffe8ff4cff01b7fe0ff0
  | 4, 11 => 0x8aaabfffff5548aaabb7ff75508aaabedf5f5048aaab7dddf4448aaab255570008aaab25557000ffff5ffffcffffffddffffafff
  | 4, 12 => 0x8aaabfffff5548aaabfffff5548aaabfffff5548aaabfffff5548aaabfffff5548aaabfffff5548aaabfffff5548aaabfffff554
  | 4, 13 => 0xebbbbfffff776ebbbba7777332dafaffffff5f5dafaf375f70f1baafffffff55fbaaff6d55f00f8aaabfffff5548aaab25557000
  | 4, 14 => 0x9eeef7dddfccd9eeef255578899eeeffffffddd9eeeffffffddd9eeef7dddfccd9eeef255578898eeabfffffdd48eaebfffffd5c
  | 4, 15 => 0xafafbffffff5eafafbffffff5eafafbedf5ff0eafafb25557a0a8faabffffff549eeeffffffddd9eeeffffffddd9eeeffffffddd
  | 5, 0 => 0xbfeffffffffdfbfeffedf5ff8fbfeff7dddfecfafafbffffff5eafafbffffff5eafafbffffff5eafafbedf5ff0eafafb25557a0a
  | 5, 1 => 0xcffabfffffff4cffabfffffff4cffabb7ff7ff0cffab25557aa0cffabfffffff4cffabfffffff4cffabb7ff7ff0cffabb7ff7ff0
  | 5, 2 => 0xefffbfffffffeefffbfffffffeefffbb7ff7ffaefffbedf5ffaedffeffffffffddffeffffffffddffefb7ff7ff9dffef7dddfeed
  | 5, 3 => 0xfffff25557aabffffffffffffffffff25557aabfffffffffffffffffffffffffffffffffffffffffffffffffffffffff25557aab
  | 5, 4 => 0xfffff6d55faaffffff25557aabfffff25557aabfffff25557aabfffff25557aabffffffffffffffffff25557aabfffffffffffff
  | 5, 5 => 0xfffffa5f57fabfffff7dddfeeffffff7dddfeeffffff7dddfeeffffff35dd7eebfffff6dd5feaffffffa7777bbbfffff375f7afb
  | 5, 6 => 0xfffffb7ff7ffbfffffb7ff7ffbfffffb7ff7ffbfffffb7ff7ffbffffffdfdffeffffffedf5ffaffffffedf5ffaffffffedf5ffaf
  | 5, 7 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 709 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 709 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 13 696 = true)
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
private theorem wjoin_672_709 : ∀ i, 672 ≤ i → i < 709 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_709 : ∀ i, 576 ≤ i → i < 709 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_709
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_709 : ∀ i, 384 ≤ i → i < 709 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_709
private theorem wjoin_0_709 : ∀ i, 0 ≤ i → i < 709 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_709
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 709 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_709 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 709 then wireAt i else 0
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
private theorem z4_c1 : span (Z 4) 23 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 55 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 55 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 55 → Z 4 i = true := z4_m0_0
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
private theorem z5_c15 : span (Z 5) 17 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 497 → Z 5 i = true := span_ok z5_c15
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 497 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 497 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 497 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 497 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 497 → Z 5 i = true := z5_m3_0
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
private theorem z6_c61 : span (Z 6) 14 1952 = true := by decide +kernel
private theorem z6_b61 : ∀ i, 1952 ≤ i → i < 1966 → Z 6 i = true := span_ok z6_c61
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
private theorem z6_m0_30 : ∀ i, 1920 ≤ i → i < 1966 → Z 6 i = true := range_split z6_b60 z6_b61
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 1966 → Z 6 i = true := range_split z6_m1_14 z6_m0_30
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1966 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1966 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1966 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1966 → Z 6 i = true := z6_m5_0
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
private theorem z7_c32 : span (Z 7) 31 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1055 → Z 7 i = true := span_ok z7_c32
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
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1055 → Z 7 i = true := range_split z7_m4_0 z7_b32
private theorem z7 : ∀ i, 0 ≤ i → i < 1055 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446741878847045632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741878847045632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446741878847045632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113791__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (27 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (27 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113791__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446741878847045632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446741878847045632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113791__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113791__k11

theorem PEqualNP.Outside.V_meta_113791__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326432871538595727336581011341312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113791__k11.Seven.upper, PEqualNP.Outside.V_meta_113791__k11.Seven.lower⟩
