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

namespace PEqualNP.Outside.V_meta_113021__k11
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
def goal_63 : Nat := 0xfffffffafeccf000fffffffafeccf000fffffffafeccf000fffffffafeccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 48), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 36), (32, 40), (32, 48), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 24, 24, 24, 24, 32, 32, 32, 32, 34, 34, 34, 34]
def r2sG : List Nat := [33, 18, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 48, 19, 25, 49, 22, 28, 52, 23, 29, 53, 25, 26, 28, 56, 33, 36, 40, 48, 35, 38, 42, 50]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [12240776596520, 37431044288545, 23137561874969, 23236176521252, 23235891700016, 37473994938657, 26534494152752, 26418916893708, 23235958415652, 12124811301394, 26436095320345, 37430993956904, 12184940848176, 7842795628580, 26478827344402, 26479046435865, 26436096499993, 37486660298800, 26491711398960, 23137561882636, 37413863567396, 23235892875809, 12240775029032, 37473708280857, 26435644296217, 23193396454418, 23137107453977, 7744398829580, 37486828528680, 26534494673170, 12185395277842, 26418916435993, 37473993953825, 23193395995673, 37431043430689, 12240776401448, 37431045265697, 26479045978124]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 38
  | 5 => 462
  | 6 => 1757
  | 7 => 967
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9e06e2ee19808bbe0a8ee4edd4d9fa1dc12d4a2dbced119daaa4674d363fbfcd249ba38cd707edcc6ef382fc65238d8c5d088aeb8f1ae39af5a780cae3e07ddab802ec783b6b604801c23787731b3a868d30c1f68644ba46862ab516732be1863ea686e5c54e0e85637cbfd546e70f84da057304ca5832048d87d523a74017f37f589172840b31323d18070156982650952173606b13b1c
  | 5, 0 => 0x24f25bcd22f7bc4222d30a8822c02392226494e0225419d721576e3b210111c120e00192204d2abb1fcacef91f86bb3c1f44884e1f139f521e5fc9061dd738f91d2e38331d072a3d1caff20f1b71b2ec1a894daf167ce1e4159a1e62148f66cd144a1c851441414913f766461357a2b612b6d5f21270532611f347ee11edefb9110c81bc1101e7c3101983c810076c180f9a9b160f6f0ee40f08629b0ef666ae0e514a860e3702290de0e9b80dd8d1830dc99b120cb0fc7f0c6581ba0b7ea2a00b3a715f0aa84e6e0aa790eb0a6d7e07098d12d0098012db0968a6d507ce466e06b13b1c0524cb0404f10eb80300865902d548cf0208b0e301c13a7900d78783
  | 5, 1 => 0x4f29cdb14e1d48c14d5009324d0cbfb94c61600a4bb6d0324b5936a54b07f2d44a895c7148ea7d82489d43b5481e65064770f2ed475058bf46f5b25a46dc8b50454ea1a4452c575545010b874469100c4251db90424635be420e776f416c8551403620a0402ad913400ca4233fd0442d3f70e6c73f70a4233f691b4b3f5f9b513e5e3d8d3e400e993cce30153c9cb2633bebdee63b38b8fc3b376d60399663af3754ebe635e3d020356c98eb35634ef634b036bd34798dfe336a92a6323ca0bc320d2b73312b8e92312799db2f49a1dc2f196c1e2e61a1842aadf47329ec0f622934f46b28b36f74289f9cc927eae47627d74021272fd5b82644b969259a61df
  | 5, 2 => 0x6f3252cb6f1768ad6eb8e92f6e3b15156e1ef1cc6e0a6d276d189b286c6d76966c20c6ad6be53fd46ad3248a6ac06fce696263cc693d9bf068d7fbf36880fbd967e0be3d6701802966efc1f166e4f64b668dc12465ce2afd6478cdb26466d1c5636dea21625c16aa62531cc861384a9760026e365fd9e9c25f9b340c5eefb7cf5eb2edc75e56b7345de642705c276efe5bcfe5325b896f915a6a6e375955438159514c20591d5cba585c06b35817fdfa57f103d757d9d9a857bccbeb5791d49a5720fc46560e285a55488c67552097f054a84ecb54779f9952ca7d345196acff515079bc51405e40512e6253506989554ff2d7734fb4b1e34f9a60e14f476395
  | 5, 3 => 0x96ca473a967b59b49656ab8995bd1bad95901ba595841bfe951e87ac94cfe2c093799f9492b94ea091855f9390fecae38e9a77c58e0762ab8c1a4aeb8bcc6c4d8a2c637389c384c8899d165b8905837288e0bdf487d3e2dc87ad0bd38722512f87164722868a7915864c635e856040c0852d9e2f8469030a8400855a83d20c9b83a480f6838d9e308292c9a5825889be8104ae048101127f808bb1908026b7f67fba8d6d7ef378a07e0612dc7dc2614c7c53ff687c01e37f7ad3474b7a9865ae782b293f77f834af77bed80c77abfcaf779a035676c66b1776b7c8127659f05b74749c6173cadb407373288c714e3d2370da09d570999d29700d18096f9a3b59
  | 5, 4 => 0xbc89ab81bc74dcf9bc218d5abb917cacbb7c5740ba319b7eba1ee1c6ba1c737eb8de5538b7d063b9b778a08fb71cfc53b53725d4b44900edb351c337b26adf8db2076e7fb192114ab15e62d1b12d859db0b68054af500badaf1823a8aecfda51ac2f7983ab732be0ab67e9c6ab0adf6dab038aaeaa6d15b6a94ac580a905a175a901278fa84ab352a7d8ed6da7785e3da7485fcfa6bb0a37a6bb00a4a5a5e5c6a586cb7ca4b6f148a43550a0a3dbf447a39806eaa34536f8a34232a3a30940d8a2e5a5b3a18f9fe8a17ded96a14c7d9aa05a51689f936a3d9e3ba8d19d0499719c74da4a9bfd86389a7560c79a737f369a1c49ee99250c3897327cb996dcf068
  | 5, 5 => 0xde385f1cdd914d75dd73c77eda74961ad9cb16e8d97f5cccd8eeec0dd88eea79d82cf90ad803086fd7fbaac2d769ce4bd725962cd69d2c66d64491fad5e5f376d5bf1e8dd5669a05d4f9463ed44d467ad411bb37d387a545d32b11d7d1e1d7ded1bf6aa1d1b5ac8ed0155e87cfea3b22cf257824ce9c27e7cdf96dabcd629f71ccd0baffcc4cde7dcbbc9a00cbacdebecb682cd1caf38a42caf3285ecac128afc9fff293c94fbed7c90843acc871df45c823caa8c8213e63c69a9eb5c65c6f27c63b3521c50eb80fc4fd5b12c421e259c3158424c2f49a6ec2d4d735c2b9356dc2a938bac2351097c1c6d95ec1b1fb04c118e766c0e147c6c0ca0cd5be72e73f
  | 5, 6 => 0xf9649e61f9186ffbf8ffd4cff76f2179f757024cf613eaedf495d6fcf3d8d1aef2f2f485f2f2dc26f2eddb2bf2db0d1df281cd67f25a9b77f1b36e47f170ce8ef117c66ff0ae2d2ff0132040f00deebcef68f37bee8248baedd437e3ece17079eccaca96ecc31241ec479fe7ebbef9e8eb3b77e1eb34e65eeb2e1dd1ea7ca2d2e9d55038e9574a26e782fc76e762e5a9e74ffafae727e803e6fe1044e6c5d8b6e6b87bebe60d6119e5a42626e53e010de538f5ace3dd593fe3dbb8ece2fcf34ee24df562e242b469e20277a3e1f8cf0ee1e1a86ee17e489ae17cdc71e1554205e1528627e10b39ede0588107dff32258df4ec131df39113cdec61852dea4d2a7
  | 5, 7 => 0xff85381bff7c1ac0ff54a1f5fe2965b4fe0dc089fdc97851fdaf8876fcf3676ffcbe428afc2641e8fbb60a64fa7855e0f9ecaf5ff96f1258
  | 6, 0 => 0x8d010fd088fc13e0883171b087e210f0871fc6c0864c5f2084de90c084b23b00846951a081140cd07b47afd0785e6ae073d06f2073a1e58071e494006fc084b06c73e9906b688fe06aa428206a973f706a0f18c06945a98067c6af7065d3d590580ac9d055db73c04b859e304b10f0f04acf97404896ee704312c2e041ed5b4040db7df03f7a40b03cb9f6103bc4e1f038203d6036480d7034af004032c26c102fc949b02e750dd0291f596027e83de02620266025e50840214881901d1a7a201cfc98501bb348101a5ad6501915bcb0184224c0170127f015e878b0148469b01050fb400d2cec200ae6faf008ce4960080785a007a657e004da7b000151d28
  | 6, 1 => 0x11cf2752119f051411647fb01145ac69113345971101e7c310db8f9d10ce1ec310b4450410979547108d6dfb107ccc2b107504ce105afeac10583fa8105162f11044a1990ff1f60f0f85ffeb0f6adb3d0f408e930f3e842d0f1d4f220e696beb0e62efad0e5f270a0e3db8130e38b01a0e12aed70dff27980ddef9b40dd920b80d9991b70d8c2bd40d8afd610d8980780d5efca40d4965320d3b0df90d17f10f0cee109c0ce0e7820cb26ec30c8aade10c6e00580c4cfba40bed97cd0be956c10bab00b30b7c4e350b38ebe60aae8dce0aa790eb0a7240570a608e050a450ed20a1f104709f70c1909a61a45098ce86609643866094735c2093cf1d7090e5014
  | 6, 2 => 0x19f2dac819dd43561995abc91980755219801457195ba19d191cdc0d190f85b218f7901a18d79dea18cdf4fa18ac0f7318a57000189626ae186b1afb18297e2a180af29317e84e8417e82fef17a4fc3a177c84401773e0151768039c17616bc0174baffd1737929e16f4bd9116e7c4d316ca781316c82cb9169a44a51682720416764e001667598a1658483c1642b0ca1617db901602441e15dab27a15c7d8c51575aca91501900414d9ca7014b67c2e1495a714148964fb147ca217141e97fa140f8b811406203813b9537c13b8d2211388ab8e1379f3a413416f15130cc59b1300680312e4520812e25bb912c4e729125c166f1252992811e3c7fe11e323be
  | 6, 3 => 0x24f23b8224de85352494191e24695732242401bd2418bf8f23c3623923b7c92e2399e48a23844d182329643f22f16bd822ed074d22d30a8822a98a43227d76022251ff682226ea7e22094a8b22056e60220256a921d7c2c7219710852146b70f20f75b5a20ee334f20ad7b24209e212c208757682080c8032059322c2012dee12001fb171ffca32d1faaa9621f64e1d01f5043851f1208151f01a0ae1eac8e6b1ea91a451e647e261e19c6431df8574c1de9dcf51ddcb4371d9998ed1d70ab011d5b138f1d3d16731d1841bd1c5e45b51c37c9811c3606791c01cdd81b69c04a1b5cfaba1b4d7ffc1b2ebe321b03cb501aea0eee1ab036231a7543dd19ffae0b
  | 6, 4 => 0x2e61a2d32e5ce8c32e576c1f2df5eb342dd0a5142dc179f02d9753702d7c113b2d5221432d2b4a3a2d15b2c82cd4fb9f2c8a426a2c6fcbe02c534b512c08b77c2bdc6d1a2bc607db2ba593ef2b2d316e2b0586a02afeb9f82aac4f872a9e4c0a2a7002102a5e4fbe2a5da1ce2a50d0922a14711329faa0ef29e98c4a29e7417129c6907529acad44297ec3c1297655692956e11929504b02293ab3902928cf83291e187f28b2c6c828a600a228787444287524372812d24327d6c82527bc7131278839aa272fd5b8271c0af926eca7fb26b68635267f50e6267e1f67266a0530264d853d263971db262c23dc2621347c25d5c2eb259485e1256c4bf0254a09ad
  | 6, 5 => 0x398166223956e37139506fb63918a00e38f5820e3882791f383c03dd381b167137f3088337866f11372947ae370d76eb36ba137536a75b373687f2d835ee21ca35dbd3b535bd60913575707e3574572e355c5a49355085cb353ea5f8353bf206348f7f2d3460a2d134477e9433bb875633b1403633a982f9339ae0f83386b1233385a112337d025e3334e2be333277b3332e550833292e07331d4d4f32b4607a3214d910321388e8321213ce31e189b73174cb8a31066b1730cf848730cbe07c30ca8a8030a56afb309c702a3093d18330843acc3058c065301c681330171b6d2faaa1da2f8916c12f7d3f242f6f14e72f085c782e8a1c342e6976b92e672da4
  | 6, 6 => 0x4313754d42adb757426ed9354251db9041f6af7241eccbc2419aab8e41889975417e354b4158260c411f391140e4399240bcd0e140af25044075203a400524533fc061a43fa6ae2d3f847cf53f7734563f6dc2573f4d2ac13f48cc143f446f073f349da03ea34a9f3e5049883e2197f13e1787fc3ddade863dc1e23a3d988b833d94ed113d1653c73d1019ec3d0964093cf125383ce31c9c3cb0bb203c9b23ae3c998df33c56390a3c42916b3c32255f3c0eb80e3bebdee63b4b41b53b4742ce3b3b5a143b1828e53b025a653ae911df3ae7d0a73aa243643aa20b103a8e6cb13a8941343a4e21273a3ec4f93a0d2d5f39efcfc439d94ba639d715a539d5d0ac
  | 6, 7 => 0x4cbe595b4c973cc44c90df3d4c4a26764c41a5474bdf93bd4b8832634b43fc064b295b844b1234654b0509e34afac5024aef72714ae856074ae52d904ab798c44a93c7734a925d2c4a923ef74a5d6e934a3793cc4a352faf4a0f327d49d4a19249b38f0749aa6efd497971f749109226490a157348dc2ce348d5c2c748cc563d488f05694866a60f4864be7f4863e41a48390b8c47f4547f47e8a62f474a2bc64737352d470dde4f46e501f34699c5904656d15946073f5145d88fcf45bd5ba245ae1bfe45aa01d4456a0da9455c568f455665ca454a8f0c45178d9044b6de484471ded44419554743d4f3af43bb798643b9e73843a44fc6438696ef433b7a23
  | 6, 8 => 0x54ea932954da236d54d31b005496620f548d40e6546fa0ed5448f6175415a57f53d9e84553b15088534caf2b5300150a52f0d9d752e5fe1d52d83cd952b7f0a7529fba645290449e52163a01520b9c7851fdb54b51e7ed3f51e6a48651d9883e51d53b5d5196acff518c98525166948f51554ac751042cd050d2440450a658f4509722af50800a0a50723bfc50495ffd500ec92a4fe0b0b34f9097724f7b00dd4f73099e4f6cd6a04f4763954f17c0474f00383b4edf59054ec04f524ea3ff434e7fb2404e7f65f64e6a39784e11a42f4dddbd3a4dd581524d9404604d6d785c4d69bcbb4d5425494d4ed8184d3086114d2ed5b84d0522bd4cf69ca44ce10532
  | 6, 9 => 0x5e1deb845df0df425dc0b3195d9e1a625d454e925d06d9565d017bdb5cdead0a5c6f92b05c22b63d5c04c5af5b910ae75b6021595b3d3be65b2f8bbf5abdb0d15ab5643b5a9fccc95a82c9205a6d8e545a56c5fa5a54636f5a4a35135a3ab9d05a3667c25a204a29599f16e6598f40cb5983aba2597009a05948ee2a592e0344592bda1e59261f815918e547591381dd590cf89559041b8858d0019e58be4366586058f4581440cf57e91df457ada84e579e8b145785ace657701574576df88e575865e7571c723257104fb15707b0a456e40b6456dca13856bf06615694a49256864f1c566ef9fc56301aa355d8b48355ce3f8155b487765545d1d3550abdec
  | 6, 10 => 0x65a6801c6581a161657d22846564cbee6538234364e4416864cf16496498cad7649790ec648dba396478cdb26466d1c56403955063cf922163cc1f8063a95cdc63a6eec563767e4c6361f6766354f8426343286f633677b76325d7b262fb132762d7517862d0424562b8a14e62ab791062995b8a6294f66f6269df1162697a5461f8bec461e2753e61856b84617e5c61615ffae8613fe10361313ef8610fbb1360bdcb9f60970308606cdbc5605599ab6051c1e8604a91e8603d4ddc6023d3336017fc025ff46bb55ff120485fdfc4e75fd956625fce5da45fc9a70c5fb4ab965fb310f05fafd9e55fab7b9f5f6056255efd949a5efa38285edba16b5e4a749e
  | 6, 11 => 0x6e67fb316e3f9ba66e01243e6ddd8f946db1567c6d622dac6d58b99b6d1de6496d07e3fc6cbc1b146c73f9c46c6c52136c6528a86c6352d66c33eb456c2c1ea26c18dd1c6c0345aa6bdd55766ba064196b912da86b8e682c6b50fa1b6b07f70d6ae811116ae617c06adfeef66ac9ebab6a9ec9ab6a937e0a6a7b99796a7784b66a5b304c69eb9c1569c6c71a69ba27f2699d45c4695fe4d269463536692ce4c4690203f568ee81da68d7fbf368d60ea468d3848068b61b0c68851bef6853159c68485b0c6814ae6b6806c50168028e2d67e0be3d679aee0e6794722c675612c36730396b671e27a7669228e566571e4766484b3c6632b3ca660322af65b32cab
  | 6, 12 => 0x77c33c6177a01c55774b8d4c773da9087730f7cf771adf5076ed538b76bfe6e576a9563b767f7a39766b6d2c7630cf677617859875c9bd8f75b15e1c758349f8756cde6375464425754016d9750ac3d8750a9f4874ec355574c3104074a90597749da2637461430f744b848d73daa2cf73b3107373aa2f2d738a315a737d9e1e73577b2c72e4e7ad72b5b260727e8ec57237ac4e722597be720714e97206a3bd71bef8dc71bb60ef71aeb491715b5fcd715731eb71406e98713f41d6713ad8677094e4687094df4c707dbe047071a95d7068f97a703d8e667026107b6fde726c6fa29ee66f8047b06f7e30fa6f0854a46eeef0fd6ebaee2e6ea7c7856e75901b
  | 6, 13 => 0x81759f608115ff0681029ce380bf4ed8808bda1d8057d6ee804f83a1803226f58028cfdc802683fb7ff2d4817fc4003b7fbed1a37f8ce1837f49554f7f4815917f33bddd7f137b2e7eff31c87ec66b487e7cbed17e758d677e14bd517dfc55fd7de77ad37ddbc63f7dc42c327d72073c7d4e4dd27d36d36a7cda06b57ca64ce07c696c817c6735be7c26f14c7c0f114a7bee8a7e7b731af47b54894c7b3afd9f7aeebcf87ae098ff7a9a8e2f7a7784a57a3223ef7a2ddffc7a0d9b9679fd4a7279e4883279da817f79cbbf4879baccb27995a453792eadd87928344579134aa078ef740f78eaae9c78c0927c788e6d49788d0a7c7877ca1a78634ea77810c323
  | 6, 14 => 0x8ab734138a90f3578a27aab289f38b8489e2b31789e0fe6889b7e9ab8959f7538950959a8921a23c88b3ab0c88a54dd5887b31b588659a438847cad28804a3b287be881287bb583487b7621e87ad0bd38783f3ff878245b7876e5c8d87613c02875c9fc48733c81786fc870186f4177c86ee53f286e1e76186a9da79868fea9e868aded1868978548620702486188c4c85e9caac85d58be585d3b55585c92b7c85b2a79685a6dfa285972e5d8587a68e857160bf855bc94d84f91ec584c8785b84bd147584a4658f84941dc18441b93e83d20c9b83cd53da83c2ec51833ea177831ffd5a82e5648582c5e5ca82b1dc988248423c81f8d22381e036f781831c85
  | 6, 15 => 0x9294944c928085039277672692509aa3924d9c75924beaa0923b4d4391d02bb991c45f6691960fe39171fda391563981913376dd90858279901f39419012762790057e1c8ffae1398fd048e28fb924738f867e048f538e9f8f48c3a58f4780bc8f3df72d8f1b5b5b8ef934e88ee7445a8ed5888d8ed4a23a8ec774b58ebfe1518eaf431b8e5fd7478e24b6c48e03bf888dde4ad78dddc97c8dd4abe98dc931968db529bc8d7d9de38d69dee88d50bbf48d32c0a78d1d29358d1134728ce0feb48cc53a928c7c4eab8c66b7398c22ca0a8bf354c18bcca44d8bb0398c8ba2c4018b50c5798b4211188b0dc3298b0d9f6e8b05d7708af9a3028af03ffe8ad38ec6
  | 6, 16 => 0x9b3daacc9b1f412b9b0878569af3f66e9af1a6d19aefcbe29adba4889a9475c89a91fdfd9a17d27b9a0a3a4a99e249eb99d686b99970388c9941429c993d5a9198b244c298af36199876cf4b9868164898594b849838bfd697e40c4c97d8d9de979dde0e97862fa097620dce974441f39716d45f970ee745970528f396dcf06896bf9379969ade58962ced2c9629fe669601fc7395f0e62f95a1d7949569885d952d84f8951c7e7c94f5fefd94de5f82949861fc945f04c8945ed843944c28d9944b4dba93fa387993efc70b93e3dbb193a3241d939094e2938889679387f313936cdbdd9352764a932a29bb9309496b9306338592f8097f92e3794a92b72fbd
  | 6, 17 => 0xa5860be7a52d92a2a5106beca5037682a4ce7f55a4b4156ca4a41de6a42185e1a40c38cca3d3b762a37fa95fa3711472a34e9104a347b6b8a32dc6dda2f7c798a29b7fe6a2940fd7a2845312a279d6bca24ff7a7a2494682a21e0a8aa137312ea122c067a12156fca107b81fa0c89a53a06b3019a055e729a05598a7a04686a99fd60a059f90bdbe9f5d440c9f550afc9f4a8e769f1280a39e96ae629e7e13369e7a808a9e687bc49e601ec69e17cbfc9e00690f9dc023059d7d37fe9d6fc8f59d21a3719ced5fe09ce920829cd7c86e9ccb56669c9444759c64f7779c4d33159c45082f9c3e1d799c2a65bb9c2513509bf4a0bd9beb9c319be5e6819b50b54e
  | 6, 18 => 0xae0ef7c4adfd30f1ade6a943add15b64adb1b80dada1eb12ad5e3b4dad32d879ad0ef62bacf202e9acdf4b0baccb79afac9ed1a0ac905595ac2f7983ac0ec2d1abffa768abcfc589abc22377aba085baab9c08ecab6263abab32ee62ab0c0567aaf117deaaef81dbaac1c22eaabbbd70aa9cce58aa4d5ccaa9f65c2ca9f38682a9d900c1a93f0c6fa92f46f6a8e2e7aba8afdbc7a897ce4fa88a08e4a8860ce2a850ef07a84b12a8a7b51e29a791a954a7876473a7402b2ea73f78e0a719dc19a716c0a3a7023bcca6f02346a6d91a4fa6d8fdfaa6cf8c91a6c586f1a6c1cf20a688a08aa655c5eaa6402e78a6319680a60e9a5ba5fefe1ba5e78c65a5b4be1a
  | 6, 19 => 0xb8ad7f39b8991715b88b60e6b8391510b81587fcb80183a2b7ee918db7ed4b8fb7d870d8b7cc6bbeb77da585b755253db74203acb709cdf7b7055a36b6f73497b6d1d354b680262ab60eabb1b60cc656b6007a43b5d1bd8fb5ad79c7b58fea87b587f407b55163dcb5440079b53933beb53725d4b5058be7b486a102b46aa33fb451b142b4124c57b38e569bb33b6ccfb32fdeccb2f301d6b2e55436b2d771ebb2ac420db1d533d4b1acf4cfb193d19cb18b9d34b184f7d2b17ffef1b1072594b0fce107b0ea0834b0a4597bb0651da6b04949e8b025cf52b01037e0af78856eaf167653af12025caf08c9d0aef5f4e9aee7049faebf4213ae761a3eae3e570a
  | 6, 20 => 0xc26fd132c237e3f0c22c862bc21fe8aec20952c0c1c6e78bc1c20703c1b0f6e7c19962dac184527ac183ea12c17fcd3bc11f18b5c10baab8c08bceb7c05ef8b4c03451a2c005eb9fc003e921c0039cb5bffce274bfd040cabfcef5f8bf818b26bf31ec16bf2582a5bed4785ebe521a44be4b8b82be4b7f02be251f1ebd836ce7bd62c6a2bd55dfadbd50df20bd1e8435bcf374e6bc7a805dbc74d3a7bc67b668bc5ebc3bbc4af4cebc03baedbbfb204bbb7f30e1bb343a5ebb1e73e5bb1d02e4bb185cc9baed8d9bbae1668cbaa96c26baa33badba9a709cba0da534ba07fc03b9f80dc2b9bf7fb0b975a4adb8de5538b8d98466b8d577e2b8c841fab8b723fb
  | 6, 21 => 0xcc5fb16fcc5a1f5acc0b9be1cb852d28cb6d6a53cb50eaf2cb2697e6caeed997cac03323cabd5f0aca91e6edca7fc677ca1aeb06ca118b63ca068328c9e53fd7c9acd26ac9973af8c9189a62c91682c8c8f46d55c8d6c0e0c861adecc8533540c83e61f9c828ca87c81f4512c800546dc7f3b449c7d02735c7b194f6c7af3e81c7aa2df0c7958e36c7477ddac729f662c71c2625c709aed7c6eb9591c6c8e2dfc6b6768ac6afe9e5c65fd4c7c65e3ff9c606effbc5eb77fec5a352c3c5938cacc5769d1cc54c2219c4f8b4ddc4cc410ec4bce472c4b75487c48f42f4c4573584c444b9b7c4300942c3de076dc3b221dbc2d4eaadc2ac769ac28568a4c27fb580
  | 6, 22 => 0xd541c232d5218509d5037d34d503671cd4fd6b31d48eede0d3dfdfebd3dd6a0ad3ca4879d3bcd061d3b30d2cd3988779d38e3526d38a77c7d36cc114d36b7282d31faac6d3011eefd2b9bc7bd2a4f09bd27ce222d27b0670d276c3c5d25a025cd2534c70d230378dd1d895e8d1926dd6d17dc8abd123383dd0fec72ed0d468d1d0c35eacd069b8bfd046bf35d02c32dad0169b68d0147dcfd00ca78ecfd61482cfa1da8dcf7e45bacf62b904cf4507c7cf3c2a5fcf2d77d2cf257720cefd3637ceb416f0ce731013ce5ac5afce31addbce1ddb30ce0cb97dcdfd96b0cd82f550cd4d26edcd391f2ccd356140ccc8eefcccb76f88ccae141fcc807bc5cc679555
  | 6, 23 => 0xdf0a453fde7d03d4de534426ddee4a8cddecfb32ddbcf4f4ddb835e9dd88b0f3dd573cd0dd2e1100dcfa0dd1dce4d3b5dcc9f9a2dc8c2deedc711ea0dbd5f4c0db8c67d2db15c103dafe01e9dae18d5dda5e0d86d9fc28ebd9bcaa44d99fdf10d99b76ead97c3d98d968f0c2d960ce75d951d175d90a4097d8f6c28dd8e8d10dd8d3399bd8af0c8ed884918bd833f3e3d8150faad801cf71d7ecf578d7d8b0b6d7badf23d7a547b1d7a24d7dd78b69dad7884408d7766248d775e161d775d268d75a51cbd72bda60d70c055fd6e942bbd6c76f17d6a5d842d694bbb3d6859cf8d64bba7dd6306b5ad62b9a69d5f2bbd5d5c70b38d5bfc745d5becfc7d5620d4d
  | 6, 24 => 0xe832a85be7eb92a8e7c47425e7934fefe78cb5d6e7787b0fe754bd06e74fbb2ce6fe4692e6c6a498e6bd83fde6a3e1f4e689cb6ce683354be6742d63e65a30e0e5e696c4e5d8ff68e5c296c6e5b45f07e598f35be546899ce52b3227e50916fee507d126e5004e88e4ddd9b8e4d2a496e4d0671ae4c5bc9de4bd2151e475dcafe4109370e3918820e3451700e33fb3c4e329ffcae3120e08e2fcf34ee2da49ffe24c6e7ce235a5a9e21c3aa4e1fe0030e1c8b963e1933521e16d968be16c138ce16a1d4de15530c6e14a12a0e11ef245e1091038e106812ce0d50d09e0c0f6e3e07e4a0ce0580566e047c9dbe03dd0ede0015e6edf6a42e2df662fe0df31e557
  | 6, 25 => 0xf1df9e71f1b57346f1b36e47f184b01af17c0da7f148371cf12f2f11f118a607f0d5486df0c12065f0c0b67ef0afaa15f08fac42f0132040f0026914eff505e1efeea7d8efcc3f19efbb2d48ef924ed6ef8d70e4eee8079beee49c29eec1b166ee70bfd5ee623ffdee37a30dee086729edd55083ed9ca36ded9a5f50ed8f42c9ecf0a546ece57c22ece3ed54ecc4a838ecb4ad0aec73f0c1ec31db96ec2b8227ebf5631aebe02e10ebc46f2ceb735b7feb6d7619eb4c49feead0603ceaaa95bcea94fe4aea7f032fea655323ea5e3483ea2489b5ea18acbfea04092de9ffccc4e9eff5dce9c195fce9bf6018e9231d0be908ee1ce8e2d05ee8b1101ce8ac5fd4
  | 6, 26 => 0xfc332792fc194883fbb00253fb7326b3fac1ce00fab0ea81faacfd65fa4e3850fa407ab6fa3df938fa3c6ce0fa2839c3fa268d32fa0a95c6f9ba6bfdf9b5a12af97d1e85f979ff51f95062c4f92c6c34f91f1a54f90f4729f8f40566f8e35ce1f8dc9939f8ce71c0f8ac9763f88ed988f86510bbf821d21ff7e8d76ff7759eb3f76f2179f76dd305f71b773df719df12f6d32e34f6be9ca7f6b8ca74f6846db8f6782336f6561caff63fdbb0f632af3ff5e7c7bcf57115daf55b3fc5f55a79e4f5516cfcf52c5680f519062ef503743ff50128d5f48d1ed8f486daccf3fdc3b5f3c398d9f38566fef3521ca4f2ef1263f2ecd598f2ce4799f2a2b254f219efbf
  | 6, 27 => 0xffef6679ffcd5bcdffbed04cfface7a9ffa9ec47ff982a3aff6cf4caff63f199ff62afe9ff628eccfee8feb7fed381e8febdea76fe9d1a96fe96b7e0fe842708fe29f2fdfe1b79eefe08e54afdc28486fda45d6bfd54fe89fd337163fd12f81efcf7cf8afcc0f1a0fc9f3aadfc7ca44efc606629
  | 7, 0 => 0x107e9cd91073d4a3106456270ff961120f1d4f220efed3900ee46b7e0ec4739d0eaedc2b0e6bec110e239eb20df434990d8bff020d5efca40cfc97570cee109c0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b3298160ab417a50aa790eb0a4423ee0a37662809f70c19092efea209252d2c090f95ba08b8aa74089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc883068b880005fd5b9805963a690580a2f705314f57050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d025ceb71024753ff0170127f0143c50101423917010f494e00fce9f100d2cec200c6acbb00bf5a2e00a9b6ee00276699
  | 7, 1 => 0x216351582151742e20c46e74209774912061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e3fc1051e268b4a1e19c6431dcb9ee81dc4750a1d96888e1cbeb3591ca63d3d1ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac2519ffae0b19421b8b18fbccf41872376217a1d4e0173d374317035d2d16f4bd9116beacff16be2ba416a993be1660a9ab157dfcbb14ba5037148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212c8614412718a3412518a1a11f189ee11cf33d111cf275211bc967a117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb
  | 7, 2 => 0x30ad98653058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2da2f9af2d9753702d2b4a3a2d15b2c82cec9af42c7a8afd2c08f66c2be3a8ff2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d02999973429504b02293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27ce15be27bd9fd72783a8672777f9d2271c0af926e9630d269d98d625f1c52f255d20cc253d100a2527789824fc49b024de89592458c7552452cdc424342e362427675d241d4e53241544ca240359d3237d110b236ae55923625cbf233e2fb2228477082264100421bd913e216e0155
  | 7, 3 => 0x423d6f4541d1bbf641b38e9741a8a422416bc30e40f7b01940cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43eba49d63e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d624ab33d4cb3413d31d5783c9f70d03c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b39e381c638ed93633882791f3800e7bd37f376e33747a33c3741a9933728610b3726a6e335ee7aef35a0434c359a0ff735847f2a3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d335c07e333476ffd32dbd398328c7aad3237c4543222731331fb38f831e189b731b123d5317830773155c7bc30f9371a30cbe07c
  | 7, 4 => 0x5208bc6f51f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe95004196a4fed32064f7b00dd4e7fb2404e160cb64e0334ef4e0075444dbd02604cf333df4ce293504c94ff0a4c7f67984c6f61cd4c2c42b44c06b8254a9d762e4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47f8152347ce360e47cd49bb47b89e9c4769b008475adbcb47262b3a46e268c946aad186468a39f0467a579345dd3277455ae2854554486c453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d442d74538425f623e
  | 7, 5 => 0x63e804d863cf922162ec02f962c48a1a62bc7e7262ab7910626c9aee6222d9da61f8bec461e3275261ae9954613ba461613b70c660f571d2608d6d446059882c6058469f6051c1e860507374603a407f6018af03600317915fa7d13f5ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485c9d32895c74a7ca5c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675bf09d825bb4500b5acdc93c5ac0007d5ab5643b5a9fccc95a2630c359faba28598f40cb58f343c758e8093e58c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755a748a75597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d
  | 7, 6 => 0x77161f99769f308075cfafc575a50a60758f9198753e177d74cbf73074bf20bf73c9d6b4738a315a7333f1ae72b5b26072b011097235adef7220167d720dae277202970771c040997189da48717442d67147ddb07094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6efad82d6e67fb316d9d83796d58b99b6d2c97716d15c5bb6cbc1b146c8f8fb06bdd55766bd916aa6b61244d6b528ff76b51130e6af728886ae617c06a7a24be6a3592ee6a154a566a108697698ccbd569312ed568d38480672bcafc6645b3a565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea651431fe64de2bae648dba396424cfef64039550
  | 7, 7 => 0x85a4aeb3856bdd2585678de28533794e851cbea0850f19b08505f60184b43a9184a986b684941f588402cd1183cd53da83b40fc98325922d831d3b7982c568298285997581e036f781c9af7b819149778115ff06804f83a1804e352d800c08e37f49f9f97ed86a567ec4ae837e584d187df19bd27d934e117d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c26f14c7c12c6ab7bee8a7e7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5793b9221793b0ec87925775678ed8fab78e5caf7783810287826769478247a4177c869c377bc7acf77a4d5ec7778a69a77334466
  | 7, 8 => 0x977fb57d9716e5d696d76d9f96a2744c960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df01928085039274261d9242e69f9239bfcd922d4f2d9224dfdb90ec1f3a904ea41b90127627900c538b8f8d1c798f4780bc8f2ae6e28ee8e5178eab8a668e2d73338de180848dc45a808dc125a48d69d10f8ca504ad8c2ce74c8c2983ba8c0f4c408bd40c478b5ee6068b5e8acf8af4ea418aba633689b7e9ab899b077d89917c1f898ed1d7896d46be893bd29b88a54dd5887b31b58865dea0884a1a7e879233e58783f3ff871e73af871cce6686dc1fab868fea9e8654e00086304c04
  | 7, 9 => 0xa7fcc245a7e72ad3a792c680a77d2f0ea732e9f7a6e9585ba66b02e7a60b22fda5e78c65a5bbe715a5499956a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0da3fd3a06b3019a05598a79fca64329fa82ea49f58456f9f47bbb29e7a808a9e70e56c9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d4c0f8b9ced5fe09cec116c9cd7c86e9cd679fa9cc9eb919cb62c479c172ec79afd85b69ab8b7ce9a8677eb99eeea2499e249eb99a208f7997ef51b9949cbf999330d2b98c0fff498995e8e98758bd3983672d69794ee85978f8c23
  | 7, 10 => 0xbc2f4f9abc2d8309bc1b571dbbe597f1bbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9f4cfacb9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7d43899b7760c77b7604e59b74b3e38b74203acb6c4d658b680262ab665dce9b5eea7e8b511a1d5b43a8cbdb4368c92b3f83c3eb38e569bb32ec8b4b193d19cb1928328b1679528b151fdb6b0d55eebb025cf52b01eb719b01037e0afa94676af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadbee75dad0ef62bacfc9db3acfa5fb3abd1ce00abadfb45aba085baab280454aaca9169aab824efaaa2ac27a98c50e3a9578f43a9399454a9219e7ba835d4b7
  | 7, 11 => 0xcadffcb6caae8294ca821623ca5cc39cca472c2aca3c7572c927175ac9202378c8fa9c71c86faa3fc85a12cdc8261d77c756012ec74e1866c74069bcc730abb0c71353fdc60e06e4c5dfd410c5d77093c5c1d921c5c14d79c5622e4dc54ce7a6c54bd80dc5475b0fc51cb283c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc2374599c216fef1c200fca8c18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc0579f48c003e921bfd79ce2bf8b44f0bf1e0518be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bca33401bc67b668bc4af4cebc434c84bc39383c
  | 7, 12 => 0xdbacb6aadbab524fdb399693db233980dafbf2fedab80af6daa1994bda86b7b4da7de24fda1fed82d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed878299ed78e28cad70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d3c8b82fd37a265ed36cc114d3460116d29d4c98d2869fc0d228d5a5d1fce127d1f178f1d14559c6d08c09adcffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccd974070ccae141fcc898f34cc576b08cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaeed997
  | 7, 13 => 0xecb4ad0aec8750edebfb57f7eae4bbcbeaddbe6fea351cafea18acbfe9e711a8e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e7c27ad4e7934fefe766eb92e6cbbc2ce6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3ce87efe3b8f07de36a6108e3451700e334c597e2da49ffe27d7739e26bf825e235a5a9e1933521e17d8ef4e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edf033558deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dd161bfbdcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbfc72ea
  | 7, 14 => 0xfd2be6b5fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa5861d4fa42ca62fa0a7bdbfa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8dd09adf8d00aecf874f9abf7d55f41f78bea83f76d0a1af6a2d07af6782336f672b767f62e76c6f566c459f54dc236f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f26366b0f226975ef2184e9af1ca359af1b57346f101ad9ef0e60ae7f0cdc61bf0c12065f08fac42f066946ef050fcfcf002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21
  | 7, 15 => 0xffd2a1d6ffbd0a64ff9b4bc7ff7b92f2ff63f199fd54fe89fd53b015
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333ffff000000003333333300000000333300000000000033003300000000000fff0fff000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cccc000000000000aaaaaaaa0000000055555555
  | 0, 2 => 0x33330000000000000fff00000fff00000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff
  | 0, 3 => 0xcccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000ffff000055550000555500003333333333330000333300003333
  | 0, 4 => 0xffff3333ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc
  | 0, 5 => 0x3300ff003300ff00330033333333330033003300330033000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 6 => 0xcc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa00550055555555550055005500ff00ff00550055005500550033333300333333
  | 0, 7 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f0
  | 0, 8 => 0x333033303330333030333330303333303030f0f03030f0f03030303333333330303030303030303030303030000000000ffffff00ffffff00ffff0000ffff00
  | 0, 9 => 0xa0a0a0a0a0a0a0a0555055505550555050555550505555505050f0f05050f0f0505050555555555050505050f0f0f0f0505050505050f0f0505050505050505
  | 0, 10 => 0xf000f00ff00ff000f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa
  | 0, 11 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0000ffff00000f0f00000f0f0000
  | 0, 12 => 0x111111113333333311111111111111110fff0fff0fff0fff0fff0fff000000000fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 13 => 0x2222aaaa2222aaaa2222222222222222151515151515151513131313131313131155115511551155113311331133113311115555111155551111333311113333
  | 0, 14 => 0x333322223333222233330000333300003300ff003300ff0033003300330033003030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa
  | 0, 15 => 0x33333333333333333333333333330000333333333300330033333333303030303333333322222222333333330000000033333300333333003333303033333030
  | 1, 0 => 0x33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f3333333333ff33ff333333333333ffff
  | 1, 1 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333ffff000000003333cccc3333cccc3333777733337777
  | 1, 2 => 0x55005500ff00ff0055005500550055005050f0f05050f0f050505050f0f0f0f0505050505050505044cc44cc44cc44cc44444444cccccccc4444444444444444
  | 1, 3 => 0x5555555555ff55ff555555555555ffff555555555555555555555555555500005555555555005500555555550000000055550000ffff00005555000055550000
  | 1, 4 => 0x575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa5555555577777777
  | 1, 5 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 6 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88888888cccccccc8888888888888888
  | 1, 7 => 0xaa55aa55aa55aa55aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5
  | 1, 8 => 0xaaaa8888aaaa8888aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 1, 9 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0
  | 1, 10 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa00aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0
  | 1, 11 => 0xaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 1, 12 => 0xaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaafaaafaaafaaafaaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaafafaaaaafafa
  | 1, 13 => 0xbbbbbbbb00000000bbbb3333bbbb3333bb33bb33bb33bb33babababababababab3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafaf0f0fafaf0f0f
  | 1, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbffffffffbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbb33333333
  | 1, 15 => 0xcc33cc33cc33cc33cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0cccccccc
  | 2, 0 => 0xcccc0c0ccccc0c0ccccc00cccccc00cccccc0000ffffffffcccc0000cccccccccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 1 => 0xccccc0c0cccc0000ccccc000ccccc000cccc8888cccc8888cccc8888cccc0000cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333
  | 2, 2 => 0xcccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000ccccc8c8ccccc8c8ccccc0c0ccccc0c0
  | 2, 3 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888
  | 2, 4 => 0xccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddcccccfcfcccccfcfccccccffccccccffccccccccffffffffccccccccccccffff
  | 2, 5 => 0xcfcfcfcfcccccccccfcf0f0fcfcf0f0fcfcf0000cfcf0000ccffccffccffccffccffccffccccccccccff00ffccff00ffccccffffccccffffccccffffcccccccc
  | 2, 6 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcf
  | 2, 7 => 0xeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaa
  | 2, 8 => 0xeeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceecccccceecccccceeccaa00eeccaa00eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaa
  | 2, 9 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeccaa00eeeeaaaacccc0000eeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000cccc0000
  | 2, 10 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeecceecceeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeaeaeeeeeaea
  | 2, 11 => 0xf0a0f0a0f0a0f0a0f050f050f050f050f00ff00ff00ff00ff000fffff000fffff000f0f0f000f0f0f000f000fffffffff000f000f000f000f000f00000000000
  | 2, 12 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 2, 13 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 14 => 0xf0faf0faf0faf0faf0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000
  | 2, 15 => 0xf3f3f3f3f0f0f0f0f3f3f3f333333333f3f3f3f300000000f3f33333f3f33333f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0
  | 3, 0 => 0xf8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3fffffffff3f3f3f3f3f3f3f3
  | 3, 1 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 3, 2 => 0xfafaf0fafafaf0fafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0
  | 3, 3 => 0xfafafafafa00fa00fafafafaf8f8f0f0fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaeaeaaaaafafafafaaaaaaaaafafafafa00000000fafafaaafafafaaa
  | 3, 4 => 0xfbfbfbfbfbfbfbfbfafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaf0f0f0fafafafafaaafaaa
  | 3, 5 => 0xfcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccf000fcccf000fcccccccfcccccccfccc0000fccc0000fc00fc00fc00fc00
  | 3, 6 => 0xfcfcf0f0fcccf000fcfcf0f0f0f0f0f0fcfcf0f0cccc0000fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000cccc0000fcf0fcf0fcf0fcf0
  | 3, 7 => 0xfeccfeccfeccfeccfeaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0
  | 3, 8 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefeccccccccfefefafafefefafafefef0f0fefef0f0fefeaaaafefeaaaafefafefafefafefa
  | 3, 9 => 0xff00ff00cc000000ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ff
  | 3, 10 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000ff00ff00cc00cc00
  | 3, 11 => 0xff33ff33ff33ff33ff33ff33ff00ff00ff33ff3333333333ff33ff3300000000ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffff
  | 3, 12 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff5555555555ff33ff33ffffffff
  | 3, 13 => 0xffaaffaaeeaaaaaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000
  | 3, 14 => 0xffc0ffc0ff00ff00ffc0ff00ffc0ff00ffbbffbbffbbffbbffaaffaaffaaffaaffaaffaaff88ff00ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaa
  | 3, 15 => 0xffccff00ffccff00ffccff00ff00ff00ffccff00cccc0000ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffcc0000cccc0000ffc0ffc0ffc0ffc0
  | 4, 0 => 0xffeeffeeffeeffeeffeeffeeccccccccffccffccffccffccffccffccff00ff00ffccffccfcccfcccffccffcceecceeccffccffccccccccccffccffcc00000000
  | 4, 1 => 0xfff0fff0f0f0f0f0fff0fff0f000f000fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000
  | 4, 2 => 0xfffafffaf0f0f0f0fffafffaaaaaaaaafffafffa00000000fff3fff3fff3fff3fff0fff0fff0fff0fff0fff0ffc0ff00fff0fff0ff00ff00fff0fff0fcf0f0f0
  | 4, 3 => 0xffff000033330000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafffaff00ff00fffafffafafafafa
  | 4, 4 => 0xffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000eeee0000ffff0000eecc0000ffff0000cccc0000ffff0000aaaa0000
  | 4, 5 => 0xffff333300000000ffff3030ffff3030ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff3333
  | 4, 6 => 0xffff8888ffff0000ffff5555ffff5555ffff555555555555ffff3333ffffffffffff3333ffff3333ffff3333ffff0000ffff3333cccc0000ffff333333333333
  | 4, 7 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888
  | 4, 8 => 0xffffc0c0ffff0000ffffc000ffffc000ffffbbbbffffbbbbffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaacccc8888
  | 4, 9 => 0xffffeeeeccccccccffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0
  | 4, 10 => 0xfffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 4, 11 => 0xfffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaafffff3f3fffff3f3fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fefef0f0
  | 4, 12 => 0xffffff00ffccff00ffffff00ff00ff00ffffff00cccccc00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffafaffff0000
  | 4, 13 => 0xffffffaaffff0000ffffffaaff00ff00ffffffaaaaaaaaaaffffffaa00000000ffffff33ffffff33ffffff00ffffff00ffffff00fffff000ffffff00ffff0000
  | 4, 14 => 0xfffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff0ccccccc0ffffffccffffffccffffffccccccccccffffffaaffffffaa
  | 4, 15 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffffafffffffafffffffaffff0000fffffffaf0f0f0f0fffffffa00000000
  | 5, 0 => 0xffffffffa000a000ffffffff88888888ffffffff88880000ffffffff55555555ffffffff3333ffffffffffff33333333ffffffff33330000ffffffff33003300
  | 5, 1 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0
  | 5, 2 => 0xffffffffccccccccffffffffcccccc00ffffffffccccc0c0ffffffffccccc000ffffffffcccc8888ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 5, 3 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeeeaaaaffffffffeecceeccffffffffeecc0000ffffffffccccffff
  | 5, 4 => 0xfffffffffcfcf0f0fffffffffcccfcccfffffffffcccf000fffffffffccc0000fffffffffafafafafffffffffafa0000fffffffffa00fa00fffffffff0f0f0f0
  | 5, 5 => 0xfffffffffff0fff0ffffffffffccffccffffffffffccff00ffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfc
  | 5, 6 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x292911d5659000a4a27755a540029296dff699000a5252755a640029296dd570d000a4a5b7544840025b755a601d2aaa5e27755a65002a596dd53690009f221755a54a4a5b755a61fd400a9e27848da40029296dd564d000ac221755a54002ad89e10369000a4a5b755a64
  | 4, 0, 1 => 0x2a496dd536927c9965b755a65aae979bd723696979e9d569972500292959d5369000a4a58754da4ac2ab99572369400ac267905724002a589e13369000ac26795cda40028b901d55c9000a4a5b6983d40029296dd5631000a49d569813400292949d5699000a6644755724
  | 4, 0, 2 => 0x9f27a6257247d400a4a3b755a64a5e7a7557236967889d895c91f50027c96dff70d000a9627755a64
  | 5, 0, 0 => 0x29e949d56991f59f227855895c91f60029289dd55c8da50027c89dd5675465a827c95227754da60029fa5e5b754da50027c96dff6990359f27a7557247cda600000a4a5b755a640027c89dd547cb85a4a7c89dd56e1a660027c89dd547ca850029ea5e2784cda5002277357247cda500292754da170585002925c8da0f4265
  | 5, 0, 1 => 0x28c89df26751f50029289dd56e0da50027c90dd56951f50027c7fdb83682650029e89e136991f5002b0885d55c8d650029296dd55c89d5002ab89e0f47c9d50027c949d5699035002a9a5e6a5c8da50027c911d5659035002929f25b755a650027c89dd56ada650027c89dd56950350027c89dff3684550029289dd5698b75
  | 5, 0, 2 => 0x29289dd55c86950029289dee7557250027c755a640c135ac27c995d55c8da6002ab89e0f47cd250029289dfe5c8da50029289e13564da50029289dd564d725002b0995d55c8da5a4a27755725347f60029289dd56985c5002a089e113687f5002b099a3f5c91f50029289dff5c89d5ac2aba5e6a5c8da60029289e125c8da5
  | 5, 0, 3 => 0x27c889d55c8da59f252755a647c7f60029e89e1347cda500292965d55c8da5a9e9289dd55c94d6002a0a5e27844da59f227755a547c7f60027c7557247cc6500292939d56e0da50029e89dd56987f50027c89dd55c8aa5a5e7c9aa5b755a660027c89d5d47cda50027c89dd55c8b350029289dd56d8da50029e969d547cda5
  | 5, 0, 4 => 0x2929a1d55c8da59f26596dd55c8da60029289e0f754da50029ea5e27755a65002a089e116991f500292755722742650029290dd55c8da500227755725340750027c96da640c3d5a4a27755a65c87f60029289d72368755a5e7c9bdd55c8da60027c89d723688c50029289dd53685c5002a789dd55a8da50027c96dd5631035
  | 5, 0, 5 => 0x227755a65c80750027c7557247ca350029296dd55c94d5002b0a5e57754da5a4a27755723687f69f2277b5895c91f60027c89df25c9465002a589dd55c8da59f25b8cdd56991f6002b0885723683d5002ab89e0f3687f500292921d55c8da59f26f755a65c91f60027c885d55c8d650029289dd55c84f50029289d722743d5
  | 5, 0, 6 => 0x2aba5e685c8da50029289dd55c8485002b095e21754da5002aba5e2783cda5002a089e1147cda5a4a27755b83687f60029289dd56995950027c89dff6e09d50029289dff5c94d50029289dd55b8da50027c96dff6f4da50027c89dd56951b50029e89e1340cda50027c949d547c485002ad89dcf5c8da5002928edd55c8da5
  | 5, 0, 7 => 0x27c75572368895a4a7c89dd570d7260029289dd570db850029289dd5678da5a4a27755723681860027c94a136b4da5002b0a5e665c8da59f25b89e1a6251f6002b0a5e5b755a650027c89d1f3686250029e89d1f3682a50029289dd56b8da5002a0965d56e8da5002b0a5e417557250029289dd570d7250027c949d56990e5
  | 5, 0, 8 => 0x29295627754da50029089dff5c8da5002a089e196991f5002ab89e1883d1f50029289dff699725a4a7c89dd570db86002b0901d55c8da500227755723680750027c7217247cda50029296dd5699725002ab89e0f6991f5a9e9289dd56e0da60029289dd51704f5002b0906217557250027c89dff5c95150029e89dd56991f5
  | 5, 0, 9 => 0x2a0a4a27755a65001d55c91f3682850029289dd55b0da50029275572534265a4a7c89dff6997260027c89dd565d1f5002a09661147cda50029289e115c8da5002a7a4a5b754da5002277fd725340f5002ab89dfd5c8da50027c969d56f0da500227755b8368075002b0a5e3f7557250027c5c91f368405002a089d1f3682b5
  | 5, 0, 10 => 0x29289dff5c8da59f227755723688460029296dd56991f5a867c89e1a5c91f60028c89dd55c94b50027c89dff5c94150029296dd55c8da5002ab89e0f47cda5002b0885d55c89d5002b0a5e675c8da50027c7556347cda50029289dd55c8d650029289d725343d500227755723688450027c9a9cb6991f5002a089e1140cda5
  | 5, 0, 11 => 0x27c89dff6e14d500292895d55c8da50027c949a647c3d50029289dff6e0da500227754da17007500292929d55c8da50027c89da547c3d50027c959d540cda50029296dd5588da50029e89dd56990350029296dd56e0da5002b099e215c8da50027c96dd56988b50027c755a547c2650027c89dff5c94d5002a089e1947cda5
  | 5, 0, 12 => 0x27c949d56b5a650027c96e21755a6500292939ff5c8da5002ab9a1ee5c91f50029289d724a8da5002ab89e0f7b91f50029289dd5368735002277557247ca150029289da65c83d5aaa7c89dd56991f60029289df35c8da50027c99e5789cda50029289dd563172500292755a65c8265002b09564c754da5a5e8089dd55c8da6
  | 5, 0, 13 => 0x27c89dff6e1a650029296dd5699035002ab9d22747cda50029289dd5618da5002ab89e0f40cda50029296dd53685c5a7a27755a647c7f60027c8e5d56991f50028a90dd55c91f50027c89dff5c93f5002a089e116e8da5a5e7c89e1a625726002a09d62747cda50027c99e4189d7250027c96dd56acda50029e965d547cda5
  | 5, 0, 14 => 0x292755b836826500221755723680050028c90dd55c95450029e89e136311f5aae7c996275c8da60029289dd55c93850029289d723683d5002277fdb83680f50027c8edd56990350029289dd53684550027c89dd55c94c50027c89dff5345c59f22775572420da60029289dff3685c50029289dd55c94a50029275572368265
  | 5, 0, 15 => 0x29295e27754da50027c89de35c94d50028b89df25c91f5a4a5b755723687f6002ab89e0e47cda50029289de35c8da50027c911d55c9425a829289dd55c94d60029289dd55c8d350028c90df25c91f50027c89dd56dcda50027c89df26591f50027c88dd55c8cf50029289db83683d50027c90dd55c9465002ab9a20f47cda5
  | 5, 1, 0 => 0x29289df65c8da5a4a27755805c8da600292906277557250027c969d56811f500292754da170265002a089dd56d4da50029289dd56697250029e89dd547c4850025b755a640c0f50029e84d1f3682659f27989dd547cda60027c89df25c95559f2277fd725347f6a4a277fd723687f60029289df45c8bc50027c89dff6e0da5
  | 5, 1, 1 => 0x29289dd5674da50027c89dd53e4da50022784d1f36803500292911d55c8c35a9e9289dff5c8da60027c939ff6e0da5a827c89dd56d4da6002b0885d56997250029299a275c8da50029296e27755a650029289cda1703d5002ab89e1747cda500297a32437557250027c89dd547c495002ab89d1f3682c50027c89dff5c8695
  | 5, 1, 2 => 0x2928fe277557250029296dd5698da50029289dd55c86f50029e89e1147cda5002275c91f3683e5002277557245cda50029296dd5564da5002277fd723680750027c96dd56990350021e7557247cda50025b75572368075002b0a5e27755a55aae7c89e1747cda6aaa9789dd55c8da60029e89e136b4da50027c89d723fcda5
  | 5, 1, 3 => 0x29299e275c8da50028b885d55c8da50027c89dd56851f50029289dd56e09d5002a08451f3682650029296dd56f4da5002278451f36802500294949d55c8da5002b0885d55c8da5002b099a5547cda5a5e7c89dd568d7260027c885d5658da50029289dd55c89d50027c89d725342f50029289d723682f5a4a3389dd55c8da6
  | 5, 1, 4 => 0x9f23189dd55c8da60027c89dd53688e50029289dd54b8da59f26589dd5699726002277557247ccd5002a6a7a2784cda5a829289dd56e0da60027c949d56987f50027c96dff5c94d50027c89dd46991f5002ab9a2015c8da50029296dff5c8da50027c89dd56947f5002ab89e0f804da50029289dd55c8d25002b099a4c5c8da5
  | 5, 1, 5 => 0x27c89dff70d7250029e89da647c3d5002a0a4a5b754da50029288dd55c8da5002a489dd55c8da5002b09323f755725002b0875d56951f5001d55c8da09807500292755765c8da50027c96dd564d0350027c89df45c94350029e755a647c26500292899d55c8da59f2277fdb83687f600292949d55c8da5a5e7c89dd572da66
  | 5, 1, 6 => 0x29e89dd56b5a65002b0885d53685c5002927557236813500227755a647c0350028e89dd56e0da5aae9789ded5c8da60027c89dff70db850027c89df66e0da50029289dd52745c5002979f252755a65002979f227755a55a9e7c89dff5c8da689dd55c91b3687a6002275c8da0f40750027c89dff6b8da50029e89e1347c9d5
  | 5, 1, 7 => 0xa5e27855d5699726002ab83d1f3682659f25b755a640c7f60029289dd55c93350029289df25c8da5a5e7c89e17754da60029e96dd540cda50027c89d9747c3d5002a089dd567d1f59e227755a65c91f60029289e10754da50027c7551f3686050022783d1f36801500297a2e44755725a9e7c89dff6e0da6002a089e116691f5
  | 5, 1, 8 => 0x27c89db83682f50029289dd566d7250027c7fd7253426500252755a647c0f50027c90dd56591f50029296d723683d50027c9a5d56991f50027c89e136acda50027c89d7247cbf5002927fd7236826500227755a547c0f50029289dd55c94150027c96dd56991b5002b0951d55c8da50029e94a1347cda50027c96dd56a4da5
  | 5, 1, 9 => 0x29289dd56157250029289dd56e14d50028789dd56991f50029b89dd55c8ce5002ab89dd16991f50027c75572420da50029289dd55c93a50027c885d55c8d750027c96dd568d1f59f227755a65fd1f60029289def7557250027c901d55c8c3500292755723685850029989dd55c8da50029289dd5658da50029289dd55c94d5
  | 5, 1, 10 => 0x27c969d56991f50027c96dff6e0da50027c89dd56951f50027c755a647c165002a6a7a27755a650028589dd55c94d500292881d55c8da5002a089e1147c9d50027c96dff6991f59f27b89d895c91f6002a7a4a27755a65002a0a5e59754da59e2277557247cda69f27389dd55c8da6a867c89df45c91f6002928e1d55c8da5
  | 5, 1, 11 => 0x2b0755723682750029289dd55c93f5002929a9c75c8da50029289dd5699725a9e9296e27754da60029e89dd56691f59f27a755a65c91f60029e89e133687f5002277551f3685e50027c89d7247ca55aae6c89d7247cda600292939d55c94d50027c96dd5699135a4a27755723688560027c949d56991f5a5e27855d55c8da6
  | 5, 1, 12 => 0x29289dd55345c50029e89dd56811f5002a9885d55c8da50029489dd55c8da50028a89dd56751f50029289dd56e1a65a4a27755723687a6002b0a5e55754da5002277556847cda500227755722740750027c96dd570d035a9a9e96e27754da60027c96dd540c485aae7c9bd7247cda6
  | 6, 0, 0 => 0x27c815723f4da0998009f2767557247cda60027c75572535030998009f227755073685c60027c89dff755725358009f227755723680b60027c911d55c8c31fda7c89dd55c91f3686870027c89df26751f36980089d7247cda0f40f6002927557240cda099800a4a277fdd55c8da69f227755ba5c8da1fdc009f2275c92a47cda60029e89dd55b11f369800a5e7c89df45c8bc6
  | 6, 0, 1 => 0xa827c986277551f369c009f2277557247cec60027c98dd55c9033698009f227755a65c94660027c89dd547ce93698009f2277556c40cda6a2a7c89df47557247dc009f24c89dd53685c60027c89dd55c9504418009f2277559d3687f60027f9f227755a647d800a4a5b89dd55c8da60027c89e017b9d55c9800a825389dd547cda60029289dd55c8da03d800a3227755723287f6
  | 6, 0, 2 => 0x27c89dd56b5a65c98009f2277557240cd660028c89dd56657247d8009f227755723685460027c89dd547cd61718009f1d55c9292742660027c89dd55c90b3698009f227755a65811f60027c89d72535030f5a7c89e15755a65c91f79f2277557247cf1369e7c89dd55c90d3687f70027c89e136315947d800a4a275c9033683d6002a09f227755a640d8009f227755725509d6
  | 6, 0, 3 => 0x27c89dd55c91f3958009f227755ac5c8da60027c89df4755725198009f23b89dd56991f60027c75572440da0998009f2278657247cda60027c9c627755723698009f227755724a0da60027c89dd55c8f03698009f25789e21754da6a4a7c89dff75572369e979f27789dd55c8da70027c89dd55c95047d80089dd55c9463680f6002979f2277559a5c9800aae277317247cda6
  | 6, 0, 4 => 0x27c75572368760998009f22775572428da60027c89dd56191f369a979f22777dd55c8da700000a4a27755723696979f227755805c8da7002979f24189dd55c980089dd56b5723680f60027c90dd55c91f3598009f25b7557240cda6a4a7c96e2775572369c009f2447559647cc360027c89dd56991f13d800ac2668757247cda6002979f1d53685c099a7c89ddc7557247cda7
  | 6, 0, 5 => 0x2979f25b89dd56998009f2277558547c4860027c89da65e91f0f58009f1d56991f2dc2660027c89dff5c9033698009f2277fd1f3685c60027c89df25c91f275800a5e7c89cda1703d6002829f227755723698009f227755725291f60027c7557247cda0998009f227805d53685c60027c96dd56991f40d8009f2275c9103683d60027c8fe27755721fd800a4a27755723f4da6
  | 6, 0, 6 => 0xa5e7c9aa27755a65c9c00a4a27755725a8da60027c89d72368760f58009f2277551f368456a827c96e2775503369c009f26a8957247cda60027c89dd55c89d1fd800a5e7c99a275c8da60027c89e097551f369800a5e27755722740f600227754da1700f02d8009f26a5c91f3684160029289dd573d723698009f2277557247c6d60022775572410da03d8009f2275c91f39c346
  | 6, 0, 7 => 0x2929f227755723698009f25b7556240cda60027c89da647cb70f5a7c956277551f3687f7a827c89dd56991f009c000029289dd56e0da50029789e0075572369800a5e8c89dd55c8ca60027c89dd55c93847d8009f22775572508da60027c89d7247cda0f58009f22784dd147cda6002829f22775572331800a5e7c911d55c8c36002277d17247cbc03d8009f25b755b840cda6
  | 6, 0, 8 => 0x27c89dd55c88b1bd800a5dd55c8da0982560027c89dff6e1033698009f2277fd72534da60027c929d55c903369a7c89e115c91f3687f70029e89dd56317247d8009f1d56e11f3682660027c89dd544cda171800a827c965d547cda60027c89dd56fd723698009f24189e217557260027c981d56997247d8009f2367557247c986002979f2277559d3698009f2277557247ce16
  | 6, 0, 9 => 0x9f2277557247cda29dc00a4a277557259cda60027c89dd56317240d8009f2277558c47c5c60027c755a65c9030998009f1d56991f1702660027c9022775572369800ac23f875d55c91f60029289dd55c91f2758009f227775d55c8da60027c89dd56357247d8009f22d7551f3685860027c895d55c903369a7c89dd55c91b3687f70027c89dd55c91f145a7c89dd55c9293687f7
  | 6, 0, 10 => 0x9f2277556c47cda1fdc009f227755722748b69f24c89dd55c8da1fdc009f2135651f368266002a0965d559d1f369a7c89ddf755a65c91f70027c9a2017557236980089dd56697247c0f60027c89dd56591f275a7c89dd5699805c91f70027c89dd55c9463698009f2276e11f3683d6aae7c9c2275c91f369c009f23c7557247cda60027c755935c91f0998009f22783e01754da6
  | 6, 0, 11 => 0x27c89da65c9030f58009f2276991f1703d6001d55c9033682603d8009f2447557247cd66001d547cda1702603d800aae277b9cc5c91f6002b0885d55c91f3698009f22775572448da6002b0875d55c91f275aa09f227755a647c7f70027c89df25c91f3498009f2277555947c4860028489dd55c91f269a7c89e157557247cda70027c89dd55c8da015800a4a7c89dd56e0da6
  | 6, 0, 12 => 0x22747cda1703d03d8009f24e7fd7240cda60027c89d724a903369800a5e277557246cda60027c9d6275c91f3698009f22775503368736002a089dd559d033698009f26a7e97247cda69f2277557247cd61fde979f23389dd55c8da70027c99a276997247d8009f22787dd55c8da6002979f23f89dd55c98009f227755723487f60027c89d935c91f0f58009f227755ad5c8da6
  | 6, 0, 13 => 0x27c8e9d55c91f3698009f2277517247cda60027c95e277551f369800a5e27755723680060027c75dd55c91f3698009f1ee7557247c2660027c91dd55c91f36980099a275c91f3680f60027c89dd56999d47d8009f22778d7247cda6002979f227755722758009f227754da1700b60027c89e116e97236980096e27755a647c0f60027c89dd55c90436980089d7240cda0f40f6
  | 6, 0, 14 => 0x27c89dd547cda0e580089dd56751f3680f60027c89df46257247da7c89dff5c91f3687f70027c89df47397247d800a4a27755723682660027c985d56457247da7c89e01755723687f70027c90dd55c91f30d8009f22775572510da6a127c89dd55c903369c00911d55c91f30c0f60027c89d7247cda15d8009f252755723687f60029289dd55c8da0f58009f2277d17247cbc6
  | 6, 0, 15 => 0x27c89e136b559369800a4a2775572368b069f227755724a4da061c00a4a2775572368ce6a5e7c89dd572d72369c00ac27c955d547cda60027c89dd55c8da0b98009f227755724249d6002ab89dcc5c903369800aae277311f3685c6a827c89dd559d03369c00a4a2775572368c360027c89dee5c91f0f58000029e89e1347cda50027c89dd55791f3698009f2277558f47cda6
  | 6, 1, 0 => 0x9f26189dd56257247dc000029289dd53685c50027c89dd56697247d8009f22d89dd56991f60027c89dd55c89d0198009f25b755033685c60027c89e21755722758009f227815d56e0da6002277557247cdf025800a79d55c91f3682660027c89dd55c91f35580089dd55c8dd03c0b60027c89dd55c94d2c18009f2607557247cda6002979f26789d72369800a5e27755a65c9166
  | 6, 1, 1 => 0x9f2277557d5c91f369c00a5e7c89dd55c8d260027c89dd55c94a40d800a0a7c89dd53685c60027c96e27755a64418009f1d55c9033682660027c7551f3685c099a979f2277b5d55c8da70027c89e055c93e3698009f2277c972550da60027c9657247cda0f58009f2277551f3689560027c89dd55c8f21b9a7c8ce27755a65c91f70027c89dd561903369a7c89dd55c9133687f7
  | 6, 1, 2 => 0x27c89dd55b51f3698009f2277d97247cda60027c89dd52747f1718008fe277557247c0f60027c89dd57057247da7c89dd56317247c7f79f22777dd55c91f369c00aaea089dd56991f69f227755805c91f369c009f24189dd55c91f60027c89dd55c8da11180089dd55c8da22c8a60029e89d7247cda0f5800a7a7c89e1347cda6002277557447cda0318009f2277fd033685c6
  | 6, 1, 3 => 0x2ab9a1cc5c91f36980089dd55c91f2740f6002929f227754da171800a3a277557247cda60027c99e2788572369aa09f227885d55c8da70027c96e27755a647d800aae2783dcc47cda60027c89dd55c93840d8009f2275c9033683d60027c89d1f3685c0f58009f2278455947cda6002989f227755723698009f26a71d7247c9d60027c89dd55c9553498009f22775503368456
  | 6, 1, 4 => 0x27c89dff6f572369800a7e7c96dd547cda60027c89dd55c91f3118009f2435c91f3683d60027c89dd56817247d8009f2447557247cc360029289dd55c8da01d800a067c89dd55c8da60027c755b840cda0998009f2277fdd56e0da6002979f25275572369800a5e7c89dd55c8d46002ab89e0d5c91f3698009f1d55c8da22c7660027c89dd55c8da1e18009f26689d7247cda6
  | 6, 1, 5 => 0x27c89db840cda0f58009f227755463685c60027c89e055c8fd2758009f20f7551f3682660027c89dd55c8da2018009f2277997247cda60027c9564c89dd5369a7c89dd55c8da1fc0b7002277557247cda00d800a4a277557240c9d60027c89ddf5c8da1d18009f2277559d47cda60027c89dd55c956301800a5e7c899d55c8da60027c89dd56391f369800a32277557247cca6
  | 6, 1, 6 => 0x27c89dd55c8dd02d800aae275c91f3683f60027c7557247c4f0998009f2278456c47cda6002a99f26a5c91f369800a827c89dd547c4860027c8b2277551f369a7c89dd55c91f3b07f7002979f223755723698009f2277557251d1f60027c5c91f2743d0998009f227859d55c91f60027c89df25c8da1fd800a9a7c89dd55c8da60027c96dd55c11f369800a7a27755ad5c8da6
  | 6, 1, 7 => 0x27c9122775572519aa0a4a277557240cda70027c89d7247c4f0f5ab0aae7c9a97247cda7a5e7c9a22775572369c00a5e2775572458da60027c96dd56c91f3698009f2275e91f3683860027c9a17247cda0f58009f25b891d547cda6002297557247cda0398009f22783d1f3683d6ac2a09f25b7551f369c009f22775572538da60027c89dd56b4da171a7c89ded755a65c91f7
  | 6, 1, 8 => 0x9f25b7557240cda1fdc00a8227755ba59cda60027c89de35c9033698009f2277a5d55c91f60027c8fe277557247d8009f227755a55c91f6002979f2277549d1718009f227755bc5b0da60029789dd55c8da02daa09f227755725350370027c89dd55c91f1bd8009f227755be5c91f6002277557247cd203d8009f227755725047f60027c89dd55c9102758009f2277557246cd66
  | 6, 1, 9 => 0xa5e7c8a22775572369c009f25b7557246cda60027c89dd55c89d1d98009f24e5c9033683d60027c89dd5745a647d8009f227755725347f60027c89df45c9032f18009f2277d11f2f05c60027c89dd55c9562ad8009f2437557247cbc60027c949d56997247d8009f2275c91f3682f60027c89dd55c925369800a4a27755723687f69f23389dd55c91f369c00ac29789dd5699726
  | 6, 1, 10 => 0x2527557247cda03d8009f227755845c91f60027c9aa5b755a647d8009f227755b55c8da6002b0875d55c8da1fd800875d55c91f3680069f2277558047cda1c9c009f2697557247cda60027c965d56697247da7c89dff5c9033687f70029289dd55c8da2f18009f227755723681960027c89dd55c91f2758009f2277557249cda60027c89dd5658da1fd80089dd55c91f414da6
  | 6, 1, 11 => 0xa4a7c89dd55c8da1fdc00a5e7c89df25c8da6ac2979f227755a65c9c00002a089e1147cda50027c7557247cda045800aca7c885d55c8da600227755a65c87f03da7c89dd55c91f3684770027c7557247cda1658009f2277917247cda60022775572458da0198009f227755724e87f69f2277557247cda1f9c009f24d7557240cda60027c9a1d55c912369a7c9ae277557247cda7
  | 6, 1, 12 => 0x27c89dd55c94d22d8009f227755723689260027c99e275c91f3698009f22775572490da60027c89dd55c945369800a1e277557247cda6002ab89dd15c91f369800a4a27755723688b60027c89dd56e11f2758009f1d56995947c2669f2277557f5c91f369c009f227755855c87f60027c89dd56697240d8009f2277559a47c5c6002a089dd56999947d800a4a27755725351f6
  | 6, 1, 13 => 0x9f26c89dd55c91f369c009f1d56e9723682660027c89dd56755647d8009f2277d97240cda69f22775572518da1fdc009f2276995947c3d60027c9bdd55c91f369a7c89ddf7557240cda70027c7557247c48099a7c89dd56017240cda70027c89dd55c90f369a7c89dd55c91f3b8da70027c89dd569972551800a5e8289dd55c8da60027c755033685c099a7c96e27869d56991f7
  | 6, 1, 14 => 0x28e89dd55c9033698009f25b7fd7247cda60027c89e055c913369800a5e7c89dd55bcda60027c89dd547cda1298009f25b89dd5699036002a7a4a277557236980089dd55c9543680f60027c89d033685c0f58009f2277557247cd26002a09f2278451f369800a327c89dd56751f60027c89e135651f2758009f1d55c9293681f6002979f227755725058009f1d5699724a4266
  | 6, 1, 15 => 0x2979f227755963698009f1d55c90d3682660027c89dd55c920369800755724a4da0980f60027c89dba5c8da0f5800a5e7c89dd55c94d689dd55c91f458da1e9e7c89dd56b5723687f79f24e8cdd55c91f369c009f2275c91f1203d60027c99a275c90336980089dd55c9032740f60027c99a2747cda171800a5e9289dd55c8da6002277551f2745c03d8009f25b89dd564d1f6
  | 6, 2, 0 => 0x2b0a5e27755723698009f2277559d40cda6002b0a5e1d75572369800a82278456747cda60027c89dd54b91f3698009f1d55c91f3681660027c89dd55c91f1498009f2277d17247cd260028c89dd55c903329800a32277551f3285c60027c89dd55c8b0199800a9a9e89dd55c8da6a5e829f22775572369c009f2277557347cda60027c911d55c90330d8009f2447551f30c5c6
  | 6, 2, 1 => 0x29789dd56997203d80089dd55c91f3688a60027c89d72434da0f58009f25b7557244cda69f2277557247cda205c00a5e7c89dd55c93a60027c89dd55c8da21d8009f2527557247cda60027c89df26997247d8009f2277557247cd4600000a7a27755a647d4009f2277559647cca69f2277557e5c91f369c009f25a7557247cda6a827c89dd56997240dc00a0a2775572368066
  | 6, 2, 2 => 0x27c89dd55c95147d8009f227755724ecda600297a2e2775572369a7c9c227755a65c91f70027c7551f1704f0998009f2437559d47cda60027c89dff5c9563698009f1d56f4f73682660027c7557247cda18d80000227755723680750027c89dd55c91f1c58009f227755ad6995960027c89dd5699721fd8009f2267557247cda60028c90dd55c91f3298009f227755825c91f6
  | 6, 2, 3 => 0x9f22775572518da1a9c00aae9289dd55c8da600227755723687f03d8009f25b7555940cda60027c88dd55c91f369800a2e277557247cca60022775572558b003d800a5e27755723688560027c7557240cda0618009f2277fd7244cda60029289e21755723698009f221755c75c8da6002277c97247cda03d8009f26a71d723687f60029d89dd55c91f369800a5e7c89dd5615726
  | 6, 2, 4 => 0x9f23089dd55c91f369c00ac227755723680660027c96dd569903369800a6e9289dd55c8da6002b089e21755723698009f2277557240c6f6002a089dd56651f3698009f26a74d7247cda60027c89dd55c94b369800a7a7c89dd56991f60027c965d55c91f2758009f22747c5c13c3d60027c8b9d55c8da1fd8009f2276f4f73683d60027c89dd56517247d800a5e27755163685c6
  | 6, 2, 5 => 0x27c955d547cda0998009f22775572418da600227755725051f03d800a42277557247cda6a0a277557247cda1e9e7c89e147557247cda70027c89d7240cda0bd8009f227755723680769f2277559a5c91f1fde959f25b89dd55c8da79f23389dd55c903369c00a4a27755a65c91f60029e89dd55c91f2758009f23f89dd55c90360027c8fe277551f171800aae7c89dee5c91f6
  | 6, 2, 6 => 0x27c89dd55c9032758009f2277551f2745c60027c89dd55c91f3918009f25284d5947cda60029e96e277551f369800a4a27755723dcda60027c89dd55c914369800aae277316c47cda60022775572415033698009f227755a65c88b60027c89dd56f5603698009f22775572550da60027c89dd56999647d8009f227755723688860028989dd55c91f369800a32277b5d55c91f6
  | 6, 2, 7 => 0x27c90dd55c91f2758009f22781572504fd60027c89dd56297247d80089dd55c8da22c0f60027c96dd56999147d8009f25589d1f3683d6002277559647cda03d800a4a2775572588da60027c7557246cda09980089dd55c94d47c0f60027c755724a4da099800a4a27755b85c8da60027c8457247cda099a979f22775572368857002b0875d56997247d8009f1723687f0f4266
  | 6, 2, 8 => 0x29289dd55c8da2758009f227755bd3688f60027c7556c47cda0998009f2275c9293683d60029289dd55c94d40d8009f24c755723682660027c89dd55c91f1358009f227815723688d60029289dd55c8f53698009f25b755bd40cda69f26689d7247cda1fdc009f227755a647c0260027c965d55c90f3698009f227755724d09d69f25b89dd56991f1fdc009f2277d1d56591f6
  | 6, 2, 9 => 0xa827c89dd55c903369c00a5e7c9a9c75c8da6ac2277557247cda1e9e9e9f25b89dd547cda7002a089dd547cda17d800a0e7c89dd55c8da60027c911d55c91f2918009f227755b840c9d6002a09f1d56991f0998009f2275dd1f3683d6002b0a5e6a75572369a8c9f2277b5d55c91f7002979f227755a65c98009f2275c91b3683d6002959f2277557236980089dd55c93a47c0f6
  | 6, 2, 10 => 0x29289e1375572369800aae27805cc5c8da60027c9b6277557247d8009f227755724cd1f60027c7557247cd6099a7c96e27755a66251f79f2277559d47cda1fdc0089dd56157247c0f60027c89dd54c0da14d8009f227755ba669726a4a7c89dd56e172369c009f2277c97247cda69f227779d55c91f369c00a4e7c89dd55c8da60027c911d55c94947d8009f24f89dd55c8da6
  | 6, 2, 11 => 0x28d89dd55c91f3698009f1d55891f3681360027c9a1d55c91f2758009f227755a62dc7f60027c89d7847cda0f5800ac2647557247cda6002277557247cca021800a827c89da647c3d60027c89e0f7551f2758009f227755723687f600000a4a5b75572369400002ab89e0f47cda50027c89dd55c9562c1800a5e27755723680f60027c89d6c47cda0f58009f24c89d723683d6
  | 6, 2, 12 => 0x9f2277557247cda1edc009f227755723307f60027c89dd56617247da7c89dd56997247c85700000a4a277fd723694009f22775572474da6ac2979f26a75572369e7c89dd55c91f3681770027c96dff5c9033698009f2275c91f3583d6a5e7c89dd55c8da1e9e979f22775572368ab70027c89dd55c9033498009f2277551f3485c6a2e7c89dd56997247de7c89de07557247cda7
  | 6, 2, 13 => 0x27c89dd55bd1f3698009f1ff5c91f368266a5e2775572458da1fdc00a5e7c5c8da0f4266a5e7c89dd55c8da021c009f2277557247c9c60029289dd55c8da2dd8009f201755723682660029e949d55c91f3698009f227755a65c8066000009f2277fd725354009f2277ad7247cda60027c89dd55c94147d8009f227885d56997269f2277557247cf0369ea09f227755b840cda7
  | 6, 2, 14 => 0x27c949d55c9033698009f2527551f3685c60027c89dd55c94d47d800a4a7c96dd55c8da60027c89dd56ad72369800aae7c89e0f47cda60027c89dd55c91f12d800ac29789dd53685c60027c89dd56e0da1fd800a4a277557247cda6001d55c8da0980f02da8b9f2277d1d55c91f70028a9f2277d17247d8009f24e7557240c9d60027c89dd54b90336980089dd55c91f3780f6
  | 6, 2, 15 => 0x2b0875d55c91f369800a7a277556747cda6002978a627755723698009f227755a61fc5c60027c7557247ce0099800a7a2784d7247cda60027c89dd55c8da22d80089dd55c9033688a60027c89e015c8da0f58009f2277559647cda6002ab9f2685c91f36980089dd55c8da03c0669f22775572518da275c009f23589dd55c91f600227885d55c8da03da7c8fe277557247c7f7
  | 6, 3, 0 => 0x227755a65c91f03d800a323e89dd55c91f60027c96dd56451f3698009f22780dd55c8da6a827c89e1375503369c009f24475572434c360027c89dd55c9433698009f227755724e91f60027c7557244cda0998009f22784d593687f60027c755765c903369800a4a7c89dff5c8da60027c89dd55c8ed36980089d723683d03c0b60027c9a9c76997247d8009f227755935c87f6
  | 6, 3, 1 => 0x9f227755a65c91f1e9c009f1d56317247c2660027c89dd56157247d800ac27c9997247cda60027c89dd56e14d47d8009a9c75c91f3680f60027c755a647c260858009f25b5891f3683d60029289dd55c8da1718009f2277559a5651f6002b09f25b755a647d80089dd53687f1700f60027c7557240cda1d9800a4a27755b847cda60027c89dd55c8da1a9800a827c96dd540cda6
  | 6, 3, 2 => 0x27c89e05699723f58009f2277555b47cda69f227775d55c91f369c009f26289dd55c8da60027c8ddd55c91f369a979f227755723680470027c89dff5c8fb369a7c972277557247cda70027c7557247cbd099800a5e7c89dd5698b760029289dd56997240da979f227755723687470027c89dd56e0da22d8009f227755724acda6002979f227755723698009f2275c9133683d6
  | 6, 3, 3 => 0x27c89dd55c91f345800a5e7c89df0755726a5e8289dd55c8da1fdc009f227755032745c6002277556747cda0098009f2277557247cc560027c89dee755721fd8009f2276317247c3d6a5a7c9aa2775572369c009f1a65c91f0f42660028589dd55c91f3698009f22775572554da60027c89dd5550da1718009f2278459a5c91f60029089dd55c903369a7c89df45c91f2f09d7
  | 6, 3, 4 => 0x2979f227755b8369800a327c89df25c91f60027c89dd56e97227580089dcc5c91f3680160027c90dd55c9543698009f2277c9725591f60027c89dd55c9093698009f2277557b5c8da60027c89dd55c92636980089e055c8fd3680f600227755725350303d800a81d559d1f3682660027c755293685c099a979f227869d56997270027c89dd56991f1598009f2277559f5c91f6
  | 6, 3, 5 => 0x2a089d6747cda0f5800a5e7c89dd55c8d760027c89dd55c8da0198009f227755a65c91060027c89e2175572369a929f227755a65c90370027c96e277551f121a7c89dd55c91f3688579f2277557247cd21fdc009f2669562747cda60027c755723682602d8009f1d55c9033681360027c89dd55c91f3798009f1d55c91f30c1a60027c7557247cda06d8005c91f3683d0980f6
  | 6, 3, 6 => 0x27c89df247cda171aa19f227755a65c91f7002b09f23f7557247da7c89e0577d7247cda7002979f22784d593698009f2275c8da0f40b60029e89dd55c8da1fd8009f227755724349d6002b0a5e4475572369a7c89dd55c91f3688370027c89dd55c923369800a5e7c89dd564d726a5e7c9aa5b75572369c009f24e755723688b6002979f227755a61718009f259755723687f6
  | 6, 3, 7 => 0x27c755724a0da0998009f227754da1fc5c60027c7557247ce3075a7c949d55c91f3687f70027c89dd5558b0171800a5e27754da1700f60027c89dd56997247d8009f227755ad6317269f227755bd6011f369c00aadcc5c91f3682660027c89dd55c93340dab0a5e27755723687f70029289dd571d7236980089dd55c9103680f60027c89df25c9033698009f227755a65c8766
  | 6, 3, 8 => 0x2b07557247cda0a580089dd56991f2dc0f60027c90dd55c8da1fd8009f227861d55c91f600000a49d55c8da09940089dd55c91f3680f60027c89dd56816c47d8009f227755bd3dc9d60027c89dd57017247d8009fe277551f3685a600227755723687603d8009f2437c97247cda69f227755815c91f369c009f227755724fd1f60027c9a9c75c91f3698009f266932275c8da6
  | 6, 3, 9 => 0x2979f2277559c5c98009f1ff5c9033682669f23289dd55c91f369c00a0a7c75572368266002979f2277b9d55c98009f2275c91f3943d60029a9f22775572369a7c911d55c91f30c9d7002a389dd56657247d8009f227755925c91f60027c89dd55c94047d8009f227755b35c8da60027c89dd55c94140d8009f2277554147c5c60027c89dd55c8da1e58009f22e7557247cda6
  | 6, 3, 10 => 0x227755725691f3698009f2277557247c7060027c89d795c91f3698000029289d723683d50029289dd55c9033698009f2277557247c9b60029289dd547cda1718009f2558fe277551f60027c89dd53dcda10d8009f1d55c95c47cda60027c96d7240cda0f58009f227755a65991f60027e89d7247cda0f18009f252755a65651f60027c89dd56e1a647da7c89dd55c91f3687a7
  | 6, 3, 11 => 0x27c7557240cda1618009f25589dd547c9d600227755b847cda03d800a0a7c89d723683d60027c89df75c91f3698009f227754da22c5c60027c5c91f3683d0998009f2277559640cda60027c89dd56e0f73698009f2277557247cdc69f2277557247cf21b9c009f227815723f4da60027c89dd55c94d40d8009f2277554d47c5c60027c755722747f099ab09f2277b9d55c91f7
  | 6, 3, 12 => 0x27c89e115c91f2758009f227755724e90360027c89dd54e91f1718009f2275c89d1fc3d60027c9a1d55c8da1fd8009f24e885d55c8da6a5e7c89e1a75572369c00a5e7c965d55c8da60027c89d723688b1d58009f22784da65651f60027c89e0f754da1fd8009f1d55c91f384266002b0875d55c903369800a4a7c75572368266002b0875d547cda171a7c89dd55c9543687f7
  | 6, 3, 13 => 0x27c89dd56e0f5369800a827c89dd56691f60027c89df45c93e47d8009f24c8fe277557260029289dd56e103369800a4a2775572534da60027c89dd55c91b275800a4a2775572408da600227755935c91f03d8009f227815d05c8da60027c89dd55c9292758009f227755721fc4f600227755a65c90303d80089dd56991f1700f60029ea5e2775572369800a82278457247cda6
  | 6, 3, 14 => 0x27c89d7247cda0c98009f2387557240cda60027c89dd56897247d8009f25289dd56991f60027c89dd55c92f3698009f227755855c90360027c912277559647d8009f22775572440da60027c89dd56151f17180089dd55c91f3686460027c89dd55c95633d8009f2517557247cda60027c89dd56e14d40d800a4a7c89d723683d6a827c9de277551f369c0089e135651f3680f6
  | 6, 3, 15 => 0x27c7557247cda0518009f227755723687660027c89dd55c948369a7c89ddf5c91f3687470027c89dd26997247daa19f2277557247cda70027c89dd56991f2a58009f2275c91f3682460027c89dff5c8fd369a979f227755a65c87f7002a089dd55b11f3698009f2277556c47c9d60027c93227755722758009f227755a65e91f60027c75572518da099800a5e7c89dd53685c6
  | 6, 4, 0 => 0x27c89dd55c90c3698009f2275c9463683d69f2277c97247cda1fde7c89dd55c91f3686c70027c89dd547cc5171800a5e7c90dd55c8da60027c89e1347cda1958009f2277557247cda69f2277557247cda201c009f2207557240cda60027c755ad5c8da099800a16277557240cda60027c89dd56991f321800a82277559a59d1f60027c89dda47cda1598009f227809d55c8da6
  | 6, 4, 1 => 0xa027c89dd55c91f369c00a5e4b89dd55c8da6002277b9d55c91f03d8009f26e89d7247cda60027c89dd55c922369a979f227755a66257270027c89dd56e1103698009f2277d17247ca660027c89dd562d7247da7c96e337557247cda7002a9a5e2775572369a7c916277557247cda70027c89dfb755723698009f227755a647cb760027c96dd547cda1858009f227755835c91f6
  | 6, 4, 2 => 0xac2aba5e2775572369c009f227754da1700660027c89e21754da1718009f259755a65c91f60027c939d55c94d40d8009f2277551f3681560029289dd55c8da329a7c89dd55c9033688570027c89df07557247daa09f26a89dd56991f700292939d55c903369800a5e7c755722742660027c89e056a1723698009f2277557247ccc60027c89dad5c8da0f58000027c89dff6e0da5
  | 6, 4, 3 => 0x27c89dd569972445800a5e7c89d722743d60027c89dd56991f3418009f227755a547cda6002979362775572369800a5e7c9a1d55c8da60029789dd55c8da0958009f227755723688660027c89e0175572275a7c89dd55c94147c7f7002979f22783dd53698009f227755b847cda60029e89dd56997247d8009f2277557247c3560027c912207557247d8009f1f45c91f2f0266
  | 6, 4, 4 => 0x9f227755725351f1fdc009f227755a65c90360027c89dd55b11f3498009f227755a647c5c60027c89dd55c8da19d8009f252755a647cda60027c89dd55c91f35d800a5e7c89dd55c84f600227755722740f02d8009f23375572368766a4a277557247cda1fdeb09f22783dd547cda70027c89dd5699591fdaa09f2277557247cd67002597557247cda03d8009f2277fd7247c9d6
  | 6, 4, 5 => 0x29289dd55c9593698009f25b7556247c9d60027c89dfe5c91f3698009f1d55c91f388da60027c89dd56751f30d8009f227755721fc4860027c89dd55c93f40d8009f26a71d7240cda60027c89e135651f3698009f26a71d1f3685c69f2277557247cda065c009f227755a647c1369f2277559647cda1fdc009f227869895c91f6002b08f9d55c91f3698009f227755935c91f6
  | 6, 4, 6 => 0x9f1d55c9033687f1d9ea09f2277fd7247cda70027c89dd55c8da0dd800a4a2775572368ae60029289dd5699723698009f25489dd55c8da60027c969d55b11f3698009f2277557247c9f69f227755724e91f1fde979f227755723c8da70027c89dd55c9132758009f2277557247ccb6002277557240cda03d8009f243755a65c91f6002277551f3685c03d8009f1d56697247c266
  | 6, 4, 7 => 0x27c89dd25c91f3698009f227814fd3685c6002b0a5e27755723598009f2277554d40c5c6a5e7c89dd55c8da1fde7c89dd55c91f3ccda70027c949d55c90e3698009f2276697247c3d60029289dd540cda17180090dd55c91f3680f60027c89df45c9462f18009f22775572534ae60027c89dd55c93147d8009f227755b86990369f2277557240cda1e9c009f227755a657d1f6
  | 6, 4, 8 => 0x29289df4755723698009f25b89dd56311f60027c89dd97551f3698009f227755724e51f69f2277557247cda1f1c009f22783dd56991f600227755b840cda03d8009f25b755a647c2660027c89dd56717247d8009f17240cda0f42660027c47cda1703d099aa29f227755a65c91f70027c89dd55c91f1a5a7c89dd55c91f3acda70027c89dee7557247d800a627c75572368266
  | 6, 4, 9 => 0x27c89dd51fc5c13d8009f2277557247c9e6a5e7c89dd569972019ea99f227755a65c91f79f2277d5d55c91f369c00a4a27875d55c8da60027c97e277557247d800a5e2775572548da6002b0a5e5b75572369aa09f2277557244cda70027c9a1d56997247d8009f2665c91f368266001d55c91f2742603d8009f227755b647cda60027c755033685c1618009f22784d6c47cda6
  | 6, 4, 10 => 0x27c89dd55c89d02d8009f227755103685c60027c89dd55c94d4358009f2597557247cda69f227755a76997247dc0089d7247c9d0f40f6002687557247cda03d8009f1d56751f368266002979f227755a6565800a4a27755bd5c8da60027c89e1883dd547d8009f2275c8fd3682d60027c96e276991f0f580089e0f7551f3680f60028c7557247cca099800a82277556747c9d6
  | 6, 4, 11 => 0x2979f227755721218009f2277f5d55c8da69f227755a65c91f3c9c00a32275c91f3283d60027c89de5755725598009f2275c91f3103d60027c9117247cc30f5a7c89e21755723687f70029e89dd55c91f3698009f2277897247c9669f23489dd55c91f369c009f24e755a65c90360027c89dd55c91f1ad80089dd55c91f13c0f6000009f25b755a640d4009f2277552f3685c6
  | 6, 4, 12 => 0x27c89dd5699032ddaa09f25989dd547cda700227755a647c0f0318009f2275c91f398da60024e7557240cda03d8009f2277557240cda60027c89dd547cda171ab0a5e7c96dd55c8da7a5e7c8da2775572369ea09f227755a640cda70027c89dd536876171800aae2783d7247cda60027c89d9d47cda0f58009f227755a45c91f60027c89dd55c911369a929f2277d1d55c8da7
  | 6, 4, 13 => 0x27c90dd55c90c3698009f23f7557247c2660027c90dd55c91f3698009f227845723687f6002ada4a2775572369800a727c89dd55c8cf60027d7557247cda0958009f2277558747cda60027c89dd56996947d80089dd55c91f3680760029775572458da099a7c89dd56997247c7f7002ab89dcc5c91f2758009f24289dd55c91f60027c89d7247cda1d58009f25589dd53687f6
  | 6, 4, 14 => 0x9f2277557247cda209c009f227755b840cda69f2277557247cda0c1e7c8b9d55c91f3687f7a5e7c96e2775559369c009f1d55c92d47cda60027c949d56317247d8009f227755725451360029789d72458da0f58009f227755a647cb46a5e7c89dd55c8da061c009f1d55c92536826600000a4a27755722754009f227755bd4e8f760027c96dd55c9032758009f227755724d0da6
  | 6, 4, 15 => 0x27c89dd5715723e9800a827c89dd56987f60029293a277557236980089dd55c91f3740f600227755723680f029800a7a2784d5947cda60027c89dff5c9032758009f23f89d7247c3d60027c8aa275c91f3698009f2277556c3687f6002829f227755722758009f2277557247cb260027c7557247c9d0998009f2277551f3685d60027c7557249cda099a7c89dd55f17247cda7
  | 6, 5, 0 => 0x27c89e13565033698009f2687557247cda6002b09561d7551f3698009f2277559d47cbc60029289dd55c91b369800a4a6a89dd55c8da60027c89dd564d7240d8009f22783dd547cda60027c89dd564d1f171a7c89dd55c94d40c7f70027c89dd569903171800002b0885d55c8da50027c89dd55c8da081800a5e7c89dd51704f6a4a277557240cda1fdc009f1d55c91f3683b6
  | 6, 5, 1 => 0x27c9a9cb5c91f369a979f227755d35c8da70027c89dd547ccb171800aae277317247cd2600227755033685c03d800a829289dd55c8da60027c89dd55c8da09da979f22775572368067002929f227755722758009f2277557247c4f60027c89dd56e9a65c98009f2277f97240cda60029e89e137551f36980089dd56995947c0f60027c89dd55c8d61fd8009f2275c91f2743d6
  | 6, 5, 2 => 0x27c89dd569972435800ac27c885d55c8da60027c939d55c903369800a5e7c95627754da60027c89dd56991f1958009f227755723689160027c89dd56998547d80089dd56e9723680f6a827c89dff5c903369c00a5e27755b95c8da69f227755a75c91f369c0089dd55c91f1200f60027c89d7247cda25d80089dd65c91f3680d6002b0875d55c91b369a7c89dd55c91f3bcda7
  | 6, 5, 3 => 0x27c89dee7551f171800a5e7c89e115c8da69f2277559647cda275c009f227755b15c8da69f227755a65c91f061c009f2277fd723687f6a4a7c9aa2775572369c009f1d55c92940cda6002b093227755723698009f227755725189d6002b09321d75572369aaba5e7c89df45c8da79f2277557247cf2369c009f2277557247c3369f22775572440da1fdc009f227755a647c0c6
  | 6, 5, 4 => 0x27c89dd56f5a63dd8009f227755c4699726002b0875d55c91f359a7c89dd55c91f3687f70027c89dd56993647d800a4a5b7557247cda60027c89dd56b5722758009f2277557247cd960027c89d5947cda0a98009f22786dd55c8da60027c89dd56d90336980089dd55c90d3680f60027c7557247cd20998009f2277557240c6960027c89dee7557240da979f22775572368437
  | 6, 5, 5 => 0x2b0a5dd55c8da099800a82979f227755a660027c96e27755ad3698009f25b755723688b60027c89dd56a9723698009f2467557247cda6a9e9289dd55c903369c00a5e7c89dd55b0da6002969f227755723698009f2275c91f3483d60027c89e0a755a647d8009f24e755b840cda60027c96dd5588da1fda7c89dd55c91f3687d79f227755a647cb71fdc009f2277557247c1e6
  | 6, 5, 6 => 0x29e89dd55c903369800a7a277551f3685c6002277551f1704f03d8009f2277fd725351f600227755bd3dcda03d8009f227755724f0da60027c89d724b0da0d9a7c89dd55c91f3307f70027c965d55c9033698009f2597551f3685c60029289dff5c91f369a7c89dd56b5723684770027c89dd55c91f3758009f227755723680a60027c755755c91f3698009f2277557247cd86
  | 6, 5, 7 => 0x27c89dd547cea13d8009f2277551f3685b60029289dd55c956369800ac29789d723683d60027c7557647cda0858009f2277e5d55c8da69f227755b847cda1fdc009f227755a65651f60027c89dd5631721fd800a327c90dd55c91f60027c89dff5c8da22d8009f1d5699721fc266002979f227755723598009f243755725591f69f25b89df4755a647dc0089dd55c8da2c40f6
  | 6, 5, 8 => 0x9f227755935c91f1fdc0089dd55c9033680760027c89da65c87f0f5a7c89dd56997240c7f70027c89d7240cda1d58009f2277557247c486001d55c8da1fc2603da979f25289dd55c8da70027c9a1ee7557247d8009f2277555e47c9d69f26a89da66257247dc009f25589dd56991f600292a3227755723698009f227755033685c60027c9497247cda0f58009f22783dee7551f6
  | 6, 5, 9 => 0x2979f2277fd72369800a8227755673687f60025589dd547cda03d8009f2437557240cda60027c90dd547cda1718009f2277c97247cc360027c89dd56997246d8009f227755c35c91f60027c89dd5699724a58009f227755723685560027c89dd56a572369a7c89dd56997247c4370027c89dd56e972369a7c89dd55c91f3b4da70028c89dd56751f3298009f227845a65c91f6
  | 6, 5, 10 => 0x227755724a4da03d8009f2277557147cda60027c75572550da099aa0a5e7c96e27754da70027c89dd57091f36980089e115c91f3680f6002ae9f227741723698009f1d54b51f3685c6002ab992275c91f369800ac27c89dd56951f6002275c8da1fc3d03daaa9f2277557247cda79f2277557247cda1a9c009f2275c91f2f03160027c89dd56b91f369a9e9f2277557240cda7
  | 6, 5, 11 => 0x9f2277557247cda061c009f2277557247c506aae979f26a89d72369c00a5e7c96dd5588da60027c89dd55c8ec1fd8009f22775572470da60027c7557240c9d0998009f2277551f2c85c60027c7551f2745c099800a4a27755cc5c8da60027c976277557247d8009f227755af47cda60027c89dd56996c47d80089dd55c91b3680f60027c89dd55c90d3698009f24c89dd5699726
  | 6, 5, 12 => 0x27c9962775572369a7c89dee7557247c7f7002277556c47cda03d80093227755723680f60029289dd55c9163698009f22783dd540cda60027c89d72550da0f58009f227755723687769f2277557247cda119c009f227755c36e11f60027c89d72418da0f58009f252755ad5c8da60027c99a3f89d7247d8009f25b885d55c8da60027c89de17557247d8009f2277559547cda6
  | 6, 5, 13 => 0x27c89dd547c5c13d8009f227755bd3dcda60027c89dd5711723698009f27489dd547cda6002929122775572369800aae27731723687f60027c7617247cda08d800a8227755a647c0f60027c89d7240c9d0f58009f22747c9d1703d69f227755725591f3c9c009f2687557240cda60027c89d7247ce40f58009f227755a35c91f60027c89dd56151f24d8009f2687551f3685c6
  | 6, 5, 14 => 0x27c89e067557236980089dd55c8f83680f6002a089e117551f3698009f2487557240cda6002277557247cd603d8009f2277557247cbe6002979f2277558c5c98009f22775572368b160027c89dd55c93247d800a5e7c755a65c82660027c89dd53688b1cd8009f227755bb6991f69f2277557b5c91f369c009f1724a4da0f42660027c99a275c91f2758009f2277557240c4f6
  | 6, 5, 15 => 0x27c89dd5600da1c980089dd56997203c0b6a7a277557247cda1fdc009f2397557247cda6002b39f227755a647da7c89dd55c9033c8da70027c755723687f0998009f2277fda65c91f6002979f227699720f58009f1d55c9562c026600297755723682603da7c965d55c91f3687f70027c89e01755a65c98009f24e755033685c60027c89dd56751f2758009f1f25c91f368266
  | 6, 6, 0 => 0x9f2277557240cda1fdc00a4a5b7557240cda60027c89dd55c8da11d8009f22775572558fa60027c89d72558b00f580089dff5c91f3680f60029789d723683d03da7c89ddb7557247cda70027c89dd55c8da1f98009f227755bd5acda600227805d55c8da03d800a227c89dd56991f60027c956277551f369aa09f25b89dd56991f7002a0a5e2775567369800ac2537557247cda6
  | 6, 6, 1 => 0x2927557247cda0998009f2277557747cda60027c89dd55c91b3698009f227755a65c91369f2277557246cda201c00a5e27755724589d600000a4a27755725354009f227755724a4da60027c96dd55c94d40d8009f2278457247cda60027c89dd547cb71218009f1d55c94147c2660027c96dd56996247d8009f2275c8da1fc3d60027c9a20f7551f3698009f2277fdb85c8da6
  | 6, 6, 2 => 0x27c7559647cda0998009f2275c94147c3d60027c911d56457247d8009f2277fd725350360022775572484da02d80096dd55891f3680f69f2277557247cda109c009f2277557241cda60027c755725351f0998009f227755bd440da60027c8edd55c903369a7c90dd55c91f3687f70027c9a9c75c913369800a8227835d547cda60029289dff5c903369800a7a27755a65651f6
  | 6, 6, 3 => 0x27c89dd55e11f369800a4a275c91f3683d69f227755b840cda1fdc00a827c89dd56991f60027c89dd56995940da7c9ee27755a65c91f70027c965d56e9723698009f227755bc5c8da6002aba5e27731723698009f2277556c47cda6002277557244cda03d8009f24c89dd55c8da60027c89dd55c91f0718009f1d55c8da22c2660027c89dd55c9564018009f227755cb6991f6
  | 6, 6, 4 => 0x27c89dd547c5c121a7c8be277557247cda79f26a96dd56991f369c009f2275c8da22c3d6002929f227755725358009f2277557247cd660027c89df17557247d80089dd56317247c0f60027c89dd55c9564358009f2276591f3683d6001d56997247c2603da7c89dd55c8da2140b70027c755724e91f0998009f2275c94d47c3d60027c89dd55c90e3698009f25e89dd547cda6
  | 6, 6, 5 => 0x28a89dd55c91f3298009f1d55c91f3689960027c89d724e91f0f5800ac29289dd55c8da6002979f1d55c8da0998009f227755c35c90369f2687557247cda1fdc00a8227755a659d1f600227755723f8da03d8009f1d56157247c2660027c89dd56e8da1718009f2277c97247cbc6002b08757247cda0f5a7c89e0f7551f3687f70027c89dd55c8f83698009f2277557240c486
  | 6, 6, 6 => 0x27c89dd55c9352418009f2277551f3689460027c89d855c91f0f58009f227755724dd1f6a9e7c89dd55c903369c00a4a27755723ecda60027c89dd547cda1318009f2277557e5c8da60027c7555b47cda099aa09f25b89dd5440da70027c89dd56997202d800a32277557247ca260027c95a277551f3698009f227755ae40cda6002276997247c3d03da7c89dd55c91f1fc4f7
  | 6, 6, 7 => 0x9f2277557240cda061c0089dd55c8da03c0b6000009f252755a647d4009f227755a547cd669f24c89dd55c8da065e7c939d55c9033687f7a5e7c89dd55c8da281c009f2277d1722f07f6a827c98627755a647dc009f2277fd7247cda60027c96dd5589103698009f2275c92b3683d6002979f2275c8da0f58000027c89dd56951f50027c89e01755723698009f2277550d3685c6
  | 6, 6, 8 => 0x27c75572368260198009f227865a65c91f60027c885d55c8da0998009f25f956277551f60027c96dd55891f3698009f22b5c91f3683a60027c89dd55c91f3818009f25b7556647cda6002ab89dcc6997247d800aae277b57247cda60027c89dd55c9153698009f22782d7247cda60027c89dd56996447d8009f227755c36e1036a827c96e277551f369c009f1d55c926368266
  | 6, 6, 9 => 0xa4a27755a65c9400a4a27815d55c8da60027c89dff6e11f3698009f23089dd55c8da60028c89dd55c9543298009f25b755a65c90360027c89dd547ce83698009f2277551f2f85c60027c89dd55c9133698009f2277551f3682260027c965d55651f3698009f22175572368c36a9e7c89dd56e103369c009f227755031704f60027c89e05755725058009f2497557247cda6
  | 6, 6, 10 => 0x27c89e177551f3698009f1d56997247c2660027c89dd55c9463298009f2275c8da0f4066002b0a5e2175572369800ac29789dd55c89d60027c89e215c8da0f58009f2277551f3682c60027c89dd56991f085800a0a27755723687a6aae8c9f2277d17247dc00aa27c89dd55acda60027c89e05755725358009f2277559a5c87f60027c89dd5675543698009f2275c91f3682b6
  | 6, 6, 11 => 0x9f227755a65651f1fdc009f1c75c91f3681060027c89dd55c8fe3698009f2277557247cbd60027c89dd55c91f36da7c9ee277557247cda7aae7c89ded5c91f369c009f2598457247cda60027c754da1fc5c099800a7e9789dd55c8da60025b7557240cda03d800a7a27755a647cda60027c89dff6997240d8009f2527557247c9d60027c89dd56317247d800a0a7c89dd5699726
  | 6, 6, 12 => 0x27c96e27755a61fd800a4a7c89dd5699726a2a7c89dd56997247dc00aaea089e1347cda60027c89cda1fc5c0f58009f22775572478da60028b9f2447557247d80089dff5c9033680f60027c89da65c91f0f5800a0a27755723680f6002ab89e0f7551f3698007557247cda0980f6a5e7c89df4755a65c9c009f25589dd540cda69f2337557247cda1d9c009f2277557247c4e6
  | 6, 6, 13 => 0xa32277c97247cca60027c89dd546cda1718009f2275c91f368126002979f25789dd53698009f227755bf6997260027c89dd547cda1cd8009f26689d723687f6002a089dd559d1f36980089dd55c89d1fc0f60027c89dd54a4da1718009f25b755935891f60027c89e115c9033698009f2278451f3685c6
  | 7, 0, 0 => 0x27c96dd55c91f3682670027c7557247cda0980f7002849f2277557247cda70027c89e1d755723687f70027c89dd55c96240cda70027c89dd55891f3685c7000009f227755723680b60027c89dd55c91f3685f79f2277557247cda30c9d80027c89dd56e17240cda70027c89df4755723687f70000089d7247cda0f40f6002979f22775572368ca70027c89dd55c95f47cda7002277557247d033680f70028c9f2277557247c9d7
  | 7, 0, 1 => 0x27c89dd571d7247cda70027c96e275c91f3683d70027c89d7247cda0f40f70027c89dd55c91f3685a70027c89dd57317247c9d700000aae277317247cda60027c89dd55c93547c9d7002a09f2277556747cda70027c89dd55c91f3686e70027c89dd55c9033689d70027c89dd547cda2745c70027c89dd55c9033d4da7a5e7c89dd55c91f3687f80027c89dd56f5723687f70027c89dd55c91f2749a70027c89e0f7557247cda7
  | 7, 0, 2 => 0x9f1d55c91f368266002b089e1d7557247cda70027c8ce27755723687f70027c89dd55c91f368587002919f2277557247cda70027c912277557247c9d7002979f227755a65c8da70027c89dd547cea3685c7000000029289dd55c8da50027c89dd55c95347cda70027c89dd55c91f4589d7000009f25b7557240cda60027c89d7247cda0f43470027c89e137557240cda70027c89e137551f3685c7002979f22775572564da7
  | 7, 0, 3 => 0x27c89dd57297247cda70027c89dd55c96947cda70027c89dd55c91f40cda7002979f2277d1d55c8da7000009f227755722747f6aae7c89dd55c91f3687f80027c89dd55c956368b070027c89dd55c903368b770027c89dd547cda2dc5c7002277557247cda03c0c7002ab9f2277317247cda70027c7557247cfd3682670027c89dd56997247cca7000009f2277fd7240cda60027c89dd55c96547cda700000a0a7c89dd55c8da6
  | 7, 0, 4 => 0x27c89dd55c91f38cda70027c89dd55c91f368b47a827c912277557247cda80027c93a27755723687f70027c89dd55c91f3682a70027c89dd55c91f368b970027c89d7247cfd3683d700000a4a7c89dd55c8da60028a9f2277557247cda7002979f227875d55c8da70027c8e2277557247cda70027c89dea7557247cda7002277557247cda3280f70027c7557247cda0981f700227759d55c91f3680f7000009f2275c91f3683d6
  | 7, 0, 5 => 0x27c7557259d1f3682670027c89dd56997247cfa70027c89dd55c9033685c79f227755725891f3687f8000009f22775572518da60027c89dd56e11f40cda70027c89dd55c94d47cda70027c89dd55c91f408da7002a09f227755723687f70027c89dd5699725651f70027c89e207557247cda70027c9aa27755723687f79f2277557247cf73687f80027c89dd547cda170537002979f227755bd5c8da70027c89dd55c94147cda7
  | 7, 0, 6 => 0x9f22784dd55c91f3687f80027c89dd55c91f3686570027c89dd56157247cda70027c89df4755a65c91f7a5e7c89dd55c91f3680689f2277557247cda2f09d80027c89d7259d1f3683d70027c89dd55c91f368c9700227755a65c91f3680f70027c89dd55c93a47cda70027c89dd57197247cda70027c9a9d571d7247cda79f2277557247cda2747f8000009f227755ad5c8da60027c89dd5715a65c91f700227755725651f3680f7
  | 7, 0, 7 => 0x29f9f2277557247cda70027c89e05755723f4da70027c89dd55c91f368ca70027c89dd56f5a65c91f70027c89dd67557247cda70027c939d55c91f40cda70027c89dd55c91f368bb7002277d1d55c91f3680f7002b09f2277557247c9d7000009f2277d17247cbc60027c9aa2771d7247cda7002b19f2277557247cda70027c89dd55c91f3689870027c89e1d755a65c91f70027c89dd55c91f3680c700000a5e7c89dd55c89d6
  | 7, 0, 8 => 0x27c89dd87557247cda70027c89dd55c97047cda70027c89dd547cda1705a79f2277557247cda1fc7280027c89e0a7557247cda70027c89dec7557247cda700227755bd5c91f3680f79f2277557247cda1fc768002979f26a89dd55c8da79f2277557247cda2dc7f80027c89dd55c91f1704f70027c89dd56f5723dcda70027c89dd55c93647cda70027c7557247cda0f426700227875d55c91f3680f7002979f24e89dd55c8da7
  | 7, 0, 9 => 0x27c89dd55c95947cda70027c89dd547cda1705870027c89e247557247cda70027c992277557247cda79f25b89df47557247cda80027c89d7247cda0f42670027c9de277557247cda7ac2a09f2277557247cda8000009f2277559a5c91f60027c7557247cda2c02670028c9f227755723687f70027c89dd55c9563687f7002a0a5e7c89dd55c8da70027c89dd571d7240cda70027c89dd571d1f3685c70027c7557247cda30c267
  | 7, 0, 10 => 0x9f2277557247cda1fc5c80027c89dd55c93d47cda70027c89dd55c91f368ae70027c89dd56997247cda70027c89e057557247c9d70027c89dd55c91f3e8da70027c89d7247cda2c03d70027c89ddf7557247cda70027c956277557247cda70027c89dd56017247cda70027c89de77557247cda70027d9f2277557247cda7000009f1d55c903368266000009f1d547cda1702660027c89dd56c97247cda70027c89d7247cda30c3d7
  | 7, 0, 11 => 0x27c89dd55c9163687f7000009f2447557247cc360027c9aa27755a65c91f70027c89dd55c91f400da70027c89df47557247cda70027c89dd56e97247cda7000009f26689d7247cda60000089dd55c91f2740f60027c93a27755a65c91f70027c89dd5731723687f7000009f25b89dd56991f6000009f2275c9033683d6000009f22747cda1703d60027c89dd547d033685c70027c89dd57157247cda7002a8a5e7c89dd55c8da7
  | 7, 0, 12 => 0x26a89dd55c91f3680f70027c89dd55c91f434da70027c89dda7557247cda70027c89dd55c94d40cda70027c89dd55c903408da70027c89dd56697259d1f70027c89df87557247cda70027c89dd55c91f368907002a09f227755a65c91f70027c91227755723687f7000009f2277559d47cda60024e89dd55c91f3680f70027c89e1d7557247cda70027c89dd55c96c47cda7002ab9f2277556c47cda700000a32277557247cca6
  | 7, 0, 13 => 0x9f227755c75c91f3687f80027c89dd56f51f3dcda700000a5e2775572458da60027c89e007557247cda70028c9f2277557247cca70027c89dd55c95647cca79f2277557247cda1fc6e80027c89dd56ed7247cda70027c89e137555947cda70027c96e277557247c9d7002a089dd55c91f3680f700297a327c89dd55c8da70027c89dd55c91f2740f70027c89dd55c93e47cda7002979f22775572558da70027c89dd56f57247cda7
  | 7, 0, 14 => 0x2829f227755723687f7000009f2277557247c9d6002889f2277557247cda70027c7557247cda1fc2670027c89d7247cda0f43870027c89dd55c903368ca70027c89dd547cda3285c7a827c96e277557247cda8002979f227755cc5c8da70027c89dd55c91f368a670027c89dd55c91f464da7002b39f2277557247cda70027c8ce277557247cda70027c7557247cda098257000009f23f89dd55c91f60027c89dd55c91f3f0da7
  | 7, 0, 15 => 0x29e89dd55c95947cda70027c89d7247cda1fc3d70027c89dd5699725591f79f2277557247d033687f80027c93a277557247cda7002979f24489dd55c8da70028f9f2277557247cda70027c90dd55c91f368ca70027c7557247cda2f0267002979f22775572458da70027c96dd55c96247cda70027c89dd55c91f3f49d70027c89dd56991f368b770027c89dd57257247cda7ac27c89dd57317247cda80027c89dd55c91f368667
  | 7, 1, 0 => 0x27c932277557247cda7002b09f227755723687f70027c89dd55c91f3680070027c89df4755725591f70028c89dd55c91f3680f7002a09f2277557247cda70027c89dd55c95940cda70027c89dd55651f3685c700227755725591f3680f70027c89d7247cda2f03d70027c89dd572d7247cda70027c89dd55c91f46cda70027c9aa277557247cda70027c89dd55c92947cda70027c89dd55c91f3689370028c9f227755a65c91f7
  | 7, 1, 1 => 0x27c89dd55c96747c9d7000009f2277557247cd260027c966277557247cda70027c89dd5731a65c91f70027c89ded7557247cda70027c89dd56217247cda70027c89e077557247cda70027c89dd564d7247cda70027c89dd55c91f3683c70027c89dd55c903368ae70027c89dd56997240cda70027c89dd55c91f3682970027c89dd56991f3685c7002ac9f2277557247cda79f2277557247d163688580028c9f2277d1d55c91f7
  | 7, 1, 2 => 0xac29789dd55c8da60027c89e1d7557240cda70027c89dd5699915c91f70027c89e1d7551f3685c70027c91227755a65c91f7002979f1d55c91f36826700227755cc5c91f3680f70027c89df47557240cda70027c89df47551f3685c70027c89dd56997247d1670027c89dfc7557247cda7002a89f2277557247cda70027c89dd55c946368bc70027c89dd55c91f368ac70027c89dd55c91f3681d7002a089dd55c96747cda7
  | 7, 1, 3 => 0x9f2277557247cda3287f8002277557247cda03c0b70027c90e277557247cda7000009f227755a65c87f60027c89e05755723687f70024489dd55c91f3680f7002979f2275c91f3683d70027c89dee7557247cda70027c89dd55c96447cda70027c89dd55c91f3680170027c89dd56f57240cda70027c89dd56f51f3685c70027c89e017557247cda70027c89dda7551f3685c7002277557247d163680f7000009f2527557247cda6
  | 7, 1, 4 => 0x27c89dd55c91f39cda70027c89dd55c91f2c09d70027c89dd55c8da1fc7a7002ab9f1d55c91f3682670027c89dd55c91f44cda70027c89dd55c91f3682170027c89dd55c91f30c9d70027c89d7247cda0f43a7002b0a5e7c89dd55c8da70028c9f2277557247cda70027c89dd55c91f2742670027c89dd55c95647cda70000089dd55c8da1fc0f60027c89dd55c91f368b67002a09f22784dd547cda70027c89dd55c91f2743d7
  | 7, 1, 5 => 0x27c7557247cf73682670027c89dd55c93547cda70027c922277557247cda7000009f1d55c9293682660027c89dd55c8da1fc0f79f22777dd55c91f3687f89f227755805c91f3687f80027c89dd56c17247cda7002ab9f2275c91f3683d7000009f2277557240c9d6000009f2277551f2745c60027c89dd55c91f3689a79f227755725651f3687f8000009f22775572550da60027c9a2277557247cda70029ca5e7c89dd55c8da7
  | 7, 1, 6 => 0x27c8f6277557247cda700000a5e7c89dd5699726002979f227815d55c8da70027c89d7247cf73683d70027c9aa277557240cda70027c9aa277551f3685c70027c89dd55c91f458da70027c755725891f3682670027c89dd55c91f3683670027c93a277557240cda70027c93a277551f3685c70027c89dd55c91f468da7002b49f2277557247cda70027c89dd57317247cda79f227755a65c91f3687f80027c96e27755723687f7
  | 7, 1, 7 => 0x27c89de27557247c9d700000a5e27755723680f60027c8ae275c91f3683d70027c89d725891f3683d79f227875d55c91f3687f8000009f2277c97247cda6002b09f227755a65c91f70027c7557247cda274267002a09f2277557240cda7002a09f2277551f3685c70027c89dd55c91f3680b70027c89dd56457247cda79f2277d1d55c91f3687f80027c912277557247cda70027c8fa277557247cda70027f9f2277557247cda7
  | 7, 1, 8 => 0x27c89e135c91f3683d70027c942277557247cda7000009f227755725051f60027c89dd55c91f3684f70027c8ee277557247cda70027c89d7247cda2743d7002b089dd55c91f3680f70027c89dd55c8fd3687f70027c89dd56997247c4870027c84dd55c91f3682670027c9c2277557247cda79f227755bd5c91f3687f80027c89dd55c8da1fc747000009f227755723687f60027c89dd55c96047cda7000009f22775572558b06
  | 7, 1, 9 => 0x9f227755723688b6002829f2277557247cda70027c89e05755a65c91f7000009f2277559647cda69f23389dd55c91f3687f8000009f227755725351f60027c89dd55c91f3688d7002979f25b89dd55c8da70027c89d7a5c91f3683d70027c7557247cda2dc267002979f227755723680f700000a4a277557247cda60027c89dd55c91f3688f70027c96dd55c91f40cda70027c89dd55c94147cfd70027c755765c91f368267
  | 7, 1, 10 => 0x27e9f2277557247cda70027c89dd55c91f2f09d70027c89dd55c95640cda70027c89dd55591f3685c70027c89dd55c91f368af70000089dd56997247c0f600227815d55c91f3680f70027c89dd55c9673687f7000009f227755724e91f60027c89dd55c91f2747f70027c89d7247cda2dc3d700227755724851f3680f70027c89dee755cc5c91f7a827c89dd55c91f36802800000ac21d7557247cda60027c89dff5c91f40cda7
  | 7, 1, 11 => 0x27c89dd55c91f3d0da7a827c89dd55c91f3687f80027c89dd56995947cda7002b09f2277557247cda7002b09f21d7557247cda70027c89dd55c91f274967002979f227755723f4da79f26a89dd55c91f3687f80027c7557247cda17026700000a5e7c89dd55c8da60027c89d724b11f3683d7000009f227755855c91f69f24e89dd55c91f3687f80028c9f2277557240cda70028c9f2277551f3685c7002929f2277557247cda7
  | 7, 1, 12 => 0x27c89dd56b57247cda7002979f227755d05c8da70027c8da277557247c9d70028b9f2277557247cda70027c89dd57317240cda70027c89dd57311f3685c70027c89dd55c91f3684870029c9f2277557247cda79f24489dd55c91f3681a80027c96e27755a65c91f70028c9f24489dd55c91f70027c89dd55c91f3ecda70027c89dd56997247c0f70027c89d7247cda1703d70027c91227755725591f70027c89dd55c94647cda7
  | 7, 1, 13 => 0x27c89dd55c91f3682370027f9f2277551f3685c70027c89dd55c8da30c7f70027c89dd56757247cda70027c89dd55c91f368ad70027c89dd55c91640cda70027c89dd547d163685c7000009f227755723680660027c89dd55c91f368c27000009f227885d55c8da60027c89dd55c8da1fc2670025b89dd55c91f3680f70027c89dd55c91f3688570027c89dd55c91f368c070027c89e117557247cda70027c89dd55c8da1fc3d7
  | 7, 1, 14 => 0x27c89dd55c94f47cda7000009f26a71d7247cda60027c755c75c91f3682670027c89dd56997247cfd7000009f227754da1fc5c6000009f227755a65c91f60027c89e057557247cda70027c89dd55c91f368b57002979f2277557259cda70027c89dd55c92147cda70027c89dd55c8da2c07f7002979f2277557247c9d70027c95627875d547cda70027c912277557240cda70027c912277551f3685c79f2277d1d55c91f368318
  | 7, 1, 15 => 0x27c89dc75c91f3683d70022989dd55c91f3680f79f2277d1d55c91f3689d80027c98e277557247cda70027c89dd55c91f368617002277557247cfd3680f70027c89dd56591f368c370027c8b6277557247cda70027c89e0d7557247cda70027c93227875d55c8da70027c9a1d57317247cda70000089dd55c91f3680f60027c89dd547cda1704f79f24e89dd55c91f3681880027c89e0f755cc47cda79f227755bd5c91f368438
  | 7, 2, 0 => 0x27c98627755a65c91f70027c7557247d033682670027c89dff7557247cda7002979f227755723683d7000009f227815723f4da6000009f22775572535036002aba82277557247cda7002ab9f2277557247c9d7002b09f26a7557247cda700000a4a277557240cda60027c96e2775572440da7002277557247cda03c097a327c89dd55c91f3687f80027c89dd55c91f3687a70027c89dd55c91f368ab79f227755725591f3687f8
  | 7, 2, 1 => 0x27c89dd55c91f328c379f227755cc5c91f3687f80027c89dd55c91f3dc9d7002979f22775572368b070027c89d7247d033683d70027c7557247ce33682670027c89dd55c95847cda70027c89dd55c91f3683470027c89dd56997259d1f7002979f22775572368c370027c96e277557247cda70027c89dd55c91f3683f70027c89dd55c91f3680f7002979f22775572368267000009f17247cda0f42660027c89dd55c91f368087
  | 7, 2, 2 => 0x27c96e277556247cda7000009f22775572368766002a09f227755a647cda7002b09f2277557240cda79f24489dd55c91f3687f8002b09f2277551f3685c70027c89dd55c8f23687f79f2277557247d163687f80027c89dd55c96247c9d700000a5e7c89dd53685c60027c89dd55c96147cda7002277557259d1f3680f7000009f22775572440da69f227815d55c91f3682d80027c89dd5631725651f7002929f2277557240cda7
  | 7, 2, 3 => 0x27c89dd56997247c2670027c89e137557247c9d70027c89dd55c91f3680970027c89e1c7557247cda70027c89dd56997247c3d70027c89e257557247cda70027c8a6277557247cda70027c89dd55c91f368d670027c89dd55c91f3684170027c92a277557247cda70027c89dd55c91f3f4da70027c89dd55c9033ecda7000009f227755a647cb76002ab9f2277557247cd270027c89dd55c91f368747000009f2277557247cda6
  | 7, 2, 4 => 0x2277557247cda30c0f7002277557247cda0980f70027c89dd57457247cda70027c89dd56997247cb070027c7557247cda328267000009f227755b847cda60027c89dd57417247cda7002277557247cda0f40f70027c89e0c7557247cda70027c89dd55c91f3d8da70029789dd55c91f458da70027c89dd56997247cc370027c89e1a755a65c91f70027c89dd55c8da2f07f70027c9aa278157247cda70027c89dd55c91f3681f7
  | 7, 2, 5 => 0x9f22784d5947cda6a0a7c89dd55c91f3687f8002ab9f22784d7247cda70027c761d55c91f368267002277557247cda2c00f70027c9ca277557247cda70027c89d7247cda3283d7000009f227755935c91f60027c89df47557247cc370027c9aa5b7557247cda7000009f227755a65c90360027c89e057557240cda7000009f227755a647c5c60027c89e057551f3685c70027c986277557247cda70027c89dd55c91f2dc9d7
  | 7, 2, 6 => 0x27c755a65c91f3682670027c89dd56a17247cda70027d9f1d55c91f3682670027c89dd55c91f3682d70027c94e277557247cda70027c89dfa7557247cda70027c755725651f3682670027c89dd55c91f404da70027c8b6277551f3685c70027c9122775572434da70000089dd55c9033680f60000089dd547cda1700f6aae8c9f2277557247cda8002ab89dd57317247cda70027c89e047557247cda70027c89dd55c96747cda7
  | 7, 2, 7 => 0x27c96e277557240cda70027c96e277551f3685c70027c89dd55c9033680f70027c89dd547cda1700f7002979f22775572368bc7ac27c89dd55c91f3687f80027c9aa277557244cda70027c89dff7557240cda7000009f2277b9d55c91f60027c89d725651f3683d7002aea5e7c89dd55c8da70027c89dd55c91f460da70027c89dd55c91f2745c7002b09f2447557247cda7002979f227755723687f70027c89dd56317247cda7
  | 7, 2, 8 => 0x27c89dd55c91f368b0700000a7a277557247cda60027c89df45c91f3683d70027c755bd5c91f3682670027c89dd55c91f368c370027c89e1a7557247cda7000009f2597557247cda6aae7c912277557247cda80027c89dd55c91f3681a70027c89dd55c91f3682670027c875d55c91f3682670027c89dd55c91f328bc70027c89dd55c93047cda70027c89dd55c91f3683d70027c7d1d55c91f3682670027c89da65c91f3683d7
  | 7, 2, 9 => 0x9f2437557247cda60027c89dd571d7247c9d70027c89dd56997247c7f79f227815d55c91f3687f80027c89dd55c9033f4da70027c89dd547cfd3685c70027c89dbd5c91f3683d7000009f2277557240cda60027c89dd55c91f368c17000009f2277551f3685c60027c89de87557247cda70027c89dd56b572564da7002ab9f227755723687f7002b0a5e277557247cda7002849f2277557247c9d70027c89e1d5c91f3683d7
  | 7, 2, 10 => 0x27c89df47557247cbc7002979f22775572368cf70027c89dd55c95747cda79f2277557247cda1fc7a8002277557247cda2f00f70027c965d55c96747cda70027c89dd56597247cda7000009f1d55c91f2742660027c89dd55c9623687f7000009f227755b840cda69f24489dd55c91f3689d80027c89dd5699895c91f7002277557247cda1fc0f70027c89dd55c8f73687f70029e9f2277557247cda70027c89dd56997247cbc7
  | 7, 2, 11 => 0x2979f227885d55c8da70027c89dd55c91f368ba7002a99f2277557247cda70027c89dd55c96740cda70027c89dd559d1f3685c70027c89dd56d17247cda7000009f2275c91f2743d60027c89dd55c91f40c9d7000009f2687557247cda60027c939d55c91f368267000009f22783dd547cda60027c89dd55c8da2747f79f24489e137557247cda80027c89dd55c95447cda70027c89de27557247cda70027c89e01755cc5c8da7
  | 7, 2, 12 => 0x27c89dd55c93a47cf770027c89dd56751f368ca7002a09f1d55c91f3682670027c93a275c91f3683d70027c92e277557247cda7002aba5e7c89dd55c8da70027c89dd55c91f3681070027c89e13755723687f70027c89dd55c91f3680270027c89dd55c91f368c770027c9a9d55c91f3682679f25b89dd55c91f3687f8002979f22775572368067000009f2277557247c4f60027c755724a51f3682679f2277557247cda1fc0f8
  | 7, 2, 13 => 0x2979f227755723dcda70027c89dd55c8da2dc7f70027c7557247cda0981d7002a09f2275c91f3683d7a827c89dd55c91f40cda80027c936277557247cda70027c89dd55c91f368257002277557247cda03c0d7002a39f227755a65c91f70027c89dd55c91f3c8da70027c89dd55c91f368387002979f227755a65c91f70027c9aa275c91f3683d70027c89e05755bd5c8da7000009f24e7557240cda6ac2ab9f2277557247cda8
  | 7, 2, 14 => 0x27c99a277557247cda79f2277557247cfd3687f80027c89dd54c11f3685c70027c89dd55c9033683d70027c89dd547cda1703d7002979f22775572588da7002b09f2277557246cda70027c89d7247cda0f43c7002277557247cdf3680f7002ae9f2277557247cda79f2277557247cda1fc7480027c89dd55c91f3687f70027c89dd55c95647cb070029789dd55c91f3680f70027c89dd55c8da1fc7270027c89dd55c8da1fc767
  | 7, 2, 15 => 0x2979f227755725acda70027c89dd55c91f368967002ab9f227755a65c91f70027c89dd55c903368b070027c89dd547cda2c05c70027c89dd55c91f2749870027c89dd56257247cda70027c89dd57397247cda7002979f227755723689d70027c89dd55c903368c370027c89dd547cda30c5c70027c89dd56157247c9d70027c89dd55c903368267002869f2277557247cda70027c89dd547cda1702670027c89dd55c91f368bc7
  | 7, 3, 0 => 0x27c8da277557247cda70028c9f1d55c91f3682670027c912277557247cc370027c755725591f368267000009f2277557247c486002ab89dd55c91f3680f70027c89dd55c91f3688b7000009f227755033685c6002979f22784dd55c8da70027c99a278757247cda7002b09f2277557247cd670027c89dd55c8da1fc5c70027c89dd55c91f3289d7002277557247cda03c0e70027c89df45c91f368bc7000009f227755a65651f6
  | 7, 3, 1 => 0x2979f2277557247cda7002277557247cf73680f7000009f22775572434da60027c89dd55c95947c9d70028c9f2275c91f3683d70027c89dd5699725891f7002979f22775572368b770027c89dd56697247cda70027c89d725591f3683d70027c89dd55c91f3680d79f2277557259d1f3687f80027c89dd56997247cf770027c7557247cda0982170027c89dd55c95247cda7002b09f25b7557247cda7000009f227755ba5c8da6
  | 7, 3, 2 => 0x9f2277551f1704f60027c7557247d163682670027c89dd55c91f368cf7000009f227755bd3dcda60027c96e27755a647cda7002b2a5e7c89dd55c8da70027c89dd55c8da1fc6e70027c89dd55c91f36856700227755725891f3680f70027c96e277555947cda70027c89d7247ce73683d70027c755cc5c91f3682670027c89dd56997247c9d70027c89dd55c91f3681870027c89dd55c91f37cda7002a39f2277557247cda7
  | 7, 3, 3 => 0x28c89dd55c91f368ca70027c89d7247cda0f43670027c911d55c91f368c379f26a89dd56997247cda80027c89dd56e97259cda70027c89dd55c91f3680e7002979f227755723685c70027c89df47557247c9d79f2277557247cda1fc3d80027c911d55c91f3682670027c89dd571d723687f70027c89dcc5c91f3683d70027c89e13755a65c91f7002277557247cda2740f70027c89dd55c91f3683a70027c8fe27875d55c91f7
  | 7, 3, 4 => 0x27c89dd56f57247c9d70027c89dd55c91f368a270027c912275c91f3683d70027c89dd55c94947cda7002ab9f2277557247cda7000009f1d55c8da1fc2660027c89dd574d7247cda79f2277557247cda30c7f80022784dd55c91f3680f70027c89dd55c91f2749070027c89d7247d163683d70027c89dd55c91f368a470027c89dd55c91f3680670027c89e217557247cda70027c89e1d7557247c9d79f2277557247cda1fc268
  | 7, 3, 5 => 0x27c89dd55c91f3dcda7000009f227755724a4da60027c89dd55c91f368437002277557247cda2dc0f7000009f2278457247cda6000009f2275c8da1fc3d6002ab9f2277d17247cda70027c89e0575572558da70027c89dd55c9033687f70027c89dd547cda1fc5c700227755745c91f3680f70027c96e27755bd47cda70027c89dd55c91f368317000009f25589dd547cda69f2277557247cda2c07f80027c89dd56997247cb77
  | 7, 3, 6 => 0xa827c89dd56991f60027c89dd56997247c5c70027c89dd55c954368ca7000009f2277556c47cda6000009f24c89dd55c8da60027c89dd56e57247cda70027c8ae277557247cda70027c8fe277557247cda70027c89dd55c96247cda70027c89dd55c96647cda70027c949d55c95947cda70027c89dd56e17247cda70027c89dd55c903368bc70027c89dd547cda2f05c70027c89dd5699995c91f7000009f2277557246cda6
  | 7, 3, 7 => 0xa5e7c755723682660027c89e137557247cda70027c93a277557247c9d7002277557247cda1700f70027c89dd55c96b47cda70027c89dd55c9033688b7000009f2277557247cd660027c89dd559d5947cda70027c912277557247cbc70027c89e135c95947cda70027c89dd55c91f3689d70027c89e055c91f3f4da70027c89dd55c94d47d037002979f227755c75c8da70027c89dd55c91f3d4da70029289dd55c91f40cda7
  | 7, 3, 8 => 0x2979f2277557240cda7002979f2277551f3685c70027c89dd55c91f368a97000009f227805d55c8da6002a09f2277557247c9d70027c89df25c91f368ca70027c89dd564d725891f70027c89dd55c91f440da70027e9f2275c91f3683d7002b09f1d55c91f3682670027c89dd55e97247cda70027c89dd55c91f3a8da70027c9aa277557247c9d70027c89e115c96747cda70027c94a277557247cda70027c89dd55c91f274937
  | 7, 3, 9 => 0x27c89dd55c91f368d270027c89dd55c91f3687270027c89dd55c91f3687670027c89dd547cda170567002b09f2275c91f3683d7002a09f25b89dd547cda79f2277557247cf23687f80027c89dd55c91f368b77002af9f2277557247cda70027c89dd55c8da3287f70000089dd55c8da03c0b60027c89dd55d17247cda70027c89dd55d97247cda70027c89dd55c91f368c87000009f2277fd7247cda600000a5e7c89d723683d6
  | 7, 3, 10 => 0x27c89dd56417247cda700227755c75c91f3680f70027c89dd55c8da03c0b70027c89dd55c91f368d079f2277557247cda2f07f80027c89dd55c91f368537002b29f2277557247cda70027c89de57557247cda70027c89dd56657247cda7000009f2277557244cda60027c7557247cda0982370027c89dd55c92c47cda70027c89dd571da65c91f7a827c9aa277557247cda8002ab9f26a89d7247cda7000009f25b7556247cda6
  | 7, 3, 11 => 0x27c89dd56997247d037000007557247cda0980f60027c89dd5699723687f70027c89dd55c91f3681370027c89ddf755723687f70027c89dd5601723687f70027c89df27557247cda70027c89dd55c91f3685c7002ab9f2277557240cda7002ab9f2277551f3685c70027c89dd55c9293682670027c89e087557247cda70027c89dd55c9593687f7000009f2277558c5c91f6000009f1d56997247c2660027c815d55c91f368267
  | 7, 3, 12 => 0x27c89dd55c9033dcda70027c89dd547cf73685c79f227755725591f3686680027c89dd55c95647c9d700000a82277556747cda6000009f2276997247c3d60027c89e055c91f3683d7
  | 8, 0, 0 => 0xa327c89dd55c91f369e7c89dd55c95647cda7a827c89dd55c91f369e7c9aa277557247cda79f24e89dd55c91f369c009f2277557247c9d69f227755bd5c91f369e7c89e1d7557247cda79f2277d1d55c91f369e7c89dd56997247cda79f227755725651f369e7c89dd55c91f368ca70027c89d7247cda0f5a7c89dd55c91f40cda70027c7557247cda099a7c89dd571d7247cda7
  | 8, 0, 1 => 0x9f2277557247cda099e7c89dd55c91f3683d79f2277557259d1f369e7c89dd55c91f3f4da70027c89dd55c91f369a7c96e277557247cda79f2277557247cda03dc0089dd55c91f3680f60027c89dd56997247da7c89e057557247cda7ac27c89dd55c91f369c00a5e7c89dd55c8da60027c89dd55c8da1fda7c912277557247cda79f2277557247d16369e7c89dd57317247cda7
  | 8, 0, 2 => 0x9f2277557247cda171e7c89dd55c91f368b779f22784dd55c91f369e7c89dd55c91f3689d79f227755725891f369e7c89dd55c91f3dcda7aae7c89dd55c91f369e979f2277557247cda79f2277557247cda2f1e7c89dd55c91f3687f70027c89dd55c9033698009f2277551f3685c69f2277557247cda2c1e7c89dd55c91f368c37
  | 9, 0, 0 => 0x9f2277557247cda6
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
  | 0, 0 => 0xffffffffff00fffe07c0f100fffe00000000f00007c00000ffffffffff00f03fffc00f000ffe003fff000001ffffff
  | 0, 1 => 0xffffffffff00fffe00000000f001ffc000000fc0003ff0000001f83f0e000000000000000e39c738cd00f1c638c732
  | 0, 2 => 0xf0000000000ff0001fffffffff03fffc00fff0001ffffffff0001ffc00fff0ffe003fffff0001ffffffff0000003fff
  | 0, 3 => 0xf00001f83f0e000e39c738cd000001c738cdfff1c638c732ff0001ffffffff000038c7320ffffe07c0f10f000007c0f1
  | 0, 4 => 0xffffffffffffff0001ffffffff000000000000f001ffc000000001ffc000000fc0003ff0000000003ff0f00001f83f0e
  | 0, 5 => 0xff0ffe003fff0ffffe07c0f10f0ffe0000f1fff03fffc00fff0ffe003fffff003e00000ffffffffffffffffffe000000
  | 0, 6 => 0xf00001f83f0ef00000003f0e000e39c738cd000e380038cdfff1c638c732ff0ffe003fffff01c60007320f0ffe07c0f1
  | 0, 7 => 0xfffffffffffffff001ffc000ff0ffe003fffff000000000000fffe000000000ffe000000000fc0003ff0000fc0003ff0
  | 0, 8 => 0xffffe07c0f10ff03e07c0f1fff03fffc00f0ffffe07c0f10ff03e07c0010f0000000000ff0fffffffff000fffffc000
  | 0, 9 => 0x39c7000dfff1c638c732fff00638c732fff007ffc00ffff1c638c732fff03fffc00ffff007ffc00ffff00638c002
  | 0, 10 => 0xf001ffc00000f001ffc000f00001f83f0ef00001f83f0ef00001f8000e000e39c738cd000039c738cd000e39c738cd
  | 0, 11 => 0xffffffffffffff0fc0003ff0fffffffffffffff03fffc00ffff001ffc000ff000000000000fffe00000000f03e000000
  | 0, 12 => 0xffffe07c0f10ff1c600c030ffffffffffffff000000000000fffe00000000ffc1fffff0fff03fffffff00f03e003ff0
  | 0, 13 => 0xe39c738cd000e380700c1fff1c638c0320ff1fe07c031fff1c600c7320ffffe00c0f1fff1c638c7320ff1c607c0f1
  | 0, 14 => 0xfffe0700c100fffe00000000f001ffc00000f00007c000000fc0003ff0000fc00000f0000e39c700cd000e380738cd
  | 0, 15 => 0xffffe07c0f10ffffe0000000ff00007c0000f0fc00000f00f0e380700c10f000000000000fffe07c00000fffe0000f0
  | 1, 0 => 0xffffffffc0fffffffe07ffff0fffffffffff0f0001f83f0e0ffffe3fc7f30fffffffc0ff0ffffe07ffff0fffffffffff
  | 1, 1 => 0xffffffffc0fff00fc1f800fefffffe07fffff0f00007ff0effffffffffffff0000000000f0fffff83f0efffffe3fc7f3
  | 1, 2 => 0xf001ffc00000f00038c0000001c0003ff0000fc0003ff00001c0000730f00000383f0ef00001f83f0ef00000380702
  | 1, 3 => 0xfffffe38fffffff1c7fffffffff1c638c732fff1c6000000fff00038c000ff000000000000fffe00000000f1c6000000
  | 1, 4 => 0xfff1fe3fc733fffffe38ffff00fe3838f8cdfff1c7ffffff00f1c7c738cdffffffffffffff0e39c738cdfffffe3fc7f3
  | 1, 5 => 0x1c00000000000003800fffffe3fc7f3f00e383f07c3fff1ffffc73f0001f9c7073d
  | 1, 6 => 0xe000038c0000000000000000e000000000000000000000ff1c7c0f83c000039c7380d000001f83f0e000001c0380c
  | 1, 7 => 0xff01c7c70732000039c7000d000001c738cd000001c70000000000000000000000000000000e01c038ccfffe0638f8c2
  | 1, 8 => 0xe39c0380cff0e3838c732000e39c7000d000e380038cd000e38000000000000000000000e01c738c0000001c7380c
  | 1, 9 => 0x1c0380c00000000000000f1c638c732000e380700c1000039c7000d000000000000000e39c70000000e380038c0
  | 1, 10 => 0xe39c0380c000e38000000000e01c738c0000001c7380c000001c70000000001c70000000000000000000e000038c0
  | 1, 11 => 0xffffffffff000ff9c73ffd000e39ff3fcf000fffc73fff000e39ffffff000e39c738cd000e39c70000000e380038c0
  | 1, 12 => 0xff0fffc73fffff0ffe003fff000fffc738cd000ff9c73ffdff0e39ffffffff0001ffffff000e39fff8cd000e39c73ffd
  | 1, 13 => 0xf00000000000ffffe07c0f10fffffc7c0f1000ff9c738fd0ffffe07f8f1fffe3ffff8cffff03fffc00ffffe3fffc00f
  | 1, 14 => 0x3f000000000000000000000000000000000000000fffffffffff0fffffc7f8fd0f0e39c738cd0ffffe07c0f1
  | 1, 15 => 0xf0ffff800f1000001f83f0e000001f80000000000000000000000000000000001c03f0c0ff03e07ff01000001f83f0e
  | 2, 0 => 0xf00001f8000ef00000003f0e00ffffffffff000001f83f0e000000000000000000000000000001f83f00000001f8380c
  | 2, 1 => 0x1c0380c000000000000000001c00000000000003800f000003807020f000007c0f1
  | 2, 2 => 0xf0fffe07c0f1f00000000000000001f83f00000001f8380c000001f80000000000000000000001c03f0c000000003f00
  | 2, 3 => 0xf00001f83f0ef00001f80000f00000003f00f00001c0380cf00000000000f00001f80000f00000003f00f00001c0380c
  | 2, 4 => 0xf00001ffff0ef00001f83ffef00001ff3fcfff0001f8ff3eff0001ffff0fff0001f83ffff0fffffffffff00001ffffff
  | 2, 5 => 0xff0001f83f0efff03fffc00f00f03e000000ff0ffff83fffff0001f83f0eff0ffe003fffff0001ffffffff0001f83f0e
  | 2, 6 => 0xe39c738cd000e00003fc0fff1c7f8ff3eff0001f83f0efff1c638c732fff1c7f8c732fff1c638ff32fff03fffff0f
  | 2, 7 => 0xe39c738cd000001ff0000f00e01f83fcef00001f83f0ef00001f83f0e000e39c73fcd000e39c738cd000e39c738cd
  | 2, 8 => 0xe39ff3fcdf00001ff3f0ef00001f83f0ef00001f83f0e000001c70000000000000000000e39ff38cd000e39c738cd
  | 2, 9 => 0xf00e39f83f0ef00001f83f0e000e39c738cd000001c70000000000000000000e39c738cd000e38000000000000000000
  | 2, 10 => 0xf00e39ff3fcff00001ff3f0ef00001f83f0ef00e39c738cdf00000000000000e39ff38cd000e39c73fcd
  | 2, 11 => 0xe000038c00001c0000730ff003e00000fff0001ffffff000000003ff000ffffffffff000000000000000000000000
  | 2, 12 => 0xfc0000000000fc0003f00000fc00038c0ff0fc1ffc00f000fc0000000000000000000000000003f00
  | 2, 13 => 0x3f00000000000000000e000038c0000000000000000000003f00000000000000000e000038c000f03fffc00f
  | 2, 14 => 0xff8003ffdff0fc1ffffffff0001ffffff00ffffffffff000ffe003fff000fc0003ff0000fc0000000000fc0000000
  | 2, 15 => 0xf0fc0003ff00ffffe07c0f10f00000000000ffffe07c0f10ffffe07c0f1ff0ffe003fffff0ffe003fff000ffe003ff0
  | 3, 0 => 0xfc0003ff0000fc0003ff0ffffc638fff2fff1c638c732ffffc638c732fff1c638c7320fffffffffff0ffffe07fff1
  | 3, 1 => 0xfc0003ff0000fc0003ff0000e39c73fcd000e39c738cd000e39c738cd000e39c738cd000001c70000000fc1c03ffc
  | 3, 2 => 0xff8003ffd000ff8003ff0000fc0003ff0000ff9c73fcd000ff9c738cd000e39c738cd000ff8000000000fc1c73ff0
  | 3, 3 => 0x1c70000000fc0003ff0000fc0003ff0000e39c73fcd000e39c738cd000e39c738cd000000000000000ff9c738cd
  | 3, 4 => 0xfffffc7fffd000ff9c73ffd000ff8003ff0000ff9c738cd000ff8000000000fc1c73ff0000fc0003ff0000e39c738cd
  | 3, 5 => 0xfc0003ff0000fc0003ff0f00001f83f0ef00001f83f0e000000000000f00001f83f0e000000000000000001f80000
  | 3, 6 => 0xfc0003ff0000000000000f00fc1f83f0ef00001f83f0e000fc0000000000000000000000fc1f83ff0
  | 3, 7 => 0xf00001ff3f0e000e39ff38cdf00fc1f83ffef00001f83f0ef00fc0003ff0f00001f83f0ef00000000000000fc0003ff0
  | 3, 8 => 0xf000000000000000000000f00ff9ff3ffff00001f83f0e000ff9c73ffd000ff8003ff0000ff9c738cd000ff9ff3ffd
  | 3, 9 => 0x1c70000000ffe003fff00000000000000f00000000000f001f8000000f001c70000fff000003fff
  | 3, 10 => 0xff0001ffffff00ffffffffff00f001ffc00000f00000000000f000000000000001c70000000000000000000001f80000
  | 3, 11 => 0xfffffffc0f10ff001ffc0000ffffe07c0f10f00000000000ffffe07c0f1fff03fffc00ffff03fffc00ffff001ffffff
  | 3, 12 => 0xfe01fff8c000f001ffc00000f001fff80c00f001ffc00000f001ffc000fff1c7ffc732fff1c638c7320fffffffffff
  | 3, 13 => 0xe39c738cd000e39c738cd00000000000000fe39ffc00000f001ffc00000fe39c738cd000e39c738cd00fe38000000
  | 3, 14 => 0xf001ffc00000f001ffc0000ffffffff8fd00fe39fff8cd00f001ffc00000f001ffc000000e39c738cd000e39ff38cd
  | 3, 15 => 0xf001ffc00000f001ffc000000000000000f0f001f83f0ef00001f83f0e00f00000000000000000000000f001ffff00
  | 4, 0 => 0xf0fe39ffffcff00001f83f0ef0f001ffff0ef0f001ffc000f00001f83f0ef00001ff3f0ef00001f83f0ef00000000000
  | 4, 1 => 0xfc0003ff000000000000000000000000000ffc1ffc00000f001ffc00000ffc0003ff0000fc0003ff000ffc0000000
  | 4, 2 => 0xfc0003ff0000e39c738cd0000000000000ffffffffff100ffc1fffff000f001ffc00000f001ffc000000fc0003ff0
  | 4, 3 => 0xfffe000000000001ffffff000000000000f0ffc1fffffef00001f83f0e00fff9fffffd00f001ffc000000ff9c73ffd
  | 4, 4 => 0xfffe00000000f00000000000f000000000000fc0000000000e38000000000000000000000000000000000e38000000
  | 4, 5 => 0xf000000000000fffe0000f0ffffffffc00ffff03fffc00ffffffe003fffff0ffe003fff00ffffffffff00fffe07c0f1
  | 4, 6 => 0xfffe000000fffffe38c732fff1c638c7320fffffffffff0ffffe07c0f10ffffe0000000f00000000000ffffe07c0f1
  | 4, 7 => 0xe39c738cd00000000000000ffffc7000000fffe00000000fffe0038c000fffe00000000fffe00000000ffffc0380c
  | 4, 8 => 0xfffe00000000fffe0000000fffffc7f8fd00ffffc738cd00fffe000000000ff9c738cd000e39c738cd000001c0380c
  | 4, 9 => 0xf00001f83f0ef0fffff83f0ef0fffe000000f00001f83f0ef0000000000000fffff8000000fffe00000000fffe003f00
  | 4, 10 => 0xfc0003ff0000ff8003ff0000fc0003ff0000000003f0000000000000000fffe00000000fffe000000f0ffffff3fcf
  | 4, 11 => 0xff9c73ffd000fc0003ff0000e39c738cd0ffffe07fff100fffe003ff000fffe00000000fffe000000000ff8003ff0
  | 4, 12 => 0xf001ffc00000f001ffc000000001f80000000000000000f0fffff83ffef00001f83f0e00ffffc73ffd00fffe000000
  | 4, 13 => 0xfffe00000000f001ffc000000e39c738cd0000000000000fffffffc0f100ffffffc00000fffe00000000fffe000000
  | 4, 14 => 0xfffffffff000fffe00000000f001ffc000000fc0003ff0000001f83f00f0ffffffff0ef00001f83f0e00fffffff8cd
  | 4, 15 => 0xfff03fffc00fff0ffe003fffff0001ffffffff000000000000fffffffffd00fffe000000000fc0003ff0000000000000
  | 5, 0 => 0xff0000000000ff0001c0380cff0000000000fff1c638c732fffffffffffffffffe07c0f1fffffe000000fff00007c000
  | 5, 1 => 0xff0000003f00ff0000000000ff0000000000ff0e39c738cdff0e38000000ff0001c70000ff0000000000ff0e000038c0
  | 5, 2 => 0xff0001f83f0eff0001f80000ff0000003f00ff0000000000ff0001c0380cff0000000000ff0001f80000ff0000000000
  | 5, 3 => 0xff0fc0000000ff0000000000ff0000000000ff0e39ff3fcfff0e39c738cdff0001ff3f0eff0000000000ff0001ffffff
  | 5, 4 => 0xff0fc0003ff0ff0001f83f0eff0000000000ff0000000000ff0ff9c73ffdff0ff8000000ff0001c70000ff0fc0003ff0
  | 5, 5 => 0xffffc1fffff0fff001ffff0efff001ffc000fffe39fff8cdfff001ffc000fff000000000fff000000000ff0fc1f83ffe
  | 5, 6 => 0xffffffffc000fffffe003ff0fffffff83f0effffffc738cdfffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54904b495000549003405000549002000000549003405000325a92120600301a92000600024a001206000000494950
  | 0, 1 => 0x76dadb5b560076da921206007490db49500046c0495b5000224ad81b0600224a901206001618c318440060c2184312
  | 0, 2 => 0x700000480a177000124a4a955301bb6800f5500016dc95955000124800933024a0036af330000496df93300000024a9
  | 0, 3 => 0x700001682d08111619c738cd1100014528c96660c238c73266000069cd7066000028c53007549007c0f107000005c0f1
  | 0, 4 => 0x7754916fedf97700016dedf977000124a4a9447491ffc9504400016dc9502246c0497ff0220000496df070224bf83f0e
  | 0, 5 => 0x3b09240024a90b5db40340f10b09240000a199303e92000f99026e00120f99002e00000f7776dbffffff7776dbb6b6af
  | 0, 6 => 0xb0224ad83f0eb0024a00360e111e38c338cd110a2800308daa61c6184732aa034e001626aa01460006220f092405c0f1
  | 0, 7 => 0xbb7ffedb7fffbb7db4db6df9bb0b6e0036afbb09240024a9887ffe921206880b6e001206224fc0497ff0220b400036a0
  | 0, 8 => 0xf99340680a10f903407c0f15d90352680090dd4b407c0510d90340680010d8024048001ff0b6f6dffffcc0b6f6ddb56
  | 0, 9 => 0x11103986000deea146308622eea00638c532dda00734800bcce0c638c312ccb01eb28006cca006308002cca006308002
  | 0, 10 => 0x44f491ffc95044b011b68000f0224bb0360ed0224bf81b0ed0200bb0000e111a3986308d111039c728cd111639c7184d
  | 0, 11 => 0xddf6ffffdb5fddc6e56ddb59ddb27fb6920fddb03fb6800fddb035b68009dd802524800988f6fe92120688b03e920006
  | 0, 12 => 0xed59403c0700ec18400c030ffbb7fb6b6afff892524a4a988bb7e92120666bb51b6b6a0ffb03fffedffaab03edb6df6
  | 0, 13 => 0x111c314728c9011c300700c1cee18630c0320fd1b406c031aec1c600c6320fc9a400c0b16ec18428c5300fc18405c0f1
  | 0, 14 => 0x9ddb40700c108ddb402000044d4916fc95004d49007c050224d80496df0024d800140f0111c398700cd111e380730cd
  | 0, 15 => 0xfddb407c0f10fddb40680a10fddb407c0f10fcda405c0f10f9d340780e10f89240480a10cddb407c0500addb40340f0
  | 1, 0 => 0x5fddb527c0f93fddb407e4f90ffffedfdbf70fab6edc9ba70ffdf61fc3f30ffdbe97c0f70fdffe07d2f70fddb44fc9f1
  | 1, 1 => 0xdffdbfb7c0ffd26d8bb140febfdffe07f6ffb4d6da07f65e7fddb56fedf97f892524a4a978ddb56a2d086fddb42fc5f1
  | 1, 2 => 0x44f490fbc95044e08038c1102241c0496ff02247c0495f702241c0084730f0224a38370ee0224af81f06e02042380702
  | 1, 3 => 0xeee3ce38d736eee1c679cf72eee1c638c732eee1c6308622eee18438c530ee810420842088f7de92120688e1c6100202
  | 1, 4 => 0xeff1f63ec733ffebee38f7bf55eaa838f19dffe1c77deffb99e1c7552acbeef7defbdf76ee971ce39c64eef5d63bc772
  | 1, 5 => 0x100001002008000208801004000001c00800000200403800effdf63fc7f3e13c723f07c3fff1ffbec73f3351f98e473d
  | 1, 6 => 0xe004138c0000800002080000e000010000004004108401ec38dc0f83c111239c6380d10224bd83b0e100209c0380c
  | 1, 7 => 0xaa1557c70e62111439c7084d111411c728c9001411c70840000001040000001410820000100e09c138ccccae0671b8c2
  | 1, 8 => 0x101e39c2380c661e38aad534111e3986100d111e3882308d001e38821004000820000000001e11c738c0101619c7384c
  | 1, 9 => 0x110a29c4388d110a2984308d1168e31c639b111c310720c911183986208d110821042089001e39c71844001e38c338c4
  | 1, 10 => 0x111e39c6388d111e3986308d111e31c738c9111e39c738cd111e39c738cd111c31c728c9111c31862089110e214538c9
  | 1, 11 => 0x117efbdf7bdf115ef9cf7bdd113e7bdf3bcf111e7bc73acf111e39cf79dd111e39c738cd111e39c738cd111e39c738cd
  | 1, 12 => 0xbb1f7fc73eefbb0b6f0436af991f7fc73acf331f79c73eed771e39effdfd7708216dedf9551e39eff9dd331e39cf7dfd
  | 1, 13 => 0x1f892504a0a90fdfbc87d0f50fddb5c7c8f1135fb9c778fd0fdfb447f8f1ddbe3ff7b8cfddb83fb6a08fddbe3fb6900f
  | 1, 14 => 0x200240483f002000000024000002400012000000004809001fffffdffbff1fdfbdc7f8fd1f9f3dc7b8ed1fddb507e0f9
  | 1, 15 => 0x4b2925f809a140224bf81b06402001f80900400001200000002000900000300249c83f0c2d92744ebf0120224ad83f06
  | 2, 0 => 0xd0224bb0120eb0224a90360e8076dadb5b5680224ad81b0680224a901206800000000000602241f83f00502209f8390c
  | 2, 1 => 0xa0224a90360680224ad81b0690224bd03a0e90224b90320e80224bd01a0680224ad03a06e0224ab8170687224a95d2f7
  | 2, 2 => 0xf05491236458f00001202408e0224bf83f06d0224bf83b0ec0224bf81b06c0224bb01206b0224bd83f0ea0224ad83f06
  | 2, 3 => 0xf0224bf83f0ef0224bf83f0ef0224bf83f0ef0224bf03e0ef0224bb0360ef02001f82d08f00241683f08f00209e03c0c
  | 2, 4 => 0xf4224bfdff5ef2224bf97ffef1224bfd3fcff6224bf8ff3ef5224bfcbf0ff3224bf83faff076dbfb7f5ef0224bf97f5e
  | 2, 5 => 0xfda26ffcbf0fddb27fb6920f88b27e921206fb2b6ff83faffb2b6ff83fafbb2b6e9036aff7224bfdfffff7224bfcbfaf
  | 2, 6 => 0x111e39cf39cd200e40493fc0fee3cff8ff3efea34ff8bf2eeee3ceb8d736eee1c7f8cf32eee3c678ff32fdb27ffebf0f
  | 2, 7 => 0x113e39d738cd403411ff0940f02e4bf93fcef02a4bf83f8ef0264bf93f4e311e79cf3fcd311e39c73ccd111e79c73acd
  | 2, 8 => 0x713e79ff3fcdf0365bff3f4ef0224bfc3f0ef0365bfa3f0e80365bd71a4680365a921206513e39ff39cd511e39e738cd
  | 2, 9 => 0xf03e7bfa3f0ef02a6bf83f0e913e7bd73acf913e7bd73acf912a6b94328f911e39c738cd803e7a921206802a6a901206
  | 2, 10 => 0x4480000000f13e7bff3fcff13e7bff3fcff12a6bfc3f8ff11e39e73ccdf10821242489d13e7bff3bcfb13e7bdf3fcf
  | 2, 11 => 0x4e804979d02245c0494f709944ae49495f7744816dedf9224480496df00076dadb5b56004480494950000000000000
  | 2, 12 => 0x2209000024a0004fc0495b50204fc0483f00004fc0413ac0554fc1249209004fc00012000009000000002046c0497f50
  | 2, 13 => 0x224fc0497ff0224fc0497ff0224f80497df0224d80496df0220b40483fa0220b400036a0220f00413ce022391a9224a6
  | 2, 14 => 0x334fe8497ffd774fc16dfff97709016dedf9227fdadb7ff6224fca497ff6224fc0497ff0224fc0497ff0224fc00036a0
  | 2, 15 => 0x2fcfe44dfff12fddb407e4f12f892404a4a10fdff407d2f10fddb44fc9f1bb4fee497fffbb0b6e0036afaa4fee497ff6
  | 3, 0 => 0x324fc1497ff8224fc8c97ff4eeefc679fff2eee9c638e7b2eeefc638d732eee5c679cf722ffffedffff72fdff44ffff1
  | 3, 1 => 0x224fc14d7ff0225fd0cb7ff0315ef9cf7fdd115eb9cf79dd111e39c738cd115eb9c738cd005491cf4950324fc9c97ffc
  | 3, 2 => 0x335ff8cb7ffd225ff8cb7ff4224fe0497ff0315ff9cf3fcd115ff9c73acd111f39c738cd005ff8821204225fd1cf7ff0
  | 3, 3 => 0x335db1cf6df9334fe9cd7ffd334fe14d7ff9331f79cf3fed331f79c73eed331f39c73ced3309210424a9115ff9cf7bdd
  | 3, 4 => 0x3fdffdcffffd335ff9cf7ffd335ff9cf7ffd335ff9c73eed335ff98636ad335ff1cf7ff9335ff1cf7ff9335fb9cf7dfd
  | 3, 5 => 0x624fc1697ff0226fc0d97ff0f066cbf97f5ef0224bf83f0e8066cad95b56f066cbf83f0e8066ca901206406481f94950
  | 3, 6 => 0xa26fcad97ff6a24fc0497ff0a22b4a9036a6f06fcbf83f0ef02b4bf83f0e806fca901206802b4a901206626fc1f97ff0
  | 3, 7 => 0xf076dbff7f5e517eb9ff79ddf26fcbf97ffef26fcbf97ffef24fc1697ff8f22b4bf83faef209012024a8a26fcad97ff6
  | 3, 8 => 0xf490920000008000000000f37ffbff7ffff32b6bfc3fafb37ffbdf7fffa27ffadb7ff6917ffbd73acf737ff9ff7ffd
  | 3, 9 => 0x44a001b48000449411e7884044824b24920644800124800000f490db495040f491fa090000f491d7084033f4909224a9
  | 3, 10 => 0x7780016dedf944f6dbffdb5644f491ffc95044f491ffc95044f491b6800044d491efc95044c4816dc95044a001fc8900
  | 3, 11 => 0x4ffdb5ffc9f14ffdb5ffc9f14fddb527c0f14f89252480a10ffdb497c0f1ddf4bfffc95fddb03fb6800f77f491ffedf9
  | 3, 12 => 0x44fe91fff9d044fc91ffe9d054f699fff95c54f491ffe95844f699ffd954eef5d7ffcf72eee1c73cc7324fffffffdbf7
  | 3, 13 => 0x55be39f7b8cd559e39e7b8cd55882124a08944feb9ffd95444fcb1ffc95011feb9d738cd119e39c738cd00feb8921004
  | 3, 14 => 0x64f491ffed5044f6d1ffdb505fffbdfff9fd55feb9fff9dd55feb9fff9dd55fcb1ffe9d955deb9eff9dd55be39ffb9cd
  | 3, 15 => 0xc4f6dbffdb56c4f491ffc950c4a24bb49206f0f6dbfa3f0ef0a24bf83f0e80f6da92120680a24a90120664f6d1ffff50
  | 4, 0 => 0xf5fefbffffdff5aa6bfcbf8ff4f6dbffff5ef4f491ffed58f4e6cbfdff5ef4b65bffbf4ef4a24bfcbf0ef4800124a408
  | 4, 1 => 0x66cfc16dfff066cd816dedf066890124a4a044ffd1ffdb5044fd91ffc95022ffd0db7ff022cfc0497ff000ffd0921200
  | 4, 2 => 0x77cfe16dfff9779f39e7bced77892124a4a96ffff5fffff166ffd1fffff066ffd1fffff066fd91ffedf066efc1fdfff0
  | 4, 3 => 0x88ddb4020000888924494950888924000000f6ffdbfffffef6ab4bfcbfae77fff9fffffd77fdb1ffedf977dff9effffd
  | 4, 4 => 0x88fffe92120688fffe92120688fdb492000088cfe400120088bf7e92120688bf7e92120688ab6e901206889f3c821004
  | 4, 5 => 0x8f89240480a18afffe9352f6ddffffb6920fddb93fb6800fbbfffe9236afbb8b6e0036af88fffedb5b5688fffe935256
  | 4, 6 => 0x98ffff92320eeefffebad736eee9e638c7328ffffedfdbf78ffffe97d2f78ffffe9692a78fab6e9492a78fddb407c0f1
  | 4, 7 => 0x999f3dc738cd99892504208988ffffd71a4688ffff96120688fffed33ac688fffe92328688fffed31a4698ffffd23a0e
  | 4, 8 => 0xa8fffe92360688fffeda1b069fffffd7faff99ffffd73acf99ffff96328f99dffdc73acd99bf7fd73acf99ab6fd43a8f
  | 4, 9 => 0xf9ab6ffc3f8ff8fffffa3f0ef8ffffb2360ef8ab6ff83f0ef88925202408c8fffffa1b06c8ffffb21206a8fffeda3f06
  | 4, 10 => 0xaaefeed97ff6aadffccb7ff4aacfe4497ff0aaab6ed83fa6aa89240024a088fffedb5b5688fffe921206f9ffffff3fcf
  | 4, 11 => 0xbbdffdcf7ffdbbcfe54d7ff9bb9f3dc73cedaffffedffff7aafffedb7ff6aafffedb7ff6aafffe9236a6aafffedb7ff6
  | 4, 12 => 0xccffffffdb56ccfdb5ffc950ccab6ffc9b06cc8925248000fafffffb7ffefaab6ff83faebbffffdf7fffbbffff9636af
  | 4, 13 => 0xddffffb6b28fddfdb5ffe9d9dd9f3de7b8cddd892524a089cfffffffdbf7ccffffffdb56ccffffffdb56ccffffb69206
  | 4, 14 => 0xeefffffffff6eeffffb6b6a6eefdb5ffedf0eecfe56dfff0eeab6ffcbfa6fcffffffff5efcab6ffcbf0eddfffffffbdf
  | 4, 15 => 0xffb93fb6a4afff8b6f24b6afff89256dedf9ff892524a4a9ffffffffffffffffffb6b6afffcfe56dfff9ff892524a4a9
  | 5, 0 => 0xff8d2565ace9ff8b2de4bcadff8b2da4b4adffe9e73ce7bbffddb56fedf9ffddb527e4f9ffddb526a4a9ffddb527e4f9
  | 5, 1 => 0xff8b656cbfa9ff8b6524b6a9ff89256cada9ff9f3de7bcedff9f3da6b4adff9d35e7ace9ff9d35a6a4a9ff8f2565bce9
  | 5, 2 => 0xffab6ffcbfafffab6ffcbfafffab6ffcbfafffab6ffcbfafffab6ff4beafffab6fb4b6afffa925fcada9ffa925b4a4a9
  | 5, 3 => 0xffcfe524b6a9ffcda56dedf9ffcda524a4a9ffbf7fffbfefffbf7ff7beefffbf7fffbfefffbf7fb6b6afffab6ffdffff
  | 5, 4 => 0xffefeffdffffffefeffdffffffefeffdffffffefefb4b6afffdffdeffffdffdffda6b6adffddb5efedf9ffcfe56dfff9
  | 5, 5 => 0xfffff5fffff9ffffffffffffffffffffffffffffbdfffdfdfffdb5ffedf9fffdb5ffedf9fffdb5b6a4a9ffefeffdffff
  | 5, 6 => 0xfffffffffffffffffffffffffffffffebfaffffffff7beefffffffb6b6af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 693 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 693 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 21 672 = true)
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
private theorem wjoin_576_693 : ∀ i, 576 ≤ i → i < 693 → wireDOK i = true := range_split wjoin_576_672 wcheck_672
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_693 : ∀ i, 384 ≤ i → i < 693 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_693
private theorem wjoin_0_693 : ∀ i, 0 ≤ i → i < 693 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_693
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 693 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_693 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 693 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 6 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := z4_m0_0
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
private theorem z5_c14 : span (Z 5) 14 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 462 → Z 5 i = true := span_ok z5_c14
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
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 462 → Z 5 i = true := range_split z5_m0_6 z5_b14
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 462 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 462 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 462 → Z 5 i = true := z5_m3_0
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
private theorem z6_c54 : span (Z 6) 29 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1757 → Z 6 i = true := span_ok z6_c54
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
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1757 → Z 6 i = true := range_split z6_m0_26 z6_b54
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1757 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1757 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1757 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1757 → Z 6 i = true := z6_m5_0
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
private theorem z7_c30 : span (Z 7) 7 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 967 → Z 7 i = true := span_ok z7_c30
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
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 967 → Z 7 i = true := range_split z7_m0_14 z7_b30
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 967 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 967 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 967 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 967 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744052214591488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744052214591488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744052214591488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113021__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113021__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744052214591488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744052214591488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113021__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113021__k11

theorem PEqualNP.Outside.V_meta_113021__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524426435107567502393090244608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113021__k11.Seven.upper, PEqualNP.Outside.V_meta_113021__k11.Seven.lower⟩
