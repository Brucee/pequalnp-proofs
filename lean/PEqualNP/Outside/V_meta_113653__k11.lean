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

namespace PEqualNP.Outside.V_meta_113653__k11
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
def goal_63 : Nat := 0xffffeae0fc000000ffffeae0fc000000ffffeae0fc000000ffffeae0fc000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (7, 39), (9, 41), (10, 26), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 38), (36, 52), (40, 41), (40, 56), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [5, 6, 7, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [37, 38, 39, 41, 26, 27, 43, 28, 29, 45, 30, 46, 31, 47, 48, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 26, 28, 56, 27, 29, 57, 48, 37, 41, 49, 38, 50, 39, 43, 51, 37, 38, 52, 41, 56, 43, 46, 58, 45, 46, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [38672592872997, 38581944591920, 27638503578153, 27552955246106, 27587164580124, 16673485167654, 25478168582694, 48486140156976, 48486592944668, 25353781850140, 27552805561628, 38547753606181, 16643386579497, 38591022049577, 27677359613212, 27677022627376, 25469409568304]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 75
  | 6 => 998
  | 7 => 836
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd25af0f1d1019254ca5d7b6eca2d18c8c69d9356c50eb80fc3158424c18341e5bd5515d8bcc6d318b351db3db0b68054af500badad58d6f5ab732be0aa87f783a905a175a84ab352a38cbafe9b34535c8c7bdfd88c569e9c88172dcc83ac1cfc7f131378782a69c17659f05b7477ff106ca7dc7a64be07b662531cc85fd9e9c25f6be91f5e56b73457bccbeb5526ebc8515079bc4f29cdb14a879aa74945a1b848ea7d823e400e993da3ed8c3b45ff923b0adc88381122c533162c1631eea4432ff2241128cb0d6427d74021210111c11fcacef91f44884e1f139f5215fa426f147be7a5137abb8d1040119009eeb55a08236d600524cb04030086590208b0e3
  | 5, 1 => 0xff2bccf7fe42249cfcbe428af4c6b1cdf2f2f485f2f2dc26ef8bfb7ce727e803e1528627ddfb9bfed769ce4b
  | 6, 0 => 0xf6adb3d0f3e842d0f1d4f220ec97f570e62efad0e38b01a0e23ab2d0e2208050dff27980dd920b80d8980780ce0e7820cb26ec30c4cfba40bed97cd0be3ffc30b9658c30b38ebe60b3716a109d3a31009534d29094735c209308a8508df58de08d010fd08cea77508896db00885999c0871fc6c0846951a076544d3073d06f206fc084b06b19df906a0f18c05d1bf9105d132ca05c3a1420578b830053de0eb04d91b3504c24e3a049ea0660425e619041fddb2041ed5b4032c26c102fc949b028e06ff0276de4e0268e32c025e5084025da04a01d1a7a201cfc98501b0da2c01b052b5015e878b012a192c00d2cec2008473600083fc0b0044de7a00094a57
  | 6, 1 => 0x1fa9db7a1f87832b1f87460b1f84781b1f64287e1f01a0ae1ef4fbe41eac8e6b1e59de031e19118e1dde4a661d5b138f1c72435c1c7200081c37c9811c1b380d1c1389a81aef822c1ade1e521ab036231aa6ae2c1a8473661a7543dd1a6b01df1a04909619c2bfe619801457195fc4ba1939724f1903006a18f7901a18a57000184038d517febdff17b577ad17a4fc3a178dd166172c9edc16e7c4d316c82cb9169a44a515c7d8c515ad42331584d33a15231f5a14b67c2e14800fa2147ca2171478c2a5130cc59b12be928312572066125299281237712411912a0511647fb010e1b16d10c2d2d710b44504108d6dfb10583fa81045747f10306e620f7157fb
  | 6, 2 => 0x2f7c77152f3f17542f085c782ed712c62e6976b92e672da42e63948d2e5ce8c32e4278472e30d4252dd3b0c72d15b2c82cd4fb9f2c6fcbe02c4ad57d2c3046c52bdc6d1a2bce28e12ba593ef2b2d316e2b0586a02ae09e972a5e4fbe2a25a11829e98c4a2988b0dc2986c81e293ab39029136dc028752437286fd6452860e3f227b20afd2703204026b7adad2686b2d4264d853d262c23dc25826ef3250324b1247d35e9243361de23b8b18123b7c92e23844d1823708f7423657fba235f775322ff1e5d227d760221f09a2a21c625b8215bed4a20f75b5a209e212c209296132087576820232cb22012dee12001fb171ffca32d1fddb2491fc1d7dc1faaa962
  | 6, 3 => 0x411f39114114ea4140e4399240bba6ab40af25043f6dc2573f4d2ac13ee2f4bb3e5889e93e3495853e2197f13e1787fc3d9d43143d0964093ce31c9c3c9b23ae3c998df33c0eb80e3beae5fe3b63a42e3ae911df3ae7d0a73ae393553ad0183e3a3ec4f939efcfc439d715a539d5d0ac3882791f383c03dd381b167137afc7eb37a610c037866f1137334e0e372ec033372947ae36f346ac36a75b3735bd60913574572e355a3f8f353ea5f834ecdbd434c87da2344a042034477e94343038db33a554dc3334e2be332e550833292e0733201ef3331d4d4f331a168c32b211fe32931cd8321213ce315a4b08315627e83146f45730cbe07c305a5ddd3058c065
  | 6, 4 => 0x52e5fe1d52d83cd95290449e5205b3f851d9883e51c3ae41518c985251042cd050f3d63550ec5f4450c3a06450bd7cb6505e8cc2501631724fe0b0b34fbb12c84fa863c04fa25b594f9097724f6cd6a04ea54b154e24dc4f4e11a42f4def34be4dddbd3a4d5425494d4ed8184d0522bd4ce105324c90df3d4c0777b84bc75c214b86fea84b367c5a4b31b3d74aef72714ae52d904a5bf59449d4a19249aa6efd49363034490a157348dc2ce34827a5e4479c82204768e364476695b3475281cd46e95f6c46e501f346c276fb46ade5e54656d15945c07746455665ca44a77b0d44920245447fdc734471ded4444ca6ac43f18ef8432d97ad42afd5434213ee9c
  | 6, 5 => 0x64678459643bdc2a6403955063cc1f8063a95cdc63a192d26371a4396354f8426343286f62d7517862c92c536269df1162697a54624a9f34624a6bf4615ffae8614757af61466fcf61313ef8612fbfda6114a115604a91e86023d3335ff46bb55ff120485fce5da45fc9a70c5fb4ab965f686caa5dc0b3195d9d2f0e5d06d9565c6f92b05c22b63d5b6021595b419de15b0f21b05abdb0d15aae4c025a9fccc95a3ab9d05a1a9878598f40cb592bda1e591381dd58c3bd3f58732acb5770157456cf1f1956b8adc25672e7af55b48776557ba2615545d1d3550abdec54d31b005485cacc546fa0ed5448f6175415a57f53ea0d6b53d9e845539b2a7152f41fe1
  | 6, 6 => 0x7601fb9d75f1962675e3984675b1bfe57546442574fd45bd749da2637237ac4e722597be7206a3bd71a325ef715b5fcd70e8ab197094df4c70778bd6704b9525701b844b6ffa79d46fde726c6fc9baf06fbb97076f8047b06ea524106e75901b6e67fb316e3f9ba66d327b946cba84516c6352d66c138ede6c08eb346bec80e66bdd55766b6be00d6b00f3086ae811116a937e0a6a7784b66a77798b6a5b304c695fe4d2692d3cc668d60ea46814ae6b679aee0e6734239e671e27a766d0fe6c6659dae1664c1a9c6632b3ca662d86e86628f90d65ccf43a65acf12965ab14d86581a1616564cbee65382343652973c364dfbe9564cf1649648dba396486675a
  | 6, 7 => 0x85add12885a6dfa28587a68e84f622e584bd147584a4658f848e1e57846abfbb8459391a83d3186083cd53da83b2c971833ea17782e5648582b5cbb582b2b9ec82b13dda82435bd381f8d22381f7e2f181e036f7818f83b581831c858115ff0681029ce380d625bd808bda1d804b21bb802683fb7f8ce1837f26fb997e685c9b7de4a6ad7dce46727dc42c327d7629697d36d36a7cef36237c696c817c3def1e7c1be95c7ae098ff7aa4dedb7a3223ef7a2ddffc79fd4a7279dcfad579baccb279283445791436eb79025e3078eaae9c78c8c111788e6d4977c9e2ae77c33c6177b8fdbf7785fd2877629181775fc3917730f7cf76e3448f76178598760d33a8
  | 6, 8 => 0x949861fc94649efa945f04c8945ed843944c28d993957d8f938889679387f313930eec5892f45d1992e3794a92d70566926bdd13923b4d439211fbaf91d02bb9915b5115915639819144d80e913376dd90f4a3c290dff35d90a217fc90571a8c90539ba68f867e048f5b1dec8f4780bc8ef934e88ebfe1518ead54228e03bf888dd4abe98db529bc8cc53a928c7c4eab8c6e553a8c66b7398c22ca0a8bcca44d8af03ffe8ae92c2b8a90f3578a27aab289e2b31789b7e9ab8950959a8921a23c88b86f8e88a54dd588659a438847cad287b7621e878245b787613c02875f26c0875c9fc48759805b87409c61871a62ca86ee53f286b25e3c85e4d3c685d58be5
  | 6, 9 => 0xa69dbdd1a65cca5ba659fc6ba6402e78a60e9a5ba5f1f7dda53f627da52d92a2a46cdf88a3a2a797a3501cc8a34e9104a2875fbea2822732a25f8e54a258083ca22be5fda210f606a138dcc6a137312ea0c89a53a05598a79f90bdbe9f8abb5c9f5d440c9f15bd259ebdaad29eb5cfe19eaceaa39e7a808a9e687bc49de4668c9d704a089d6fc8f59d5ddd8e9ce920829ccb56669c64f7779c3e1d799b3834b999ef3a1299e249eb996f2f4d9941429c993d5a9198f4454498594b849838bfd697eb23e5979724659791d83897707cc79758a7fa972b49bc970ee74596f8976096a22b22969ade5895a1d7949569885d956870619545b3bd95367d1f94e88503
  | 6, 10 => 0xb5ac9716b5a724e5b587f407b53933beb51561aeb5058be7b4de47eeb4a9ac4fb4124c57b3487eb5b33b6ccfb2f9fbd7b2e55436b2cad819b1d4294db1acf4cfb18b9d34b184f7d2b1072594b0819fafb04949e8b043c4f8b03a8612b02599dbb01037e0afe7dc87af455a95aeffabe2ae761a3eae1a46bfadd15b64ad84b975ad7dd02fad5e3b4dacf202e9ac4a9aa3ac44923cac0ec2d1abcfc589ab6263abab326613ab31f666aad92bafaacf6b57aabbbd70a9f65c2ca9f38682a93f0c6fa91c932fa8e18891a8b72938a8860ce2a7af5e17a791a954a7876473a76714d6a74832bda7402b2ea7362f47a72b1c00a719dc19a6fe2c77a6d91a4fa6b33699
  | 6, 11 => 0xc52444d2c4f8b4ddc4e4b0cdc4cec32ec4bce472c4914adcc4573584c444b9b7c3eeda54c3d57869c33b7b66c2e50f28c2e24138c2d4eaadc25d03a1c183ea12c107291bc0c6fdd0c013db1cc003e921bfe4b16abfd040cabe4b7f02be251f1ebe1a6529bdd1f6bdbd50df20bd1e8435bd0ea93fbcdfff23bcbad3a3bca2df68bc6ef27cbc51f8d3bc254964bb9e01f2bb678bc3bb1e73e5bb1d02e4bb0ab1c1bae1668cba44c94eba3f65f1b9f80dc2b9cd3d68b9cb3344b92ed3b3b8f060e6b8d98466b8a86948b8a0601eb84b0256b8391510b7ed4b8fb7e9bb8ab7d870d8b7cc6bbeb7bdb280b7b29f24b74203acb709cdf7b6c44d14b6149ba4b6043ba0
  | 6, 12 => 0xd5620d4dd48eede0d46c1991d3ca4879d38a77c7d3011eefd2ce36d3d2b9bc7bd2a19f05d29ce071d27b0670d2534c70d234dbe3d1d895e8d1252fefd123383dd102c2cfd0fec72ed0ef8261d0747275d069b8bfd046bf35d01d21abce7d85b8ce2d2e4bcdfd96b0cda837f7cd380d04cc5fb16fcc5a1f5acbf93cb1cbcd9f62cb6d6a53cb386321cb222afccaf4afa6ca30b0e2ca0f04f8c92249cbc8ff8727c8fd91fbc8f46d55c8e972ecc8e55ee7c8d75c1bc8d6c0e0c8ce6585c8816e5ec861adecc83b68bac83637e1c7f3b449c7af3e81c71c2625c719b06ec6afe9e5c660faa0c65e3ff9c606effbc5a0bc33c59c8622c5938cacc54edd83c53a2607
  | 6, 13 => 0xe571b7b9e55cd9d3e546899ce507d126e5004e88e4b7ebd3e405556de37aaf6be3451700e33301d0e32e73f5e3120e08e29091b2e257233ae235a5a9e21c3aa4e1bf96cce1a8fb4ae1933521e12b4448e11ef245e1091038e0f78d89e07e4a0ce0015e6edf9b51d0df580298df5374bddf332520df0a453fde2b48bdde0a3a45ddb835e9dd7a362cdd2e1100dca9a128dc8c2deedc6cf637dc3b3906db6c606cdb15c103dae18d5dda80909dda5e0d86da537008d9c9a431d8f6c28dd8e398f2d8da3da0d8af0c8ed8997d34d84718c9d801cf71d7ecf578d7b0afd5d7a547b1d775e161d75cce08d70c055fd6e942bbd6c76f17d694bbb3d643a811d5c70b38
  | 6, 14 => 0xf719df12f6d32e34f6cbef38f6561caff58341b2f582fd0ff5392904f50128d5f4e4012df48d1ed8f3dafe7ff3521ca4f2ef1263f2ecd598f2e9132ef2a9ca3cf296c63cf1385405f118a607f0c0b67ef0354225f02f1c02f026f925efeea7d8efd04255ef924ed6ef370ff6ef0e13f6ee70bfd5ee484ac1ee086729edaed38ded7399e7ed1ce0b4ecf0a546ece3ed54eba47f2aeb955f74eb735b7feb70c905eb6d7619ead0603ceaa23a4dea87845bea58f01aea18acbfe9eff5dce957ad7ee945fffbe924f584e908ee1ce8ee5800e8e2d05ee83d2b9ce832a85be7aa6fc9e7879311e6c6a498e6a3e1f4e689cb6ce632b7aee5c296c6e59f57d4e598f35b
  | 6, 15 => 0xffe9bb3bffe1985effcd5bcdffbed04cffacf1c7ff982a3aff6cf4caff63f199ff62afe9ff549f7cfee8feb7fed977edfebdea76fe94fe9dfe3526a8fe22bd51fe1b79eefe08e54afcf7cf8afcd77fedfc7258b5fc564cc2fc194883fbcd3572fb7326b3fb3bb51ffb2b683efb07ce0cfac1ce00fa407ab6f9276cabf923d1ecf8ce71c0f7f7cad5f777e805f7759eb3f73098f3f71b9671
  | 7, 0 => 0x11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a376628092efea2090f95ba089f33cb0889bb03086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc883068b880005fd5b9805c16e280580a2f7053de0eb04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee50298d1d7027df79d024753ff0238f22e0143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee00472e2600276699
  | 7, 1 => 0x25d677f72527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca23c76841233e2fb2228477082264100421bd913e21929846216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e50d50c1e268b4a1dc4750a1d96888e1d2c03951ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac2518fbccf418723762184038d516beacff16be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea145efc6a145da40e13d3d5aa13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee
  | 7, 2 => 0x3726a6e33635668a35ee7aef35a0434c35847f2a3542839334ee3c5033efb1fa33cfe40333c0338b33ab47e9337bd49d33201ef3331a168c32f0feb8328c7aad3237c45431fb38f831b123d5317830773155c7bc30f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a86726e9630d26c4925a269d98d625f1c52f
  | 7, 3 => 0x490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b008470a126f46e95f6c46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c4435117054318d0d442d74538425fb333422a5d574203767241f7bc0441d1bbf641b38e97416bc30e4114ea4140cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3beae5fe3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b39084ce838ed936338a530ae3882791f3800e7bd37f376e33747a33c3728610b
  | 7, 4 => 0x5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c3598f40cb592c740558f343c758c48c98584e7c465800af935795b1c456e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d53a382e35283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064e0075444def34be4dbd02604cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c
  | 7, 5 => 0x7202970771c040997189da48717442d67147ddb0709395f4704d82d870300dc96fde726c6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d508f746d2c97716bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed567e78b16672bcafc6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62a9da606222d9da61e3275261ae995461959945613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5ee98ae25ecc520e5ea5d7675e6e6bde5e3d3ec55e099f4d5df407db
  | 7, 6 => 0x84a986b684941f588438049883cd53da83b40fc9831a15d582c5682982859975823479d081e036f781c9af7b81a360e581752d298115ff0680a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d978247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f9198753e177d73ca491a73c9d6b4734110bf7333f1ae7306f3a57220167d720dae27
  | 7, 7 => 0x99eeea2499e249eb99a208f7997ef51b9949cbf999330d2b98c0fff49847b04f983672d69831b2f1978f8c239716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df01926bdd13922d4f2d9224dfdb904ea41b901a8c90900c538b8f8d1c798f4780bc8e2d73338dc45a808d69d10f8d13ca228ca504ad8c2ce74c8c2983ba8bbdd7668b9539878b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87d0b47b871e73af871cce66871a62ca868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a91
  | 7, 8 => 0xaec04cbbae9f33ceae7dab5fadeb8e97adbee75dad8192d2ad78ba00acfc9db3acfa5fb3abd1ce00abadfb45aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6efb4ada6b33699a65cca5ba659fc6ba5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa39bc60fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fb13b5a9fa82ea49f58456f9f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c296cd39c172ec79afd85b69ab8b7ce9a14481b
  | 7, 9 => 0xc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc05c9a54c0162ac8c003e921bf8b44f0bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658b665dce9b645ef01b6245d62b6149ba4b5ac9716b511a1d5b43a8cbdb4368c92b32ec8b4b151fdb6b0d55eebb01eb719b01037e0afa94676af455a95
  | 7, 10 => 0xd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d29ce071d1fce127d1f178f1d14559c6d04b8feecfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccd974070cd5739facd44cd80cc576b08cc35c40ccbc63ce5cba5222acb54035dcb222afccafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c8f26b4cc8e972ecc85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5906acac5622e4dc54ce7a6c54bd80d
  | 7, 11 => 0xeaddbe6fea18acbfe9e711a8e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e758e99fe6cbbc2ce6c6a498e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e235a5a9e1933521e16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dab80af6da86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1
  | 7, 12 => 0xff7b92f2ff63f199fea9ff6bfd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af672b767f65560c0f62e76c6f5ef3d0af5013eedf50128d5f500897ef4b826c9f48b452bf2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec8750edebfb57f7eafad8feeae4bbcb
  | 7, 13 => 0xffe9bb3bffd2a1d6ffc22430ffbd0a64
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000000000005555ffffffff0000555555555555000055550000ffff000055550000555500005555000000000000333333333333
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x33003300330033000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff00
  | 0, 5 => 0xf000f000f000f000cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa0077007700770077005555550055555500550055555555550055005500550055
  | 0, 6 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00aa00ff00aa00ff000000ff0000
  | 0, 7 => 0x5055555050555550505050505050505030333330303333303030f0f03030f0f030303030303030300ffffff00ffffff00ffff0000ffff0000ff55ff00ff55ff
  | 0, 8 => 0xf0f0f0f000000000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a
  | 0, 9 => 0xf0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f00
  | 0, 10 => 0x151515151515151513131313131313131111555511115555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 11 => 0x3333000033330000333033303330333033003300330033003030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa2222222222222222
  | 0, 12 => 0x33333333cccccccc3333333333ff33ff333333333333ffff33333333333333333333333333330000333333333300330033333333000000003333303033333030
  | 0, 13 => 0x33ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f33333333ffffffff
  | 0, 14 => 0x5550555055505550550055005500550050505050505050504c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 0, 15 => 0x55555555555555555555555555550000555555555500550055555555505050505555555544444444555555550000000055555050555550505555000055550000
  | 1, 0 => 0x5555aaaa5555aaaa555577775555777755555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff
  | 1, 1 => 0x66666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff
  | 1, 2 => 0x99999999999999998888aaaa8888aaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 3 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 4 => 0xaaa0aaa000000000aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00aa00aa00aa00aa0000000000
  | 1, 5 => 0xaaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0
  | 1, 6 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0
  | 1, 7 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555
  | 1, 8 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8
  | 1, 9 => 0xaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 10 => 0xaaffaaffaaffaaffaaffaaaaaaffaaaaaaeeaaeeaaeeaaeeaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaa
  | 1, 11 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaab3b3b3b3b3b3b3b3afafafafafafafafafafaaaaafafaaaa
  | 1, 12 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 1, 13 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc00cccccc00cccc
  | 1, 14 => 0xccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 1, 15 => 0xcccccccccc000000ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0c0c0c0ccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00
  | 2, 0 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00
  | 2, 1 => 0xcccfcccfcccfcccfccccffffccccffffcccceeeecccceeeecccccfcfcccccfcfccccccccffffffffccccccccfcfcfcfcccccccccccffccffccccccccccccffff
  | 2, 2 => 0xdddd5555dddd5555d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcf0f0fcfcf0f0fccffccffccffccffccffccccccffcccccceecceecceeccee
  | 2, 3 => 0xeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 4 => 0xeecceecccccccccceeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccceccceccceccceccc
  | 2, 5 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eecceecceecceecc
  | 2, 6 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeececececeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeaeaeeeeeaeaeeeeeaeaccccc0c0
  | 2, 7 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000f000f00000000000
  | 2, 8 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000
  | 2, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f030303030
  | 2, 10 => 0xf0f0f0f0fffffffff0f0f0f0fcfcfcfcf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 2, 11 => 0xf5f5f5f555555555f5f55555f5f55555f3f3f3f3f3f3f3f3f3f33333f3f33333f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0f0f0fffff0f0ffff
  | 2, 12 => 0xfaf0faf0f0f0f0f0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5
  | 2, 13 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf0faf0faf0faf0
  | 2, 14 => 0xfcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 2, 15 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0
  | 3, 0 => 0xff00000000000000fefefefefefefefefefeaaaafefeaaaafe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 1 => 0xff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff000f00ff000f00ff0000ffff0000ffff000000ff000000
  | 3, 2 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00
  | 3, 3 => 0xff00fff0ff00fff0ff00ff55ff00ff55ff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 4 => 0xffa0ffa0ff00ff00ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff00ff00ff555555ff555555ff33ff33ff33ff33ff0fff0fff0fff0fff00ffffff00ffff
  | 3, 5 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 3, 6 => 0xffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 7 => 0xffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffcccccc
  | 3, 8 => 0xfff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0ff000000fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff0aaa0ff00aa00fff00000fff00000ffeeffeeffeeffee
  | 3, 9 => 0xfffcfffcfffcfffcfffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00
  | 3, 10 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 11 => 0xffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 3, 12 => 0xffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff3333ffff3333ffff333333333333ffff0f0fffff0f0f
  | 3, 13 => 0xffffaaaa00000000ffffaaa0ffffaaa0ffffaaa0ffff0000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888
  | 3, 14 => 0xffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaa
  | 3, 15 => 0xffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888
  | 4, 0 => 0xffffeeee00000000ffffeaeaffffeaeaffffeaea00000000ffffccccffffccccffffccccffff0000ffffccccfcfcccccffffccccccccccccffffcccc00000000
  | 4, 1 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeeecccccccc
  | 4, 2 => 0xffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafa00000000
  | 4, 3 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ff00ff00fffffff000000000ffffffccffffffcc
  | 4, 4 => 0xffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333
  | 4, 5 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 6 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 7 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7c5da66d533e961c8399b5f0c95871da54cc91b961c66d5341cae5871da66d5323d61c7693b41cc95871da66d5325d61c7699b5fd1f5871fd66d8332561c7a59b5cd07582df766d5341d61c7b59b54d075871da66d534c161c7699b41c9d5871da66d072355da6495341cc95
  | 5, 0, 1 => 0x81dda6315341d59b54d073242358715341cc90e561c831f766d0758718954d0732561c66d533246b5871f766d6f41d5d67255341cc95871da41cc914561c66d5341c875871da66d674d161c7699b5a1235871eb6c95341d61c7698c5f5535871da6315348d61c7ad9b54d345
  | 5, 0, 2 => 0x871da54ce932561c7699b38cc95872147dd5341d5f37699b51907581dda66d533d161c7699b5e51f5871da6314441d5d065d4f41cc95871da66d614d96057699b54d0757699b54d072115d66454c41cc95871ee6215341d61c769393b8aa58719b505073255da66d53324675
  | 5, 0, 3 => 0x871da7095341d61c7595341caa5872087698c54d61c80d9b5fcc95839ef66d5341d61c7699b3247057699b54d072e161c7698c54d3457bdda66d5041d61c83d9b5b1075841da66d4241d5da54d073243657699b54cfc32561c7699b5fd3157459b54d0732561c859ac54d075
  | 5, 0, 4 => 0x21c7698b54d3457bdda66d5340d5da66d4741cc957bdda66d4f41d5da66d073244d5871da54d0722d5ef7699b54d0458719b54cf232561c7695341ca55871f76b95341d61c66d073244f5
  | 6, 0, 0 => 0x21c831fb7699b41d800871da66d8350cc960021c7699b54d072ed8008c20b7699b41cc960021c7a59b54d072cd800899da66d532cc6460021c6f95339cc9085800871da66d5341ca960021c7699b5a95341d800871fb66d532b46460021c769ad54d072858007695341cc90d00a60021c83df766d5341d8008719b54ce83242160021c7ed9b54c64085800871da66d5341cbe6
  | 6, 0, 1 => 0x2347699154d07325800871da66d3e41cc960021c7699b41cc5129800871fb7699b54d0360021c7699b5f1531fd800871da66d7f3e8c960021c8518854d07325800871da66d5341caa60021c7699b59d072cd800871fb769cb54d0760021c7699b55907325800871da66d532146460021c7edda54c640d1800871da66d534d07f60021c805da66cc9129800871da66d534c4f66
  | 6, 0, 2 => 0x21c66d072cc4a085800871da66d6241cc960021c7699b54d07045800871e67699b54cf360021c7edda66d4c41d8008e2147415341cc960021c805fb7699b54d800871da66d5341cb560021c7699b54d073598008719b54d073242060021c83dda66d7c32580066d5341c2105c0a60021c66d533d8c9085800871da66d53370c960021c7699b54d07355800871da66d534c5076
  | 6, 0, 3 => 0x21c7699b41cc90f1800872167595341cc960021c7699b54c7f191800871da6395341cc960021c769c466d073258008721654d073243a6001da54d07348a2029800841fb7699b54d0760021c7699b54d0715d800871da54d0735c2c60021c66d7441c9b085800871da66d534ad0760021c66d5341cc9085800871da54cf63243460021c7c1da66d53191800871da66d534b1076
  | 6, 0, 4 => 0x1e67699b54d070298008719b5fd073242160021c7698c54d07049800871da66d53424c960021c7999b54d071e1a1c7699b54d073242b70021c769aa66d5341d800871da5d10726c3460021c7699b54d1f39d800872147695341cb360021c7699b54d1b41d800871da54d07324346001da6cd5341ca1029800871f87699b54d0760021c769cc4e5072a9800871da41cb3128346
  | 6, 0, 5 => 0x21c66d5341c2105d800871da66d83464c960021c7699b54d07271800871cc4e5073242160021c83dfb66d4041d800871da66d5341c9660021c7697f41cc90d1800871eb66d5341cc960021c66d6d54d070858008e1f07419b54d0760021c7699754cc9191800871da69d5341cb360021c7699854d07325800871e066d073244660021c7599b41cc9129800871da66d5341c416
  | 6, 0, 6 => 0x1da66d5341cd0029a1c7699b54d072a83470022b7699b54cfa2cd800871da66d53308646871da7159b54d07325c00871fb7599b54d0760021c7696d54d070d18007699b54d073480a6002077edda66d5341d800871da6a15341ca160019b41cc912821029800871da66d003244a6002237699b54d072cd800871da66d534b8b36002387419b54d071fd800885da66d5341c7a6
  | 6, 0, 7 => 0x21c7699b54d071ed8008e1d065d5341cc960021c6315341cc90858007ed9b54d070840a60021c7edda66d53401800871fd66d5341cc960021c7699b54cbf191800851da54d073240a6871fb7698c54d071fdc007699b54d072f00a60021c7695341cd2289800769073244a0d00a60021c7699b5f146325800871da66d071281260021c869da54d07325800871da54d070d0176
  | 6, 0, 8 => 0x21c7699b54d072e5800871da66d6741cc96002307edda66d4641d800871da66d072a84a60021c7699b54507325800871f766d5341cad6001fb66d5341cad029a1c7699b54d233247f70021c7695341cc9115800871da66d4441cc960021c769b354d07285800871e966d5341cc960021c7699a54d07325800871f766d5341c216001fc7699b54d070298008720d7699b41cc96
  | 6, 0, 9 => 0x21c7699b54d272cd800871da65d5341cb360021c7699b54d071f1800871da66d5341c776001da66d5341cd2015800871da66d5341cc460021c7699b54d072d1800871da66d5341ccc60021c7699b54d0736d800871e67699b54d0760021c7ddda54d070d1800871da66d533cc7f6002347699141cc9129800871da66d533b8b36001da66d5341c850298007edda54d070d00a6
  | 6, 0, 10 => 0x21c7699b53507325800871da66d5341cd060021c7699b1fc641298007c1da66d5341c0a60021c7699b6155341d800871da66d5341cd860021c7c9da66d5341d800871da66d5341cd26001da66d5741cc901d8008d1fb7699154d0760021c7699b53d033258008719b41cc91282160021c7699b54d35325800871da66d533745860021c66d5341c7a085800871d66455341cc96
  | 6, 0, 11 => 0x21c7f1da66d5341d800871fb66d5341c21600234769c954d07325800871ef66d5341c2160021c7699b54cc9181800872147695341cc960021c7695341cc90d58007699b54d071fc0a60021c7b9da66d5341d800871da6415341cc960021c7699b54d072f1800871da41cc91283460021c769cb4e507325800872166215341c7f60021c7695341c7a0d18007699b54d342cc0a6
  | 6, 0, 12 => 0x21c7699b54cc9159800871da6f95339c7f60021c7699b54cc9195800871da69d5341cc960021c7699b54d072158008720c805da66cc960021c7edda54d070d1800871ef7695341c3460021c7699b54d36249800871da689533245d6001da66d533b8c9029800871fb7698e54d0760021c769ac66d5341d800899da66d5341cb360021c7699b53d07315800871fb66d5341cad6
  | 6, 0, 13 => 0x871da72d5341cc91fdc008720f7519b41cc960021c769ad66d531918007699b54cb31900a6001dc66d5341cc90258007699b41cd21280a60021c7699b54d2e3258008d1da54d073243760021c769cb531073258007699b54d072cc7a60021c77dda66d073258007699754d073240a60021c66d071282105d800871f57699b54d0760021c54d071fc34085800871fb6a59b54d076
  | 6, 0, 14 => 0x21c7699b54d36241800871da66d53434c960021c7699b54d342cd800871da66d534d0a060021c769ab66d5341d800871f07699b54d0760021c769b554ce73258008e5ef7699b54d0760021c7699b54d071658007699b54d073080a60021c7699b54cf61fd800871da66d5340cc560022b7699b54cfa3258008720f66d7a41cc960021c7695b41cc90bd800871fb7699854d076
  | 6, 0, 15 => 0x1da66d533e8c900d800871da66d533b8c960021c7699b54d1f191800871e67699b41c4a60021c80d9b54cf13258008e1d066d53324646001d066d5341cc9001800871da72d533b4c960021c7699b54cc910d8007699b54d072fc0a60021c7699b54cc9041800871da66d5341c7f60021c7699b5f1532cd8008720454cf13243460021c7699b54d2d191800871da6cd072844a6
  | 6, 1, 0 => 0x21c7699b54cb3191800871da66d533d4c960021c7659b54d07325800871da66d073484a60021c7699b5d1534d1800871da66d53368c960021c7699b54d27325800871da65d5341cc960021c7419754d07325800871da6c95341ca060021c7699b5fd071fd8008719b54d233242160021c7699b52d07325800871fb6315341cad60021c7edda66d4441d800871fb6315341c216
  | 6, 1, 1 => 0x1da66d7c54cc9029800871d666d4c41cc960021c769ae54d072cd80087214769073244a6001da66d071fc4a029800871da66d072f04a6001da66d534d0c9029800871da66d5341cc260021c7699b54d07225800871da7313941c7f60021c66d53438c9065800871da54d233243460021c7699b54d0d05d800871da66d073604a60021c809da66d53325800871da66d7341c9a6
  | 6, 1, 2 => 0x21c7699b41c85129800871fb769071283460021c7699b54cc91a5800871da66d5341cc360021c7698454d07325800871da66d533fcc9600230769cb51907325800871da66d5341cbf60021c7699b44d07325800899da66d072cc4a60021c7699b54c9514d800871da66d5541cc960021c7ed9b41cad129800871da66d53420c960021c769cc4e4ee325800871fb66d07128216
  | 6, 1, 3 => 0x21c8598854cc91918008b5da66d5341cc960021c7699b54d20325800871da66d5341cba60021c66d83384c9085800871fe7699b60cc960021c7699b54d07169800871d866d5341cc960021c851fb7695341d800871da6315341c7f6002387419b54d072cd800871fb7699054d0760021c769cb54d072a5800871da66d4c400c960022b871da66d5347d800871da66d5341cd46
  | 6, 1, 4 => 0x21c7694f41cc90d1800871da66d5c54cc96001da6b59b54d07029800871da60ce13243460021c7699b54d070b5800871da66d6e54d0760022b7699b3e8c91298007699b54cc91900a60021c859ad6215341d800895da66d5341cb36001da66d534d8950298008adda66d533246860021c7699b54d232858008719b54cf13240f60021c7ede666d5341d8008719b53d07324216
  | 6, 1, 5 => 0x21c66d5340cc90858007699b54d2d41c0a60021c72d5341cc9085800871da66d7c54cc960022b7edda66d533e980087153324640d0216871da66d5341caa1fdc00871da66d071fc4a6002347699153107325800871da6315341c9b60021c7699b54d343258008720c66d07324216002287699b54d07325800871da6595341cc960021c7699b4d0b3129800871f07699b41c4a6
  | 6, 1, 6 => 0x21c7599b54d00325800871da6795341cc960021c7ed9b54d07221800871da65d073244a6871da7258854d07325c00871da54d03324346001da66d5347d07029800871da66d833247160021c66d4c41cc90858008720166d533242160021c7699b54d070fd800871da6f9533246f60021c7699b54c851cd800871da66d6554d0760021c7699b3b8c91298008720c76907324346
  | 6, 1, 7 => 0x21c7d9da66d5341d800872166215341cb360021c7699b54d36255800871da531073243460021c805da54cc90d1800871fb7699b54cee60021c7699b2cc64129800871da66d5345d0760021c66d5341cc5085800871da66d153244260021c7699b54cec325800871fb66d534a50760021c821da66d53325800871da66d483246460021c7699b5a10726d8008c1da66d073244e6
  | 6, 1, 8 => 0x21c84d8854d07325800871da66d5341c8360021c7699b41cc2129800871da6b59b54d076001da66d5341cb3029a1c7699b54d072a88970021c7699b54cc9189a1c7695341cc92847670021c66d4041cc9035800871da66d7426c6460021c7695941cc90d1800871da66d7c5b55360021c7699b54d070598007699b54d072cc0460021c7699b54cc9191800872117699b509076
  | 6, 1, 9 => 0x21c7699b54d2d41d8008d1d66455341cc960021c769be54ce72cd800871da66d7f3246460021c8119b54cf11fd8007699b54d0733c0a60021c7699b41cbf129800871da66d4e41cc960021c7699b54d071f9800871da66d53444c960021c769ae54d07325800871da66d532dc6460021c7699b54d05325800871fb7699754d0760021c7695341cc50d1800871da66d534a9076
  | 6, 1, 10 => 0x21c7699b54c6405d800871da67d5341cc960021c7699b54d1f41d800871da6915341c7f60021c7699b54ca4191800871da731393246460021c769bf66d5341d800871da66d6d54c646002387419b54d073258008b9da66d4641cc960021c7699b54d0704d800871f77699b54d3460021c791da66d5341d8008715341cb30d02160021c7695341cc90cda1c7699b54d07324297
  | 6, 1, 11 => 0x21c66d53400c9085800871da6655341cc960021c7699b54d072cd800871da66d5348c7f60021c7699b4e907325800871d654d073243460021c66d5341ca3085800871da66d7f4b5076002166215341cc90298008720f501073243460021c7699b54cf62cd8007699b324641280a60021c7699b54d072ad800899ef7699b54d076002297699b54cfa3258008d1da64553400c96
  | 6, 1, 12 => 0x21c7699b54cf33258008719b54d070841260021c769ad6315341d800769be54ce73240a60021c769cd66d5341d8008c19b519073242160021c7699b5f0c9129800871da66d5341cc160021c7ddda66d531918007695341cc92880a60021c7698c54cc91918007edda66d531900a6001da66d4641cc9009800871d766d5341cc960021c7699b4d0c9129800871da66d533243d6
  | 6, 1, 13 => 0x21c7699b54d070a9800871fb7699b5f15360021c7699b54d0c32580082dda66d5341cb360021c8119b54cc91b1800871da54d070d0126002307694641cc90d1800871da66d7f41cb360021c7edda66d534d180087214831da41cc96001ef7699b54d073e9800871da66d5341ccf60021c66d5341cad04980054d07324340840a60021c76953400c90d18007699154d07324016
  | 6, 1, 14 => 0x1da66d072cc4a029800871da54d072a83460021c7699b54d2541d800871da66d5341c8260021c8598854d07325800871da66d53440c960021c8520176953325800871da66cc91904a60021c66d5341cd305d800871da7313941cb360021c7699b4d895129800871da66d531e8646002346455341cc90858007699b54cf63240a60021c7699b54cb31518008719b54d072a8216
  | 6, 1, 15 => 0x1da66d5341cd1029800871da66d6b54d0760021c7699b5ed53325800872087edda66d5360023866d5341cc90918007699b5d10726c0a60021c821ef7699b54d800871da54d073543460021c7699b53d071fd800871fb7699e54d076001da66d5341cc9029800871da66d533247460021c7699b60ce11fd80087dda66d073244760021c769ad66d07129800871da54d07324386
  | 6, 2, 0 => 0x21c7698c54d072cd800871da6f95339cc960021c7699b4b5071298008719b54c7f1902160021c7695a54d07325800871da66d5341c7d60021c831f07699b41d800871da66d073244960021c7699b384c90ed800871da66d533a0c960021c7695341cc9289800871fb7699b54c6460021e7695341cc90c9800871ef7699b54c6460021c7695341cb50d1800871da54d07358346
  | 6, 2, 1 => 0x21c7699b54d031fd8007699b5b55341c0a60021c769cb54d071fd800871da66d5347cf160021c7699b54d34251800871da66d1f41c4a60021c769531fc640d18008720474d9b54cc96002387419b41cc9129800871da65d4f41cc960021c831da66d071fd8007699b5fd073240a60021c769b454d073258008715341cc90d02160021c7699b5fce1325800871da66d5341ccb6
  | 6, 2, 2 => 0x871da66d534d0b31fdc00871da66d4c41c7f60021c7699b52107325800872017699b54c7f6002387edd066d5341d8008719b54d07270216002387bdda66d5341d8008719b54d07258216871da66d5341cc9229c00871da66d53450c96001da66d5341c17029800871da66d533d8c960021c7699b54d362f1800769cc4e5073240a60021c7699b60ce0325800872017c1da66d536
  | 6, 2, 3 => 0x21c769b766d53325800871da65d5340cc960021c7699b5d10726d8008720f66d073245060021c7699b5795341d80066d5341cd20840a60021c769cc41cc9149800871da66d5341cc960021c66d5341cc9089800871d654d07324a160021c769a141cc9111800872147595341cc960021c7699b41cb3129800871da66d7441c8e60021c78dda66d5341d800871da54d073241e6
  | 6, 2, 4 => 0x21c769b36315341d800871da66d7354d346872166215341cc90d1c007695341cd20d00a60021c8558854d07325800871db66d5341cc960021c7699b54d072dd8007ddda66d5341c0a6001da6315341cc90298008ae007699b54cc960021c7699b5fcf6325800871da6cd5341c8c60021c7699b54d073458008715341c34084176871da66d5347d0715dc00871da66d533a87f6
  | 6, 2, 5 => 0x21c7999b54d07049800871da66d6d54d0760021c7999b54d07085800871da66d4c41cc260021c7699b54cc9151800871da66d5341cc660021c7899b54cc917d800871da65d5341cc560021c7edda63153191800871da66d7f41cc960021c7699b54d21325800871fb7499b54d0760021c6cd5341ca1085800801da66d5341cb360021c8119b54d2d3c5800871da66d073240e6
  | 6, 2, 6 => 0x21c7699b54cb31cd800871da6715341cc960021c799da54d070d1800871da66d5341c8160021c7699b54d072d98007699b41cc91280a60021c83d9b501071fd8007699b54d071e80a60021c769b954d07325800871da66d5341c1760021c7b18854d07325800871da66d5341ca460021c66d5341cb4085800871da7313941cc960021c8598841cc9129800872067699b54d076
  | 6, 2, 7 => 0x21c7ddd066d5341d800871da6315341cc96001fb7699b54d07029800871073244a0d02160021c7699b54d071558007bdda66d5341c0a60021c7edda54d070e1800871da6f8e73244a60021c859fb6215341d800871fb7699b1904a60021c66d5341cd2085800871da66d534590760021c7599b54d071fd800889da66d5341cb360021c8119b54cf12cd800871da66d5041cc96
  | 6, 2, 8 => 0x871fb7699b54d07185e1c7edda66d5341c9070021c7699b41cc912d8008adda66d534c8c960021c769bd54ce73258008721454d073242160019b54d071fc21029800871da66d534007f60021c7559b54d07325800871da66d7e41cc96871fb769c966d5341dc00871da54d073483460021c769cc531073258008719b54d072f02160021c7699b54d1d41d800871f77699b54d076
  | 6, 2, 9 => 0x21c7699b54d232cd800871fb54d072b43460021c769a554d071d98008719b54d072142160021c7ed5341c34085800871da66d143244a60021c7699b3d8c91298007695341c7f0d00a60021c7699b54d222cd800871fb769be54ce760021c7695341cbc0d1800871da66d4f3246460021c7695339cc909d8008999b54d072cc216002307699b519071fd800871da66d5341c806
  | 6, 2, 10 => 0x2347699154d071fd800871f47699b54d0760021c831da66cc9191a1c7699b54d073248670020466d533c4c9029800871da66d53408c96001da66d5341cd22cd800871da54d072143460021c7699b41cc9129800871da66d8354d1f60021c7699b54d071e9a1c7699b54d343247f70021c7699b54cf7325800871d666d5341cc26002267695341cb30d1800871da66d6c54d076
  | 6, 2, 11 => 0x21c7bdda66d5341d800865da66d5341cc960022b769533e8c90d18008719b54d0d3242160021c66d534d0b3085800871da66d8347ce16002337419b54d073258008e1d066d4f41cc960021c7c19b54d070858008720e66d4041cc960021c769cb54cc9191800871da66d53400c260021d66d5341cc907d800871da66d533b8aa60021c7edda66d533d98008ad9b54cfa324216
  | 6, 2, 12 => 0x21c7699b54cc9069800871da631535090760021c859f766d5341d800871d67315341cc96001da66d5341cce029800871f07695341c3460021c7699b5d15348d800871dd7695341cc960021c7699b530c9191800871da66d6f41cb360021c7699b54d072a18008719b54d071fc2160021c7699b41cc91318008d21c7695341caa60021c7edda66d5341d800871da68d9b54d076
  | 6, 2, 13 => 0x21c7edda66d7f41d800871da66d533ecc960021c7699b53d072cd800871da66d07128176001da66d5348cc9029800871da66d533146460021c7695341c7f0d1800871da66d83384b3600238831d066d073258007bdda66d535190760021c66d533b8c9085800871da66d6d41c4a60021c7699b54d1e41d8008c1da66d4641cbf6001fb7698c54d07029800871da54d342cc346
  | 6, 2, 14 => 0x21c7edda7313941d8008719b54d0d0841760021c66d532cc640858008720466d533c4c960021c7698a54d07325800871da66d53324736001da6755341cc90218008e1d066d5340cc960021c769533b8c90d18008719754d073242160021c7699b41cb61298008d1da6455341cc260021c7695341cc90c5800871da631534d90760021c83d9b5f140325800871da66d5341cb26
  | 6, 2, 15 => 0x21c79dda66d5341d8008e1d066d5341cc560021c7edda66d5041da1c82dfb7699b54d0770021c7699b5d11941d800871da72d5341cb360021c7699b54d07321800871da4e5073242560021c769532cc640d1800871fa7699b54d0760021c7ddda66d07129800871da631073244a6001fb7699b41c4a0298008719b54d073082160021c831da66d072cd8008e2017419b54cc96
  | 6, 3, 0 => 0x21c76953448c90b9800871da66d534710760021c7699b54d36279800871da66d5341cce60021c7699b54d0731d800871da66d7654cc960021c66d5341cbf085800871da54d073083460021c7698b54d072cd8008720466d7f3c4c960021c83d9b500c9191800871da66d5340cb360021c7699b54d072f5800871da66d5341c186871da66d5347d071fdc00871da6915341cc96
  | 6, 3, 1 => 0x21c66d5841cc906d800871f17699b54d0760021c7699b54d23325800871da54d072fc3460021c7699b54cc91798007699b53d073240a60021c7699b531072cd800872017699b54cb360021c7599b54cc91918007699b60ce13240a60021c7edda6315341d800871da66d534d09560021c7d9d666d5341d800871da66d53488c960021c7699b58507325800871ef7698c54d076
  | 6, 3, 2 => 0x21c7edda66d533dd800871da66d7841cc960021c7699b54c64049a1c7699b54d07324797002307699b518c9191800831da66d073240a60021c7699b5f553325800871fb66d5341c1760021c839fb66d5341d80066d53324640840a60021c7699e54d07049800872177698c54d0760021c7699b41cd9101800871da66d073244860021c7699b5d12326d800871da66d071e84a6
  | 6, 3, 3 => 0x21c7699b5bd07325800871da66d53410c960021c66d7c54cc90858008719b41c7f128216001da66d5340cc9029800871da66d5241cc960022b7699b54cfa2f18008719b54d343242160021c7699b54d07301800871fb7699b41c4a6001da72d5341cc90298008d2137695341cc960021c7bdda66d0712980076953324640d00a60021c825da6315341d800871da54d07284286
  | 6, 3, 4 => 0x21c7699b3ecc9129800871da66d83384c960021c8119b5e953325800871da5f153324346002347699154cc9191800871a054d073241d60021c7699b54d07335800871da41c7f1283460021c7699b581071d58008720f66d4041cb36001da66d4c41cc9029800805da66d533240a60022a7699b54cfa325800871da54d343243460021c7699b54caa191800872147c1da54d076
  | 6, 3, 5 => 0x21c66d5332464085800872157ed9b54d0760021c66d534d895085800871da66d533246d60021c8119b3c4c9129800871da629073244a6871fb7699b54d071a9c008bdda66d4641cc96001da66d53388c9029800871fe66d533c4c960021c7699b54d0f3258007699b54d073140a60021c7599b54d072cd800871da66d4f41cc960021c851da54d071fd800871da70d9b54d076
  | 6, 3, 6 => 0x2307699b519072cd800871da6215341caa60021c76953324640d1800871f37699b54d0760021c7699b54d36391800871da54d362543460021c769a454d071e9800871da66d533246360021c831da66d07325800871fb7695341c3160021c6b59b54d0708580066d5341cb30840a60021c7699b54d002cd800871da66d5d3245b60021c7699b54d070558008719b54d07084166
  | 6, 3, 7 => 0x21c7edda631071298008cdda6455341cc960020f66d4041cc90298008719b54d2d41c2160021c7699b60cf6325a1c7699b54cf63247f70021c7698b54d07325800871da66d534d4bf60021c7699b54d03325800871da6b55341c346001da54d072cc340298008adda66d533e87f60021c811fb66d533c5800871da66d534d0a160021c769cb54d07325800871da66d0726c3e6
  | 6, 3, 8 => 0x21c66d531902105d8008719f54d073242160021c66d5347d07085800871da66d53404c960021c769534b5070d18007599b54d073240a60021c7699b56507325800871da66d233244a60021c811da66d7f325800871da66d4c41cc960021c805da66d53325800871da66d5341c1460021c76953444c90d1800871fb66d6954d0760021c7699b5cd0726d8007699b54d0b324066
  | 6, 3, 9 => 0x21c795da66d5341d8007699b54d003240a6002247699b54d072cd800871da54d1f41c3460021c7699b54cee1fd800841da66d5341cc960021c769b254d072858007699b54cd21900a6002387415341cc90d1800871da66d53388c960021c7699b54cdc2cda1c7699b57d5341cc970021c7699b54cea325800871da66d5341cc560021c7699b54d363d18008d1da6455341cb36
  | 6, 3, 10 => 0x1da66d5341c851e9800871f766d5341cac60021c769b354ca11918008720f66d403d8c960021c7699b54ced3258007699b54d070480a6001da66d53428c9029800871da66d534607260021c7699b54cc9199800871da66d534690760021c7699754d071fd8008719b54d072cc2160021c66d3a41cc9085800871f97699b54d076002267699b54d07215800871fb7699b54d236
  | 6, 3, 11 => 0x21c785da66d53325800899da66d534d0b360021c7699b55107325800871da66d073241c6001da66d5341caa029800871da66d5336c6460021c799da66d531918008720f66d4041cc96001da66d5641cc9029800871de54d073243060021c7699b54d342f1800871da66d533e4c960021c769c754d07325800871da66d745090760021c7695341cb30d1800871fb7699b5f5536
  | 6, 3, 12 => 0x21c6215341cc902da1c7698c54d073247f70021c7699b54d0728d800871fb7699b60ce160021c7699b54cd2191800871da66d7f4d8c960021c7699b54d073298008719b324641282160021c7699b54d34215800871eb66d5341cb36002207699b54cc9185800871d666d5341cc96002077699b54d07325800871da54d073242660021c7ddda62d5341d800871fb7699b54d046
  | 6, 3, 13 => 0x21c851da54cc91918008c1da66d4641cc96001da66d531fc64029800871da66d6354d3660021c83d9b5b54041d800871da66d532f06460021c769cb41cc9129800871da54d103243460021c825da66d533d1800871da66d5341ca760021c768c91904a0d1800871da66d53418c960019b54d0732421029800871da66d53400c960021c7699b54cef325800871fb7699b53d076
  | 6, 3, 14 => 0x21c7699b54d07049800871da66d53428c960021c7699b40cc9129800871da54d073240c60021c7699b5e4e1325800871da66d073245c6
  | 7, 0, 0 => 0x21c769ca66d5341cc970021c83d9b54d073242170021c66d5341cc90840a700221871da66d5341cc970021c7699b54d072cca070021c769d066d533246470021c7699b501073244a7871da7319b54d073243480021c7699b54d073244e70021c769b366d53324647000007695341cc90d00a60021c7699b54d3c41cc970021c7699b54cfa39cc97001da66d5341cf13240a700234871fb7699b54d07700226871da66d5341c7f7
  | 7, 0, 1 => 0x21c7699b6215341cc970021c7419b6215341cc970021c83dda54d073243470021c7edda66d535010770021c7695341cc90d00a70021c7699b54d073244770021c7699b6455341c7f7000008d1da6455341cc960021c7699b54d1841c7f700230871da66d4641cc970021c7699b54d073245870021c7edda66d5341ce170021c7699b41cc91fc4a700000871da66d5341caa60021c7699b60d533246470021c7699b54d071fc7a7
  | 7, 0, 2 => 0x234871da6455341cc970021c66d5341ce73242170021c7699b5d15341cb370021c7699b54d4341cc97000008719b54d0732421600238769d066d5341cc970021c789da66d533246470021c7699b54d0732446700229871da66d5341cc970021c7edda66d5341c7f70021c7699b54d3941cb370021c7699b41cd93244a70021c7699b54d3341cc970021c7699b54d073e87f70021c7695341cc90d02c70021c769cc66d073244a7
  | 7, 0, 3 => 0x21c7695341ce732434700224871da66d5341cc970021c7a1da66d5341cc970021c769ad66d5341cc97001da66d5341cc92cc0a70021c66d5341cc9084197001da6759b54d073240a700000871da54d073243460021c7699b6355341cc970021c7699b54d4941cc970021c7699b54d073c4c9700000871da66d531fc6460021c7edda7319b54d0770021c7699b54d363249570021c7699b41cc926c4a7001da66d5341cc9028077
  | 7, 0, 4 => 0x21c7699b54d073c0c9700230871da66d533246470021c7699b60d5341cb370021c769d266d5341cc970021c7edda66d5341c9b70021c859da66d53324647871da66d8854d4641cc980021c7699b41cc91284270021c769d066d5341cb370021c7699b54d2641cc970021c7699b54d0734cc970021c7699b54d073249870021c811da66d533246470021c769b366d5341cb370021c7699b54d073242570021c7699b54d073249e7
  | 7, 0, 5 => 0x21c7699b5815341cc970021c7edda66d5341c4a7871da66d5341cc92847f80021c76953519073243470021c7699b54d07324b17001da66d7454d073240a70021c7699b54d1f41cc970021c7699b61d5341cc970021c8599b6215341cc97000007699b54d073480a6871da66d5341cc91fc648001da66d534e5073240a70021c66d5351907324217000008719b54d070841760021c7699b5fd073c4c970021c7699b54d2d41cc97
  | 7, 0, 6 => 0x22b872047699b54cc970022f871da66d5341cc970021c769be66d5339cc970021c7699b54d07324b370021c7699d66d5341cc970021c8119b54d073c4c970021c7699b54d07324a07001da6cd9b54d073240a700238871da66d5341c7f700000871da6cd5341ca160021c859da6215341cc9700239871da66d5341cc970021c7699b54d07324787871da66d8854d073243480021c7699b54d073240770021c7699b54d07324527
  | 7, 0, 7 => 0x21c859da66d5341cb370021c7699b621073244a70021c66d5341cc92b42170021c769a066d5341cc970021c7699b54d4f41cc970021c7699b41cc912847700000871e67699b54d0760021c769c666d5341cc970021c769af66d5341cc97001da66d8354d073240a70021c811da66d5341cb370021c7699b60d53384c970021c7699b54d1941cc970021c66d5341cc90d0217001da7419b54d073240a70021c7699b54d073480a7
  | 7, 0, 8 => 0x21c769a866d5341cc970021d871da66d5341cc97000008719b41cc91282160021c7699b5e95341cc970021c7695341cc92b43470021c7699b54d3941cc970021c7699b41cc91284670021c769d466d5341cc970021c84dda66d5341cc970021c7695341cc90d021700230871da66d5341cb370021c86dda66d5341cc970021c66d5341cc925421700238871da65d5341cc9700226871da66d533246470021c7699b54d36324647
  | 7, 0, 9 => 0x21c7699b6455332464700000871da41cc91283460021c7699b41cf13244a70021c7699b6195341cc970021c7699b54d2341cc970021c7699b54d073249370021c7699b5d15341cc970021c7edda66d8854d0770021c769be66d5341c7f70021c7699b54d07390c970021c7695341cc92543470021c769a266d5341cc970021c831da66d5341cc970021c7699b5755341cc9700000871da66d5341cd260021c7699b54d233249b7
  | 7, 0, 10 => 0x21c7699b54d073247270021c7edda66d53324647002047699b54d073240a70021c769d066d5341cc970021c7699b54d4c41cc9700234871da66d4c41cc9700000899da66d5341cb360021c7699b54cfa32464700000871fb66d5341cad60021c7699b54d073acc970021c769b366d5341cc970021c7699b6055341cc9700000871fb66d5341c21600000872147695341cc96000007699b54d071fc0a600000871da66d5341cbc6
  | 7, 0, 11 => 0x21c769cc66d3941cc970021c7699b54d072cc9a70021c83dda66d5341c7f7002307699b54d073240a70021c7699b54d071fc0a70021c7699b54d2441cc970022b871da66d534d8c970021c7ddda66d5341cb370021c7699b60d5341cc97002167699b54d073240a70021c7699b54d073d0c970021c769a166d5341cc9700000871da66d5341c85600000871fb7695341c3460021c7edda66d5341cf170021c769b566d5341cc97
  | 7, 0, 12 => 0x21c7699b54d073248c700000871da66d534d0b360021c7699b54d073f8c970023b871da66d5341cc970021c789da66d5341cc970021c66d5341cc90841f700000871f07699b54d0760021c7699b54d07398c970021c769916215341cc970021c7699b60d07384c97871da66d5341ce13247f8000008adda66d533e8c960021c769bb66d5341cc9700226871da66d5341cb370021c7699b54d3641cb370021c7699b6095341cc97
  | 7, 0, 13 => 0x871da66d533b8c9600227871da66d5341cc970021c66d5341cc92842170022b871da66d533e8c970021c83d9b54d4041cc970021c7699b54d0739c7f70021c7699b5d1073249b70021c7699b6315341cc970021c7699b6455341cb370021c7699b54d0732453700220871da66d5332464700000871da66d5341c7f600223871da66d5341cc970021c66d5341cc91902170021c7695341cc90d02f70021c7699b41cc92cc4a7
  | 7, 0, 14 => 0x1da66d534d9073240a700000871da65d5341cc960021c7695341cc92843470021c7699b63d5341cc970021c7699b54d0740cc970021c859da66d5341cc970021c7edda66d5341cb370021c7699b54d0e41cc970021c7699b54d0732475700239871fb7699b54d07700234871d666d5341cc970021c7699b54d073e8b37871da7319b54d073247f80021c7695341cc91903470021c7699b5d1534d90770021c811da66d5341cc97
  | 7, 0, 15 => 0x21c7699b58d5341cc970021c769c066d5341cc970021c7699b5b55341cc970021c7699b54d073243270021c7699b54d073242470021c7699b5d1073244a7871da66d5341cc926c7f800235871da66d5341cc9700234871da66d53400c9700000871da66d532cc6460021c805da66d5341cc9700238871da66d533246470021c7699b54d07324007002267699b54d073240a700230871da66d5341cc970021c7699b4e5073244a7
  | 7, 1, 0 => 0x21c769d066d073244a700000871da66d5341cbf60021c7edda66d7454d0770022b8719b54d07324217001da66d9154d073240a70021c769b366d073244a70021c769b866d5341cc9700232871da66d5341cc970021c7edda66d534e50770021c7699b54d073249170021c7699b54d07324177002307699b54d4641cc970021c7699b54d4641c7f700000871da66d5341cc260021c839da66d5341cc970021c769b066d5341cc97
  | 7, 1, 1 => 0x21c7699b54d073249a70021c7699b54d071fc3470021c7699b54d072cc9470021c7edda6cd9b54d077001da66d5341cc90280670021c7ddda66d5341cc970021c769be66d53324647001fb7699b54d073240a70022b871da54d073243470021c769b166d5341cc970021c7699b54d4241cc970021c7699b54d073240170021c7699b60d073244a70021c769bc66d5341cc970021c769a166d073244a7001da66d5341cfa3240a7
  | 7, 1, 2 => 0x21c7699b54d0735cc970021c7699b54d072547f700238871da66d5341cb370021c7699b54cc9190617002348719b54d073242170021c7699b54d073e0c970021c7699b54d073241b70021c7699b54d072b47f70021c7edda66d8354d0770021c7edda66d5341cf470021c7695341cc90d030700226871da66d5341cc970021c7699b54d071fc2170021c7699b54d3641cc97000007699b54cc91900a60021c7edda7419b54d077
  | 7, 1, 3 => 0x21c7699b54d07400c970023c871da66d5341cc970021c7699b6455341cc970021c83dda66d533246470021c66d5341ce13242170021c7699b54d1841cc970021c7f9da66d5341cc970021c7699b54cc91900a700000871da66d7c54cc960021c7699b5e55341cc9700234871da54d0732434700000871da66d071fc4a60021c7699b54d073247a700000871da66d534d0c96872167699b54d073243480021c855da66d5341cc97
  | 7, 1, 4 => 0x21c7edda66d8c54d0770021c7699b5a55341cc970021c7edda66d5341cc970021c7bdda66d5341cc970021f871da66d5341cc970021c7b1da66d5341cc970021c7695341ce13243470021c859da66d073244a70021c7699b54d073e8c970021c66d53501073242170021c7699b5cd5341cb370021c7699b54d073242e70021c7699b54d072ccac70021c769cc66d5341caa70021c811da66d533c4c970021c811da66d073244a7
  | 7, 1, 5 => 0x2387699b54d073240a70021c7699b54ce73246470021c7319b54d073242170021c85dda66d5341cc970021c7699b54cc91905d700000871da66d533246460021c7699b54d3d41cc9700000871da66d534d89560021c811fb7699b54d0770021c769a566d5341c7f70021c779da54d073243470021c76953501073243470021c769be66d5341cb370021c66d5341cc91fc21700230871da66d073244a70021c7699b54d07324067
  | 7, 1, 6 => 0x220871da66d5341cc9700000871da66d534b50760021c7699b54d073246f70021c7695b54d073243470021c66d5341cc926c2170021c7699b54d073247170021c66d5854d073242170021c769cc54d073243470021c825da66d5341cc9700230871fb7699b54d0770021c7699b54d073244070021c7a9da66d5341cc9700000871da6b59b54d076000007699b54d072cc0a60021c859fb7699b54d0770021c7695341cc91fc347
  | 7, 1, 7 => 0x21e871da66d5341cc970021c7699b54d072847f70021c7699b54d363c4c970021c7699b4d9073244a70021c7699b54d07324947001da6f99b54d073240a70021c7699b54d46324647871da66d5341cc92848c800000871da66d5347d0760021c7699b54d071fc6470021c7695341cc926c347001da66d5342d073240a7000008e1d066d5341cc960022b871da66d5341cbc70021c83dda66d5341cb370021c7699b54d072cc0a7
  | 7, 1, 8 => 0x21c7edda66d534d90770021c7699b54d2841cc970021c7699b54d0739cb370021c7699b54d07378c97871da66d5341cc92cc7f800000871da66d5341cb3600238871da66d5341cc9700238871d066d5341cc970021c7699b54d071fc7670021c7edda6315341cc970021c66d5341cc91282170021c7edda66d535090770021c7695344907324347871da66d6054d073247f800226871da66d073244a70022a871da66d5341cc97
  | 7, 1, 9 => 0x20f7699b54d073240a70021c7699b54d073246870021c7699b54d07324a670021c7699b54d072849b70021c769cb66d5341cc970021c7699b54cc91903470021c7699b5dd5341cc970021c799da66d5341c7f700225871da66d5341cc970021c7699b645073244a70021c7699b54d073243e70022c871da66d5341cc9700234871da54d07324a1700226871fb7699b54d0770021c7699b54d07394c970021c7695341cc9128347
  | 7, 1, 10 => 0x21c7699b54d073249970021c7edda66d9154d0770021c7699b54d0b41cc970021c7699b54cc92546470022b871da66d5341c7f70021c831da7419b41cc970021c7edda66d073244a70021c7699b54d073241d70021f871da66d073244a70021c7699b54cc92b46470021c7699b5cd5341cc970021c7699b54d073249270021c7699b54cfa3c4c970021c7699b41cfa3244a70021c7699b54d07324ac70021c7699b54cc9190217
  | 7, 1, 11 => 0x21c769c966d5341cc970021c805da7419b54cc970021c7699b54ce7384c97000007699b54d073240a60021c7699b41cc91284070021c7edef7699b54d077871da66d8354d073243b80021c7699b54d2f41cc970021c7edda66d5341cfa700000872166215341cc960021c66d8854d073242170021c7699b54d4641cb370021c811da66d8354cc9700000871da66cc91904a6871da66d7454d073247f80021c769be66d5341cc97
  | 7, 1, 12 => 0x21c66d5341cf13242170021c769ba66d5341cc9700000871da6f95339cc9600234871da66d5341c7f70021c85dfb7699b54d0770021c83dda66d533d8c97001da66d5341cc902805700000871fb7699b54c6460021c7699b54d073246170021c7699b54d073249070021c7698854d07324347001dc7699b54d073240a70021c849da66d5341cc970021c7699b54d07324507001da66d5341ce73240a70021c781da66d5341cc97
  | 7, 1, 13 => 0x1da66d53519073240a700000871da66d533d8c960021c7699b54d072ccad70021c7699b54d073847f70021c7695341cf13243470021c7699b54d072cc2170021c66d5341cd33242170021c7699b54d3841cc970021c7699b54d073242c70021c825fb7699b54d0770021c7699b54d072cc3470021c83dda66d5341cc970021c7699b54d073243770021c7699b54d073240a7000008715341cc90d02160021c7699b54d07324047
  | 7, 1, 14 => 0x21c7699b54d07324c570021c7699b54d073243a70021c7699b60d534d8c970021c7fdda66d5341cc970021c7699b54d0739cc9700000871da66d7441c9b600234871da66d5341cc270021c7699b54d073245d700000871da66d5341cc960021c83dda66d4041cc9700000871da66d072cc4a600238871da66d073244a70021c7699b54cdd3246470021c7699b54d4041c7f70021c7699b54d072cc9570021c7699b54d3f41cc97
  | 7, 1, 15 => 0x21c66d5341cc92cc21700000871da66d7f41cc960021c7699b6515341cc97001da66d5341cc90d00a70021c769c866d5341cc970021c7699b54d07380c970022b7699b54d073e8c97871da66d5341cc91fc7580021c7699b54cc928464700238871fb7699b54d0770021c7699b54d073241970021c769cc66d5341c7f70021c7699b54d073240570021c769cf66d5341cc970021c769d666d5341cc970021c771da66d5341cc97
  | 7, 2, 0 => 0x871da66d5341c17600000871da7313941cc9600234871da7315341cc970021c6819b54d07324217001da66d5341cc92540a70021c861da66d5341cc970021c7695341cc92cc34700000871da66d6d54d0760021c769be66d073244a70021c845da66d5341cc970021c7699b54d0726c7f70021c7699b54d3441cb37001da66d5341cc92b40a7001da66d5341cc90840a70021c7699b6555341cc970021c769cc66d533b8c97
  | 7, 2, 1 => 0x21c66d7454d073242170021c7698854d07324a170021c7699b5d55341cc970021c7edda6f99b54d0770021d8719b54d073242170021c7699b54d073242770021c82dda66d5341cc970021c769b666d5341cc970021c66d534e5073242170021c7699b54d073b8c970021c781da66d073244a7000007699b41cc91280a60021c7699b60d533e8c97002347699b6455341cc970021c769bd66d5341cc970021c7699b54d4641cc97
  | 7, 2, 2 => 0x21c7699b54d1541cc970021c7699b54d073243470021c6cd9b54d073242170021c7697454d073243470021c83dda66d073244a70021c7699b41cc91280a70021c7699b54d072cc6470021c7699b5194041cc9700000871f77699b54d07600000871da6315341cc96000007edda66d5341c0a60021c769534e5073243470021c7699b54d073f4c970021c7699b54d071fc4a70022b871da66d533246470021c7699b5995341cc97
  | 7, 2, 3 => 0x234871da66d5332464700221871da66d5341c7f70021c769d054d073243470021c83dfb7699b54d0770021c7699b54d073249570021c7edda66d5341c0a70021c7699b5f153500c970021c769b354d073243470021c66d8354d073242170021c7699b54d07324ad70021c769ce66d5341cc970021c7699b54d073241270021c7699b54d073242170021c7419b54d07324217871da66d534d9073247f80021c7699b54d072cca17
  | 7, 2, 4 => 0x21c7699b54d40324647871fb7699b54d073247f80021c7699b54d070841770022b871da66d5341cb3700000871fb7699b54d07600000871ef7699b54d076001da66d5341cc91900a70021c7699b54ce13246470022e871da66d5341cc970021c7699b6215341c7f70021c7699b41ce73244a70021c7698354d073243470021c7699b54d07324aa700000871da66d073244a60021c769a966d5341cc9700000871da66d5341c7a6
  | 7, 2, 5 => 0x233871da66d5341cc9700238871da66d4f41cc970021c7699b519073244a70021c7699b5f15341cc9700000871da54d071fc3460021c7699b54d073c47f70021c8119b54d073242170021c7699b54cc91fc6470021c7699b54d3441cc970021c769a566d5341cc970021c769b366d5341ca170021c7699b54d3741cc97001da66d5341cc92840a70021c7edda66d5341ce770021c7699b5c15341cc97000008719b54d071fc216
  | 7, 2, 6 => 0x21c859da54d073243470021c7699b54d072cc85700234871da66d5341cb37000008720466d533c4c960021c7699b54d1f41ce170021c845fb7699b54d077002308719b54d073242170021c811da54d073243470021c801da66d5341cc970021c7699b54d073240b70021c769cc66d533246470021c7699b54d073240270021c7699b54d07324af70021c8599b54d073242170021c66d53439073242170021c7699b54d073249f7
  | 7, 2, 7 => 0x236871da66d5341cc970021c7699b54d073246470021c7699b54d3641c9570022b7699b54d073240a70021c7699b54cc91905b70021c7699b54cc91905f70022b871da66d53384c970021c7699b54cc926c6470021c66d5341cc908417700230871da54d073243470021c80dda66d5341cc970021c7699b54d073241f70021c7edda66d53519077001da66d5341cc90280870021c7699b54d07374c970021c7699b54d073242f7
  | 7, 2, 8 => 0x21c7699b64d5341cc970021c769cc6215341cc9700000871fb7698c54d0760021c7699b41cc92b44a70021c7699b5815341c7f70021c7699b54d4041cb3700222871da66d5341cc970021c7699b41cc91282170021c7699b54d07324a170021c851da66d5341cc970021c7699b455073244a70021c7699b41cc91283470021c7699b54d07384b3700238871da66d5340cc970021c7695341cc90d0327001da66d5341cd23240a7
  | 7, 2, 9 => 0x2347699b54d073240a70021c7699b54d073246c70021c7edda66d5341c1270021c7edda66d5341c2170021c851da7415341cc9700238871da66d5341cc570021c7edda66d5341c3470021c7699b54cc91904a70021c7699b54d072cc7f700000871da66d5348cc96001da66d5341cc90280970021c769b354d07324a170021c7699b54d073247670021c7699b41cc92544a70021c7699b54d071fc7870021c7699b5915341cc97
  | 7, 2, 10 => 0x22b871da66d5341cc97001da66d5341ce13240a70021c7699b54d3941c7f700226871da54d0732434700000871fb7699b41c4a60021c7699b5c95341cc970021c769534d9073243470021c7699b54d073240870021c7edda66d5341c9570021c66d5341cc90841b70021c7699b54d3241cc970021c799da66d5341cc970021c769cc66d5341cb37002268719b54d073242170021c7edda66d5341cad70021c66d534d907324217
  | 7, 2, 11 => 0x21c7699b54d073243070021c7c1da7419b54d0770021c66d5341cfa3242170021c7699b54d07324bc700000871da66d83384c960021c7699b54cc91905870021c7699b54d07324447001da66d53501073240a70021c83dda66d3941cc970021c7695341cd73243470021c66d9154d073242170021c7699b5d15341c7f70021c7699b54d073240f70021c7699b54d07348c9700231871da66d5341cc970021c7699b54d072cc9b7
  | 7, 2, 12 => 0x21c7699b54d073248870021c7699b54d073240370021c769d366d5341cc970021c769d066d5341c7f7002267699b54d07324b370021c7695341cc90d02e70021c769ad66d8854d0770021c7ed9b54d07324ad70021c7699b54d073240970021c769b366d5341c7f7871da66d5341cc91903480021c7ed9b54d0732421700000871da66d4f41cc960021c7699b621533246470021c7699154d07324347001da66d5341cc91fc0a7
  | 7, 2, 13 => 0x8720f7699b54d073247f8000008720c7699b41cc960021c7699b5d15341c9b70021c7699b60d5341c7f70021c7699b54d073248570021c7edda54d073243470021c7699b54d2941cc9700234871da66d5341cc97000008719b54cc91902160021c7699b54d3641ca170021c769b266d5341cb370021c7699b65d5341cc970021c7699b54d072cc4a7001da7319b54d073240a70021c7699b54d071fc7270021c7695341cfa324347
  | 7, 2, 14 => 0x21c7699b54d4041cc970021c7699b54d4541cc970021c7699b5fd5341cc970021c7699b41cc92844a700000871da66d5340cc960021c7699b54d07384c970021c7699b54d073243b70021c811da66d5339cc97001da66d5341cc926c0a700000871da72d5341cc9600000871da54cc91903460021c7699b54cf13246470021c7699b41cc91904a7001da66d5754d073240a70021c83dda66d8341cc970021c7699b54d07324287
  | 7, 2, 15 => 0x21c7699b54d4a41cc9700000871da66d5341cc560021c7699b5193941cc970021c7edda66d5341ca170021c769cc54d3941cc970021c7699b54d073247f70021c769be54d0739cc970021c7699b54d2d41cf170021c7699b54d0737cc970021c7edda66d5341c6470021c7699b54d34324b3700000871da66d4c41cc9600000872017699b54cc960021c7699b6015341cc970021c779da66d5341cc970021c7c1da66d5341cc97
  | 7, 3, 0 => 0x230871da66d5341c7f70021c7699b5b5535010770021c7699b54d073d8c97000008719b54d072cc2160021e871da54d07324347002388719b54d073242170021c7699b56d5341cc970021c7699b54d07364c970021c859da66d5341c7f70021c769cb54d4641cc970021c829da66d5341cc970021c7699b54d071fc7570021c769cc66d5341cc970021c811da66d5341c7f70021c7699b6215341cb37001da66d5341cc91280a7
  | 7, 3, 1 => 0x21c7699b54d07324c270021c7699b54d073245b700000871da54d072cc3460021c7699b54d073c4b370021c7699b54d073245f70021c7699b41cc912844700238871da54d07324347002308720f7699b41cc970021c7699b54d073249b700237871da66d5341cc970021c7699b54cc92cc6470021c7699b55d5341cc970021c7699b5615341cc970021c7699b54d07324b070022b871da66d073244a70021c7699b54d073248e7
  | 7, 3, 2 => 0x21c7699b5a15341cc97001da66d8854d073240a70021c7699b54d07324bf700000871d666d5341cc960021c7699b54d073244270023a871da66d5341cc970021c769a666d5341cc970021c7699b5c55341cc970021c66d5341cc90841d70022b871fb7699b54d0770021c7699b54d1241cc970021c7699b54d3639cc9700234872167695341cc97000008720f66d4041cc960021c7699b60d4641cc97871da66d53519073247f8
  | 7, 3, 3 => 0x21c7699b54d3641c7f7000008c1da66d4641cc96871da66d5341cc91fc3480021c769be54d073243470000066d5341cc90840a600000871da66d53400c960021c7699b5d1533246470021c7699b54d073240d70021c769a266d533246470021c7699b575533246470021c769b266d5341cc970021c7699b54d073244a700234871da66d073244a70021c769c166d5341cc970021c7699b54d393246470021c6f99b54d07324217
  | 7, 3, 4 => 0x871da66d5341c1260021c7699b54cf1384c9700230871da66d5341cbf70021c7699b41ce13244a7
  | 8, 0, 0 => 0x89a1c7699b54d07325e1c7699b54d3641cc978c21c7699b54d07325e1c859da66d5341cc97872047699b54d07325c00871da66d5341c7f6871da66d8354d07325e1c769d066d5341cc97871da6cd9b54d07325e1c7699b5d15341cc97871da66d534e507325e1c7699b54d07324b370021c7695341cc90d1a1c7699b54d073c4c970021c66d5341cc9085a1c7699b6215341cc97
  | 8, 0, 1 => 0x871da66d5341cc92b5e1c7699b54d07324217871da66d5341cc90d1e1c7699b54d4641cc97871da66d5341ce7325c00871da66d5341cc968720f7699b54d07325e1c7699b54d073240a7001da66d5341cc9029a1c769be66d5341cc970021c7699b54d072cda38871da66d5341cc970021c7699b54cc9191a1c7edda66d5341cc97871da66d5341cfa325e1c7699b6455341cc97
  | 8, 0, 2 => 0x21c7699b54d073244a7871da66d5341cc926de1c769cc66d5341cc97871da66d5341cc91fde1c7699b54d4041cc97871da66d5341ce1325e34871da66d5341cc978ae1c7699b54d07325e1c7699b54d07324a17871da66d5341cc9191c00871fb7699b54d0760021c7699b41cc9129a1c7699b54d07324957
  | 9, 0, 0 => 0x871da66d5341cc96
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0x3fc0fe1c000000f0f3c7600000e3332cdb40000073334c9200000fc3c30e2400003f00fc0780000003fff001c0000000003fff
  | 0, 1 => 0xe3e0f000000e247c7fff00fc0781f1ff0000001e003ffc0fffc00700fff00000001c00003ffffffff00000fffff000000003f0003ff8
  | 0, 2 => 0x1ce00000cdb40073800000000ffe31fffffffffff8c473334c92ffe3100000ffffff8c400000c92ffe310000000038f83ff0f0c389
  | 0, 3 => 0xfffff000000003fc003f0003ff8ff00000000ffe3838000ff03f87e0e0000000fe1c707c00f0f3c761c1f000000f1d80073b8cccb36d
  | 0, 4 => 0xe0f003c30004007fc0fffc007001ff0003f0003fffffffffffffffffffffff0003ffffc0ffffffffffff00000ffffffffc00003ff8
  | 0, 5 => 0xe0003fc0001c007c00f0f0006001ce03332cdb4007380ccc800500e3f00fcf000fff8c403334c9200e311cccd3248038c403334002
  | 0, 6 => 0xfffffffffffc03ffff0003ff800fff03ffffffc03ffc0fffc00700fff03fff000003ffc00000000001ce03fff0014000000fffc000
  | 0, 7 => 0xffe311c00d32487c0c470034010e3e0ffc0030e247c7fff000c0780300ffc0030023ffffc0fffffffff00003fffffe3ffffc0fffcc97
  | 0, 8 => 0x1f1ff00000000000003f00fc0001f000fc000ffe07c003f00000781c1f00003cf1d8707c0000f0070001cee0032cdb40073b800c8068
  | 0, 9 => 0xe0e00fc03ffe1c7c7ffffffffff1f1ff03fc0fe1c7c7ffffffc07f1f1fffc03ffffc7c7fff00fc0781f1fffc03f00007c7fff0000078
  | 0, 10 => 0xffe311c0cd02438f83ff030c088ffe311c0c1324b8f807f0f0c389e3e011c0c102007ffffffffc07f1fe00fffc001ffffffff00fffff
  | 0, 11 => 0xfc3c300038f803f0f00389e3000fc0000e238380000f03f87e0e00003c00e040073b80cc8369001cee0302cdb40003b80c08309
  | 0, 12 => 0xe3e0f03c3cf1db8f83fffffc38fe3e0ffc3c3ffff8f83ff0f0c389e3e0ffc3c300038f83ff0000388e3e0f00000000383803f0f0c381
  | 0, 13 => 0xe3ffffffff0e3f8c7c3ff0f038ee3ffffc3ff0e27ffffff0f0ffff1c1f0fc3c3f1dbff8fff0f0cf9bffffffc3c30fe78f83fffffffff
  | 0, 14 => 0xffe001ccc0324bfc00070000c90e0e0000cc03208707c0030f0c721c03003c3cf1d8700c003030c12ffffffc3ff0fe7f3fc000ff03f1
  | 0, 15 => 0xffe311cccd324bff8c473334000ffe311c0003243ff8c403300c82ffe3100c0c304bff8c400000000e0e001cccd32080000073334000
  | 1, 0 => 0x1ce1cccdcdb7ff8fc73334f9bffe31fffffffffff8c78cccb36dffe31fcfcf3e6fff8c7f33fccfaffe311ffff325fff8c473337fff
  | 1, 1 => 0x1c03ee0f0e3c6fffffff33fccfae0fcee0cf233abffffc7fffcc97ff1ce1f3323257ff8fc73f3cc93fffff1ccff324bffffc73337fff
  | 1, 2 => 0xe3fc11f0f1c390007380c0c336d001c003030c19000700000000000000003030000000000000030600000003000c013ff8fff3f3cf9b
  | 1, 3 => 0xe00000000007000ccc33651f0311f30dcc54007380cc0336d0000003300cc140000000000000000000330000000000000003300
  | 1, 4 => 0x7038c0c336c00e31e0ccdcda80003b80c0b369001cee0000cdb400003f0003ff800000e0000cda00000000000000
  | 1, 5 => 0x1c0e3332c193ff8c78ccc8c9200000e333200000000000000000001c0e3330cdb4000038cc0336d00000e0000cda0000000cc03305
  | 1, 6 => 0x1cee03020c240073b800c8068001ce033320014007380000336d001ce000000000000038cccb36d00000e3332cda0000038cccb305
  | 1, 7 => 0x1ce03300cc14007380cc00000001ce00000cc00007380c0c3064001ce0303000000073800003060001ce03000c0100073873334c92
  | 1, 8 => 0x1cee3332cc140073b8cccb064001cee333200000073b8cc0336d001cee3030cdb00073b80003368001cee00000000007380ccc3365
  | 1, 9 => 0x1cee3ff2ffbc0073b8fcfbf7f001ceff3f3cfb40073bfccff37d001cee3fffcdbc0073b8cccbfff001cee3332cdb40073b8cccb368
  | 1, 10 => 0xfffe3fffcdbc0073b8ffff36d001fee3f3ecdbc007ff8ccff36dfffffe3332fffc0073bffffffff001cefffffcdb40073bfcccbffd
  | 1, 11 => 0x3c0000000000000003c00e3fcfff3f3cfb78ff3ff0f0c389001ceff3f3cdb78f83ffcf0f38d1f1ffff33fcdf40073bfccff36d
  | 1, 12 => 0x1c00000000f1c0700000000000000000000000000007000f0c3c660300fffc03f038000000f0f3c760000003c00f0180000000000000
  | 1, 13 => 0x1c1c003c30f1d8700000f003c761c00000000f1c0000000f003c061c1c003030f1d0700c003033c721ce0f003c3f1c4707c000003c76
  | 1, 14 => 0x1c003c3cf198000000f0f3c060000003c3c0000007000f0f30641c03003c3c304b8f83c0f0f03890000003c3c00000000000000000
  | 1, 15 => 0x1c1f0000000000707c00f003c061c1f003030c190707c3f0f0c3891c1f00003c01c0707c0000000001c00003c3cf1d8700000f0f3c70
  | 2, 0 => 0x1c1f003c3cf1d8707c00f0f3c701c1f003c3cf018707c00f0f30641c1f003c3c0000707c00f003c761c1f003030f1d0707c000003c70
  | 2, 1 => 0x1c1ff03c3ff1dbffffc0f0f3fff1c1fe03c3cfdfc7c7fc0f0f3c7e1c1f0ffffffffc707c00fff3ff71c1f003ffff1dc707c00f0f3fff
  | 2, 2 => 0xffe311fcfd324bff8c47f337c961f1ffffc3ff1f87c7fc0f0f3c761f1ffffc3f01e073ffc0ffffc771c1f003ffff1d8707f80fcfbc77
  | 2, 3 => 0x1cee3f32fdbc007380f003c06001cee3332cdb40073800000000001cee3f32cdb40073b8cccbf6d0000003f00fc1ffffc47f3f7cf6
  | 2, 4 => 0x1c1f003c3cf1d87073b8cccbf7d001cee3332cdb47000380003f781c1f003f3cfddc707c00f0f3c761c1f003f3cf1d8707c00f0f3f76
  | 2, 5 => 0x1c1f0e3f3ef1d8707c00f0f3c76001cee3f3ecdb4007380f0f0000001cee3332cdb4007380000000000000e3f3e0000707c38f0f3f7e
  | 2, 6 => 0x707fb8fcfbf7f1c1fe03f3cfddc707f80f0f3c761c1fee3332cdb4707f800000000001cee3f3efdbc007380f0f3c06
  | 2, 7 => 0x3800000fc03f87e000003c00fe1b800000cc03f85e01ff0003ffe038380000003f87e000000000fe038000000000000
  | 2, 8 => 0xe0e00fc03f01e38380000000000e000003fc0fe00000000ff03f070000003fc0f018000000ff033051f1ff03fc001e0000000ff00000
  | 2, 9 => 0xe0e0003fc00003838000f003f86e0e0003300fe178380000003f80e0e00000000003838000f003c06e0e0003300cc178380000f00381
  | 2, 10 => 0xe0e00fffffffff838000fff3ff7e0e0003ffffe1f838000ff03fffe0e0003fc0fe1f838000ff03f80e0e0003fc0f01b838000ff03305
  | 2, 11 => 0xffe311cccd324bff8c47ff34c92e3e0ffffc3fe3f8f83ffff0c389e0fff03ffffe1f83ffc0fffc007e0e0003ffffe1fffffc0ff03fff
  | 2, 12 => 0xe0e0003fc0fe1f8073b8cccbfed001cee3332cdb78000380003fe8e0fc003ff0ff9f838000ffc3f87e0e0003fc0ff9fff8c47ff37f97
  | 2, 13 => 0xe0e0003fc0fe1c0073b8ffcbf6f001cee3ff2cdb4007380ff00000001cee3332cdb4007380000000000000e3ff20003838038ff03fef
  | 2, 14 => 0xfc1f003c3cffd8707c00f0f3c76fc00000000ffc383f3b8ffcbfefe0fce03fc0fe1f83f3b8cccb36de0fce000000003838038ffcbf87
  | 2, 15 => 0xe0e0003ffcfe1f838000ff03f871c1f003ffcfddc707c00fff3c761c1f003c3cf1d8000000fff0000fce0003fc0ffdf838000ff03f87
  | 3, 0 => 0x3f3ffb8fffbfff001cee3ffecdb7f000380003ff8fcff003ffcffdff3fc00ff03f87fcff003c3cf1dbf3fc000000000
  | 3, 1 => 0xe0000fc000fe0070003f0003f781c000fc000f1c000003f000336800000fc00000007c003f000007800ffffc000001c00003f0000000
  | 3, 2 => 0xff000fc0000003fc00000003ff0ff00000000fe03fc00000003c70ff000e0000cda3fc0000fffc007ff00000000000380003f0003fe8
  | 3, 3 => 0xffe00fc000ffffff8c7f0003ffaff000ffffffffffc003f0003fffff000fc000ffe3fc003f0003f80ff000fc000f1c3fc003f0003368
  | 3, 4 => 0xff000fc000ffe3fc703fc0c3ffcffe31fcccdffebff8c7f0003ff8ffe31fcccd324bff83ff0f0fff9ff1fffc03fffe3ffffff0003fff
  | 3, 5 => 0xff000ff332ffe3fc003f0003ff8001ceff332cdb40073bf0000000001cee3332cdb4007380000000000000ff3320003fc003fcc03ffd
  | 3, 6 => 0x1c1f003c3cf1d800003ff0f0000ff000ffc00fffbfc003f0003ff8ff1ceff332fff7fc73bf0003ff8ff1cee3332cdb7fc73800000000
  | 3, 7 => 0x1cefff3ecdb7fc7c3ff0f3ffeff1f0fc000ffe3fc7c00f0f3c76ff1f0000000003fc003ff0f3ff8ff000fc000ffe0707c3ff0f3c76
  | 3, 8 => 0xff000fc000ffe383803fff03f87e0e00fc0000003838000ff03f8700000fffc0cdb400003f000336800000fffc00003fc7fbffcfbfff
  | 3, 9 => 0xffff0ffffcfffffff3bfffcbfff001ceffff2cdb7ff803fff03fffffe00fc000ffe3ff8000ff03f87ffe00000000003fc003fff03ff8
  | 3, 10 => 0xff332000000003f00000000000003ffc0000000000ff000000000003c3c0000000038ccc80000000000000fffc0000000000000
  | 3, 11 => 0x1f1fffc03f01e003fffffffc00700fff03fff001c00003ffffffff00000fffff001c00003ffffc00000000fffc0000000003ff0f0000
  | 3, 12 => 0xffe31fffffffffff8c7ffffcc92ffe31fffff0003ff8c473334c92ffe310000000038f83fffffc389e3e0ffc3c30e247c7ffffffc078
  | 3, 13 => 0x1ce00000000000003fffff36d00000fffff000000003fffff36800000fffff000000003fffff30500000fffff000000703fffff064
  | 3, 14 => 0x1cefffff00000073bfcccb36d001cefc000cda00073b8ffcb36d001ce03fc0cc140073b8fcfb36d001ce03c3cc1900073b8cccb36d
  | 3, 15 => 0x1c000ffffff1c000003fffffc0600000fffff00000073bffffffff001cefffffcdb40073bfffff368001cefffffcc140073bfffff064
  | 4, 0 => 0x1c1fe0000000000073bffffff6f001ce000000000707c3fffffc761c1f0fffff0000707c00fff3c761c1f003c3cf1d8707c000000000
  | 4, 1 => 0xe0e00ffffffe1f83803ffffc000e0e0003ffcfe1f838000ff03f87e0e0000000000380003ffffff801c1feffffffdfc707f80f0f3c76
  | 4, 2 => 0xff1ceffffffff7fc003fffffff8ff000fffff0003fc003f0003ff8ff000000000003f3fc3fffffff7e0fcefffffffbf83f3800000000
  | 4, 3 => 0xffffffc03f01e3ffffc0fffc007fffff00000ffffffffc00000000ffe00fffffffffff803f0003ff8ffe00000000003fc7c3fffffffe
  | 4, 4 => 0xfffff03c00f01bfffff8cccb36dfffffe33320003fffff80003368fffff03300cc17ffffc0c0c3064fffff1cccd324bffffff0f0c389
  | 4, 5 => 0xfffff03fc00003ffffc00003f80fffff000000003fffff8fcfbf7ffffff03c3cf1dbffffc0f0f0000fffff00000f1c3ffffc00000000
  | 4, 6 => 0xffffffffc0fffffffffff0f3ffefffffff332fff7ffffff0003ff8ffffffc0000003ffffc0fff3ff7fffffe3ff2ffbfffffc0ff03f87
  | 4, 7 => 0x3ffffffffffff8fffffffffffe1fffffffffffc76ffffffffffcdb7fffffffffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4954056000000095051430000006111044800000031110490000004814006000000090050030000000000000000000000000000
  | 0, 1 => 0x2120600000082414210900500780508400000012001948000000070065200000001c00001b55515b0000006d55456c000001b55515b0
  | 0, 2 => 0x252c600000893494b180000224d484106d55476c92104031110c92484100000020092104000000802484100000020088481920500389
  | 0, 3 => 0x6d6d600000a93db4211b5553ff86d08400000a921a194925503f876865200000a81d3134095053c764c4d000000a11894b198444336d
  | 0, 4 => 0xa0b002830004004a4000ac000001290002b0001b5b59b5553fff6d6d66d554fffdb5b5800002a4f6d6d600000a93db5b5800002a4f
  | 0, 5 => 0xe5202a80001c015c00a0a0006253ce02222893400d280888800500e3b00a8b000d230c40222480200c310cccd1248030c402224002
  | 0, 6 => 0xf7b6ffff56dc03dedbfffd5b700f7b02aab001c03dec0aaac00700f7b02aab001c03dec0aaac00700b6b02aab0014024a40aaac000
  | 0, 7 => 0x5a4311400d204848084500340102320f9000308241c2364000c0480300d900030021b7ffc0aaaea4f6d9ad02aaba92123dec0aaac807
  | 0, 8 => 0x171ad9002b0120484a6d00fc03017084fd55457e05c212d00500785c5f02403ca1d850680900f0070253cea003289b414632800c8068
  | 0, 9 => 0x7a77bb403fa8dc5c6b7f55fd5f8171add956b57205c6b6d00fc078171adb403f01e05c6b6d00fc078171adb403f01e05c6b6d00fc078
  | 0, 10 => 0x928211c0cd02420e0366030c088cac11180c1220a0a0056070418082801180c102005fffedaafc07f17ed6b6a9401fdfdffed00fea7f
  | 0, 11 => 0x82809d83c306028e81b60f00389a3004d81400e23a394920f02b87a0a02483c00e0494e3b80cc8369252cec03028d348483b00c08309
  | 0, 12 => 0xa3a0fb569758e68e83f60f0c389a3a0fd83c30e268e83f60f0c389a3a0fd83c30e268e83f60f0c389a3a0f9028308268a82f60f0c381
  | 0, 13 => 0xa3f7fdabeb0e3e8d5d36a5a038ea3b2fd83eb0e27bfb7f60f0ebcfcecd9d83c3a71baf87f60f0cb8ba7a8fd83c30f268e83ff5f5d7b9
  | 0, 14 => 0xdac101ccc4324b6800071110c90c8c1008cc03209716c0930f0c725843025c1c70c9610c013030c12b7baffc3ff0fe6d2e89b0ff03f1
  | 0, 15 => 0xdac311cccd324b6b0c473334c92dac311cccd324b6b0c463324c82dac3114c8d304b6b0c442224802dac311cccd324a4a08473334490
  | 1, 0 => 0xb7ae71cccd9b77ef8dc73334e9bdac317dddd76cb6b0c5c6665922dac315cdcd364b6b0c4f3374cb2dac311cccd324b6b0c473334c92
  | 1, 1 => 0x7963ec4f0e3c6f7f6f6f33fccfacdd9ca8cf233ab6bdec7bbbcc97da34a1e66632576b8ec73b3cc93dad391ccef324bffbdc73336edf
  | 1, 2 => 0x869c13b0f1c39094f188c0c326d041c023030c19010700080820440010023030408010200840430600004003000c013ef8ff73f3cf9b
  | 1, 3 => 0xe1110448090f098ccc3365322635730dcc5494b190cc0334d2024243300cc148090808802205000004330044008000104403300
  | 1, 4 => 0x252c6822008934947138c4c336c25cb5e1999cda894a3b84c4b369252c6e1110cdb494213b55537f825084e1110cda09421200002248
  | 1, 5 => 0x41c8e3332c591214638ccc992200108e333244800042208888000253c6e3330cdb494b1b8cc4336d252c6e3310cdb494b1b0cc0334d
  | 1, 6 => 0x253cec23228d3494f3a888ca26d253ce82222893494f3a0888a24d253ce82222893494f3b8cccb36d2518ce3332cda080d2b8cccb325
  | 1, 7 => 0x253cec3322cd3494f3b0cc8b34d253cec3322cd3494f3a8c8cb26d253cea3232c9b494f3a8c8cb26d253ce83222c93494f3a3999a6dd
  | 1, 8 => 0x253cee3332cdb494f3b8cccb36d253cee3332cdb494f3b8cccb36d253cee3332cdb494f3b8cccb36d253cee3332cdb494f3b8cccb36d
  | 1, 9 => 0x253ceeb772dfb494f3b9dcdb77d253ceeb372cfb494f3b9ccdb37d253cee3332cdb494f3b8cccb36d253cee3332cdb494f3b8cccb36d
  | 1, 10 => 0x25fffe3bbbcdbc96fbf8eeef36d257fee3b3acdbc94fbf8ccef36d6d7dee3332edbc94f3bbdddb7fd253ceef776dff494f3bbdddb7fd
  | 1, 11 => 0x3c0050012000005003c00a7bcffb3f3cfb69ef3f68f8e3cda7bcffb3f3cfb68e93f6cf0f38d373eff733fcdf4dcfbfdccff37d
  | 1, 12 => 0x5c08025414f1c17020000002840100002541450c1317408f0c3c664b45d93c03f039211409f053c364845003c00f019211400a002806
  | 1, 13 => 0x5c5d027c34f1d9713409f053c765c4d027c14f1d9611409f053c365c1c027434f1d1712c097073c725ca8b25697f1c57134095053c76
  | 1, 14 => 0x5c5f027c3cf1d9615c09f0f3c365857027c3cf0d8507809f0f34745853027c3c70c8c4c989f0f16391012027c3c50c0404800a0a0000
  | 1, 15 => 0x5c5f027c3cf1d9717c00f0a3c465c5f023838e199717c12a5a29c65c5f02683ca1d9717c00a0a28465c5f027c3cf1d9706809f0f3c70
  | 2, 0 => 0x5c5f027c3cf1d9717c09f0f3c765c5f027c3cf1d9717c09f0f3c765c5f027c3cf1d9717c09f0f3c765c5f027c3cf1d9717c09f0f3c76
  | 2, 1 => 0x5c5f927c3ff1d9f5fd89f0f3e7f7d7f627c3cf9fd757d09f0f3c7e5c5f06fd7cf7d9717c1bf5f3df65c5f027c3cf1d9717c09f0f3c76
  | 2, 2 => 0xdad313fcfd72cb6b1c47f337c965f5fdb7c3ff1f97d7f6df0ffc7e171adb7c3f51e173fec9faffc775cdf927ebff1d971fe89f8fbc77
  | 2, 3 => 0x6d7dee3f32fdbdb5f7a0f88be4f6d7dee3b32edbdb5f7a0a88aa4f253cee3f32ddb5b4f3b8dccbf6d6865243f00fc1f7b7c4ff3f7cf6
  | 2, 4 => 0x7d5f4a7c3cf9f9f4f3b9dcdbf7d353cee7736ddf5f421395453f787c7f267f3cfdddf1fc89f8f3e775c5f067f3cf5d9f17c19f4f3f76
  | 2, 5 => 0x5c5f8e7f3ef5d9717e29f8fbc76353eee7f3eddf4d4fba9f8fb67d353eee3b3acdb4d4fba0a8aa24d10128e7f3e54c1f57d39f4f3f7e
  | 2, 6 => 0x80000495405601f5ffb9fcfbf7f7d7fee7f3efdfdf5ffa9f8fbe7f7d7fee3b3aedbdf5ffa0a8aaa4f7d7fee7f3efdfdf5ffa9f8fbe7f
  | 2, 7 => 0x8080002a800003a19492fd03f87e84504bd40fe1ba09092dd03f85e81294956bfe03a194925503f87e800049540fe03a000000002a00
  | 2, 8 => 0xe8e5226a94a8dfa39480aa02a07e88004bfc0fe03a39492ff03f87c8c504bfc0f61a829092ff03785858844bfc05722020012ff01580
  | 2, 9 => 0xe8e524bfc0fe1fa39492ff03f87e8e524bfc0fe1fa39492ff03f87e8e524bfc0fe1fa39480fa03e07e8e5243b80ec1fa39492af02b87
  | 2, 10 => 0xe8e526ffd4fedfa3949bff53fb7e8e524bfc0fe1fa39492ff03f87e8e524bfc0fe1fa39492ff03f87e8e524bfc0fe1fa39492ff03f87
  | 2, 11 => 0xfae731eecdba5f6b0c57ff35d92ebe5fdbfc3fe3e8e83f6ff0d789e8f7b4bfebfe1fa3dec0aaaea07e8f7b4bfebfe1fb7b592ff03fcf
  | 2, 12 => 0xeded6cbfc0ff3fb4f3baddcbfeda53ceeb772dfb7b4213a5543fe8ecfd26bff0ff9fa3d49affc3fa7eced26bfd0ff9feb9cd7ff37f97
  | 2, 13 => 0xe8f5acbfe2fe1fb7f7baffcbfefa5bceebff2dfb696f3b2ff8b7cda5bcee3bb2cdb696f3a0aa8a24d80908ebff25683b7b5baff43fef
  | 2, 14 => 0xfc5f06fd7cffdb717c1bf5f3df6fc0806d554ffc3b7f7baffcbfefedfdecbfe2ff3fb7f7b8eecbb6fedfde82aa2a93fa3d6baffcbfa7
  | 2, 15 => 0xf8f726fffcfedfe3dc92ffa3f87fcff26fffcffdf737c1bfff3df6dcdf027ebcf1da42481bfff15b0fced26ffd4ffdfe3949bff53fb7
  | 3, 0 => 0x92000900000003f7ffbbfffbfffb5beeefffedff7f4213b5553ff8fcff26fffcffdff3fc92ffa3fc7fcff227ebcf9dff3fc80aaa2a47
  | 3, 1 => 0xfa000fd554fec3fc213f5553ff8de080fd554f7c2dc213f55537f8b7084fd554dfe25c213f55515f892652fd55456de48003f55515b0
  | 3, 2 => 0xff084fd554ffe3fc213f5553ff8ff084d9540ff23fc212d5053e78ff084f1110eda3fc21240002a48ff08490000a923fc213f5553ff8
  | 3, 3 => 0xff6d6fd554fffffd253f5553ffaff084fd554ffe3fc213f5553ff8ff084fd554ffe3fc213f5553ff8ff084fd554ffe3fc213f5553ff8
  | 3, 4 => 0xff2c6ff754fff7fc713fd5d3ffcffcb5fddddffebff2d7f7777ffadac31fdddd76cbfea3ff5f5fff9ff1adfd57fffe3fdb5bf5553fff
  | 3, 5 => 0xff18cff776ffe3fc633fdddbff8b73ceff776dff6dcf3bfdddb7fdb73cef3332cdb6dcf3a4888a24d92108ff77656c3fcb1bfdd53ffd
  | 3, 6 => 0xde5f0b7c3cf1da48483ff5f15b0ff4d4ffd54fffbfd353ff553ffeff3ceff776fff7fcf3bfdddbffdff3cef3332edb7fcf3a4888aa4d
  | 3, 7 => 0xb73eefff7edff7fd7d3ff5f3ffeff5f4ffd7cfffbfd7d2df0f3e7eff5f492828a93bfc693ff5f3ff8ff1a4ffd7cffe3797c3ff5f3df6
  | 3, 8 => 0xff884fffd4ffe3eb94bfff53fb7fae52fffd4fedfeb94b6ff03f87b7ac6fffd4dff6deb1bfff537fd92800fffd456c3fdffbffdfbfff
  | 3, 9 => 0xffff6ffffcfffffff7bfffdbfffb7bceffff6dff7ffb5bfff53fffffed6fffd4ffffffb5b6ff03fcfffed692a80a93ffe213fff53ff8
  | 3, 10 => 0x92929fffff56c24a4a7ffffd5b092929fffff56c24a4a76ffad58092929b7ebf50c24a4a7ceeed1209292992aab00024a4a64aaac000
  | 3, 11 => 0x979adb6abf01e24bdefffffd5b792f7b92aab001e4a4a7ffffd5b092929fffff56c24a4a7ffffd5b092929fffff56c24a4a7ffffd5b0
  | 3, 12 => 0xdad39fffff76cb6b4e7ffffddb2dad39fffff76cb6b4e67bbbcc92dad3992aab200acecbfffffd7b9b3b2fdabeb0e265e6b7ffffd5f8
  | 3, 13 => 0xb7bef92aab8936defbffffff7fdb7beffffffdff6de6b7fffff7f8b79adfffffdfe2cadaffffff7b5b2b6bfffffded65a7a7fffff5f4
  | 3, 14 => 0xb7beffffffdff6defbffffff7fdb7beffffffdff6defbfeffef7edb7befdbfebdf36defbfdfeff77db7befb7ebfd9f6defbfceeef36d
  | 3, 15 => 0xde9a9ffffff7c36b5e7fffffdb6dad79ffffff6dadefbffffff7fdb7beffffffdff6defbffffff7fdb7beffffffdff6defbffffff7fd
  | 4, 0 => 0xfffff92aaba93fffffffffffffffffff92aaba93f7b7e7fffffdf6dedf9ffffff7db7b7e7fffffdf6dedf9b7ebff1db7b7e64aaae846
  | 4, 1 => 0xfaf7bffffffedfebdefffffffb7faf7bffffffedfebdef6ffaff87faf7b92aaba81fea4a7ffffffb0ffffffffffffffffffedfaffe7f
  | 4, 2 => 0xffbefffffffff7fe6b7fffffff8ff9adfffffffe3fe6b7fffffff8ff9ad92aaba923fbfeffffffff7ffffffffffffffffffe4aaaea4f
  | 4, 3 => 0xfffffb6abfa9ffffffe4aaaea4ffffff92aaba93fffffe4aaaea4fffffffffffffffffffffffffffffffff92aaba93fff7f7fffffffe
  | 4, 4 => 0xfffff93eabf93ffffffceeefb6fffffff3bbbedbffffffceeefb6ffffffd3babed3fffffeceaefa6ffffff9eeefbb7ffffff6afaebcf
  | 4, 5 => 0xfffffdbfebff3ffffff6ffaffcffffffdbfebff3ffffffdfefff7ffffffb7ebff9ffffffedfaffe7ffffffb7ebff9ffffffedfaffe7f
  | 4, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffbffbffffff6ffaffcf
  | 4, 7 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 573 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 573 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 21 552 = true)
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
private theorem wjoin_528_573 : ∀ i, 528 ≤ i → i < 573 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_573 : ∀ i, 480 ≤ i → i < 573 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_573
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_573 : ∀ i, 384 ≤ i → i < 573 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_573
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_573 : ∀ i, 0 ≤ i → i < 573 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_573
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 573 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_573 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 573 then wireAt i else 0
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
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 11 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok z5_c2
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := range_split z5_m0_0 z5_b2
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := z5_m1_0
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
private theorem z6_c31 : span (Z 6) 6 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 998 → Z 6 i = true := span_ok z6_c31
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
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 998 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 998 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 998 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 998 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 998 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 998 → Z 6 i = true := z6_m4_0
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
private theorem z7_c26 : span (Z 7) 4 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 836 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 836 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 836 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 13 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446720850754273280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720850754273280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446720850754273280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113653__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (26 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (26 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113653__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446720850754273280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446720850754273280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113653__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113653__k11

theorem PEqualNP.Outside.V_meta_113653__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281938533025808796815858864729620480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113653__k11.Seven.upper, PEqualNP.Outside.V_meta_113653__k11.Seven.lower⟩
