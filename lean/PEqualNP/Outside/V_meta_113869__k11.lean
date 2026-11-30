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

namespace PEqualNP.Outside.V_meta_113869__k11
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
def goal_63 : Nat := 0xffffff88e0c08000ffffff88e0c08000ffffff88e0c08000ffffff88e0c08000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(3, 35), (6, 22), (7, 15), (7, 23), (7, 39), (8, 40), (9, 41), (10, 42), (11, 15), (11, 43), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (32, 40), (32, 48), (33, 35), (33, 41), (33, 49), (34, 35), (34, 42), (34, 50), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54)]
def r1sG : List Nat := [3, 6, 7, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 32, 32, 33, 33, 33, 34, 34, 34, 36, 36, 37, 37, 37, 38, 38, 38]
def r2sG : List Nat := [35, 22, 15, 23, 39, 40, 41, 42, 15, 43, 44, 15, 29, 45, 15, 30, 46, 48, 49, 22, 50, 23, 51, 22, 52, 23, 29, 53, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 40, 48, 35, 41, 49, 35, 42, 50, 44, 52, 39, 45, 53, 39, 46, 54]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40802410044720, 15423867398159, 29846081515555, 14414146572061, 14457214152744, 7786994801942, 29845847478056, 41897878887715, 30950157398038, 29850141139752, 14324338993167, 30902743674928, 14452684690984, 30945476875824, 30949653227568, 7855715913507, 29743120193039, 29850376941608]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 126
  | 6 => 930
  | 7 => 788
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x78ab7a3977f86d1d771c38b17659f05b73d6c78c730d311671cf08d26cf94bb76ab7f239689b5c2b648520d46412661363f697b063a4d82d62531cc8603766db5fd9e9c25e56b7345c9e57a358c3af6957bccbeb56382a53559bfb1a5507d741515079bc4f29cdb14ed2da0d4b710abb4b63a1d248ea7d82421a4e013e4335d83e400e993bcd510f3ba902993a73dc0433ca68763242a13f31a6b0f131832b182fc9b8e22e80b8b42e1f6bfc27d74021240fc93d210111c11fcacef91f44884e1f139f521cfb5dff13f4964f13c2771910e045e51074a05d0cd8242c0befdc4b0bb891de08e7813a062eb09e0524cb0404b8873e0300865902bad58a0208b0e3
  | 5, 1 => 0xff80fe89fcbe428afc353d12fa16bdc9f63d9584f637aab8f2f2f485f2f2dc26efc65f50ea5c1e90e727e803e70ceb2be1528627de5b56aed863e32cd7ec42ddd769ce4bd7524bf2d4e87294d4394036d0160c19cc242c38cb1c84efc8691cbac76b88b4c66b6b06c577f4f2c5403dfbc50eb80fc48e1d82c45a151fc3158424bfa2e3cebb2ec8d8b9e84034b5e0f083b0cfe35eb0b68054af6c00d1af500badaec16704ae341a80acf4e426ab732be0aa109372a905a175a8e734cca84ab352a4bc9fd1a1167e599e797b47996a040193353b7290cd149d88f5573387b30c56851a57fb7f6c50057f39e1a67b88e56b7a88c7bd78b615c2
  | 6, 0 => 0x123d766411647fb010db8f9d10b44504108d6dfb107ccc2b1065cf8310583fa80f4cb4460f3e842d0f1d4f220eb3078d0e8bff0b0e62efad0e38b01a0de3c6b80ddbb0630dd920b80d8980780d4965320d2b58b30d024bcf0ce0e7820cc9d8350cb26ec30c8aade10c1b642b0befdc4b0bed97cd0b9d7da709db0d9209b48a70094735c209357edd08d010fd088fc13e084de90c07e8fdfb07441a2a072a40d50705ff0506fc084b06b19df9065bde050625450a060fc5cf05a0c9810413f735038203d6032c26c102e750dd0282d72b02620266025e5084020c917501d1a7a201cfc98501abc2130179c445015e878b00d2cec2009c4fc80081e951007a657e
  | 6, 1 => 0x22a8c3ab227d76022260cf322251ff68223159e92226ea7e220256a9215bed4a20f4f61620ee334f20b95de6209e212c20232cb22012dee11ffca32d1f69216d1f5043851f1d5d6b1f1208151ef4fbe41eac8e6b1e94d6421e8cc30f1e85cffa1e647e261e2da6641d5b138f1d3d16731d285a801c404ed91b69c04a1ab036231a2642291995accb19801457195d11de195ba19d1939724f18f7901a18a57000184eaf2f17b577ad17a4fc3a178791461768039c1766b2a6173201d616c82cb91689081316827204160dc9d815ca650815c7d8c5156585c315231f5a1501900414b67c2e13dff2ac1357029e133c75d613252d4a12cfa252125b452f12529928
  | 6, 2 => 0x3334e2be333277b3331d4d4f3314b0603279df4b32387bf4321213ce31edca9031e189b731df89cb319c0e4f314451173131372930dc662330d3dabe30cbe07c308c36d73073fd1f3058c0652f40bbe82ef30acf2edb52a32ec5bb312e672da42e61a2d32e5d7cbc2e5ce8c32e2974592df5eb342d7c113b2d15b2c82d0007422c6fcbe02bc607db2ba593ef2b2d316e2ae09e972add4adb2a5e4fbe2a24ac5929e98c4a29d6dfe12984dc2429427218293ab39029034fd228dd2c2b288c9a65287524372747b56f271b511226b7adad26a38d71264d853d262c23dc262ad94125d5c2eb25b8c282250324b123c3623923b79f6e23844d18234fe4ab22ed074d
  | 6, 3 => 0x44a5e0ed4478554b4423555643ce69ec43c6392d439e8cbd42d3967142cf4f9941f6af72417cf75241676f024158260c4147ed984122f784411f391140e41ea940e243d540d5c5d33f72ef1b3f6dc2573f4d2ac13eb96c723e3495853e2197f13e1787fc3d0964093d07449d3ce31c9c3c9b23ae3c998df33c32255f3b97efe33b599c493afe19303ae911df3ae7d0a73ab08d623a7849183a5624e93a3ec4f939efcfc439e56b533985fbc8397c2e233963151439424d523882791f3842c449381b167138167ae637f30883379313b737866f11372947ae370d76eb36a75b3735c9ccf035bd6091355c5a49353ea5f834ce342b349cce1f34477e9433ca6876
  | 6, 4 => 0x54b5fefb549a0f15548d40e6544c680f5448f6175415a57f53d9e84553b3228f5346aa80530ce41e5300a5b052e5fe1d51d9883e515e6cf9511fcf9451042cd0509ce30e50723bfc502fe9644fbf89bc4f6cd6a04f5a5bb44ebb874b4def34be4de7ae424dcd83244d54c2514d5425494d4ed8184cfc41ec4ce105324cc978274cc1e3d64c973cc44c39d0ac4b63a1d24b3cfb964b1775224aef72714ae52d904a923ef74a3793cc4a1021ad49aa6efd497b25394979c319490a157348dc2ce348d7016f47a138654768e364476781d1474b720046e040d946c276fb469a7725466710ac460a130b45846c29456a0da9455c568f455665ca44fc023744bc1bd7
  | 6, 5 => 0x657d22846564cbee64e4416864cf1649649790ec648dba39643b9bd86403955063a95cdc63767e4c6361f6766354f84262de265e62d751786269df11615ffae861313ef860f263af60f128556070411f605f4d41605629eb600709f25ff46bb55fce5da45fbf855e5fb4ab965efa38285d06d9565c34a3835c22b63d5b4466685abdb0d15a9fccc95a4a351359d783b55995be8a597009a05951222e593d169a592e0344592bda1e58c3bd3f5890fe335804ecb357e86c0c57936a2d5770157457561487574635625722f9d856bf06615694a49256934c7f567eff6f565d012155ea1fdf55b4877655972db9555fc800550abdec54facecc54df006954d31b00
  | 6, 6 => 0x7875334a77d13a497730f7cf7713dfa776ed538b76611b7075f19626757b05b3752b6297752b5266750a9f48749da26373f63b11729c434e7298c597727e8ec5722597be7206a3bd71b0b9f0715b5fcd70e8ab197094df4c705e5a9c703d8e666f8047b06e87e6786e6c5dd66e67fb316e3fd4996de88ffb6d4c658e6d07e3fc6cfd091c6c73f9c46c6352d66c2e63206be2a0816bdd55766bc4638e6bb9c79b6b9577d26b748c796b324e146aed17256a937e0a6a81d0996a77798b6a5b304c69eb9c15699eb8cf69505dc3694f71c6692ce4c4690ea34068d60ea468169b1068142456679aee0e6710b3c066efe2e96632b3ca65d63a9a65c3b9976581a161
  | 6, 7 => 0x88a54dd58884cad288659a438847cad28838c26487fd623e87b30c56878245b787613c02875c9fc48756ab2f87406f7b872a8f3186ee53f2864adbad8638c832861b183485e4683685d58be585a6dfa285972e5d8587a68e84bd147584b43a9184a4658f8478f1b383edf39383cd53da8398f88d833ea177832abff282e564858284e8cd81f8d22381f7e2f181e036f781831c858115ff068112b49681029ce3808bda1d802683fb7f4fc0ba7f1ebb9f7e598b9a7e42c1317e26fd0f7e2239197dfc55fd7d36d36a7d08a3037c696c817b370d257ae098ff7a8400097a2ddffc7a13881a79fd4a7279c6cb7879baccb2798142b27954de5578eaae9c788e6d49
  | 6, 8 => 0x993d5a91986ce05e98594b849838bfd6982d24e2981c73f5980facca97b7c96d979c8cb39728d2d0969b27b3969ade58962ced2c961a901395f2c4f695aaf9f295a0b5119569885d952d84f894e29013949861fc945f04c8945ed8439432c4619408ef4b938889679387f31393733b5992e3794a92cfdff092c0287b923b4d4391fee71291edc15991d02bb9919d30bc9193c3f3916878a7913376dd90dff35d9067e28e8ffae1398f5c4ea28f42f14c8ef4e0b88ee7445a8ebfe1518e03bf888dfb79fb8d7d9de38d6ff02a8c46f0ff8c22ca0a8bf354c18bcca44d8b67f2148b0dc3298af03ffe8a90f3578a71e7b58a526cba8a3e9f4289b7e9ab8921a23c
  | 6, 9 => 0xac9c265eac37cd3babe9ad3babc22377aba228a7ab6263abab32ee62ab0c0567aabbbd70aa6fb7cdaa4d5ccaa9f65c2ca9f38682a99f6854a99e78cfa8fb1b0aa870f621a791a954a7876473a74832bda7402b2ea6f02346a6c9593ca6c6e40fa6402e78a60e9a5ba5e78c65a5a348c3a5894032a5860be7a57861d3a55b544aa52d92a2a4f793f7a49d2f4ca343322fa2f6125ca2845312a258083ca22b9cf5a1550e8fa137312ea05598a79fca1b3b9fc6456d9fa9cfbd9f90bdbe9f5d440c9e7a808a9e687bc49e4e20699d0005a59c64f7779c3e1d799c1200799b50b54e9b0878569a91fdfd9a6137be9a2c86ee9a2a9d959a11fa269970388c9941429c
  | 6, 10 => 0xc003e921bfd4ca81bfbd9318bed7367bbe4b7f02bde87088bdd718cdbd9f050dbd1e8435bc73d320bc16e74ebbf9cb49bbde858dbb1d02e4baf6eeddbaed8d9bbae1668cbae11e44ba9c55cfba7213bfba07fc03b9cb3344b8d98466b8c2e8eab8b723fbb7ed4b8fb7d870d8b773b5b2b76fe05cb74203acb6d0b279b68a4ec4b587f407b533010cb47a33c7b46aa33fb4124c57b2e55436b2d771ebb2b2d4fab23e9c82b1acf4cfb18b9d34b17ffef1b17f4a1cb153edfbb1072594b0ee3b4bb0b4d9f3b08a62bfb075012cb05185b0b04949e8b043c4f8b01037e0aff18c23aee7049fae761a3eae341a80ae064349adde4373add15b64ad5e3b4dacf202e9
  | 6, 11 => 0xd229e40ed1d895e8d15bca1bd123383dd069b8bfd04f4769d046bf35d03fda5ccfee193acfe7f674cf57f0a4cf257720cedeba5cce54800ecdfd96b0cdb7ea88cd4d26edccefe047cce1b1b3cc679555cc5fb16fcbd18687cbd0e412cb72cf32cb6d6a53cb47619ecaf4afa6ca9bbd7dca4b97b1c9e53fd7c9e51381c91682c8c8f46d55c861adecc83ab4abc7af3e81c719b06ec6e5a80bc6afe9e5c69b0de9c606effbc5ebaa19c5de68a4c59c8622c5938cacc56ca22bc4573584c444b9b7c441f0d2c42541b4c3dcc8edc3b221dbc2d4eaadc28832b6c26fd132c26d7433c1c6e78bc183ea12c10baab8c094a830c075be13c059f9f1c0371015c007898d
  | 6, 12 => 0xe36ac637e3433d8ae3337c46e3120e08e2989397e27ad973e21c3aa4e1c7cc57e1933521e16d968be11d63f9e1091038e106812ce0c609b9e077b685e047c9dbe03b2f70e0015e6edf0a453fdeab3ea4de6fc45fddb835e9dd780f48dd2e1100dcde9eaedcbed201dc8c2deedc711ea0dc0f5572dc078996db8b834bdb039208d99fdf10d8f6c28dd8af0c8ed833f3e3d801cf71d7f553e4d7ecf578d7a547b1d794942dd775e161d775d268d72b0c30d6e942bbd6b80a9dd6859cf8d5c70b38d5becfc7d5abc77fd5620d4dd52481e5d4ddf538d48eede0d3ca4879d3988779d3976826d36cc114d32121c4d312589bd3011eefd2a19f05d2534c70d2422f7a
  | 6, 13 => 0xf55a79e4f504f1f2f50128d5f4bf348ef48d1ed8f2ef1263f251f23cf23fb4abf1826b90f118a607f0fbb5f9f0c74a18f0c12065f0026914eff505e1efeea7d8efe91a23efcc3f19ef9e407fef9b0472ef492c0beee96a41ee1892baee086729edef1a14ed5ee482ecfa83f3ecf0a546ecd78c36ec993de7ec765e07ec48cb62ebf806dfebc34147eb735b7feb6d7619eb60b92eeb44d4bdeb112028ea9bc983ea9b73f1e9eff5dce93baf3fe9240345e8e2d05ee8ac5fd4e7f1932be7dc16d3e79600c1e788c630e724024ae70ceb2be6d02c2ee6a3e1f4e689cb6ce66d584ee59f57d4e598f35be572c578e546899ce507d126e4c5bc9de47faa4ae4162ea8
  | 6, 14 => 0xffbed04cff80fe89ff6cf4caff63f199ff62afe9fe1b79eefe08e54afdd331f3fd5e5c61fd47ac96fd369144fcf7cf8afc7258b5fc194883fb7326b3faff73f6facbbf61fac7ecb7fa81fc75fa407ab6fa16bdc9f9cfe9f3f97d1e85f971c79ef945d08bf8e35ce1f8ce71c0f8c33da4f813c818f719df12f66aa5d1f6561caff6447800f61a9dc8
  | 7, 0 => 0x123d766411fbf13d11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd9107d60a21073d4a3106456270f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee07fa652907ca88f7077170cc0758a4b0072cc77206fc084b06edc883068b8800065beee50625450a05fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274027df79d024753ff020c917501fc841c0143c50100fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x2844556e27f476ae27bd9fd72783a86726e9630d269d98d625f1c52f2527789824fc49b024de8959246bb5092458c7552452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501995accb18fbccf41872376216be2ba416a993be1660a9ab15ca65081502b3ab14d64f4e14ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67213159a4e12e935f112718a3412518a1a
  | 7, 2 => 0x3be403123bca0a203bb48dc83b4b41b53b2b78583b0c847d3ae7d0a73aca590b38ed93633882791f3800e7bd37f376e33728610b3726a6e33686c9cc35ee7aef35a0434c35847f2a3542839333cfe40333c0338b33ab47e9337bd49d328c7aad3237c45431fb38f831e189b731b123d5317830773155c7bc30da0ebd30cbe07c30ad98653073fd1f305e65283058c065302f7f702ff722cb2f7ab1342e7477fe2e672da42e5ce8c32dd41b8d2da2f9af2d15b2c82cec9af42c7a8afd2c100d5c2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd
  | 7, 3 => 0x4fed32064f161cee4ea184244e0075444def34be4d02db804cf333df4ce293504cd677234c7f67984c2c42b44c06b8254a7891e54a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044fe51e3443626984421c37643839dd5437ad2c44318d0d442d7453842cf4f9941d1bbf6416bc30e40cf7f42405b27603ffd25853faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3c118eb4
  | 7, 4 => 0x62c48a1a624424396222d9da61e3275261ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f60507374603a407f6013d73a600317915fa7d13f5ee98ae25ea5d7675e099f4d5df407db5db1c70e5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3596a63ac595c1ae8591f854a58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe9503c2a785004196a
  | 7, 5 => 0x793b92217925775678ed8fab78e5caf778247a4177d13a4977c869c377a8227577a4d5ec777bbe187778a69a7733446677161f9976d426d375a50a60758f9198753e177d75147bab73f63b1173c9d6b47333f1ae7298c5977220167d720dae277202970771c04099717442d67147ddb0709395f47051442e704d82d86fe300196fbc80dc6fb69bbc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d9d83796d2c97716bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569505dc369312ed5672bcafc6710b3c06645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f9
  | 7, 6 => 0x900c538b8ffa387b8f8d1c798f8821bc8dc45a808dc125a48d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea418a3e9f4289b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e88083ac2879233e5871cce66868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff06804e352d800c08e37ed86a567ec4ae837e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5
  | 7, 7 => 0xa547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a30dd66ea2f85a16a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0da3fd3a05598a79fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d2d330c9cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69ab8b7ce9a2c86ee99eeea2499a208f7997ef51b99595eda9949cbf999330d2b98c0fff498bbfcc5983672d69794ee85978f8c23973aef199716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df019274261d922d4f2d9224dfdb904ea41b
  | 7, 8 => 0xbd1e4c92bd158983bcdb9dfebca54e74bc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b533010cb511a1d5b43a8cbdb4368c92b3df80e7b34a8473b32ec8b4b151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3abd1ce00abadfb45ab083cc7aaca9169aabe9f12aab824efaaa2ac27a98c50e3a9578f43a9399454a9219e7ba8af8f5ca8832affa835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a55b544a
  | 7, 9 => 0xd14559c6d04f4769cfcea77fcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070cc576b08cbd18687cba5222acb54035dcb045f54cafd6bbdcaf3b50fcaae8294ca9bbd7dca5cc39cca472c2aca3c7572c927175ac9202378c85a12cdc8393e20c8261d77c74e1866c74069bcc730abb0c71353fdc6eb9d8dc5dfd410c5c1d921c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3e0fed7c3dcc8edc3c4d2fec32c5e84c3210f03c26d7433c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc021465fc003e921bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bb
  | 7, 10 => 0xe3b8f07de3b4f0e8e334c597e27d7739e26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0015e6edeee27ecde776508de5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dce8d6aedcccb1b4dcc7593ddcbc7251dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb399693dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed7f553e4d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d4823c91d3c8b82fd3976826d392c3c9d37a265ed36cc114d3460116d29d4c98d1fce127d1f178f1
  | 7, 11 => 0xf8e49492f8d00aecf7d55f41f7ac38b7f799c4cdf78bea83f76d0a1af74446bef6a2d07af672b767f62e76c6f5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f283dbbcf238b68ff226975ef2184e9af1ca359af1826b90f101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf002dfd9f0026914efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec993de7ec8750edebfb57f7ebcba282eb112028eae4bbcbeaddbe6feadcbe92e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e792017be6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae4bbaa12e4716d0f
  | 7, 12 => 0xffc22430ffbd0a64ff7b92f2ff63f199fd53b015fcf7cf8afc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb579f69facbbf61fa9f5b04fa42ca62fa0265aef9ce9059f9bc3353f978b0ddf91bc0fb
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000555500003333333333330000333300003333
  | 0, 3 => 0xffff0f0fffff0000ffff0000ffff0000ffff0000f0f00000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f0
  | 0, 4 => 0x55005500550055003300ff003300ff00330033333333330033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 5 => 0xff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa0055005555555555
  | 0, 6 => 0xff00ffff00ff0000ff00ff55ff55ff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000f000ff00ff00aa00aa00ff00ff0000000000ff0000ffff0000
  | 0, 7 => 0xa0a0a0a0a0a0a0a050505050f0f0f0f0505050505050505030303030f0f0f0f030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 8 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c
  | 0, 9 => 0xf0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 10 => 0x22222222222222221f1f1f1f1f1f1f1f111155551111555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff
  | 0, 11 => 0x333322223333222233330000333300003300ff003300ff003300330033003300323232323232323230303030f0f0f0f030303030303030302222aaaa2222aaaa
  | 0, 12 => 0x3333cccc3333cccc333377773333777733333333ffffffff33333333cccccccc333333333f3f3f3f333333333333333333333333303030303333333300000000
  | 0, 13 => 0x505050505050505044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff
  | 0, 14 => 0x555555555050505055555555000000005555444455554444555500005555000055445544554455445500550055005500545454545454545450505050f0f0f0f0
  | 0, 15 => 0x5555aaaa5555aaaa555577775555777755555555ffffffff55555555aaaaaaaa555555555f5f5f5f5555555555ff55ff55555555555555555555555555005500
  | 1, 0 => 0x66666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa55775577557755775555ffff5555ffff
  | 1, 1 => 0x88888888cccccccc88888888aaaaaaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 2 => 0xa0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998f8f8f8f8f8f8f8f
  | 1, 3 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a88888a8a88888a888a888a888a888a5a5a5a5a5a5a5a5a0aaa0aaa0aaa0aa
  | 1, 4 => 0xaaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa00aa00aa888888aa888888aa55aa55aa55aa55aa00ff00aa00ff00aa00aaaaaa00aaaaaa00aa00aa00aa00
  | 1, 5 => 0xaaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8
  | 1, 6 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaa88aaaaaa88
  | 1, 7 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 8 => 0xababababababababaaffaaffaaffaaffaaffaaaaaaffaaaaaabbaabbaabbaabbaaaaffffaaaaffffaaaabbbbaaaabbbbaaaaaaaaffffffffaaaaaaaaafafafaf
  | 1, 9 => 0xc000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaafaf0f0fafaf0f0fafaaafaaafaaafaa
  | 1, 10 => 0xc8c88888c8c88888c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000
  | 1, 11 => 0xccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0
  | 1, 12 => 0xcccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8
  | 1, 13 => 0xccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000cccccc88cccccc88
  | 1, 14 => 0xccccddddccccddddccccccccffffffffcccccccccfcfcfcfcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000
  | 1, 15 => 0xcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcf0f0fcfcf0f0fcfcccfcccfcccfcccdcdcdcdcdcdcdcdccffccffccffccffccff00ffccff00ffccccffffccccffff
  | 2, 0 => 0xe0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0e0c0e0c0e0c0e0c0ddddddddddddddddddddddddccccccccdddd5555dddd5555cfcfcfcfcfcfcfcf
  | 2, 1 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaa
  | 2, 2 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaae0e0a0a0eeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccc
  | 2, 3 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 4 => 0xf0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000ff00f000ff00f000f000f0f0f0f0
  | 2, 5 => 0xf0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a000f0f0a000f0f08080f0f08080f0f00f0ff0f00f0ff0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000
  | 2, 6 => 0xf0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0
  | 2, 7 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0
  | 2, 8 => 0xf0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 2, 9 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0f0f0f0f0ff0000f0ff0000
  | 2, 10 => 0xfafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0
  | 2, 11 => 0xfafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaa
  | 2, 12 => 0xfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccccccccccfc00fc00fc00fc00
  | 2, 13 => 0xfefefefefefefefefefefefef0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0
  | 2, 14 => 0xff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000
  | 2, 15 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00a000a000
  | 3, 0 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ff55ff55ff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 1 => 0xff55ff00ff55ff00ff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff00ff0fff00ff0f0f0fff0f0f0fff00ffffff00ffff
  | 3, 2 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff88ff88ff00ff00ff88ff8888888888ff88ff00ff88ff00ff55ff55ff55ff55ff55ff5555555555
  | 3, 3 => 0xffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 4 => 0xffccff00ffccff00ffccff00ff00ff00ffccff00f0c0f000ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00
  | 3, 5 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffccf0c0f0c0ffccffccccccccccffccffcc00000000
  | 3, 6 => 0xfffafffaf0f0f0f0fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 3, 7 => 0xffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcf0f0f0f0fffafffafffafffa
  | 3, 8 => 0xffff0000ffff0f0fffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000
  | 3, 9 => 0xffff333333333333ffff0f0fffff0f0fffff0f0fffff0000ffff0f0f0f0f0f0fffff0f00ffff0f00ffff00ffffff00ffffff00ff00ff00ffffff0000ffffffff
  | 3, 10 => 0xffffaa00ffff0000ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff0000ffff8800ffff8800ffff5555ffff5555ffff555555555555ffff3333ffff3333
  | 3, 11 => 0xffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 3, 12 => 0xffffeeeeffffeeeeffffccccffffccccffffccccffff0000ffffccccf0f0c0c0ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 3, 13 => 0xfffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 3, 14 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ffccff00ffffff00ff00ff00ffffff00f0f0f000ffffff0000000000fffffcfcfffffcfcfffffcfcf0f0f0f0
  | 3, 15 => 0xfffffff0fffffff0fffffff0f0f0f0f0ffffffccffffffccffffffccccccccccffffffcc00000000ffffffaaffffffaaffffffaaaaaaaaaaffffffaa00000000
  | 4, 0 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 1 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00
  | 4, 2 => 0xfffffffff0f0f000fffffffff0f0c0c0fffffffff0f0a0a0fffffffff0f00000fffffffff0c0f0c0fffffffff000f000ffffffffeeeeeeeeffffffffe0e0e0e0
  | 4, 3 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2007198350091500200719834e48d500200719aa370be500200701833c8be500200771833d0aa500200719833488450020071983360b5500200719833489d5002006f583500e4500200719834108d5002007198336095500200719833d099500200700ec2f834500200719833d085500200701832f8635001c65dd403d0be5
  | 5, 0, 1 => 0x20060d403d07f50020071983414e45001c660cec2d40a50020071983364b55002007198336495500200701833b07950020071983364865001f8719403d0a0500200719832546b5002007198346c8d500200701833d07b500200719402f8695001c660cd92540a50020060d403d0ab5002007198350087500200719223d0be5
  | 5, 0, 2 => 0x1c660d402f864500183500f42f8205002006f983500ac5002007017c3d079500200500f42f8395002007197e3b0be50020071983450f450020060cec2f81f5002005c9403d0be50020060d402f867500200719833b09c5001d971979500f4500200719833b0b5500200718f42f852500200701833b0b55001f2719403d0b75
  | 5, 0, 3 => 0x2005f0ec2f81e5001c060cec2f80a500200700f42d4345001c660d403d07c500200701833d0bc500200700f42f835500200719833489a5002007198341ce45002007157c3d0be5002007017c3d0b5500200719833b09d5002007190723434583200719832548d6002006fd835008d50020060d2b3d0be50020060d072341e5
  | 5, 0, 4 => 0x2007cd713d0be50020071983358be500200709833b0be500200719834188d5001c05f0f42f80a500210801c660c8d500200719832746d500200705833d0b5500200718d227434500200701833b0be50020060cd22741e500200719833b07b5002007017c2f8625002005f0f42f81f5002007197c2f863500200799a7501155
  | 5, 0, 5 => 0x200718ec2f8355001c660d403d0b25002007198341c88500200719a53d0be5002007197c3b0b5500200719834148d500200718d9254345001c6500f42f83750020079183388be5001c660d403a8be50020071983234565002007017c3d0be50020060cd92541e5001bc60d403d0be5002007197c3b07950020071940374be5
  | 5, 0, 6 => 0x2007d9403d0b7500200719833b4b550020060cf42f84f5001c660d072340a5002007198335c955002007197c3bcbe500200719833b0b6500200701823d0be500200701832d462500200718ec2d43450020060cf42d41f500200719832d46350020071979500e45801f6500f42808d600200719832f86c50020060cec2d41e5
  | 5, 0, 7 => 0x2007197c3b0be5001c660d363d0be5001c660cd22740a500200701833d0b5500200719833489c5002007017c3b0be5001c660cf42f84a500200719403d0825001c65f0ec2f80a5001c060cf42d40a50020060d4038cbe5002007198341c8d500200719403d0a3500200719833489b5
  | 6, 0, 0 => 0x200719833d0cb2f9800801e3719832f84960020071983578be18980071983500f42b00a600200719a967583501800861ea719833d0be6002007197c500f42f9800829c660d402c4626002006b140370be079800801c660d40348ac60020071979500be189800801de60d402a8626001c6500f42f834029800801c6500f42f8a2600200719833d0be259800801c6500f93d0be6
  | 6, 0, 1 => 0x2207d1bb500f42f9800801c6610f42f80260020071983500f4315800801c660d61500be6002007f1c660d402f9800801c660cf432049600200701403d0be0d1800801c65f0f4348be60020071983490f42f9800871c65d9403d0be6002007198349cf42f9800801c660cd22548d600200719834b8f42f980080dc660cf42f80a60020071983500f41f9800801c660cf4300026
  | 6, 0, 2 => 0x200719833d0be139800801c6500f43182960020060d5f3d095079800801c669cf42f849600218801c6675833d1800801c660d203d0be60020071983501133d1800862007197d3d0be60020060d403d0be079800801c66a5832f849600200719834bcf42f980000200719833489d500200769c660d40189800801c66a9833d0be6001c660d263d0be029800801c65f1293d0be6
  | 6, 0, 3 => 0x20071983500f42b1800801c657cf42543460020f719a860d402f9800801c660d40420f4600200719403d0be0d1800801c66d97c3d0be60020071983538f41e58007199f500f42800a60020071983500f4311800801f770d403d0be6002007198350079189800801c66b126370be600218801c260cf42f9800801c66bd833d0be6002007dd403d0be0e9800801c660d393d0be6
  | 6, 0, 4 => 0x83e0071983500a0235c00801c66d1a960cbe60021f801c65f0f42f980080e00719833d0be600220769bb60d403d1800801c660d403f8be60020071980500f42f9800801c663583500be600200739833d0be111800862007197c3d07960020060d323d0be07980080183500d42f81e60020071983494f42f9800801c65e5403d0b160020071983500f4309800801d260d403d0746
  | 6, 0, 5 => 0x2146ed83500f42f9800801c660d263d0be6001833d0be1241e029800801c660d403d0ae60021c7199d5d9403d180081dc660d403d0b16002206ed83500f41e5800815c660d403d0766801c662583500f42f9c00801c660d403d0976002006d91f3d0be07980086200719833bcbe6002007d9a960d402f9800801c6500f426034600200719323d0be0d1800801d760d403d0be6
  | 6, 0, 6 => 0x20061d83500f42f9800801c660d62348be60020067583500f4079800801c660d402d4626001f4719403d0be029800801c65f0f42f8496801c664d83500f42f9c008620060cf41e41e60020071992500f42f9800801d360d403d0be6001c63d0be12434029800801e669d40388be600200719833d079009800801c663d403d0796002007dda2500f42f9800801c660d402dc626
  | 6, 0, 7 => 0x200719493d0be0d1800801c660d553d0be600218801c63d0790d1800801c660cf42f82e600218801f660cf42f980071983578f42f80a6002007199f5e5403d1800801c660d3e3d0be60020070583500f42f9800801c660d4043cbe6001c65e5403d0be02980077983500f42a80a600200719834c4f42f9800801c667d403d0a060020071982500f42f9800801c660d1b3d0be6
  | 6, 0, 8 => 0x20071983500ce15d8008620079983388be6801e660d40388be125c00801c660d403d077600200719403d0be0d980071983500f43040560020071983500f42e5800801c660d1f3b0be6002007198350115235800801c6701833b0be60020071983500f4301800801c660d402f825600218801c65f0f42d5800871c65d8f42f8496801f775583500f42f9c00801c6675403d0346
  | 6, 0, 9 => 0x2007dd71500f41e5800801c6681403d0be600200719831e462125800769c660d403d00a60020071983500f4329800801c660d403346260020076dc660d403d1800801c6611403d0be6001c660d413d0be01d800801c660d404248d6801c660d303d0be125c00801c660cf42f85160020060cf42f849079a08801f7719403d0be7801c660d40390be1e5c00801c66d17c3d0be6
  | 6, 0, 10 => 0x20071983500be16d800801c65e5403d0be60020077983500f42a9800801c660cf52f802600218801c660cf42f1800801c660d40388ac600200719833d0ac125800801f4719403d0be60021c7d976500f42f98008620060cf42d41e6001c660d403d07902980086200718f42f83560020b71983500f42f9800871c66d1763d0be600200718f42f8490d1800801c660cf42d4026
  | 6, 0, 11 => 0x200719ac500dc1e5800801b460cf42f81e6002007ade3719832f9800861c660cec2f80a600213801c660cf42f980086200718f42d4346002007198e500be171800801c660cfe2f84960020071983578f42f98008620071983364be6002007198350107235800801c660d6d3b0be6002007dd40474f42f9800801f7719263d0be600200791c660cf42f9800829c660d403d0b16
  | 6, 0, 12 => 0x2007194a3d0be0b5800801c660d40274626002007d9403d0be0d180086200719833d0a66002007b5c060cf42f980072183500f42f809600200719b43d0be0d1800801c660d40458be6001c660cf434cbe029800871c6500f42f83860021b801f7500f42f9800801cc719833d0be60020070183500f41e5800801c660d6c3b0be600200500f41e4340798000020071983364955
  | 6, 0, 13 => 0x20071983578d82f9800821c65d9403d0be6002007199860d403d1800801da71983500f4600218801c660ce42f9800801c660d404288d600218801c65f0be189800801c660d403d0586001c660d403d0b702980086200719833d0b6600218801c060cec2f9800801c660d403d09b6002007c1c660cf42f9800801c6671403d0a060020f71983500e92f980080dc660cf42f8026
  | 6, 0, 14 => 0x1c63d0be0d00a01d800801c660d40390aa600200719303d0be0d1800881bb60d402f8626001bb60d403d0be001800801e660d40388ac6001c660d403d0b5029800801c660d402f81160020071983500f41e5800801e6500e22f8346001833d0be0780a01d800801c660d40454626002007199f3d0a0125800801c660d4047088600200719403d0be099800801834c0f42f81e6
  | 6, 0, 15 => 0x20070183500f42d580086600719833d0b5600200719403d0be0c9800801c660cff3d0be60020060d40364be079800801c660cbe188026002007199d5e5403d180086200719833b0be60020060d403d0be031800801dc719833d0be6001f871983500f42f9800801c6651403d0be6801c660d403d0c92f9c00801c660d303d0ac6001c660d403a4be00d800801c6675403d0a06
  | 6, 1, 0 => 0x218801c62f8620d1800801c6500d92f834600200719833d0ca125800861c660d353b0be6002007198341cf4235800801c060d7c3d0be60020071583500f42f9800801c660d402f861600218719835a8f42f9800801c660d2e390be600200719833d0d32f9800801f5719403d0be60020071983500f72f9800801c660d40440be600218801832f862079800801c660d323d0796
  | 6, 1, 1 => 0x20060cf42f81e01d80080183500e42f81e600200719c05f0f42f980000200719833b0b5500200719b247cf42f9800801c6501213d0be6002007d1c63d0be125800719833d0791240a600200719ac500e72f9800801c660cf42f83e6002007197c500ec2f9800801c660d403d0b760021a801c660cec2f980080183500f42981e600200719b647cf41e580080183500f82f8166
  | 6, 1, 2 => 0x200718f42f83401d800801c6500e42f83460020071983500f52f9800801c660d2d3d0be60020071983500f42e1800801c660d403f0be60020071983510f42f9800801c660d403d0b5600218801e3719832f9a007ddc6500f42808d700200719403d0a60d1800829c660cf42c449600200719835008d151800801c65e4f42f849600200779833d0aa1258007edc660d403d0be6
  | 6, 1, 3 => 0x20060d403b0be079800801c6500d52f8346002006fd83500f42f9800801c660d4b3d0be6001c660d404708d02980083dc660d402f86560020060d40388be041800801c6500f42f833600200719834d0f42f9800801c660cf4348b5600200779c65e5403d1800801f75c5402f86260020060d6d348be079800801c660d403d09c60020060d073d0be079800801c460d403d0be6
  | 6, 1, 4 => 0x1c660d403d09d02980086200719a960cbe6002007a5834a4f42f9800861c660d5c3d0be6002007dd7f500f42f9800801c660d402f86360020071983500d2275800801c660d263d0a66002007d9403d0be281800801c65b4d22f834600200719834a4f42d5800801fa719403d0a060020f719833a4be125800801c641cf42f834683200719833d0be255c0071983500be1880a6
  | 6, 1, 5 => 0x200500be18834079800801c660cf41e44960020071983500e82f9800801c660d403d0cd6002187197c3d0be029800801c660d402f86660020071983500f41cda00735c660d403d0be70020a7199c60d403d1800801eb60cf42f81e6002007197e500f42f9800801c6500ec2f834600218801c669cf42f9800801c6615403d0be60020060d403d0be07d800801da719833d0496
  | 6, 1, 6 => 0x20077983500f4201800801c660cf42f8416002007ddc6500f42dd80080148500f42f8346002007198359cd22f9800801c65e1403d0be600218801c05f0f42f9800801c660d6d2f86d60020078d83500be079800801c65f0f43b0be600200719ac500be1a9800801c660d40408796002007adc63d0be0d1800801c660d40390a06001c660d40454f4029800801c060d402f8626
  | 6, 1, 7 => 0x2007d983500f41e5800801c660d5f254626002207c983500f42f980071983500f42c404600200719b460cf41e5800801c660d402f86260021860cf42f81e029800801c660d404708d60020078dc6500be0d1800871c66a576500be6002007e5c660d403d1800801c660d40404f46001c660cf42f80a009800801c660d002f84060020077983501123d1800861c660cf42f84b6
  | 6, 1, 8 => 0x20069d403d0be079800801c65b0f42f834600218801c65f0f42f9800801c060cf42f8026002006a583500be079800801c660d403d0756002007199a500f42f9800861c63d0be0d00a60020071983500ed2f9800801c660d403c8be60020071983500f4275a0071976500f42808d700200719833d0b7125800801c660d4e3d0be60020060d6c3d0be079800801834a4f42f80e6
  | 6, 1, 9 => 0x200719834c0f41e5800872007d9403d0be600200745c660d403d1800801c660cf43489d600200719833f0be125800801c660d40454f4600200719834b0f42f9800801c660d4035cbe60020071983500f4211800801c660cf42f847600200719834c8be189800801c660cf42f83c60020079983500e21e5800801f3719833d0be600200719833d0b5125800801c660d3b3d0be6
  | 6, 1, 10 => 0x1f75c5403d0be029800801ed4a4f42f8346002007198f500f42f9800719832f8621240a60020071983500f42a1800829d971983500f4600200719a7494f42f9800801de60d40390aa600200719b647cbe18980086200700f42f8346001c660cf41e40a01d800881bb60d403d0be60021c861c65d8f42f9800861c65f1353d0be600217801c660cf42f9800801c66a5402f8346
  | 6, 1, 11 => 0x200719833d0be16980086200718f42f8346001c660d353d0be009800801c660d6e3d0be6002007199d60d4018980086200719831e46260020071981500f42f980080183500f42f81d60020071d833d0be009800801c660d403647960020075183500f42f980080183500f42841e600218801833d0be07980080183514f42f81e600200719833d0be009800882007d1403d0be6
  | 6, 1, 12 => 0x20071983500e41e5800801e660d402f868600200719833d0be135800861c64d4f42f8346002005f1403d0be079800801f47adc63d0be6001c060d403d0be02980080183500f42a81260020071976500f42dd800500f42f8340780a600200500f42f8a207980071976500f42f801600218801c660cf42b1a0071983500f42b0497001c66b140370be029800861834d4f42f81e6
  | 6, 1, 13 => 0x2007198341cf41e5800801c660d40430f460020071983500f41ed800801f75c5403d0be6002007d1e3719402f9800801c660cbe1884968220071983500f4235c0080183500f430c14600200719834708d12580087176500f42f81e60020060d2e3d0be079800801c660d15414f460020071983500d9255800861c660cf42f807600200719833d07901d800801c660d403d0a46
  | 6, 1, 14 => 0x20071983500ec1e5a0071979500f42f879700200719403d0c50d1800801c660d58500f4600200719835010d3d1800801c660d66500be60022060d403d0be085a00739c660d403d0be7001c660d5f3d095029800801c65ed403d0be60020071983424f425580071983500f42f80a600200719833d09d125800801c660d6d348796002007192e3d0be0d180080dc660cf42f8486
  | 6, 1, 15 => 0x200719ac500dc2f9800801f75c5323d0be60020071983454f412580080183500791881e600218801c160cf42f980084600719835008d600000801c060cec2f9400801c660d403d0786002007adda719833d1800801c660cd22f83b600218801c667cf428180086200719823d0be60020071983500e4255800809c6500f42f831600200719835011123580086200719832d4626
  | 6, 2, 0 => 0x218801c660cf41dd800801c66b17a500be600218801c660cf42e580086200719833d0c0600200719401e4620d1800801f660d402f862600200799be60d402f980080183500f42b01e600200719b460cbe189800881bb60cf42f8496002007adc660cf41e5800719834c8f42f80a600210801c660cf42f9800801c060d403d0be600200500f42f834079800801c660d403d0bf6
  | 6, 2, 1 => 0x20071983418f42f9800801c660d072f88d600200719403d0be06d800801c660d4045c8d60020f719835b0e92f980086200719843d0be60020078dc660d401e580080183500f425c1e6002007198351cf42f9800801d560d40388be600200701833d0d22f9800801c6500f42b034600203801833d0be079800801e860d403d0be6001c66d91f3d0be029800801e3769c660d406
  | 6, 2, 2 => 0x218719833d079029800801c667d403d0836002007198354d403d1800719832f86202807600200719a360d402f9800801c660d5f3d0956002007b5833d0be141800801eb60d293d0be600200719833d0d9255800801c66d8f42f85360020071983500f42f9800801c660d302f8626002007198c3d0be10980080e00718f42f83460020060d263d0be079800801c660d5f3d0866
  | 6, 2, 3 => 0x20067d403d0a0079a0071983500fd3d0be7002007998350115389800801c660cf42f80f600200719835f0ec2f9800801c6701833d0b5600218829c660cf42c580086200719793d0be600218801de60cf42a9800801c660d6c3d079600200719263d0be0d180083de271983500be6001c667583500f4029800801c760d403d0be60020071983500ec2d5800862007d1c63d0be6
  | 6, 2, 4 => 0x200719b647cf42f9800801f75c4f42f849600200701833d0be255800801c660d40360be60020071983500f42ed800801d060d402f85e600218801c060cf41e5800801c669d403d0796002007198357cf42d5800801c66a5835007960020071983500f4261800801c660d323d0be6801d571983500f4281c00801c660d40350be60020071983500f40a9800801de6f583500f46
  | 6, 2, 5 => 0x200719ac370be125800801c060cf42f8b5600200719832f86201d800801c660cf42f846600200779834b8f42a9800801c660d402f82c600200719834f4f42f980086200769c660cf460020071983500a6189800801c660d403d07a6001c660cf42f849029800801c65e5403d08d60021883dc660ce92f9800801c660cf42f8566002007b5834a4f41e5800801c6699403d0be6
  | 6, 2, 6 => 0x2007198347107235800801f4500f42f81e600183500f41e41e029800801c260d403d0be600200719835a0f42f9800801c662d833d0be60020071983414f42f9800801c060cf42f8496002003d0be12434079800801c660d403d0556002007199d60d403d1800801c660d493d0be60020c71983500e92f9800801c65f5403d0be600218719833d0b502980086200719833d0796
  | 6, 2, 7 => 0x2007197c500f41e5800801c660d6d3489d600218801c060cf42d5800801c660d40454e4600200719833d0ec2d5800719403d0790d00a6001f660d403d0be02980080183578f42f81e60020071940370be091800801c660d6c3d09c6001c66d1833d0be02980082983500f42c41e600218719834d4f41e5800801f74a51f3d0be6002005e5403d0be079800801c660d072f8626
  | 6, 2, 8 => 0x200719834b8f41e580085a00719833d0be600200719834ccf42f980083e0071983500a66001e660d40388be029800801c660d403bcbe600200719833d0be125800801c660d403d0c76002007195e3d0be0d1800801c660d40398be600000801c05f0f42f940086200715833d0be600218801c660cbe185800829c6500f42c434600200779403d0aa0d1800801c6645403d0726
  | 6, 2, 9 => 0x20f719403a4be0d180086200719833d0b560020071983508f42f9800801c660d40408be60020076983500f407980080583500f42f81c60020071983540f42f9800719834c0f42f80a60020071983544f425580083d83500e92f81e60021c71976500f41e5800801c6500f42f85d60020071983564f4255800862007197c3b0be6002007adc660cbe18980086200719833d0b76
  | 6, 2, 10 => 0x2207adbb60cf42f980071983500d92f80a600200719833b0be009800801c660d403d071600200719b460cf42f9800861c660d353d0b560020071983500be05d800801c660d403ecbe60020060d403d0be0c1800801da719403d034600200725c6500f42f980086200719833d4be6002007d94047cf42f980080183500f41e41e60020071983348be275800801c66d11f3d0be6
  | 6, 2, 11 => 0x20079983500e22f980086200718ec2f83460020071983500d22998008620060cf42f81f6001c6619403d0be021800801c660d403d0a5600218801c660cbe18d800801c660d6c2f86260021c71976500f42dd800801c65f1403d0b5600218719832f8620298008620060cec2f81e684a00719834a4f42f9c00801c6500f41e434600218801c63d0be0cd800801f660d403d0be6
  | 6, 2, 12 => 0x200501213d0be079800801c660d263d0796001c660cf42f80a01d80071983500e42f80a60020060d403d0b707980086200701832f8626002007199d60cf4125800801c660d303d0be600200719a7500be189800881e36ed83500be60020071983500f40a180071983500f42980a60021880dc660cf42f980080e00719833d0796862007d9c660cf42f9c00862007197e3d0be6
  | 6, 2, 13 => 0x1c660d6d348be029800801c6500fa2f82b6001c660d073d0be029800801c660d403d0bc60020060d403d0b5079800801c6500f42f835600200719403d0b70d1800801c660d402f86b6002007b5834a4be189800801df60d293d0be600200719833d0be131800801c660d403d0b460020071983500f4055800801c66b140370a660020071983500f42f5800801c647cf42f8226
  | 6, 2, 14 => 0x2007d99d60d403d1800801c660d403d09a600200719833d0be10d800801c66d19d60cf4600200719833d0cc0fd80086200719832f8626001c660d403b0be029800801c660d5f3649560020060d463d0be06180086200719834708d600200719403d0b50d1800801c660d40364be60020071983530be18980071983500be23c0a60020072d83500f42f9800801c669d40454f46
  | 6, 2, 15 => 0x218839c660cf42f9800719402f8620d00a60020071983500f42c1800801c6500f428027600218719834d4be189800801c660d403d0a66001eb719833d0be029800801c660d0a348be6002007198a500f42f9800801d660d293d0be600218801c660ced2f9800829c660d5e3d0b1600218801c660cf22f980086200719833d09d600183500be1881e029800829c65e5403d0b16
  | 6, 3, 0 => 0x2007199060d403d1800882186ed833d0be60020071983568f42f9a007d983500f42f88d7002007018347cf42f9800801c660d403c4be60020060cf41e449079800801c660d633d0be600200719833d0be01d800801c660d40390be600218801c660d153d1800801c65f1402f862600200719834fcf42f9800801c660d403d0b660021c7c9c6500f42f9800801c060d403b0be6
  | 6, 3, 1 => 0x20071983500be23d800801f4719403d079600200719835b4d22f9800801fe719833d0be60021c71976500be189800801c660d073d0be600200621403d0be069800801c63d0791243460020071983500d52f9800801c660d4f3d06f6002007d9833d0be125800801c660d2e2f8626001e371983500be029800801eb701833d0be60020071983500be17d800801f4769c6500f46
  | 6, 3, 2 => 0x20060d403d09d079800801eb719833d0be60020071983534be165800801c660cd92f8956801c660d403d0be241c0080183500be1881e60021271976500f42f9800801835011c2341e6001c660d6c3d0be0298008620060cf42f81d60020079983388be125800801c660d5e3d079600200719833d0be115800801c660d6c348be60020071983500ec2f9800801c65e5403d0796
  | 6, 3, 3 => 0x20060d48500f42f9800801c660d402b062600200719834a4ec2f980083dc660d403a4796002007d1404a4f42f9800862005f0f42f81e600200719833d0950f5800861c060cf42f80a600200719402f8620d1800801f66d1833d0be6002007197c3d0be009800801c65011c234346001c669d403d0be029800801d560d403d0aa600200719b960cf42f9800719a960d402f80a6
  | 6, 3, 4 => 0x2007ddc6500f4299800801c6655403d0a060020071983364be125800002007198341c8d500203801c660cbe189800801e371983500be60020071983500f404d800801cb60cf42f84960020071983578f425580071983500f62f80660020071983500f42058007b5834a4f42f80a60020060d40454f4079800861c66cd833d0be600200719a147cf42f9800801c6500f4274346
  | 6, 3, 5 => 0x86200739c660cf42f9c00801833d0be078026002007199e500f4281800881bb500f42f83460020071983500f4321800719834a8f42f80a600218719833d0be02980082a0071983500e460020071983498be189800801c660d40470e4600218801c660cf41ed800862007dd713d0be60020071940454f40d1800801ee719833d0be600200701833d0ec2f980088e00701833d0be6
  | 6, 3, 6 => 0x218801c66b0dc2f9800801c660cf42f870600200718f42f834009800801c660cec2f8956002007198350cf42f9800801e660d30388be6001c660d403d08e029800829c660d403d07d60020071983544d22f980086200719833b0796002007198350112235800821c660d403d0b1600200719833d0a6125800801c660d6c3d0be6002007198a3d0be125800801c660d5e3d0b56
  | 6, 3, 7 => 0x20078183500f42f9a1883e00719832f88d7002007b5834a4f42f980085600719833d0be600200729403d0be0bd800801c66c5403d0be6001c65f1403d0be02980083e0071983500ac600218801c060cf42f9800801c667d4028062600218800f42f834079800719833d0be2580a600200719a7500f42f9800801c66a583500be60020071983390be125800801c660d4040c6e6
  | 6, 3, 8 => 0x200779c660d073d1800801832f8621241e600000801c060cf42d5400801c660d043d0be600200719b760cf42f9800801c660d453d0be60020071983530f42f9800801c660cf42f82360020471983500be181800801c05f1403d0be600200719833b0be125800801cf71983500be6001c660d2e3d0be029800801c660cf42f819600200719833b0be2d5800861c060d353d0be6
  | 6, 3, 9 => 0x2007d1c6500be189800861c660d353d0be6001c660d401e462029800801c62f8621243460020071983500f32f9800801c660d403d08e600218801c760cf42f980071983480f42f80a600218801c660cec2d580060d403d0be0780a60020071983500e02f980080171500f42f80b60020071983500f4285800801c660d2a3d0be600218801c660cf42f9a0c801c660d402f88d7
  | 6, 3, 10 => 0x200719403d0be035800002007197c3b0be5
  | 7, 0, 0 => 0x20071983500f41e476700200719b460d403d0be7002007b583500f42f81e70020060d403d0be0780a700205801c660d403d0be7801c660d403d0be23479800200719bb60d402f862700200719834a4f42f849700000801c65f1403d0be600218801c660d7c3d0be70020071983500f42f84b7002007199f60d402f862700000719403d0be0d00a60020071983501233d0be7001c660d403d0e22f80a70020a801c660d403d0797
  | 7, 0, 1 => 0x200719b660cf42f849700200719835c5403d0be7002007b5c6500f42f834700200719403d0be0d00a70020071983500f42f848783e0071983500f42f8a0800200719835b5403d09d700200719835d9403d079700000871c65d9403d0be60020071983501033d079700218801c660d353d0be700200719ac60d263d0be700000801c660d2e3d0be60020071983500f42f857700200719833d0be1e449700200719835b5402f8627
  | 7, 0, 2 => 0x200719835011c2f88d700200719833d0be254497001c660d403d0be0280770021c801c65d9403d0be70020060d403d0dc2f81e70020071983501303d0be70000080183500f42f81e600220719bb60d403d0be700200741c660d402f86270020071983500f42f84470020d801c660d403d0be700200779c660d403d079700200719833d0cc2f84970020071983501193d0be70020071983500f43a479700200719403d0be0d0297
  | 7, 0, 3 => 0x801c660d403d0ac600218801c660cf42f81e70020071983500f42f89d700200719403d0dc2f834700208801c660d403d0be700200755c660d403d0be7002007199960d403d0be7001c660d403d0be2c40a70020060d403d0be078167001c661983500f42f80a700000801c6500f42f834600200719835d1403d0be700218801c660cf42f83470020071983501373d0be70020071983500f4388be700000801c660d401e4626
  | 7, 0, 4 => 0x20071983500f4384be700218801c660d402f86270000080e00719833d0be600218801c660cf42f88d7801c660d403d0be23449800200719bd60d403d0be700200779c660d403d0957002007ddc660d402f862700200719833d0be12440700200719835010e3d0be70020071983500f430cbe70020071983500f42f892700218801c660cf42f8aa7801c660d403d0be2a849800200799c660d402f86270020071983500f42f8227
  | 7, 0, 5 => 0x20071983500f42f87470020071983500f42f80770020071983500f42f8537002007198353d403d0be7801c660d403d0be28079800200719404d4f42f83470020071983500f42f8af7001c660d5f500f42f80a70020071983500f42a88d70020071983501093d0be700200719835c1403d0be7002007dd835c5403d0be700000801c660d263d0be6001c660d4047cf42f80a70020060d404d4f42f81e70020071983501153d0be7
  | 7, 0, 6 => 0x200719835b540348be70020071983501073d0be70020060d403d0be0d01e7001c66ed83500f42f80a70020f801e671983500be700214801c660d403d0be700200719ac60d40370be70020071983500f42f8b17002007198660d403d0be70020079983500f4388be70020071983500f42f89f7001c667d83500f42f80a700220801c660d403d079700000801c667d403d0a06002007ddc65c5403d0be700221801c660d403d0be7
  | 7, 0, 7 => 0x200719c060d403d0be7002007c9c660d403d0be700200719403d0be0d01e7002007fdc660d403d0be70020060d403d0be2341e70020a801c660d402f862700200719835011c2f862700200719835c4f42f84970020060d403d0be2a81e7002007198860d403d0be700218801c660cf42f802700200719835013c3d0be700200719833d0be12448700200719b060d403d0be7002007199b60d403d0be7001c660d6d500f42f80a7
  | 7, 0, 8 => 0x200719835010a3d0be70020071983500f42f88b7002007198357d403d0be700200719ac60d403d07970020071983500f4364be700200719403d0be234347002007198e60d403d0be7002007adc660d403d0be70020071983535403d0be7002007199660d403d0be700201801c660d403d0be700000801833d0be1241e60020071983595403d0be700200719403d0be2a834700200719835011f3d0be700200719833d0be124447
  | 7, 0, 9 => 0x20071983500e92f862700000801c65e5403d0be600200719834a51f3d0be700000801de60d403d0aa60020071983500f4378be7002007199f60d403d0be700200719835ad403d0be700218801c660cf42f8a0700000801f4719403d0be60000071983500f41e40a6002007198347cf4348be700200719835d9402f862700000801c63d0be12434600200719833d0e22f849700200719835bd403d0be700218801c660cf42f8627
  | 7, 0, 10 => 0x21871983500f42f80a70020071983500f41e40a700200719835010b3d0be700200719835b5403d0be7001f771983500f42f80a70020071983500f4390be7002007198c60d403d0be700200719a160d403d0be70020071983500f42f86e700200779c660d402f862700000801c660d5e3d0be6001e671983500f42f80a700200719bb60d403d0be700200719835013a3d0be700200799c660d40348be700000829c660d403d0b16
  | 7, 0, 11 => 0x21986200719833d0be70020071983500f43b0be700223801c660d403d0be700200741c660d403d0be70020060d403d0be0781c70021883e00719833d0be700000801da71983500f460020071983500f436cbe700200719835b4f4348be70000083dc660d403a4be600200719a860d403d0be70020a801c660d403d0b1700200719835b1403d0be700200719b660d1f3d0be70020071983500f42808d7002007b5c660d403d0797
  | 7, 0, 12 => 0x20060d403d0be2801e7002007ddc65011f3d0be70020f801c660d403a4be7002007b583501293d0be70020071983500f4370797002007198357cf42f895700200719835cd403d0be70020071983500f42f854700204801c660d402f862700000801c660d403d079600207801c660d403d0be70020060d403d0be1881e700200719403d0be0d02d700200719833d0be2c44970020071983500f42f883700218801c060d403d0be7
  | 7, 0, 13 => 0x20071983500f42f80070020a71983500f42f80a700218801c660d403d0be7002007198347cf42f8497001c660d40470f42f80a70021c86200719833d0be700200719403d0be28034700200719835d5403d0be70020071983500f43c0be7002007ddc660d403d0be70020071983500f83d0be70020071983500f42f86f70000086200719833b0be600200719403d0be18834700200799c660d403d0be70020c801c660d403d0be7
  | 7, 0, 14 => 0x21871983501353d0be70020071983501353d079700000801c660d403d0b76002007b1c660d403d0be7002007199c60d403d0be70020071983545403d0be700200719ad60d403d0be70020071983565403d0be70020071983500f42f83170020071983500f42f8217002007198357cf42f8497801c660d403d0be2547980021d801c660d403d0be70020a801c667d83500f470020078dc660d403d0be700220801c660d402f8627
  | 7, 0, 15 => 0x1c660d403d0e92f80a70020071983500e9348be7801c660d403d0be25486800200719bb60cf42f849700000801c660d403d0b5600218801c660d293d0be70020f80183500f42f81e7001c660d76500f42f80a7801c660d404a4f42f8498002007199f60cf42f849700200719a460d403d0be70021a801c660d403d0be700218801c660cf4348be70020071983500f42f8897002007ddc660d323d0be70020071983500f42f8147
  | 7, 1, 0 => 0x71983500be1880a60020071983500f42f894700218801c66d9833d0be70020071983500f41e4347001c660d403d0be02806700200775c660d403d0be700200719ac60d402f8627001de71983500f42f80a70020f801c6500f42f8347002007199d60d403d0be700200719835012e3d0be70020071983500f42f801700200719835b4f42f849700200719a960d403d0be700218801c660cf42f8797002007198c60cf42f8497
  | 7, 1, 1 => 0x20071983500f42f876700218801c660cf42f89570021f86200719833d0be700200719765011f3d0be7002007d9c660d403d0be70020071983500f4318be70020071983500f42347970020071983500be1886070021c80183500f42f81e70020071983500f439cbe70020071983500f42f81870020071983500f42a879700200719403d0be0d02f70020a801c660d403d0be70020071983500f41e41e700200719835011c3d0be7
  | 7, 1, 2 => 0x20060d404a4f42f81e70020071983500f42f82b700200799c660d40388be700200799c660cf42f8497801f771983500f42f88d80020071983500f43b8be700224801c660d403d0be700200719835d9403d0be7002007b5c660d402f86270020060d403d0d22f81e70020071983501033d0be70020077dc660d403d0be70020071983500be1880a70020071983591403d0be70021c801c6500f42f834700000801c660cf41e4496
  | 7, 1, 3 => 0x200719404a4f42f8347002007198357d40364be70020060d403d0be1e41e700218801c660cf42f84970020071983500f42f80670020071983500f42548d7002007198355d403d0be700200779c660d403d0be700200765c660d403d0be700203801c660d403d0be700200761c660d403d0be70020f801c66b183500be700200719403d0d22f834700218801c660cf42f8b57002007ddc660cf42f84970020071983500f43a4be7
  | 7, 1, 4 => 0x862007197c3d0be60020079dc660d403d0be70020071983500f42f83f700000801c660d403d09d600200759c660d403d0be700200719403d0be1e43470022071983500f42f80a70020071983500dc2f8627002006d983500f42f81e7002007e9c660d403d0be70020071983500be1885c700000801c660d402f86260020071983501263d0be700000801c660d404708d6002007199160d403d079700200729c6500f42f8347
  | 7, 1, 5 => 0x200719ac60d40348be7801c660d71500f42f84980020071983500f41e462700200719403d0be254347001c660d403d8f42f80a7002007199d60d76500f4700000881bb60d403d0be600200719a7500f4388be700204801c660d403d0be700000801c660d40454f460020071983500f42f86a7002007194a500f42f83470020060d403d0be2541e70020071983500f42f86d70020060d46500f42f81e700200719b6500f42f8347
  | 7, 1, 6 => 0x20071983500f41e4727801e671983500f42f8a08000008620060cf42f81e60020060d403d0be1241e700200719403e8f42f834700000801c660cf42f80260020a801c660cf42f84970020e801c660d403d0be700202801c660d403d0be70020071983500f42807970020071983470f42f84970020071983500f42f88c7001c66b183500f42f80a700200799c660d303d0be70020071983501352f862700218801c660d713d0be7
  | 7, 1, 7 => 0x209801c660d403d0be700200719835d8f42f84970020071983500f42f83d700211801c660d403d0be70020a801de71983500f470000086200718f42f83460020071983500f4368be700218801c660cf4388be700200719403d0be124347801c660d403d0e22f849800200779c660d40470f470020071983501113d0be70020071983500f433cbe7801c660d76500f42f88d800220801c660d403d0be700220801bb60d403d0be7
  | 7, 1, 8 => 0x200779c660cf42f84970020071983500f42f81a700203801c660cf42f84970020071983500be2a86270020071983579403d0be70020071983500f42f88a700200719833d0e92f84970020071983500f42f8a970020071983500be1881e7001ed71983500f42f80a70020071983500f42f86570020071983500f42f8a6700200719b560d403d0be70020071983500be1883470020071983589403d0be700200749c660d403d0797
  | 7, 1, 9 => 0x200719b360d403d0be70020078dc66ed83500be7002007d9835d9403d0be70000071983500f42f80a600200719833d0be1243f700200719b460d763d0be70020071983501173d0be700000801f75c5403d0be60020060d71500f42f81e700000801c660cbe18849600200719ac60d403d0be70020071983500f42f89370020071983500f63d0be70020071983500be2346270020f801c660d403d0797002007adc66ed833d0be7
  | 7, 1, 10 => 0x20071983500f42f80470020060d403d0e22f81e700200719a760d403d0be700000801c66b140370be60021c801c660d403d079700218801c660cf42f8b1700220801f760d403d0be7001c660d403d0be0280570020071983500f42f86070020071983500f42f88870020071971500f42f8347001c871983500f42f80a7002007c5c660d403d0be70020071983500f42f8507001c660d403d0dc2f80a700200739c660d403d0be7
  | 7, 1, 11 => 0x20071983501283d0be700218801c660d1f3d0be7001c660d404d4f42f80a700218801c6701833d0be70020071983500f43487970020f801c660d402f88d700200719403d0e22f834700218801c660d403b0be70020060d403d0c32f81e700200719835011e3d0be70020071983500f42f8297002007b5c660d403d0be70020071983500f42f83870020071983500f42f80a700000801c060d403d0be600000801403d0be0d01e6
  | 7, 1, 12 => 0x200719ba60d403d0be700200719c360d403d0be700200721c660d403d0be70020071983500f42f8ba70020071983500f42f83a700200785c660d403d0be70020071983500f4370be700000801c660d5f3d09560021c801c660d403d0b770020071983500f42f85c700000801c660d403d0be6002007b5c660d293d0be700218801c660d5f3d0be700220801c660cf42f84970020071983500ce2f86270020071983501293d0797
  | 7, 1, 13 => 0x200719835f1403d0be700000801c660d323d0be60020060d403d0be2c41e700200719835e9403d0be7001c660d403d0be0d00a70020071983471073d0be700200719b260d403d0be70020071983500f4344be70020f71983500f43a4be700218801c66ed833d0be70020071983500be280627002007ddc66b1403d0be70020071983500f42f816700218801c667d833d0be700200719b660d403d07970020071983500f42f8057
  | 7, 1, 14 => 0x719833d0be1240a60021c719835d9403d0be700200719ab60d403d0be70020071983501353d0be700000801c66d91f3d0be60020062183500f42f81e7001c660d403d0be2340a7002007f5c660d403d0be700200719403d0be2c43470020071983500d22f88d700200719ac60cf42f8497002007bdc660d403d0be70020071983500f4254797001c660d403d0be2a80a700218801c660d6d3d0be7001c660d403d0be0780a7
  | 7, 1, 15 => 0x20071983500f43acbe70020071983500f41e44970020f801c660d402f86270020071983551403d0be70020060d5f500f42f81e70020071983581403d0be700218801c660cf43b0be70022386200719833d0be70020180183500f42f81e70020071983500f42f8247002007a9c660d403d0be700200719a260d403d0be70020060d4047cf42f81e70020071983500f437cbe700200739c660cf42f849700200779c660d40390be7
  | 7, 2, 0 => 0x20071983500f42f812700218801f7719833d0be70020071983500f42f81e7002006ed83500f42f81e70020071983500f42c4a070020071983501003d0be70020071983500f42f83470020067d83500f42f81e700218801e6719833d0be7801e671983500f42f8498002007195f500f42f8347002007b5c660cf42f849700200719833d0be1240a700000801c667583500f46002007194047cf42f83470000086200719833d0796
  | 7, 2, 1 => 0x21a86200719833d0be700200719835c5403d079700200719833d0dc2f8497002007196d500f42f83470020071983500f42f8a7700000801c660cf42f8496002007199760d403d0be70021c801c660d402f862700205801c660d403d079700200719bb500f42f83470020071983500f42f88d7002007199f500f42f83470020060d6d500f42f81e70020071983500f42f8aa700200719b860d403d0be782a0071983500f42f8798
  | 7, 2, 2 => 0x200719835011a3d0be7002007199160d403d0be700200719a960d76500be7002007199f60d403d0a0700200719835b0f43a4be700200719835011d3d0be7001c660d403d0be2800a7002007198356d403d0be70000080183500f41e41e60020071983501292f8627801de71983500f42f87980000086200719833d0b56001c660d403d0be1880a70020071983500d22f862700212801c660d403d0be700218801c65f1403d0be7
  | 7, 2, 3 => 0x20071983500f42f8ac700200719ac60d403d0a670021882a00719833d0be7002007dd83500f42f81e70020060d403e0f42f81e700218801c660d1c3d0be70020071983500f42f89e70021b801c660d403d0be700200719834d4f42f8497002007198359d403d0be700000801c6500f41e43460020071983500f438879700000801f660d403d0be60020079983500f42f81e700000801c66d1833d0be60020071983500be1e4627
  | 7, 2, 4 => 0x218801c6500f42f834700200795c660d403d0be70020071983500f42f81c7001c660d403d0be0280870020071983500f4338be70020071983500f42f82d7002007ddc6500f42f834700200799c660d403d0ac700000801e660d40388be60020071983578f42f8b170021880183500f42f81e700200799c6500f42f834700200789c660d403d0be70020071983500f42f80b700200719b660d402f86270020071983500f42f8027
  | 7, 2, 5 => 0x20071983400f42f849700200719833d0be12434700200719403d0be0d0317001c660d403d0c12f80a70021e801c660d403d0be70020a801c660d403d08d70020071983500f42f862700200719835011c3d08d70020f71983500f42f80a70020071983500be18859700218801c660d763d0be700000719833d0be0280760020071983500be1885e70020071983500be2546270020060d403d0be07814700000801c660d303d0be6
  | 7, 2, 6 => 0x2007199f500f42f8a070020071983500f42f872700000801c660d40364be60020071983500e22f88d700200719833d0be2344970020071983500f41e47470020071983549403d0be700200719835e5403d0be700200719833d0be2a849700218801de719833d0be7002007198353d403d079700206801c660d403d0be700200719833d0be1241e70020071983500f42f8a07002007d1c660d403d0be700218801c660cf43a4be7
  | 7, 2, 7 => 0x20071983500f42f808700000801c660d403d0a660020060d403d0be0781870020071983501183d0be700200749c660d403d0be70020a80183500f42f81e700200779c660d403d0aa70020060d40470f42f81e70021c71983500f42f80a70020071983500f42f8687002007d1c66ed403d0be70000086200719832f86260020071983500be1884970020071983500f42c479700200719833d0be028077001c660d403d0be028097
  | 7, 2, 8 => 0x200719403d0c62f83470020060d76500f42f81e7002007198357d403d07970020071983500f42f81070020071983500f4304be700219801c660d403d0be70020071983500f42c49570020f801c660d403d0be700000801c660cf42f807600200779c660d2e3d0be7001c660d403d0d22f80a700000801c660d40390be600200719835011f3d07970020a801c6500f42f83470020071983575403d0be70020071940470f42f8347
  | 7, 2, 9 => 0x20077983500f42f8aa70020071983500f42f8097002007199f60d403d07970020077983500f42f81e700200719835c5402f86270020071976500f42f8347001c660d403d0be1e40a70020071983500f42f82f700200769c66ed83500f470020060d403d0e92f81e70020071983500f42f8b3700000801c660d6d348be600000801c660d073d0be60020071983500be1885770020071983500f42f8427001c660d404a4f42f80a7
  | 7, 2, 10 => 0x20071983501123d0be70021c801c660d403d0be70000080183500be1881e600200719835fd403d0be70022086200719833d0be7001c66d983500f42f80a70020071983500f41e46e78820071983500f42f849800200719403d0e92f83470020071983500f42f88070020071983500f42f803700200719be60d403d0be700200719bb60d403d07970020a71983500f42f8b1700200719403d0be0d02b700000801c660d403b0be6
  | 7, 2, 11 => 0x200719833d0be280497002007199f60d403d09570020071983500f4348be70020071983500f42f83b7001c660d403d0be2540a700000801c6500be1883460020071983500e22f862700200719833d0be188497001c660d41500f42f80a70020071983500f42f827700000801eb719833d0be6002007198357d403d0957002007ddc6500f42f8a0700200719835b5403d07970020071983500f42f87d700200779c6500f42f8347
  | 7, 2, 12 => 0x200719834a4f4348be700200779c660d403d0a0700200719b65011f3d0be70020071983500f42f879700200719ac500f4370be70020071983501153d0e270020071983500f4340be700218801c66b1833d0be700000801e371983500be600200719835a9403d0be700200729c660d403d0be700200769c660d403d0be70020071983501293d0be7002006ed83501293d0be70020071983501323d0be700200719835a5403d0be7
  | 7, 2, 13 => 0x218801c660d403d07970020071983500f4394be700202801c6500f42f83470022080183500f42f81e70020071983529403d0be70020071983500f4330be7002007ddc660d403d0797002007a5c660d403d0be70020071983500f41e46f700000801c660d6c3d0be600200719b660d403d0be700200799c660d403d0797801ce71983500f42f849800000861c660cf42f80a6001c660d403d0be1240a70020071983501383d0be7
  | 7, 2, 14 => 0x200719833d0be12442700220801c6500f42f834700218801ed719833d0be70020a801c65e5403d0be700218801c660cf42f80a70020071983500f42f89570021f801c660d403d0be70020071983500be2c46270000086200701833d0be60020071983505403d0be70020071983519403d0be70020071983500f42f8ad700000801c669d403d0be60020f801c660cf42f84970020071983500f42f886700000801c66a583500be6
  | 7, 2, 15 => 0x1c660d71500f42f80a70020071983500f42f8b570020071983500f42f8407002007dd83501293d0be70020071976500f42f8a0700222801c660d403d0be7002007199560d403d0be700200719833d0d22f89570020071983571403d0be70020060d403d0be0781a70020071983500fa3d0be70021c801f7719403d0be700000801ed60d293d0be60020071983500f42f8b770020071983500f42f85970020071983500f42f85e7
  | 7, 3, 0 => 0x200719ac500f42f83470000060d403d0be0780a6002007198357d402f862700218801c660cf4370be70020071983500f42f80e7002007198e60d402f86270020071983535402f8627002007199e60d403d0be70000086200719833d0be60020071983500f42f84970021c801c660cf42f849700200719ae60d403d0be700200719834a4f42f895700200719835011f2f8627002006b183500f42f81e70020071983559403d0be7
  | 7, 3, 1 => 0x218801c660d403d0b5700200719833d0d22f849700200719835011c3d079700000861c660d353d0be6
  | 8, 0, 0 => 0x82a0071983500f42f9e00719835011c3d0be78620071983500f42f9e007ddc660d403d0be7801e671983500f42f9c00801c660d403d0796801c660d6d500f42f9e00719bb60d403d0be7801c667d83500f42f9e007198357d403d0be7801c660d4047cf42f9e0071983500f42f8b1700200719403d0be0d1a0071983500f4388be70020060d403d0be079a00719835c5403d0be7
  | 8, 0, 1 => 0x801c660d403d0be235e0071983500f42f8aa7801c660d403d0be079e0071983500f42f8347801c660d404d4f42f9e0071983500f4370be70020071983500f42f9a007b5c660d403d0be7801c660d403d0be029c0071983500f42f80a6801c66b183500f42f9e20801c660d403d0be70020071983500be189a00779c660d403d0be7801c660d403d0e92f9e00719835d9403d0be7
  | 8, 0, 2 => 0x218801c660cf42f9a0071983500f42f8497801c660d403d0be255e00719b660d403d0be7801c660d403d0be1e5e0071983501293d0be7801c660d403d0d22f9e1c801c660d403d0be783e0071983500f42f9e0071983500f42f8a07801c660d403d0be189c00801c660cf42f8496
  | 9, 0, 0 => 0x801c660d403d0be6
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
  | 0, 0 => 0xe03e07f078000078079c39f000019b990ed7400039919bc4a20000e1fe18f18000007f07e03e10000003ff8007c000000001ffff
  | 0, 1 => 0xff1fc1f80f8403fc0000003e1ffff003ff8007ffffc00001ffffffff000000007c0003fffffffff0000fffff800000003ff001ffe0
  | 0, 2 => 0xe0e01e01e70e7f838000001c39f1c1c19b990ed747070000003b5de3e3e6466f128b8f8c00001c4a21f1fe1fe18f1807c7c000003c60
  | 0, 3 => 0xffff1fc1fffffffffc00001ffffffff000007f07bfffc0000000000000ffc007ff80000000001ffe0ff00e03e07f07bfc0000001fc1e
  | 0, 4 => 0xe3e3000668000bfffc00f86001f1f1fe1fe18f1807c7c00f86000000ff1fc1f80f8403fc0007e0001ffffffffffffffffffffffe0000
  | 0, 5 => 0x3ff80003fc0380f81fc1eff00003e00007b838078079c39fe0e00001e0007c707066e643b5d1c1c00399000778f8f9919bc4a2
  | 0, 6 => 0xffffffc007ff83ffff99fffc4bfffff1ffff80ffffffc00ffe001fffff003e00007bfffc00e64001dffff00000000000003ffffe0000
  | 0, 7 => 0x1c1981900d04038c7f07e03e100e30640680280007c7f07e03e1001f01c0180183fffc00fffffff0000003fffff83fffffffffffff
  | 0, 8 => 0x1fc1f80f8003807f07e0381001c1fc1f80d0400007f07e000000e01fc1e00f8400007f00003e000fc1f81f00f040380780780381
  | 0, 9 => 0xff001fc1fff07b8ffc7f07fc7e31fff1fc1f8ff87fffc7f07e03ff00fffffffffffc03ff80f81fc1e00ff1fc1f80f8403fc000000000
  | 0, 10 => 0x1c1c01b810e1000fffff1fe07e1e3e3e0460f12880c0f811820420ffff1ffff80ffffc007ff8003fe1fff1ffff80f87fffc7f07fffff
  | 0, 11 => 0x1c1ce1fe18e100000387f8600000000e1c007ff800003870003c601f1ce1be10f1007c0380f81fc1e1f00e03e00f000707006e043b5d
  | 0, 12 => 0xe0e0e1fe1f0e7fffff87f87fce21f1ffffffffffc7c7c78079c39f1f1ffffff8ff847c7f87f863c601f1fe03e00f0007c7c000000000
  | 0, 13 => 0xe300e00607100b838018019c0821ffffffff8ff847f83f8ff83f811fffe7fe78f383ffff87ffe3c7fe0e0e1c1e0f1ffffff87f87ffff
  | 0, 14 => 0xe3e3e00607100b8f8c000000000e0e0e6466f020800039919a0000e0e0e640671288000399001c4a0e3e0e60667120b8c0380f81fc1e
  | 0, 15 => 0x1c1ce64668ed77ffff9919bfce2e3e3ffffffffff8f8c66e643b5de3e3ffc7ff1f8f8f8f99fffc4bfe3e3e6466f128b8f8f99001c4a0
  | 1, 0 => 0xfcfc07b877e30b8fffff1ffc7e3e31cf987971d0f8fff9f19fc4e2ffffe67fff12fc707399e65c4bdffffe67e7f128bffff9919bffff
  | 1, 1 => 0x1e01e70e7c000066e643b5d00001801800c74000000000000000001801800000000060000030000000000000073ffff9ff9ffce2
  | 1, 2 => 0x1c1c003800ed74700380f81fc1e1c00003800e07070000000000000000003800000000000000038000303f847881cf403fc7f07e03fd
  | 1, 3 => 0x6600000001c00183980ec74700000e00381c00001839800c740000600603b1d1ce3067868e2f0707000e64381d
  | 1, 4 => 0x1c0019b800ed700000660603b5d0000198000ed00000066060031de3e3198668ed08000066001ffe01c1c198000ed740000660003b40
  | 1, 5 => 0x19b990ed00700066e643b1d1c0019b990e070000066e64031de3e319b9971288000066e64000000000000000000700066e603b5d
  | 1, 6 => 0x1c1c198000ed00707060e603b1d1c1c003800e07070700000038001c1c1801800c7470739919bc4a21c1c0000000000000066e643b5d
  | 1, 7 => 0x1c1c19bff8ed7c707066e643b5d1c1c19b990ed00707066e64381c1c1c19b9900c74707066e6400001c1c19b800ed707070660603b5d
  | 1, 8 => 0x1c1f19f998edf7fffc66ffe3b5f1c1c19bff8ed747c7c66fe63b5dffff19b997fffc7c7c66e643f7d1c1cfffffffffc70707fe7e3bfd
  | 1, 9 => 0x700007c7fe7fe63f7d1f1f19b990ed7473fc7fe7e3bfd1cff1fc1f80f8470707fe7e3b5d00ff1ff9f80f8470707fe643bfd
  | 1, 10 => 0x1801800c77807c07007c07ee0e00001e7007f838000001c39fe000e03e07f07b800000001c01ee00000000000000000000000000
  | 1, 11 => 0xe0001e00070e78000078061c39d1f1f1e3e1f0e00000078001c380000000000000000000780000000e0001801870c7f800000001c01e
  | 1, 12 => 0x1e01e70e03800078079c31fe0001e01e70078000078078031d1f1f1e01e0f180000078078000000000000000003800078061c39f
  | 1, 13 => 0xe0e01e00070e7b838078001c380e0e01801870c7f838000001c01ee0e01801800c77838387f863c60e0e00000000000000078079c39d
  | 1, 14 => 0xe3e31e01e71eff8383fffffffffe0e01fc1ff0fff838078079c39fe0e01e01e70e03838078079c01ee0e01e01e00c778380780780000
  | 1, 15 => 0xe0ff1fc1f80f8783807f07fc39f00ff1fc1f80f8783807f079c3ffe0e31e41ef0efffffc78fffc39fffff1e3ff8007ffffc78079ffff
  | 2, 0 => 0xfc00003807e07b800000e01c01e1c00003800e073800000001f81ee3e3fe47ef1eff8f8c78079c39fe3e3fe47ef128b83fc7f07fc3ff
  | 2, 1 => 0xe0e01f81e70e7c70707ee65fbdd1c1c19b990ed7470707ee643b5d00001f8007ef03f38078e79fb9ffc1c19b997ed7c707066e643b5d
  | 2, 2 => 0xe0e01fb9f70e7f838078079c39f1c1c1fb9f0ed74707000e00381c1c1c19b990ed7400007ee7c0000e0e01f81e7ef7f838078079c39f
  | 2, 3 => 0xe00007f00000000000000000000e000000003f3f07ee7dfbdffcfc003807e07bf3f078079c39ffcfc19b990ed77f3f0000000000
  | 2, 4 => 0xfc00e03807f07b800380001fc1e0000e00007f003800380001c01e1c00e03807f07003ff8007ffc010000e00007ff80000380f81fc1e
  | 2, 5 => 0xe03e070000700380f80381c0000e03e00e000000380f80001c00ffe03e000f84000380f81fc1e0000e03e0000000000000000000
  | 2, 6 => 0xff00003800e073fc007f07e03e1ff000000000003800380f81fc1e1c00e03e07f070000380f81fc00fc00e03e07e07b800380f81c01e
  | 2, 7 => 0xff00e03e07f003fc0380f81c01eff00e03e00e073fc0380f800000ff00e00007f07bfc0380001fc00ff00003807e07bfc0000001c01e
  | 2, 8 => 0xff1fe03e1ff07bffff80f81ffffffffe03e07f07bff8f80f81fcbeff1fe03e07f1fbffff80f81fc1fff00fffffffffffc0380f81fc1e
  | 2, 9 => 0xffe3e67e6ff2fbff8f80f81fc1eff1fe1fe1ff1fbfc7f80f81fc1eff03e07e0ff0fbffff80ffffc1fffffe03e07f078000380ffe0000
  | 2, 10 => 0xf9bf900003fc03e6f81ff5eff00e03e07f0787073e6e65ff5d1c1c19b990ed740003e6001ff40ff00f83f87fc7ffc0380f81fc1e
  | 2, 11 => 0xff1cf9bf97fd7ffc7380f81fc1eff1c19b990ed77fc70000000000ff00f9bf97f07bfc0380f81fc1e1c1cf9bf90ed74707066e643b5d
  | 2, 12 => 0xe0e0fe3fe70e7f838078079c39f0000fe3fe00003fc03f8f81ff9eff00e03e07f07b8383f8079ff9fe0e01e01e70e7c0003f8001ff80
  | 2, 13 => 0xfffcffbff7ff7ffff380f81fc1effe0fe3fe7fe7fff8380f81fc1effe01e01e70e7fff80000000000ff00fe3fe7f07bfc0380f81fc1e
  | 2, 14 => 0x3ff8007c00000000000000000ffc007f0000003ff001c3800000ffc000ed03ffffff000001f0000ffc00000000000000000000
  | 2, 15 => 0xffc00000000003f8001ff800000f98007fd00000380001fc0000001f8007ef00000078001c3800000198000ed000000000003800
  | 3, 0 => 0xffff000007fffc0003fffffffff0000ffc66fff880003ff07fffe10000ffc007ff800003ff001fc000000ffc0070e000003ff0003b40
  | 3, 1 => 0xffc66fff807c7ffff87ffe01f1fe1fe18f18003ffff07fffe100ff1fc1f80f840003ff07fffe000ffffc1f80f87ffffff001ffff
  | 3, 2 => 0xfff99000007003ffe01fffc0000ffc187fff40003ff001ffe000001801800c740003ff061ffe0e3e3ffc66fff8b8f8f9919bc4a2
  | 3, 3 => 0x1c1cfff997fff47073ff001ffe01c1c19b990ed7470700000000000000fff997ff800003ff001ffe01c1cfff990ed74707066e643b5d
  | 3, 4 => 0xffc1e7ff800003ff001ffe00000e00007f0038383ff079c39fe0e01e01e70e7c0003ff0780000e000ffc007fff80003ff001ffe0
  | 3, 5 => 0xff00e03e07f0780003fff800000fcfcfff9f7ffff8383ff079ffffe0e0ffc007ff83838380001fc1ee0e01e01e70e7f8380000000000
  | 3, 6 => 0xff1ce03e07f07bfc03fff81fffeff00ffc007ff83fc0380f81fc1eff0000000000000003fff81ffe00000ffc007ff83fc03fff81fc1e
  | 3, 7 => 0x1fb9f000000000780780000000019b9900000000000001ffff00000000000003ff83ffff9ffffffe0e03e07f07bfc73fffe5ffff
  | 3, 8 => 0xfffff80f840003ffffe00000000fffe0000000003ff07800000000ffc00000000003f8ff800000000f9bf900000000380f800000
  | 3, 9 => 0x1f1fe1fe18f18003ffffffe03e100fffffff8000003fc7f07e03e10000fffff80f83ffffffffe001fffff003ff8007c0003fffffffff
  | 3, 10 => 0xfffff800007003ffffe381c0000fffff80c740003ffffe00000000fffff80c038f8ffffffc4a2e3e3e6466f12887c7fffffe3c60
  | 3, 11 => 0xe000ffffff00787073ffffe3b5d1c1cfffff80000707380f80381c1c1c1fb9f0ed74707066e643b5d1c1c00000000000003ffffe3b40
  | 3, 12 => 0xfcfcffffffef7f8383fffffc39fe0e0fffff80003838380f81c01ee0e01e01e70e7f83800000000000000ffffff0e000003ffffe0000
  | 3, 13 => 0xff1cfffffffd7ffc7380f81fc1eff00fffffff07bfc03ffffe0000ff00e03e07f07bfc000000000000000fffffff0000003ffffe0000
  | 3, 14 => 0xffffffff800003ffffe00000000ffc1e7ff800003ff001ffe00000e03e07f0000000000000000ffe0fffffffe7fff8380f81fc1e
  | 3, 15 => 0xff00fffffffffbfc0380f81fc1ee0e0ffffffffff838078079c39fe0e000000000007073ffffffffd1c1c19b990ed747070000000000
  | 4, 0 => 0xffff003800e073fffc60060031dffffe6466f128bffff87f863c60ffff1fc1f80f87fffc00ffe001fffff000007fffffffc000000000
  | 4, 1 => 0xffff1e01e70e7ffffc780780000ffff1e00070e03fffc00001c01effff0000000003fffc66e643b5dffff19b9900003fffc660003b40
  | 4, 2 => 0xffffe03e07f003ffff80f81c01effffe03e00e073ffff80f800000ffffe00007f07bffff80001fc00ffff1fb9f7ef7ffffc00e01f81e
  | 4, 3 => 0xfffffffe07fffbffffff079fffffffffff997fff7ffffff001ffe0ffffffc0000003fffff8ff9ff9ffffff9bf97fd7fffff80f81fc1e
  | 4, 4 => 0x3fffffffffffe0fffffffffff07bfffffffffc39ffffffffff8ed77ffffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a9aa364380001282a8c90e0000289881643000010808880020000209000400000000000000000000000aa000280000000004904
  | 0, 1 => 0x6d0000000b8401b40000002e12424000aa0006c9090000004915242400000000440001aa6a8d90e00006a9aa240280001aa400d904
  | 0, 2 => 0x64644a0aa72e7d9190000014b952c2c289881ed74b0b0000006b554141420226128905040000104a00909209000d1802424000002460
  | 0, 3 => 0x6d6d000005bfd5b5b4000016ff56d6d000005bfd5b5b40000126f149496a9007ff912524000016fe46d006a9aa7f479b400000016d14
  | 0, 4 => 0x82820006680008d8d8009060011121220b4184000484800906000000b6000158000402d80005600016d6d6a9aa7fffdb5b5aa6a9b6fb
  | 0, 5 => 0x9292002ff8002ad801aafa8d91eb600002ea0006a9291282f8c91fa4a4000be0006cd0d0a2e64591d343400299000660a090819a8002
  | 0, 6 => 0xb6b66ab55b6456dad908bfe801bb6b6002ff8006edad800bfe001bb6b6002ff8006edad800b760019b6b600255800464a49aaffe900a
  | 0, 7 => 0x3c1101100904030c1101200a000c30440480280006c050060060001b0140180183fffc00bff6fffdbdb002ffdbfbadad9aaffed91f
  | 0, 8 => 0xdb1541580b8003d855056028100be1541580904024855056000000ed1541400b8401245500002e000fc1501500b040390500500281
  | 0, 9 => 0x6d9215415db45107fc5505706e109ff1541589b8493fc5505602f100ff7fdbfb6fbc03fdff6fedbef00ff1541580b8403fc5505602e1
  | 0, 10 => 0x181821b010c1000ffe5515606e1434380440c12800c0e011020420b6ff156ff80beed92455ba802fa12ff1565580b85b7fc550576ff5
  | 0, 11 => 0x1a1aa1f418c100484a87d0610004949a1d005ff9024268740034601b18a1b410d1006c03aafa8fd0e1b00a0b400d000f0f086c047b55
  | 0, 12 => 0x7676a1f41d6e556d6e87d0734e01b1bebfebbf5b86c6f2dbaeed6e1b1ba1f418d1806c6e87d0634601b1ba1f418d1806c6e059062460
  | 0, 13 => 0xc300c20626100b03011809980821bffb5f558db846f92d2d5036811bdba5f458d382fefe87ffe347badada1dbe0d1edfdfe87d077ff5
  | 0, 14 => 0xc3c3c6466e128b0f0e1111304a0c2c2c6466e020a0a0b1919a8002c1c1c64266128905071900184a0c3c0c60666120b0c03aa7a9dd0e
  | 0, 15 => 0xaeaec6466bad5f2f2f1919ba4e2c3c3eedeef76bb0f0eb37335dacc3c3c6466e128b0f0f193bb84aac3c3c6466e128b0f0f1911384a0
  | 1, 0 => 0xd8d867b276c30b0fff5d1df86e3c33cd30736190f0f6f1d19f84e2f7f7c66ffe12edd5d719a6584b9d3d3c6667e128bbfbf1919beff7
  | 1, 1 => 0x24245a0ba32c7c9090e26605b1d24241809812c749090400400211000018098000200000600004b04240008088124736f6f9fd9fb4e2
  | 1, 2 => 0x3c2c28b881ed74f001aaea8f91e3c0028b881e470f000008002010100028b88040202000a240079042727984d893cf493fc752764bfd
  | 1, 3 => 0x80811000089000000e640010003c2438b981ec74f090e2e607b1d342438b9816c74b090e26607b1d3cc32cf8c9e6f0f0d0a2e64791d
  | 1, 4 => 0x3c0839b881ed70b0b0e66607b5d2c2c399101ed549090e66605b1d8a8a399669ed192524e64017fe42c2c399001ed542020e64007b44
  | 1, 5 => 0x181839b991ed30f0d0e6e647b1d3c1039b991e470d0d0e6e645b1d515139b99452a04040e6e64100810101121100000f0b0e6e607b5d
  | 1, 6 => 0x3c3c39b111ed54f0f0e6e647b5d3c3c39b991ed74f0f0e6c447b553c3c192991ad74f0f14c8cca2533c3c1121108944f0f0e6e647b5d
  | 1, 7 => 0x3c3c39bbb1ed7cf0f0e6e647b5d3c3c39b991ed74f0f0e6e647b5d3c3c39b991ed74f0f0e6e6432593c3c39b991ed74f0f0e6e647b5d
  | 1, 8 => 0x3c3f39f999edf6faf8e6ffe7b5fbebe39bff9ed7cf8f8e6f667b5d7d7d39b995fff4f4f4e6e647f7d3c3c7bbbb3ed7cf0f0e6e647b5d
  | 1, 9 => 0x40004a00072410fcfee7f667f7d3f3fb9fd99fdf4f3fcf7e767bfd3cff1561588bc4f2f8f7e767b5d10ff3df9d84ba4f1f4f7e647bfd
  | 1, 10 => 0xa4245a0ba32c7f906d2d2afc97ee4a44a0be7247f9191282a9cb9fe4006a9aa7647b9001282a9c91ee40000000400420001282a8800a
  | 1, 11 => 0xe4405e0aa72e79919178261cb9d52525e241f2e11010178001cb8440401400040a000001780008000e4245a0ba72c7f9091682e9cb1f
  | 1, 12 => 0xc0c05e0be72e3b9291782f9cb1fe4805e0be7247a9291782f8cb1f89895e0be291aa0201782f8800a808014014000039191782e9cb9f
  | 1, 13 => 0xe4e45e0be72e7f939178051cb95e4e45e0be72e7f9391782f9cb9fe4e41c09c52e779390d24511291e4e41401440a479391782f9cb9f
  | 1, 14 => 0xe5e55e0be73eff9391fa6f9db9fe4e45e0be72e7f9391782f9cb9fe4e45e0be72e7f9391782f9cb9fe4e45e0be72e7f9391782f9829b
  | 1, 15 => 0xe4ff15415c0bc793d97d2ffcb9f80ff5f4bfa0baf93b57d2f9cbffe4e75e4bef2effdbd978bffcb9fb6b65e2ffa006fb7b5782f9efff
  | 2, 0 => 0xfc006abaa7e47bd001aaea9d91ebc006abaa3e47bb001aa6a9f91ee7e7de4fef3eff9f9f793fbcfbfc3c3de4fee12ab93fd7d2ffcbff
  | 2, 1 => 0xe4e47f9be76e7df1f1fee65fbdd7c7c3db995ef74f0f1fee64fb5d48487f9007ef13f391faef9fb9ffc3c7bbbb7ed7ef0f1eeeecfb5f
  | 2, 2 => 0xf4f47fbbf76e7fd3d17cafdcb9fbcbc7fbbf3ed7ef2f1feefcfb5fbcbc3db9d1ed764241feefc900aecec7f9be7ef7fb3b17c2f9ebdf
  | 2, 3 => 0x4900ea9007f41124020000124000000ea90024003f3f1feefdfbdffcfc7fbbf7ef7ff3f17cafdebdffcfc3db9d5ef77f3f05485522d1
  | 2, 4 => 0xfd00eabaa7f47bb403aa6a9fd1ec900ea9aa7f43b9003aa6a9d91e7d00eab887f47126dbaa457fd054949ea9007ff912403aa6a9fd0e
  | 2, 5 => 0xd200eabea7643af803aafa8f91e9a00eabea3e43ad803aafa8d91e926deabea24bae4803aafa8d90e9200eabea2402a4802009000000
  | 2, 6 => 0xff00a8bc85f473fc02009012410ff008024049043fc03aafa9fd1eff00eabea7f47b6c03aafa9fd0efe00eabea7e47bd803aafa9d91e
  | 2, 7 => 0xff00eabea7f47bfc03aafa9fd1eff00eabea7f47bfc03aafa9b41aff00eabea7f47bfc03aad01fd14ff00eabea7f47bfc0328ba9ed1e
  | 2, 8 => 0xff12eabebff47bfdb7aafa9ffffff6deabea7fffffd07aafa9fdbeff09eabea7f5fbfc93aafa9fd1fff00eabea7f47bfc03aafa9fd1e
  | 2, 9 => 0xffc3eefeeff6fbff0fbbfbbfdbeff1bebfebff5fbfc6faffaffd7eff03eafeaff4fbfedbaaffffd1fffb6eabffff47e4a4baaffe900a
  | 2, 10 => 0x9210fbbfb2402bfc23eefa9ff5eff08fbbea7fd79f4f3eee65ff5d7d3cb9b995fd752423ee401ff44ff24fabfa7fc7ffc93eafe9ff1f
  | 2, 11 => 0xff3cfbbfb7fd7ffcf3eefedff5fff3cb9bd95fd77fcf2449452651ff10fbbfb7f47bfc43eefedfd1ebe3cfbbfb3ed7ef8f2e6f647b5d
  | 2, 12 => 0xf6e4febfe76e7fdb9378bf9cb9f9280febfe2402bfd03fafa9ff9eff40febea7fe7bb793fa6f9ff9fede4de0be7be7d2503fa401ff84
  | 2, 13 => 0xfffcffbff7ff7ffff3feffdffdfffe4febfe7fe7fff93faff9ff9fffe4de2fe7be7fff92509512691ff80febfe7f47bfe03faff9fd1e
  | 2, 14 => 0x4949954aa49ba925265500126e04900ffd007f4110103ff401db840808ffd003ed109093ff40090110000ffd00240000002550000000
  | 2, 15 => 0x4949ffd006db812527ff401ffe44949ffd007ff912527ff401ffe44949ffd007ff9125277d001efe44949bdd005ff912526f74017fe4
  | 3, 0 => 0x6d6d954005bfd52527ff6a9ffee4949ffd227ff992527ff401ffe44949ffd007ff912527ff401ffe44949ffd007ff912527ff401ffe4
  | 3, 1 => 0xcbcbffd66fff996d6fffd07ffe45b5bb5f41cdb8127ffff457ffe549ff95415c9b85276fff457ffe400ffffd15a4b85b5b7ff401fff5
  | 3, 2 => 0x1010fff9924021f527ffe21fffc6d6dffd987fff5b5b7ff441fff56d6d9d4985bff52527ff661ffeccbcbffd66fff9b2f2f5d19ba6e2
  | 3, 3 => 0x7d7dfff997fff5f5f7ffc45fff57d7dbdf995fff5f5f65584526f15959fff997ffb16567ffc45ffe43c3cfff993ed74f0f2f7e647b5d
  | 3, 4 => 0xc9c9ffdbe7ffbb2727ff451ffe4c9c9ffdbe7ffbb9393ff6f9db9fe4e4df4be72e7e0203ff6f8900aed49ffdaa7fffb2527ff6a9ffee
  | 3, 5 => 0xff00fffea7f47a4803fffa8900afdfdfffbf7ffffb7b7ff6f9ffffededffd147ffd7b7b7ff6f9ffffededdf4be7bfffb7b65505126f1
  | 3, 6 => 0xff7dffffb7fffffd27fffa9fffeff49fff407ffd3fd27fffa9fffeff499564049bc36d27fffa9ffeedb49fff407ff93fc03fffa9fd1e
  | 3, 7 => 0x9292fffffa402a4a4b7dbfe800a9292bdfdd840224a4a55956490492929565580003ffb7ffff9ffffffedffffe7fffffdf7fffedffff
  | 3, 8 => 0x9292fffffa402a4a4bffffe900a9292fffffa402a4a4bffffe900a9292fff55a40024a4bffffe900a9292fffffa402a4a4bffffe900a
  | 3, 9 => 0x9b9bb5f558d1824bffffffe92eb92fffffffa4bae4bfe5595602e192dbfffffa4baadadbffffe901bb6b6956ff8006e4a4bffffed90e
  | 3, 10 => 0x9a9afffffac92afa4bffffef91eb6b6fffffb6c7edadbffffe921b9292fffffb6c3b4f4ffffff94aad3d3d7677e128a6e6fffffeb46a
  | 3, 11 => 0xf692ffffff647afafbffffefb5fbebefffffac96efafbffffefb5fbebefffffbed7efafaf7f767b5dbebe95655889466a6bffffefb4e
  | 3, 12 => 0xfefeffffffef7fdbdbfffffdb9ff6f6fffffe4a6fdbdbfffffdb9ff6f6df6fff2e7fdbda559570291d2d2ffffff6e3b4b4bfffff928a
  | 3, 13 => 0xffbefffffffd7ffefbfffffff5fff92fffffff47bfe4bfffffb41aff92fffffff47bfe4a559572410db92fffffff43b6e4bfffffb40a
  | 3, 14 => 0xdbdbffffffffbb6f6ffffffb6eadbdbffffffffbb6f6fffd57ffe4dbdbffffffffbb6f6e5595726e0fff6fffffffe7fffdbfffffff9f
  | 3, 15 => 0xffdbfffffffffbff6fffffffffeffffffffffffffffff7dbffefffffff95655c9bc7fffffffffffffffffbdfdddfff7fffe5595726f1
  | 4, 0 => 0xffffbdfdddfff7fffe75b776ffdffffd7677e9bcffffed7d5736f1ffff95655c9bc7fffe55bff26fbffff95655dbfd7fffe5595726f1
  | 4, 1 => 0xffffdf6fffbfffffff7dbffa6fbffffdf655fbfd7ffff7dbffefffffffdf6ffe9beffffef7f777ffdffffbdfddcdbe7fffef7d577ff5
  | 4, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffb6fbffffffffffffffffffffd57fff5fffffffffffffffffffffffffff
  | 4, 3 => 0xffffffffffffffffffffffffffffffffffddffff7ffffffd57fff5fffffff55edbc7ffffffffffffffffffffffffffffffffffffffff
  | 4, 4 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb6fb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 549 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 549 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 21 528 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_549 : ∀ i, 480 ≤ i → i < 549 → wireDOK i = true := range_split wjoin_480_528 wcheck_528
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_549 : ∀ i, 384 ≤ i → i < 549 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_549
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_549 : ∀ i, 0 ≤ i → i < 549 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_549
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 549 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_549 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 549 then wireAt i else 0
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
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 30 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 126 → Z 5 i = true := span_ok z5_c3
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 126 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 126 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5 : ∀ i, 0 ≤ i → i < 126 → Z 5 i = true := z5_m1_0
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
private theorem z6_c29 : span (Z 6) 2 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 930 → Z 6 i = true := span_ok z6_c29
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
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 930 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 930 → Z 6 i = true := range_split z6_m1_6 z6_m0_14
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 930 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 930 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 930 → Z 6 i = true := z6_m4_0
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
private theorem z7_c24 : span (Z 7) 20 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 788 → Z 7 i = true := span_ok z7_c24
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 788 → Z 7 i = true := range_split z7_m2_2 z7_b24
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 788 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 788 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 12 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446743562084188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743562084188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446743562084188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113869__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113869__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446743562084188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446743562084188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113869__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113869__k11

theorem PEqualNP.Outside.V_meta_113869__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357483116322171911207716976066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113869__k11.Seven.upper, PEqualNP.Outside.V_meta_113869__k11.Seven.lower⟩
