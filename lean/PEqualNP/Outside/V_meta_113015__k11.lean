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

namespace PEqualNP.Outside.V_meta_113015__k11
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
def goal_63 : Nat := 0xfffefffcfea00000fffefffcfea00000fffefffcfea00000fffefffcfea00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 21), (5, 37), (6, 38), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 21), (17, 25), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 28), (20, 52), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (24, 28), (24, 56), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (33, 49), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 24, 24, 24, 24, 32, 32, 32, 33, 33, 33, 33, 48, 48, 48, 48]
def r2sG : List Nat := [34, 35, 36, 21, 37, 38, 23, 39, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 21, 25, 49, 26, 50, 23, 27, 51, 21, 28, 52, 23, 30, 54, 25, 26, 28, 56, 34, 36, 40, 35, 37, 41, 49, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [36348628644136, 16699237214242, 20986017886485, 21032708871473, 24292891043868, 24254237190170, 24254051654178, 26594757980456, 26453024052508, 16699203789864, 21097250821425, 52858567006485, 21097249840153, 20972646308121, 20994357012505, 36348629228072, 26453260444698, 26594808243240, 16699153261096, 36387333870873, 26453260445724, 20994608670746, 16596310499868, 24271416471829, 36378778278178, 26483575891996, 16634813618722, 16699389715484, 16634812834340, 20955953377562, 21032709135409]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 202
  | 6 => 1269
  | 7 => 873
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeeb6c158e39c7a5ae07ff2f7abee131898d555b37e58587648255ef1368c43542ba445b223a5e4751c1dcbe8122af1e0104471c9
  | 5, 0 => 0x5e56b7345c40f71f5a6a6e375a4c7abe59913b7257bccbeb541433bb515079bc4f29cdb14cef16c94bd1dd3149bf94d248ea7d8248c71b9047783b234660fbe544e3483342c7a34d4296a57f408447803e400e993c3cbdf2398f3e93395b9b89393a941938112dff3629febb3522b7a435195cfc347d7c0f342b660c33334ae13104b95730930e6d27d740212378aba823244b46210111c11fcacef91f44884e1f139f521e5a4a631ba66ad31a3dc53d19e0b7f41790db00152f9aef140ac9a012cda0ae123e04a90b4f19cd09bd9aa3090d3fc6076ed10806f6b3960524cb0404502a6704391207042cbc1303aec42803008659020d83550208b0e3019ab438
  | 5, 1 => 0x9f50d3879cf859369cabeaf79c81411d9c6c22809bd0d206990945599548b98794a47e968ebc0df18dd000d68bcc6c4d8adb9b868a37b669885b368987e6811f8675246e85c62bdf858a6e3f84469d0e83e4be3481c764e080f080bd80994cb87fa709687f4fb8c77ea02f207dd7e3407dcbbcee7bb929ae7ac52fe878c2105e77abfcaf77269f6276ba85357659f05b750ec97074d926d674bee03b7486e62a742f3535733cb4fc72247a8671e8d59571702bb070101ca86f7e805a6f03b8f76dd865fd6bf3f8076acd82ca6a0aae5765eb38c165d664f563c7ed8d6364554362531cc861a6487f619658d160680a0e5fd9e9c25fc81d8a5fc3e1215f45ad49
  | 5, 2 => 0xf7b431cff7993e77f63127f8f5f63b52f581d9a9f3de292df2f2f485f2f2dc26f1e014ffefdaabd7ebf4b176ea2f849ae8a8fc0ae8126dfbe727e803e51090c6e4866dede3eb3072e15a63c8e1528627df5ff280dc8ac485dc569013daa76748da9171c3d965cc71d874982ed769ce4bd384c776d3543d80d097312dceff5d90cb880fcbcb4266b8caba927bc89c5136c7710ec2c50eb80fc3158424c1c6d95ebf4e2f4abf25ef11bf06c7edbedffb38b87f2a64b630204fb5a446ccb4c02866b0b68054afd141bcaf87ea75af500badade1d018ac5dc691ac2a4921abfdfd87ab732be0ab4452bea905a175a84ab352a6514ce3a6484f29a2c9e92da1eec8c4
  | 5, 3 => 0xff9fa01eff99862dff3fd714fe7b3141fdc6e320fcbe428afb94fc90fa010f9af8ea16b1f8219d0b
  | 6, 0 => 0xe38b01a0dd920b80dbe9d660d8980780ce0e7820cb592470cb26ec30c8aade10be385490b4418b50b1253e10ab969410a450ed20a25592709c5901d09b87a7709371a260935e1c20900ea4a08db00f108da930f088fc13e0883171b086b9b7b0854beec084c4401084180b7082aa6b307fb97b207cbd111076ed108073a1e5806fc084b06d8340c06ac1f1606aa83e806aa428206a973f706a0f18c05ee1b9a05d132ca05a0c98105929b2f055c00da04ffdd2b04acf974046db57b045dd3cc03e6330802cf3d8b0282d72b0276de4e0262026601e8f11101d1a7a201cfc98501bb3481019ab438019954f701915bcb015e878b00f0f7d200d2cec2008406df
  | 6, 1 => 0x195fc4ba195d11de195ba19d19098a7918ff53d018f7901a18a57000188c92801833962818206c8b180bec7917febdff17a4fc3a177c84401768039c17616bc017239c5216f4bd9116f2b71316dd984f16c82cb9168272041642b0ca160e201915f978b815ed888315ad423315231f5a1501900414b67c2e149c5354148964fb1456a98c144353ac14390a69140ac9a013d56c2a13a0d2411310cf8512e25bb9128c73671286a7d8125b452f1257206612529928123d766411e323be11a3904a117c6c9f11647fb01162bd6b10db8f9d10c1541c10b0d6d4108d6dfb107ccc2b10583fa8103ea6180f3882430f1d4f220f0d54ba0e72c4850e6c3f470e62efad
  | 6, 2 => 0x2806c1a427b71987277100c22741ae0e271c0af926d994be26ae00fb264d853d262c23dc25a9f5f825939c4724f23b8224dd1af9241148c523c3623923844d182367f2b12349fb55233463e32332c8b522ed074d227d76022253b8b02251ff68224712a0224498cf223f0fc4220ed72c22094a8b220256a921cd989a218821f8215bed4a2146b70f20f75b5a20ee334f209e212c208757682079e9312012dee1200ac8892001fb171ffca32d1fea49071fe8adaf1f87832b1f5043851f214ac71f1208151f01a0ae1de9dcf51dbe9c651d9b67cf1d793c9f1d5b138f1cf240c91c6133741bf5a2961a5f568819ffae0b19f39cb519d30e4c19a1ae5419801457
  | 6, 3 => 0x337faa7a337d025e3334e2be33334ae1333277b3332e550833292e073310ffd1324f518c323f48cf321213ce31f9685531c976653174cb8a31445117313fc2b43124982130cf848730cbe07c309c702a30843acc306914e6305a5ddd3058c065304082693036379a2fd38c0e2fbb95322f085c782ec5bb312e63948d2e61a2d32e5ce8c32e2bd5172db4485a2d7c113b2d6cede02d4998e92d15b2c82cce854d2ca2a8022c6fcbe02c1c9e1f2c1706cb2bdc6d1a2bc0b8862ba593ef2b9218bf2b1a8a432a5da1ce2a2216da29faa0ef29e98c4a29b13d062986c81e293ab390291e187f28f61b9428d298b928a600a228752437286fe8c12856925a2826c512
  | 6, 4 => 0x40998d923fb501eb3fa6ae2d3f6dc2573f6d5bb43f4d2ac13f3a527e3f349da03f06e2e63eeb2bb73ecf576d3eb96c723e5889e93e1787fc3defaab53ddade863d192f863d0964093d0139a53ca6a8643ca52f1e3c9b23ae3c998df33b8a72603b4c56c23b1828e53b1789a53ae911df3ad5297c3aa0831b3a0d2d5f39f7657e39d94ba639d5d0ac39c3d618399f79f539761b0f388b2fbb3882791f3866a2e8381b167137f3088337a610c0379a7ffa3763829b372947ae370d76eb36d66cf936b3d5e136a75b373687f2d8367ff6ad365f7bde3649c639363250b435bd609135a90238354db9ba350a92f034ecdbd434477e9433bb875633a554dc339ae0f8
  | 6, 5 => 0x4d4e38404ce105324cbbd8de4cb4ff614cab8a4a4c90df3d4c41a5474c29d75c4bd252364bcd46ba4bc735014b86fea84b6a24814b213aa84ae52d904a8875dc497971f7490a157348dc2ce348a25ae84866a60f4828e0754827a5e44825f4c747dc76f247abf32c474477644736f6234732a8f04705726646d93eaa46c276fb46b58931466e751a466710ac462eaf254618114d45ecefed45d1d18145c0774645aa01d4455665ca4553f7c0452dd6fb450858f344a77b0d444ca6ac4419090043d99d0543ce69ec43c9b7c643a44fc6435bf6eb42debe9a42cb120c42266d5541f6af7241d0b38c417e354b4158260c411f391140fa61ed40dc38dd40af2504
  | 6, 6 => 0x5a0242a6599f16e659667bf95948ee2a592e034459261f81591c32c05918e547591381dd5908bdeb58df139658c556d5583ed111578e269a56cf1f1956b8adc25694a492567fb81b5654d78556301aa355d3cf2355b48776550abdec5509e3145507fd4654d31b00546fa0ed5463d1d95448f61754454ddb5415a57f53d9e84553cb1d3b53c4437a52f41fe152e5fe1d52d83cd95290449e525724835246e07f51fdf42c51d9883e51acfa6550f19bae50ae1bbf50a658f45096d816504810334fa8ae874fa780704f9eaa684f71bb2a4f6a9ca34efc39e04edcbe0d4ed554144e51bb324e24dc4f4e11a42f4dbec2084d9404604d701e354d5425494d4ed818
  | 6, 7 => 0x65c3b99765acf1296581a161657d22846564cbee6560cf9465116b2264e4416864cf164964a6593d649790ec648dba39645afb81644cb143641c2d23641ab2e06403955063ea524263767e4c6343286f62d7517862d042456282b286627534ba626a2d946200a49d61d93b0d61909dc0615ffae861313ef8612fbfda6114a11561104d2d60cd62da60cb5a05604a91e8601c48fc5ff46bb55fbd69ea5fb4ab965f8acd8e5f634dc05f5e014b5f23304a5f0712cc5ef017335ec9a9675eaeb2225df0df425dc0b3195d82a6ba5d6b6dd35d69a1635d19db805ca611f35c8091a95c6f92b05b8cab0a5b6021595b419de15b2c13945b0306465abdb0d15a9fccc9
  | 6, 8 => 0x722597be7206a3bd71eaf3d271de0b7171d2e080718c0bb1715b5fcd71571922713f41d670d54a9770caec6670778bd67071a95d70622a80704b95256ffbabf06ffa79d46ff6330b6f8047b06f7e805a6eeef0fd6e67fb316e6652de6e3bd3816e0726606db1567c6d1f1ce36d07e3fc6cccf6586cc07d0d6c0d15956c08eb346bdaeb756ba3feaf6b8e682c6b50fa1b6aed17256ae2d1656ac9ebab6a937e0a6a60d4496a4084ac69e439ed69b1d897699eb8cf695fe4d269441dab692ce4c4690ea34068d60ea468d384806899b2cf6846f5ca683a1e876834af7467fde0c967d1a337679aee0e67257514671e27a76713fb6166c6b02866c1a1eb665e73c1
  | 6, 9 => 0x7f9264fd7f43bc997f0c95097ec66b487e20f2177df672ba7dc26e057da7aad77d3ee4757d36d36a7d2293997ca64ce07c8c76107c7659797c6e8e9e7c696c817c6543ea7c1ffd6f7beb928d7ac987e37a9705977a2ddffc7a1b73827a16977a79fd4a7279df9c6c79dcfad579cbbf4879baccb279134aa078ef740f78eaae9c788e6d497875334a7801950377c9e2ae77b77db777b4fdfc7730f7cf771adf5076ed538b76e3448f76bfe6e576836e8b764ca6ee760d33a87601fb9d75f1962675e0d78675db4fb375c9bd8f75b1bfe575864fda750a9f4874cc0a5b74c1102474b3d2c874650d0a741523d573ce6cb27362fa8572e4e7ad7284512b724e599e
  | 6, 10 => 0x8b7ea5b08b67f2148b4a0a118b0dc3298b0d9f6e8af03ffe8ae92c2b8a04510e89e6e95f89e2b31789d571d089b7e9ab89867d52896921c888a54dd58847cad288324a9087dc393387d5f9cb87cc16fc87bb583487b7621e8768b2ca875f26c0875c9fc486ee53f28675246e86707ac785f65a0885c8eb1285a6dfa285972e5d8587a68e855bc94d8536cce685266f5f8521f79c8511c30e84d4a58184bd147584b0e52884a986b684a4658f845dc2508459391a83cd53da83b2c971833ea17782e56485823ef06481f8d22381e036f781ac586b81403e3e813201a18115ff0681029ce3808bda1d803226f5802683fb7ff578267fdc51257fd69ac67f99808e
  | 6, 11 => 0x96cdb80d96a3b84f96731662964e718b962ced2c95a935f69569885d952d84f89517053294c57ce0949861fc94649efa945f04c8945ed84393fa387993d4875693a3241d938889679388040d9387f313932a29bb92fa257792f8097f92e3794a92e0ef9292b72fbd9294944c9282c7b6923b4d439230733e9206d98e91d1ef2c919d30bc919859b69193c3f3917a4d84915fe6f391544f2890fadd7790d264a190af2b1a90459493901f39418fb0175f8f42f14c8ee7445a8ecc56178ec412f08ebfe1518ea90b328e57380e8e24b6c48dd4abe98d9c7ce88d827fa68d7d9de38d5331338d4421008cc53a928c912ccd8c517fb18c22ca0a8c17a3398bf354c1
  | 6, 12 => 0xa6402e78a5eb7ddea5e78c65a598fe10a52d92a2a4de4ed2a4647e00a42185e1a4105ff6a38efe62a37fa95fa2f7c798a2845312a258083ca210f606a1ec916da1d55886a188d53da116c3ada109bfc6a0fc95f1a05598a7a04686a9a01af7619fc4c4d59f90bdbe9f6cb7db9f676b669f5d440c9f5933989f4c8d889ed1fe9e9ec735319e7a808a9e687bc49e3889469e2e7c189d8c520f9d098c519cee21cd9cc6615d9c64f7779c3e1d799be5e6819b718e509b3834b99aa936e49a91fdfd9a7eb7879a6b72b99a60ba509a2f9ade9a17d27b9970388c996f2f4d993d5a919855b9df979dde0e9796d86c9758a7fa973574c89728d2d09716d45f970528f3
  | 6, 13 => 0xb2e55436b2d771ebb2cc4551b2c9f5a5b2ac420db2a22fb2b24fa736b2107fccb1acf4cfb18b9d34b13bb3ffb0d45681b04949e8b047c359b043c4f8b01037e0afec6a34afc950deafbdf924aecef14dae8c9dd7ae71654cae5f5ab6add15b64adb1b80dada1eb12ad832244ad6b137ead5e3b4dacf202e9acb904a5acb6eff9ac9ed1a0ac385c2caba6a522aba085baab6263abab3a9b2aab32ee62ab298fa6ab22ff09aaf3f215aacf6b57aaca9169aabbbd70aa4d5ccaaa1b5989a9f65c2ca9f38682a93f0c6fa9084984a8dcee9ba8b72938a8a31ceaa83e2e3ba7af5e17a7876473a77e123fa76714d6a76625afa7402b2ea719dc19a6f02346a6d91a4f
  | 6, 14 => 0xc396b020c3767fbcc2f26ad5c26fd132c23c1fbfc20dd3dbc1e9a112c184527ac13421fac10baab8c08895f2c003e921bfe4b16abf818b26bf2582a5bf17dff2bf176b9dbefa3302beeb9fcebeaea7cfbe6cb243be4b7f02be251f1ebe0a1de6bdffdcd5bdd1f6bdbdb6216cbda0646ebd9f050dbcbad3a3bca2df68bc51f8d3bc332533bb678bc3bb1e73e5bb1d02e4baed8d9bbace3b01bab9bbc6ba76dc02ba24dd9dba0da37eba07fc03b9e99bd0b9d86bedb8b723fbb8749894b7daa464b74203acb7055a36b6d032a5b617eccfb60b84e9b587f407b5519ce5b549d6a4b4e24d87b4d57476b4a9ac4fb41f1d39b41ceda0b3ffa52cb3487eb5b33b6ccf
  | 6, 15 => 0xd1f6bef8d1d895e8d19dde27d15bca1bd123383dd1044792d0fec72ed069b8bfd01d21abcfebb745cf7e45bacf3c2a5fcf2736a8cea0ddaece97dc3dcdfd96b0cd4d26edccd6a789cc9b7c2ecc6d8373cc679555cc5fb16fcbf93cb1cbdf713acb7eb6f0cb6d6a53cb28c7e7cb222afccac03323caaf2155ca317b3bca0f04f8c9d7e03fc9c153c6c965b441c90bced1c8f46d55c8db2667c8d6c0e0c8ce6585c8aaa2a0c8951560c861adecc847e325c838169cc83637e1c828ca87c7c2dff7c7b194f6c7af3e81c7422e73c71c2625c70028c0c6b1f2e9c65e4a1bc606effbc5a8609ec4f8b4ddc4b2f0d1c48f42f4c4573584c444b9b7c4300942c3d6bdf5
  | 6, 16 => 0xdf0a453fde83eaa5de14210fde0dba0fddb835e9dd2e1100dcde9eaedc8c2deedc6cf637dc68c8a8dc181b07dbd0fff0db6c606cdb395629da959c30da5e0d86da35f109d9f7de8ad9c9a431d99b76ead8da3da0d8af0c8ed8997d34d88dc970d84718c9d802825ed801cf71d7ecf578d7e63f1cd7b1e63cd7a547b1d775e161d775d268d6e4235ad6c76f17d6ae20bad63f1363d62dfe99d62b9a69d604e0bdd5becfc7d5b2a011d59db433d5620d4dd539e455d5218509d4b4dbd7d48eede0d46c1991d4686ee3d3ca4879d3c77880d3988779d3915d2ed38a77c7d357394cd3011eefd28779c3d27b0670d251d6f0d246f8abd24421bfd2098f46d1f6c7cb
  | 6, 17 => 0xe8ee5800e7aa6fc9e7a0de55e7929591e77744a5e754bd06e74fbb2ce731a210e6dc491ce6b9c008e6b3ab43e6ae5d5de6742d63e66b488ee66051dee65b3ebbe5f0f680e5d8ff68e5c4a143e59f2db7e598f35be58a3785e57d26d0e564be65e55cd9d3e546899ce5208276e513c8b9e50916fee4c5bc9de486fa67e3cd2715e3451700e3433d8ae3120e08e2ef5499e2ddd790e2a95770e28233c5e25fbd7fe235a5a9e21c3aa4e20197e4e1fe0030e1c42e7fe1933521e16d968be14a12a0e1446d3ee1091038e0c609b9e0ad0b62e07e4a0ce07c5f0fe077b685e071aba9e05f02c2e05874dde0580566e047c9dbdfb2d70adf775affdf4bfaa2df31e557
  | 6, 18 => 0xf60e5294f55b3fc5f55a79e4f5170febf50128d5f48d1ed8f48ac72bf486daccf4289207f3c68ae2f32330cff2ef1263f2dcc824f2d60a2cf28f741ef21e0718f219efbff2128b75f1e236d8f1d18543f19d343af16f0b5cf1365899f118a607f037184ef026f925f019a1fbf0026914efeea7d8efeca372efd04255efa7f523ef924ed6ef7caca5ef493bb6ef370ff6ef365935ef102f1cef102adceec1b166ee9607f2ee8adc09ee7f03c5ee4a51e3ee086729edf6860bedd0674eed4fa638ed1ce0b4ec993de7ebc46f2ceba9efd5eb6d7619eb5c5216eb4c49feead3fb84ea18acbfea04092de9ffccc4e9f56816e9dd9ea4e982bcb2e928c93ae924f584
  | 6, 19 => 0xffe1985effcd5bcdff995fd2ff63f199ff62afe9ff446b4cfebdea76fe6b20d8fe63e236fe4c734cfe4b4149fe3b6960fe24131dfe216f82fe1b79eefe08e54afdff2131fde6409afcf7cf8afcd77fedfc9d3e49fc606629fc24c138fc194883fb696c14fb266cfffaf6f7b6fac1ce00fab7042cfab00132fa5c7d51fa4eb9e9fa4e3850fa407ab6fa11661ef9ba6bfdf8fce5c7f8e36873f8e35ce1f8ce71c0f85d38cdf821d21ff7759eb3f74b6dc7f720ee6af6f17fddf6cbef38f6b32864f69be126f67a6a7ff639a125f62fe3aaf627e0ed
  | 7, 0 => 0x11806bee1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0eaedc2b0e7021fb0e6bec110e239eb20df434990d8ab08e0cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7073a15cb072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0232bda80143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00ab104000a9b6ee0028900600276699
  | 7, 1 => 0x24b442f72458c7552452cdc42427675d241d4e53241544ca241148c5233e2fb22286e1542284770822641004224712a021bd913e216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1dc3efb01d96888e1d793c9f1cbeb3591c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac2519ffae0b18fbccf418723762182129ae16f4bd9116be2ba416a993be16a299131660a9ab14ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a123d766412143a1811f189ee11cf33d111bc967a11a3904a
  | 7, 2 => 0x33cfe40333c0338b33ab47e9337bd49d32dbd398328c7aad3237c454323545cd323001793221249f31fb38f831d4a15631c9766531b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e5ce8c32da2f9af2d15b2c82cec9af42c90bb082c7a8afd2be3a8ff2b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029c0cf4729a703d029999734299687c8293ab3902901c84528f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a8672777f9d2271c0af926e9630d26c4925a269d98d6265444e025f1c52f25c8794d2527789824fc49b024de8959
  | 7, 3 => 0x47262b3a470a126f46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed0450858f344a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538425f623e42401eb941d1bbf641a8a422416bc30e4131bcee40fa61ed40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b77dcfe3b4b41b53b2b78583ad5297c3aca590b3aa8c51f3a90ed8d39a0948539084ce838ed93633882791f3800e7bd37f376e33728610b3726a6e335ee7aef35a0434c35847f2a354283933499b06f
  | 7, 4 => 0x5a9fccc95a2630c359f055ac58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f151faf40951f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e509dca565096d816507949fc506dc042505828d05040efe95004196a4fed32064e0075444cf333df4ce293504cbbd8de4c8ba7404c7f67984c2c42b44c06b8254b238a544a9d762e4a73a3844a3abaf44a13515249f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a89de648509f2348476cbe47df652a47cd49bb47b89e9c479702754769b008
  | 7, 5 => 0x6d2c97716c83f5186c1b06786bd916aa6b528ff76b51130e6b39c3ea6a7a24be6a154a566a108697698ccbd569312ed56903545568d3848068bfd6486899b2cf685cfb2868085fc3672bcafc6645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d260cdd88f608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485cb94f8c5c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5aab04a0
  | 7, 6 => 0x8115ff0680a0c4e6804e352d800c08e37fc9e4ab7ed86a567ec4ae837e584d187e20f2177e0276857df672ba7dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf77838102877c869c377a4d5ec7733446677161f997634d98b7608388a75a50a60758f9198753e177d74e70d7674cc0a5b73c9d6b47333f1ae7220167d720dae277202970771c0409971819a92717442d67147ddb070caec66709395f4704d82d870008ce66f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb31
  | 7, 7 => 0x95a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893d864889387f3139306df01922d4f2d9224dfdb9186531290fadd77904ea41b900c538b8fb0175f8f8d75078f8d1c798f2ae6e28ee8e5178e2d73338de180848dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8c1022408b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e879233e5871cce66868fea9e8654e00085a4aeb38583242f856bdd2585678de285644ca08533794e851cbea0850f19b084b43a9184a986b68402cd1183cd53da83b40fc983843cdf831d3b7982e3588c82859975823ef06481e036f781c9af7b81752d29
  | 7, 8 => 0xa77d2f0ea6efb4ada6e9585ba5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea138e8c2a0fedbeda05598a79fca64329fb13b5a9fa82ea49f58456f9f47bbb29f1e908b9ee135369e7a808a9e5a405f9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d60278a9cec116c9cd679fa9cc9eb919cb62c479ca69ca49c172ec79b13b0519afd85b69acb4d9c9ab8b7ce99eeea2499a208f7997ef51b9949cbf999330d2b98c33da398c0fff498995e8e9898101a983672d69796d86c978f8c239716e5d696d76d9f96a2744c961f70ec95fd8101
  | 7, 9 => 0xbca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba72233dba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b5ae747bb511a1d5b43a8cbdb4368c92b41f1d39b32ec8b4b2c3e744b1928328b151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676af2e2725aed4c7cdaec04cbbae9f33ceae8c9dd7ae7dab5fae12c002adbee75dad78ba00acfc9db3acfa5fb3ac724a76abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaaa2ac27aa5c6920a9578f43a9399454a9219e7ba835d4b7a7e72ad3
  | 7, 10 => 0xcec24d60ce5e7691ce1679b9cdffe65ccd974070cd10d5fecc35c40ccba5222acb685021cb54035dcb222afccafe545ccafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca317b3bca063748c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc60e06e4c5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc53ce369c4cc410ec4421c25c40e18f6c3f5a761c3d6bdf5c3c4d2fec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c18aba8dc11f18b5c0cd5560c0913df2c0804dacc0579f48c021465fc003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92
  | 7, 11 => 0xe16a1d4de15485dbe1470e65e1077c27df5125cddeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dda8e490dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb399693db395629dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d24cefd8b486f5d8af0c8ed802825ed70322bed6abde67d62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d3c8b82fd3915d2ed37a265ed3460116d2cbfd42d29d4c98d1fce127d1f6bef8d1f178f1d14559c6cfcea77fcfab6502cf764727cf3c2a5fcf14380c
  | 7, 12 => 0xf1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf04a5a4cf03126f1f019a1fbf002dfd9f0026914efee9e34efea776eefe92f21ef9981c2ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edc85178edb739eced80b709ed750da2ed66da21ec993de7ec8750edebfb57f7ebdb381beae4bbcbeaddbe6feac18f0aea18acbfe9d9adeae97bcb6ae942fe6fe909a3aee8f85e2ae8e3d4aae8937318e7a0de55e6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e595c0f4e4bbaa12e4716d0fe3b8f07de3451700e344a98ee334c597e30e0f1fe27d7739e26bf825e235a5a9e2355674e20197e4e1ca123de1c42e7fe1933521e173b94e
  | 7, 13 => 0xffbd0a64ff7b92f2ff63f199feae405dfd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f50128d5f4eab771f4b826c9f48b452bf42f49e8f2efe03bf2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x11110000111100000f0f0000ffff00000f0f00000f0f000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555000055550000555500000000000033330000ffff0000333300003333
  | 0, 3 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffaa0000ffaa
  | 0, 4 => 0xaa00aa00aa00aa005f005f005f005f0055ffff0055ffff0055005555555555005500550055005500330033333333330033003300ff00ff0033003300330033
  | 0, 5 => 0xff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa
  | 0, 6 => 0x30303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff0000
  | 0, 7 => 0x50505055555555505050505050505050333033303330333030f030f030f030f03033333030333330303030333333333030303030f0f0f0f03030303030f030f
  | 0, 8 => 0xc0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555050f050f050f050f
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000ccc0ccc0ccc0ccc
  | 0, 10 => 0x11111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff
  | 0, 11 => 0x22aa22aa22aa22aa22222222aaaaaaaa222222222222222213131313131313131155115511551155113311331133113311113333111133331111111155555555
  | 0, 12 => 0x333333330000000033330000ffff0000333300003333000033003300ff00ff00330033003300330030f030f030f030f030303030f0f0f0f03030303030303030
  | 0, 13 => 0x3333cccc3333cccc33333333ffffffff33333333cccccccc3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300
  | 0, 14 => 0x4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff
  | 0, 15 => 0x555550505555505055554444555544445555000055550000550055005500550050f050f050f050f050505050505050504c4c4c4c4c4c4c4c44cc44cc44cc44cc
  | 1, 0 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa555555555555ffff5555555555555555555555555555000055555555000000005555550055555500
  | 1, 1 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f
  | 1, 2 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5f005f005f005f00
  | 1, 3 => 0xa0ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998c8c8c8c8c8c8c8c8888888888888888
  | 1, 4 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2
  | 1, 5 => 0xaaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0
  | 1, 6 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555
  | 1, 7 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaa8a8aaaaa8a8
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0
  | 1, 9 => 0xaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaaaaaffff
  | 1, 10 => 0xb0b0b0b0b0b0b0b0afafafafafafafafaf0faf0faf0faf0faeaeaeaeaeaeaeaeaeae0c0caeae0c0caaffaaffaaffaaffaaaaffffaaaaffffaaaaffffaaaaaaaa
  | 1, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbb3333bbbb3333bb33bb33bb33bb33b3b3b3b3b3b3b3b3
  | 1, 12 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3
  | 1, 13 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0
  | 1, 14 => 0xcccccccccc000000ccccccccc0c0c0c0cccccccc88888888cccccccc44444444cccccccc33333333cccccccc0c0c0c0ccccccccc00000000cccccc00cccccc00
  | 1, 15 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00
  | 2, 0 => 0xccccffff0000ffffccccffccccccffccccccfcfcccccfcfcccccccccffffffffccccccccfcfcfcfccccccccceeeeeeeeccccccccccffccffccccccccccccffff
  | 2, 1 => 0xdcdcdcdcdcdcdcdccfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcf0fcf0fcf0fcf0fccffccffccffccffccffccff00ff00ffccfcccfcccfcccfcccccffffccccffff
  | 2, 2 => 0xeccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555dd55dd55dd55dd55
  | 2, 3 => 0xeeaaeeaaaaaaaaaaeeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00ececececececececececececccccccccececccccececcccc
  | 2, 4 => 0xeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eeeceeeceeeceeeceecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaa
  | 2, 5 => 0xeeeeeeee00000000eeeeeecceeeeeecceeeeececeeeeececeeeecccceeeecccceeeecccceeaacc00eeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaa
  | 2, 6 => 0xf00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaaeeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 7 => 0xf0f0a0a0f0f0a0a0f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 2, 8 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0
  | 2, 9 => 0xf0f0fcfcf0f0fcfcf0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 2, 10 => 0xf3f3f3f333333333f3f33333f3f33333f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fff0
  | 2, 11 => 0xf8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f555f555f555f555f4f4fcfcf4f4fcfcf4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3
  | 2, 12 => 0xfaf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 2, 13 => 0xfafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0
  | 2, 14 => 0xfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 2, 15 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcecfcecfcecfcecfcccfcccfcccfcccfcccfccccccccccc
  | 3, 0 => 0xfcfcfcfcececececfcfcfcfcccccccccfcfcfcfc00000000fcfcfcccfcfcfcccfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcccccfcfccccc
  | 3, 1 => 0xfcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcfcf0fcf0fcfcfcfcfcf0f0f0fcfcfcfcfcccfcccfcfcfcfcfc00fc00fcfcfcfcf4f4f4f4fcfcfcfcf0f0f0f0
  | 3, 2 => 0xfefe0000fefe0000fefcfefcfefcfefcfef0fef0fef0fef0feccfeccfeccfeccfeaafeaafeaafeaafeaa0000feaa0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0
  | 3, 3 => 0xff000f00ff000f00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafefefcfcfefefcfcfefeccccfefecccc
  | 3, 4 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff003300ff003300
  | 3, 5 => 0xff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000
  | 3, 6 => 0xff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ffccff00ffcc
  | 3, 7 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555
  | 3, 8 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaaff0000000000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000
  | 3, 9 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 10 => 0xffccffcceecceeccffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000
  | 3, 11 => 0xffeeffeeaaaaaaaaffeeffccffeeffccffeeffcceeeeccccffeeffccccccccccffee0000ffee0000ffccffccffccffccffccffccff00ff00ffccffccfcccfccc
  | 3, 12 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 3, 13 => 0xfffafff0f0f0f0f0fffafff0aaaa0000fffa0000fffa0000fff0fff0fff0fff0fff0fff0ffa0ffa0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0faf0faf0
  | 3, 14 => 0xfffcfffcfff0fff0fffcfffcff00ff00fffcfffcfcfcfcfcfffcfffcf0f0f0f0fffcfffcccccccccfffcfffc00000000fffafffafffafffafffafffaaaaaaaaa
  | 3, 15 => 0xffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 4, 0 => 0xffff5555ffff0000ffff3333ffff3333ffff0f0fffff0f0fffff00ffffff00ffffff0055ffff0055ffff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 4, 1 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555
  | 4, 2 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaa
  | 4, 3 => 0xfffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000ffffcccccccccccc
  | 4, 4 => 0xffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcffff0000fffffcfc00000000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000
  | 4, 5 => 0xffffffff00000000fffffff0fffffff0fffffff0ffff0000ffffffccffffffccffffffccffff0000ffffffaaffffffaaffffff00ffffff00ffffff00ffff0000
  | 4, 6 => 0xffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 7 => 0xffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000
  | 4, 8 => 0xfffffffffc00fc00fffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffcccccccc
  | 4, 9 => 0xffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfc
  | 4, 10 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8be016f59940022f7b1923fd2498e9ad5312c5926457b0ff2a94008be016fd9940022f7a1c13fd000925d6530aa4002497154c3fd249915ad644aa50022f7b1926450008da016b59940024979cff2a90008bdbf65d914
  | 5, 0, 0 => 0x22f805ec588ff58be017bdad3fcc7692a2f805f7634c7600236805ad644c750023a805ad5bcff50022f805cd5a4ff50022f805ad644a050022f805ad3fca15001a9530ff2a80a50022f805bf5d46a50022f805ad5688b50022f705a6530ff50022f805ad3fc8f58be01771ad530aa6002016954c3fcc750022f805ad634c75
  | 5, 0, 1 => 0x22f805bf6448350022f6a4ff2a84f50022f8054c31c715002016fd753fc0a50022f805d95f4c750022f6b54c3fcb050022f805ad5309250022f805373fcc750022f805ad5309a500244805ea3fcc750022f805ad644c259262f6b54c4b0aa68be01775c56b54c60022f805cd654ff50022f805bd5c0ff50022f6a54c3fcaa5
  | 5, 0, 2 => 0x22f6a54c3fc8b500249805e73fcc7500236805ad5c0ff50022f805ec5986a50022f6b54c3fc8a50022f801ad644c750022f805cd6596950022f805ad624c759162f7b1c13fcc760022f805ad5312b5926456b54c3fcaa60022f805bf31c3750022f805eb5d4ff50022f805bf66cff58ea2f6b59d5312c60022f805bf5d4ff5
  | 5, 0, 3 => 0x1ad530ff31c1b592645805ad644c7600245881ea3fcc750022f6a5483fcaa50022f805ec590ff50022f530ff31c3550022f6a591530aa50022f6794c3fcc750022f6b54c31c6f50023d805da530c759262f7b14c3fcaa60022f805bd644aa50022f804ff31c5558be0179dad4b0c760022f805cd6456950022f71d9d5312c5
  | 5, 0, 4 => 0x22f6b592530ff591e2f805ec644c760022f805bf5d51a59263a6b54c3fcaa60022f805ad568c750022f79d9d3fcaa50022f6a54c3ecaa58be017b9ad530ff60022f6b53d3fcc750022f805ad6212058be01775ad530c760022f6a54c3fcb95002016b54c31c6d50022f805ec72cff5002017b1663fc0a50022f805ad630c75
  | 5, 0, 5 => 0x24a8a1c9530ff500236805ad644aa5002016fd9131c0a5002016b54c3fc8550024a805a4634c750022f805bf5312c50022f805d9634c750022f805bf66d9150022f7b1c15d4ff50022f805bf6457550022f805ec3fc4159262f805ec644c760022f6b5976449e500240865d9530c750022f805ec598ff50022f805ad634aa5
  | 5, 0, 6 => 0x22f805bf644c7500245805ad5b8ff50022f735c15a4ff59122f805ad644aa60022f6a54c3fcba50022f705ad5a4ff50022f805bf3fc3e50022f735693fc1a58be017bdad3fcaa69162f6b59d644aa60022f8058d31c3150022f805c759cff50023f805d9530c750022f805d95312050022f6b58d31c1a500249805d6530c75
  | 5, 0, 7 => 0x245881ad5c8ff50022f805bf6453350022f805e8734ff50023a805c6530ff50022f805d95313250022f7599d530aa50022f805ba644c750022f805663fc1d58be01771ad530c760022f805ad530d350022f7b19d644aa50024a8a1e73fcc750022f805cd5a52350022f7159d530ff50022f805eb644c750022f805ad6649c5
  | 5, 0, 8 => 0x201530ff31c3350022f805ec64cff50022f805ec645665002016b54c3ccc750022f6b5926454c50022f6fd753fc1a50022f805ad6348350022f805753fc265001fa6b54c3fcc750022f805ad34c4f50022f8054c398c750022f805ad380c7500238805c7530ff50022f805ec5d0ff50022f6a54c4b0aa58be2d7c1ad530ff6
  | 5, 0, 9 => 0x9262f6b591530aa60022f805ad31c3850022f805bd5312c500242805ec3fcc750022f7b1c1644c750022f805ad31c745002016b54c3fcbe50024a8a1d6530c750022f805bf5c0ff58be01759cc530c768be016b54c3fcb060022f785ad644aa50022f805693fc2358be0179dad4b0aa60022f805ad280375002496914c3fcaa5
  | 5, 0, 10 => 0x22f6a94c3fcaa50022f805ad6248359162f805ad64d9160022f8054c3fca65916017c9ad644c7692645805ec3fcc760022f805bd644c750022f6b58e530aa58be01715ad5312c60022f805da5f52050022f805cd5a46a50022f6b4ff31c5350022f805ec58cff50022f805ad568aa50022f805cd3fc4058be01775ad530aa6
  | 5, 0, 11 => 0x201735693fc0a50022f805ad6353250024a805c5530ff50022f805ec5e56650022f705ad5312c50022f805bf644aa5002016b4ff31c5150022f8054c3fc8c5002016b58d31c0a50022f805ec64d9159162f805a9644c760022f705ad5312350022f7b1663fc1a50022f805ec628c750022f6b54c3b4c750022f6a54c2a86a5
  | 5, 0, 12 => 0x22f6fd9131c1a59162f7b19d3fcaa60022f8059131c2650022f805cd644a850022f530ff2a8325002016b5433fcc750022f805c75a4ff50022f805ad6649e50022f6b5483ecaa500236805ad5312c5
  | 6, 0, 0 => 0x2016b59131c0a01d8008be016b54c22c6a6002016b54c3fcb40298008be016b591500c760022f805d6725ad531800705ad530ff31c0a60023b805ad530bd1a98008bdda530e431c1a60022f8b5ad530ff31d8000022f805ad634c750022f805ad644c712d8008be016b4ec31c4f60022f849ad530aa1a98008be016b54c3fcaa600201530ff31c31029800805ad5f4ff31c0a6
  | 6, 0, 1 => 0x24a805a4530ff31d8008be016b54c460aa60022f805d9530ff31d8008be016b54c3fcd460023b805ad5c54c3fd8008be016b54c31c4660022f805ad3fcc313d8008be016b591510c760022f805ad6014c20d8008be016b54c3fc8960022f805ad564ff20d8008be017697d390c760022f805ad530aa1158008be017b1664d8ff60022f805ad3fcd531d800902016b54c4c0f16
  | 6, 0, 2 => 0x22f805ad620ea31d8008be0171d4c3fca360022f805cd530ff2a18008bdad6754c3fc8b60022f6b54c4b0aa0698008be016b578530c760022f805cd6b54c48d8008bda46754c3fcaa60022f805ad5312d31da2f805d66b54c31caa70022f6b5976454c31d8008be017b1ad598ff60022f805c76b54c4b18008be016b59131c1d6000008be01735693fd400805ad5312331c0a6
  | 6, 0, 3 => 0x22f8a54c3fcc70d98008be01530ff348276002016b4ff2a84f0298008bdad5d4ff2781a60022f805ad531273fd8008be015312c2a83160022f6b54c3fcc70698008be01759ad31c4f60022f805ec4d8ff2a98008be016b58e530c760022f805a0530ff31d8008be016b54c350456002016b579530c70298008bdbf530ff31c1a60022f8054c3fcc70998008be016b54c494ff6
  | 6, 0, 4 => 0x22f805ad530ff2818008be015d4ff2783160022f805ad3fcc71ed80090201755ad530c760022f6b54c31c450698008be016b4e531c4f60022f8054c3fcc70c58008be017b1a83fcc76002017354c3fca50298008be016b57d3fcc760022f805ad5312c2598008be016b54c20c6a68be01769ad5312c31dc008be016b54c2a85960022f6b5a1530ff2a98008be01789ad3fcc76
  | 6, 0, 5 => 0x2196b54c3fcc70298008da016b54c3fcc760022f805c7530ff2958000022f6a54c3fcaa50022f805cd6b54c4b18008be016b59131c0760022f805ad6455d31d8008be016b594530c76002016b54c4b0c7029a3b8be01731ad530ff70022f805ad530ff3318008be016b54c404c760022f821ad530ff1f58008be016b54c3fcb460022f805ad530ff33d8008bdc16b54c3fcc76
  | 6, 0, 6 => 0x22f8054c3fcc72418008be016b54c48cc760022f805ad530b71a98009122f805ad644c760022f835ad530ff31d8008be0179dd66b4c760022f805ad598ff13d80093a2f6b54c2a86a60022f8adad530ff31d8008bdad530ff2a80060022f805a9530c71a98008be016a94c3fcc760022f805b66b54c31d8008be056b4ff31c4b60022f8054c31c450c5a2f805ad530fb31c6a7
  | 6, 0, 7 => 0x22f805ad3e0c713d8008be016b54c3fcb860024a805c96914c3fd8008be206b54c3fcaa60022f805ec5d8ff31d800939f96b54c3fc83600234805ad530ff205a2f8a6016b54c3fcd178be016b54c3fcaa04dc008be016b50c3fcc760022f6b59d6454c2a98008be016b59144cc760022f7b1363fcc7069800916206b5423fcc760022f8a1d66b54c31d800805ad5c94c3fc0a6
  | 6, 0, 8 => 0x22f725ad530ff0698008be136b54c3fcc760022f805ea6194c31d8008be017f5ad644c760022f805ad530ff32d8008be016b4ff2a84f6002013fcc713c31029a4e9162f805ad644c770022f895ad5f94c31d8008be016b5693fcaa60022f805ec598ff31d8008be016b579530c760022f8053c3fcc70c58008be016b591520c760022f805e36b59131d8006b4ff31c4f0680a6
  | 6, 0, 9 => 0x22f805ad528ff31da2f805d66b54c31c6a70022f845ad530ff2a98008be016b54c484c76002126b54c3fcaa0298008be01530ff31c4a60022f805ad5c0ff2798008be017354c3fca560022f87e016b59131d8008be0b6b54c3fcc760022f805ac530ff31d8008be016b591560c760022f6b54c3fc8b1f5800939f96a54c3fcc760022f6c9ad530ff31d8008be016fdad644c76
  | 6, 0, 10 => 0x22f805ad5308b1dd8008be017654c3a8c760022f805d93fcc713d8008be016b4ff3504f60022f805c9530ff0c58008be016b5683fcc760022f805ad5310931d8008be016b4ff31c2c60022f805ad5312c31da458be01761ad530c770022f805ea6454c31d800805ad530ff22c0a60022f805cd5854c3fd8008be01735a6530ff60022f6b591530d10698008be016b4aa13c456
  | 6, 0, 11 => 0x22f805cf6b59131d8008bdad5a4ff31c1a60022f805e76b4ff2a98008be016b4d413c4560022f805ad5c94c3fda2f805ad530ff31c7378ea2f805ad6454c2a9c00805ad530ff3240560022f805ad530ff3098008be016b56e530ff60022f805ad530ff1fd8008be017b1794d8c768be017c1e66b54c3fdc008be196b54c3fcc760022f805ad530c708980092a01690ff31c4f6
  | 6, 0, 12 => 0x245805ad644c70298008be016b54c31c3a60022f805ad6454c30d80090e2f805ec3fcc76002016b54e3fcc701d8008be016b54c3fcaf60022f805ad520fb31d8008bdad3fcc713c1a60022f805da5311b31d8008be016d5ad644c760023b8bdc16b54c3fd8008be20530ff31c3160022f805ad530db1758008be017b1ad5e4c760022f8a1ad530ff2a98008bdc16b54c4ccff6
  | 6, 0, 13 => 0x2016b54c3fc830298008bdc16b4ff31c4f60022f805ec4d0ff31d80092a0179da43fcc760022f869ad530ea2a98008bdad31c4f1141a60022f804ff31c4f0c58008be016b54c20c3760022f805ad6458831d8008be296754c3fc8360022f7699d530ff2a98008be016b54c3fc5860022f805ad51cff31da2f805cc6914c3fcc770022f805ad20c6a13d8008be015a4ff31c316
  | 6, 0, 14 => 0x22f804c713c450c58008be016b5673fcc760023b805ad530ff2f58008be016b54c3fcad60022f805ad5d14c3fd8008be016b54c4c06a60022f805ad520ff30d8008be126b54c3fcaa60022f805f66454c31da458be017b19d3fcc779122f805ec6b4ff31dc008be0e6b54c3fcaa60024a805e6530ff31d8008be016b4ff2d04f60022f8054c3fcc70c980092a286914c3fcc76
  | 6, 0, 15 => 0x2378be016b59131d8008be016b52331c4f60022f805da530e420d8000022f805bf5d4ff50022f79dad3fcc70698008be016b54c31c6b60022f805be530ff31d8008be01644c70c42b60022f8114c3fcaa0c58008be016b54c470ff60022f805b7530c718d8008be016b56948cc760022f805ad530ff22d8008be016b54c4cca760022f805ad644f631d800805ad6454c2a80a6
  | 6, 1, 0 => 0x2016b54c408c70298008be016b54c4a8c760022f805ad5e4c713d8009162f805ad618c769262f6b54c3fcc72a9c008f22f805ad644c76002016b54c3fcb702980092a01530ff31c3460022f831ad530ff2a9800939ad530ff2a80a60022f885ad6453b31d800805a9530ff31c0a60022f530ff20c310698008be017c1ad530ff60022f805ad530c71718008be216b5483fcc76
  | 6, 1, 1 => 0x22f805ad531201a98008be016b54c3ecc360022f805ad645665318008be016b54c3446a60023b8be016b54c4b18008be016b54c468aa600240805ad530f131d8008bdad6457e530aa60022f805543fcc70ad8008be28530ff31c3168be017a94c3fcc720dc008be016b558530aa600248805ad6154c31d800809ad530ff31c0960022f805e73fcc70c5a4e8bdad530ff31c657
  | 6, 1, 2 => 0x22f8054c3fcc71918008be1a530ea31c316001ad6454c31c1a0298008be016b59a6454c60022f805ad6194c2a98008be01734ff2944f60022f805ad5313324d8008be016fd4c3fc8368ee2f805c76b54c3fdc00916016b586508c760022f805cd5a4ff2958008be01709ad530ff6002458be016b59131da2f805c76b54c4ccff70022f805ad64d4c3fd8008be016b54c3d0c76
  | 6, 1, 3 => 0x22f865ad3fcc713d8008be016b59131c9460022f805ad5714c3fd800939f96b54c31c6a600245805ad6454231d8007e5ad530ff31c0068be017c9ad530ff31dc008be206b572530ff68be01779ad5312c2a9c008be017b1613fcc760022f805ad4b0c713d8008be1a6b54c3a8b460022f805ad530c711d8008be016b54c3fc8369162f805f86b59131dc008be016b54c418c76
  | 6, 1, 4 => 0x22f6b54f3fcc70698008be016b50d3fcc760022f805e86b4ff31d8008be016b5723fc4f60022f6b558530c7069a2f805de6b54c3fcc770022f805ad5bcff2a98008be016b54c20c4560022f6b54c3fcc70318008be016b54c2e86a60022f6b54c3fcc71318008be016ed4c3fcc76002016b54c3c4c700d8008be016b591530aa6002016454c31c310298008be196b54c3a8c76
  | 6, 1, 5 => 0x22f805d96454c31d8008be016b54c408c7600245805ad614ff31d8008be016b5914fcc760022f805ad644df2a98008be016b54c3fcb760022f805ad5307d1a98008be016b54c360c760022f805ad530c71e18008be016b54c488c760022f80dad530ff31d8008be016b54c3fcb160024e8bdad530ff2a98008be016a54c3fcc760022f6b54c468c7069a348be016b591530c77
  | 6, 1, 6 => 0x2458be017a8ff31d8008be017b1363fc8360022f6b54c420c70558008be016b5914ecaa60022f6b586530c7069a4a8be017e14c3fcc770022f8054c468c70c58008be016b558530a060022f6b59d530ff2e98008be0177dad530ff68be0179dad3fcc72f5c008be015614c31c3160022f805ad520ff2a980092a0169191530c760022f805ad530ff2218008be006b54c3fcc76
  | 6, 1, 7 => 0x22f805ad530ff2e58008be126b4ff2a84f60022f6b591530c7069a2f805c46b54c3fcaa70022f6b54c3fcaa05d8008be016b54c400c760022f80586530c70c58008be016b58d530c760022f805c56b54c3fd80092a2f805ad634c768fa2f805ad6454c31dc00805ad6014c31c0a60022f6b54c3fcc71998008bdad530aa1a81a6002016b4ff20c4f029a458be016b5915d8c77
  | 6, 1, 8 => 0x2016b54c4c0ff0298008bdad530ff31c1160022f805ea530ff2a9a2f805da7314c3fcc770022f805ec6b5912a98008be01530aa1a83168be01769ad531332a9c008be016b58f530c760022f805ad3fc8b13d8008be016b54c3dcc7600245805ea508ff31d8008be016b5884ccc760022f805ad530ff1118008be01530ff31c9f60023b805ad3fcbd13d8008be016b54c260576
  | 6, 1, 9 => 0x9162f805ec6b4ff31dc008be016b54c368aa60022f6b5483fcc70698008be296754c31c6a600242805ad530ff31d8008be016b54c45cc760022f805ad5d4ff2a18008be016b591530b460022f805cd5a54c3fd8008bdad644df31c1a60022f705ad6454c31d8008be017694c3e0c760022f805ad530fb2a98008be016b55b530ff60022f80591530c70c58008be016b5915f4c76
  | 6, 1, 10 => 0x22f8a5a9530ff31da2f805ad6454c31c8e70024e8bdad530ff2d18008be206b54c3fc836002328be016b59131d8008be01644df31c31600240805ad3c4c713d8008be016b5912a89e60022f6754c3fcaa0c5800805ad530c71a80a60023a805ad530ff2f58008bdad6453b31c1a6002016b54c4cc980298008be016f54c3fcaa600240805ad530c71b98008bdad530ea31c106
  | 6, 1, 11 => 0x22f805ad620ff2a98008be016b5914e4c760022f805ad6454c2e18008e2016b54c3fcc760023b805c86b54c3fd8008be016b54c3acc760022f805ad5a4ff20d800805ad531203fc0a60023d805ad530ff31d8008be017b1915d8c76002016b54c3fcd1029a2f805ad6914c4b0aa70022f805914ecc70c5a458be017b1cd3fcc770022f805483fcc70c58008be016b556530c76
  | 6, 1, 12 => 0x22f805da531203918008be016b563530ff60022f805ad644aa13d8008be01759ad530aa60022f805ad531293fd8008ea2f805ad5312c60022f805ad644c71098008be016b54c3fcb560022f6b54c3ecc70698008be016b54c4ccf560022f7a94c3fcc70698008be016b580530c760022f7b1ad644c70698008be016b5593fcc760022f530c71a8310698008be016b4ff20c4f6
  | 6, 1, 13 => 0x2016b54c3fcba0298008be016b5503fcc760022f6b59131c9e0698008be01530fb31c3160022f805cd6454c2958008be016b59131c7560022f805d9620ff31d8008be017694c31c7260022f6b591548c70698008be016b54c4c0ff60022f891ad530ff31d8008be296754c3fcba60022f805ec644c70c5a3a8be0171dad530ff70022f530ff344310698008be016b48313c456
  | 6, 1, 14 => 0x22f805ad531332618008be016b54c4b09c60024a805d66914c31d8008bdad530ff30c1a60022f805ad438c71158008be016b5865c94c60022f71d9d530ff31d8008be016b4ff2dc4f60022f885ad4ecff2a98008be016fd4c31c6a60022f805ad634ff31d80093a2f6b4ff2a84f600245805ad3fcc71498008be126b54c3fc8b60022f805a93fcc713da2f805e66754c3fcc77
  | 6, 1, 15 => 0x22f6b5883fcc70698008be016b54c31c6860022f6b53b3fcc70358008be286b54c3fc8360022f805ad5d49e1a98008bdfe6b54c3fcaa6002016b54c3fc7d02980093a266b54c3fcc76002016b54c3fcbd0118008be01644c72783160022f805e76b4ff20d8008be016b54c31c6a60022f6b54c3fcaa0d98008be016b54c3fcb668be01715ad530ff2a9c008be196b591530c76
  | 6, 2, 0 => 0x22f805ad530ff1f98008be017194c3fcc760022f805ad531203fd8008be016b54c3fcd16002016b54c3fcab029a2f805c76b54c4b0ff793a2f71dad530ff31de2f89a016b591530c770022f805d95313331d8008be016b54c3f4c760022f805ad645725318008be01530ff30c3168bdc16b54c3fcc720de49916016b54c3fcc770022f6b59d5312c2a980093a2f6b54c4b0c76
  | 6, 2, 1 => 0x9162f805e76b4ff31dc008be017694c388c760024a8be0179cff31d8008be016b54c3fc3f60022f805ad3fcc70e58008be016b57a530c768ea2f805cd6b54c3fdc008be1a6b54c3a8836001ad530ff2a81a0298008be016b54c3e0aa60022f8054c3fcc70858008be017b1ad600c760022f805883fcc70c58008be016b54c3fc8260022f6b59131c4f0698008bdd66b54c31c1a6
  | 6, 2, 2 => 0x22f805b1530ff31d8008be016b587530c760022f805ec4d8c71a98000022f805ec598ff50022f805ad530d931d800939f96b54c3fcc76002016b591530830298008054c3fcaa0c40a60022f805ad530ff3418008bdad530ff3381a60022f8059131c4f0c58008be017594c31c31600245805ad508ff2a9a458be286b54c3fcc770022f8a1a9530ff31d8008be01530ff31c306
  | 6, 2, 3 => 0x2296754c3fcc70298008be214ecff31c3160022f805ad6457331da4a8be0176991530c770022f805ad6454c22d8008bdd06b54c3fcaa6002016b4c71a84f0298008be016b598530c760022f805ad530c71698008ee016b591530bd60022f805ad530ff2e98008fa016b54c3c4c760022f805d86b54c31d8008be126b591530aa60024a805a4530f831d8008be017654c3e0c76
  | 6, 2, 4 => 0x24e8bdad530ff22d8008be016b54c3fcb260022f805ea5c94c3fd8008be016b54c4688360022f805ad644c72718008be096b54c3fcc760022f805ad530ff1f58008be016b5585308360022f8a1ad530ff2e580092a016914c3fcaa60022f805d9530ff2a98008be196b54c3ecc760022f805ad531332d18008bdad5994c3fc1a6002016b54c31c370298008be016b58a530c76
  | 6, 2, 5 => 0x2456b5423fcc70698008be016b4ff31c6160022f805ad530ff2ad8008be016b58031c4f68be016b54c4b0c720dc008be016b4ff31c406002016b5423fcc70098008be016b54c3fcae60022f805c96b54c1a98008bdff6b54c3fcc760022f80566530ff0c58008be017b1383fcc7693a2f6b54c3fcaa1a9c008be016b54c31c3b60022f6b54c3e0c70698008be016ad4c3fcc76
  | 6, 2, 6 => 0x22f881ad530ff2d98008be016b57d3c4c760022f805ad4c0ff13d8008bdad530ff31c1860022f805ad644c71518008bdad530ff2a81360022f6b54c3fcaa0698008be016b5936454c60014c3fcc70c41a0298008bdad530ff31c2560022f8054c3e0c70c58008be016b586530836002016914c3fcc70058008be016b555530c760022f805ad5310531d800805da530e431c0a6
  | 6, 2, 7 => 0x22f805ad5a4c71a9a2f805f26b591530c770022f705ad530ff2a9a2f805da6dd4c3fcc770022f805ad6454c20d8008be01530ff2a83160022f805bf5d54c3fd8008be016b57d3fcaa68be01759ad530c72f5c008be1a6b54c31c7060022f865ad620ff31d8008be206b54c31c6a68be016b572530ff20de2f805da6b54c4b0aa79262f805ec530ff31dc0091601508ff31c316
  | 6, 2, 8 => 0x232805ad3fcc71358008be016b54c31c3760022f805ad5311d3fd8008be296754c3fcc7600236805ad530ff2a9800805bf530ff31c0a60022f805b0530ff31d8008be016b4c71a84f60022f6b54c3fcd10518008be016b5332604f60022f805ad5e566531800929a4530ff31c1a6002016b54c4b0aa029a2f805ad530ff3441370022f7654c3fcc70698008be196b54c3fcb36
  | 6, 2, 9 => 0x22f805ad5fd4c31d8008be016b5203fc4f60022f865ad5313331d8008be016b54c31c7760022f805ad3fcd113d80093a2f6b591530aa60022f805ad530ff335800939ad530ff31c1c60022f805a96454c31da2f805e66b54c3fcc77002016b5753fc9e0298008be016b54c48caa60022f805ad520ff20d800805ad530ff31c0a60022f805ad530c71e58008be016b59137c836
  | 6, 2, 10 => 0x92a2f805f86454c31dc00805ad530c71140a60022f805ad4f8c71a98008be016b54c478ff60022f805ad530ff17d8008be0154d4c3fcc760022f805ad5e54c2a98008be016b4ff31c4e60022f805ad37cc70dd8008c601530ff31c2f6000008be016fd9131d400916016b591614c760022f805ad6454c2dd8008be016b5914ec8360022f805ad5b14c3fd8008be016b54c47cff6
  | 6, 2, 11 => 0x2498bdad530ff2a98008bdad530ff2d01a60024e8bdad520ff2a98008be0179dad31c6a60022f6b54c3fccf069800939f96b4ff31c4f60022f805a9520ff31d80093a2f6b54c3fcb760022f805ad4ecc70dd8008be017394c3fcc769162f6b59d530ff2a9c008bd4c3fcc70c41a60022f805ad531323fd8008bdad5f4ff31c1a60022f805da530e431d8008bdad530831a81a6
  | 6, 2, 12 => 0x2017b1363fcc70298008bdc1530ff31c3160022f805ad531212a98008be017354c46cff60022f805ad530fb20d8008be016b588390c760022f869ad5312631d8008be01769a7530c760022f805ad3fcba13d8008be015f4ff31c3160022f805ea530ff20d8008be017b1ad6448368be01799ad4ecff31dc008be01530831a83160022f805ad5312431d8008be286b54c31c6a6
  | 6, 2, 13 => 0x22f805ad5312c2618008bded6b54c3fcc7600240805ad620f131d8008be196b54c3fcaa60022f805ad5312e2e98008be016b4ff1f44f60022f805bf530ff31d8008be016b599530c760022f805ec6b4c70dda458be016b59131c8370022f6b54c48cc70698008be016b54c4b0aa60022f8054c3fcb40c58008be1c6b54c3fcc769122f805ad530ff2a9c008be01795ad644c76
  | 6, 2, 14 => 0x22f805ad3fcae13d8008be017b0ff31c5660024a8be017b19131d8008be016b54c3fcc760022f6b579530c7069a4a8be017694c4ccc7700245805ad5c9423fd8008be016d4ff31c4960022f805eb530ff31d8008be0175dad530c760022f6b54c3fcc70398008be017b1cd5d4ff60022f805ad5d4ff2458008be016b5912788360022f805ad5310f20d8008be016fd753fc9e6
  | 6, 2, 15 => 0x22f805ad644e831d8008bdad3fcaa13c1a60022f805e7674ff31d8008be016b4c727837600201725ad530ff0298008be016b59b3fc9e60022f805cd530ff2358008be016b565530ff60022f805ad63d4831d80093a2f6b54c3ecaa60022f805d16b54c31d8008be016a54c3ecc760022f805ad5d4ff2798008be216b4ff31c5460022f8054c48cc70c5a458be017b1ad644c77
  | 6, 3, 0 => 0x22f804ff2a84f0c58008bdc16b54c3fca56001ad530ff2a80a025a2f805ad6454c31c8178be016b54c480ff1a9c008be016b54c3fc2860022f805ad5311831d8008bdcd530ff2941a60022f7b19d530ff2a98008be01729ad530ff60022f805ad530c71158008be286754c3fcc760022f865d9530ff31d8008be016b5883fc8360022f805da5d94c31d8008be015e54c31c316
  | 6, 3, 1 => 0x22f805ad31c4f0dd8008be017b1363fcc760022f8a59d3fcc713d8008be016b5673fcaa60022f735c1530ff2958008be016b4ff31c6260022f805ad5894c3fd8008be016b53c3fcc760022f805da6b57d31d8008be016b54c3fcc460022f819ad530c7195800881ad530ff31c0a60022f6b54c4b0c70698008be016a54c3fcc360022f805ad6448313d8008be01759ad530836
  | 6, 3, 2 => 0x9162f805d66b54c31dc0092a2f805d6530c760022f8654c3fcc70c58008be016b54c31c5960022f805ad5312c2d1800805ad3fcc713c0a60022f6b572530ff0698008be01735ad5a4ff60022f805ad66d4c2898008be216b53b3fc8360022f805ad6454c4c18008be246b591530c760022f805d3530ff31d8008be015310931c3160022f8054c4b0c70c5800805ad5a4ff31c0a6
  | 6, 3, 3 => 0x22f3fcc713c31069800902016b54c3c4aa60022f805c96b54c3fd8008be016b59131ca860022f805da390c713d8008be076b54c3fc836002016b4c713c450298008be015c94c3fc3160022f805ad5312a2a98008be016e94c3fcc760022f805cd531232958008be016b5754e0ff60022f805ad530c70a98008be016b5493fcc760022f805ae530ff31da458be016b59131c4f7
  | 6, 3, 4 => 0x245805ad508ff20d8008be016b54c3fc8460022f6b59d530aa1a98008be016b5915312060022f805ad3fcc71418008be016b591530d16002458be016b5912a98008be017654c390c76001ad530ff20c1a0298008be016fd4c4ccff60022f805ad530f820d8008be216b53b3fcb760022f805ad608ff31d8008be017b1463fcc760022f805b46b4ff31d8008be016b54c454ff6
  | 6, 3, 5 => 0x22f805ad530ff16d8008be016b52c2a84f600240805d9530f131d8008be206b54c3fcc7600201530ff20c310298008be016b54c31c996002286b54c3fcc7029a2f805e7799ad3fcc770022f805ad6414c31d8008bdad530ff22c1a60022f805ad520c71a9a2f805ad530ff31c1370022f8054c390c7081800805e76b4ff31c0a60022f6b54c3fcaa0258008edad530ff2f41a6
  | 6, 3, 6 => 0x9162f805ad6759131dc008bddb6b54c3fcc760023a805ad530ff2a58008be01530ff22c3160022f805ad5a4ff31d800939f96b591530c760022f805ad5c0ff2718008ee01530ff2f43160022f805bc6b54c4cd8008be01530ff2b43160022f805bf3fcc713d8008be017e176530c760022f8494c3fcaa0c58008be016e54c3fc7c60022f805ad530ff2018008bdad6a54c3fcaa6
  | 6, 3, 7 => 0x2306b54c3fcc70658008be016b55f3fcc7692a2f805ad530ff345c008bdad530d11a81a60022f805ad5d5443fd8008be016b59131c0260022f805cd5a4ff31d8008be016a54c3fcaa6002406b54c3c4c706980092a016914c3fc8360022f805d9530ff20d8008be016b591530ba60021a6b54c3a8c7029a2f805de6b54c3fcaa70022f805ad530fa31d8008be016b4ff31c4f6
  | 6, 3, 8 => 0x22f6b54c3fc830698008bdad5310631c1a60022f805ad4f8ff31da2f805ad530ff31c1270022f805ad644c70ad80090201530f131c3168be017cde66b54c31dc008be046b54c3fcaa60024e8bdad530ff2e98008be016b5915307d60024e7e5ad520ff31d8008be016b4c713c4560022f805ad5312e31d8009162f6b59131c1a60022f881ad4ecff31d8008be017a94c31c6a6
  | 6, 3, 9 => 0x22f705ad530ff20d800805ad5311a31c0a60022f805ad530c31a98008be01530ff20c3160022f8a1ad530ff31d8008be016b57d3fc8360022f805ad5312d2dd800805ad5614c31c0a60022f6b591530aa0698008be017b166530ff60022f805e76b4ff31da2f805da530e431c6a70022f805f56b54c31d8008bdad530ff31c2e60022f805ad621303fd8009162f8059131c316
  | 6, 3, 10 => 0x22f6b54c3fcb70698008be016b584530c760022f6a54c3fcc72a98008be016b5953fcc760022f805ec6759131d800805af530ff31c0860024e7e5ad530fb31da2f805ad530ff3448370022f80591530aa0c58008bda9530ff31c1a68ea2f6b59d530ff2a9c008be016b5915748360022f805ad620c71a98008be216b5804ecc760022f805ad530ff2f18008be016b54c3c8c76
  | 6, 3, 11 => 0x22f8054c428ff31da458bdc16b54c3fcc770022f8054c3fcb70c58008be01725ad3fc4f6002016b54c2a86a02980093a2f530ff2a83160022f8a59d6454c31d8008be016b54c48c8369162f805ec6b4ff2a9c008be016b54c3fc2460022f805ad5312c22d8008be1a6b54c3a8c760022f8059f530ff31d800805ad6194c31c0a600240805ad6154c31d8008be126b54c4b0aa6
  | 6, 3, 12 => 0x22f6b551530ff31d8008be016b54c3fcc568bdc8705ad530ff31dc008be016b577530c768bdad6754c4b0ff2a9c008e2016b54c3fcaa68be016b591530c724dc008be216b53b31c6a60022f805ad6594c31d800939f96b54c3fcc368be01799ad6454c31dc008be016b5795308360022f805ad530ff3198008be014d8ff31c1d60022f805f36b54c31d800805ad6454c31c0a6
  | 6, 3, 13 => 0x22f6b54c41cff31d8008bd91530c70c41a60022f785ad530ff2a9800902196b54c3c4c76002016b59137cc7029a2f805ad530c71a84570022f805ad5311931d8008be016b55e3fcc760022f805ad6014c2a98008be016fd4c468c760022f8054c42cc70a58006b59d530ff2a80a60022f6b597530ff31d8008be016b54c4cca260022f881ad3fcc713d8008be016b4c72644f6
  | 6, 3, 14 => 0x22f8a1c96b54c3fd8008be016b54c4b0836002408be016b58831d8008be017599d530c760022f805e7725ad3fd8008be016b4ff3584260022f805ad5d51a2798008be016fdad5d4ff6002016b5914ecc70298008bdad548ff31c1660022f805ad634f831d8008be016b54c468c760022f805ad5994c1a98008be016b54f3fcc760022f805ad5614c31d800805ad520ff31c0a6
  | 6, 3, 15 => 0x22f805ad530aa1a98008054c31c6a0c40a68be01779ad5312c31dc008be016b54c3fcbb60022f8054c3fca508d8008be016fd91530c760022f805ad5ecff31d800916016b54231c6a60022f805ad6054c31d8008bdc76754c3fcaa60022f805ad530c71218008be016b586530c760022f805ad35cc71a98008be196b54c3fc8360022f805ad560c70dd8006b54c31c6a0680a6
  | 6, 4, 0 => 0x22f6b580530c70698008be016b5915d49e60022f6b4ff20c4f06980093a2f6b54c4b0aa60022f805ad5f0ff31d8008be016b591530c76002016b54c3ecc7029a2f805ea7994c3fcc770022f805ad52cff31d8008be017654c4c0ff6002017a94c3fcc7029a2f805e76b4ff31caa7002017b1ad644c70298008be016b54c3fc876001ad530ff3441a0298008bdec7054c3fcc76
  | 6, 4, 1 => 0x22f8a1ad3fcc713d8008be016b5864ecc760023f805ad530f131d8008be016b56a530ff60022f805c6530ff2a98008be016b54c3fc5e60022f8054c3acc70c58008be016b54c4b09e60022f805b86b54c3fd8008be016b59b6449e693a2f71dad530ff2a9c008be016b56f3fcc760022f805e96b4ff31d8008be016b54c3fc4360022f805ad531203c58008be016b54c3f0c76
  | 6, 4, 2 => 0x22f805ad6454131d8008bdad540ff31c1a60022f805ad520ff31d8008be016b54c440ff60022f805ad3c8c713d8008be016b59137cc760022f869ad5f94c31d8008bdad531303fc1a60022f80580530c70c58008bdad6754c3fcaa60024a805a4530c71a98008bdb3530ff31c176002016b59131c9e0298008be017654c31c6a60022f804ff20c4f0c58008be016b55d3fc7a6
  | 6, 4, 3 => 0x22f805ad560c71818008be017b1914d8c760022f805bf5d4ff31d8008be016b591374c760022f6b54c31c6a0698008bdad531332601a6002016b5883fcc70298008be1a6b4ea31c4f60022f8059f3fcc713d8008be01531303fc3160022f805a0530c71a9800939f96b54c3fcaa600244805ad508ff31d8008be016b5914ecc768ce2f805ad530ff2a9c00805ad530ff30c0a6
  | 6, 4, 4 => 0x22f805ad5f4c71a98008be01531332603160022f829ad530ff2a98008be016b5965a4c760022f805ad530c71a5a2f805d66b54c31c2270022f805f46b4ff31d8008bdc36b54c3fcaa6002016b59131c4f0298008be017d5e76b4c760022f805ad6454531d800805d66b54c31c0a60023b805ad5312f3fda2f88e016b591530c778be01711ad530ff31dc0093a1e6b54c3fcc76
  | 6, 4, 5 => 0x22f805ad530fb31d8008be016b54c2d06a600240805ad530f120d8008be016b5912a89c60022f6b54c3fcd12a98008bdc16b54c31c6a60022f805ad530a01a980092a017554c3fcc760022f805ea530ff31d8008be016b4ff2783e60022f805ec6b59131d8008bdad531203fc1a60022f6b54c3fcd10698008be01530c71a83160022f8a1e76b4ff31d8008be016b54c31c3d6
  | 6, 4, 6 => 0x22f805c96b5915318008be01531203fc3160022f805ec7359131d8008be01530ff344316002016b54c410c70198008be016b57d480ff60022f805ad644c72458009162f805ad64483600249805a4530ff31d800885ad4ecff31c0a68be016b54c4b0aa20dc008be016fd9131c9e60022f805ad530ec31d80091601799ad3fcc760022f805ad530f420d8008be016b564530ff6
  | 6, 4, 7 => 0x22f805ad530f931d8008be016b51a31c4f60022f805ad644c72798009362f805ad644c760022f805ad5310f31d8008be206b586530c760022f805ad62d4c31d8008bdad530ff3401a60022f805bd530ff31d8008be016b55831c4f60022f805bf644ff31d8009022f805d9530c760022f805ad5313339da2f805bf530ff31c8370022f805ad6455231d8008be016b54c368c76
  | 6, 4, 8 => 0x2016b54c3e0c70298008be016b5883fcc760022f805ad618c713d8008be206b591530c760024e7e54c3fcc70c5a2f805ad6914c4b0c778be0179dad3fcc71a9e2f805ad6454c31c1370022f805ad530ff30d8008be0172dad530ff6002016b566530ff0298008bdad530ff2e81a60022f805ea4ecff31d8009162f805ad31c376001ad530ff31cac0298008bdb1530ff31c1a6
  | 6, 4, 9 => 0x22f805ad531143fd8008be01785ad644c760022f8a59d530ff2a98008be016a54c3fc8360024f8bdad530ff2a98008bdad530ff2a87d60022f805ad530ff2cd8008be016b557530c760022f805ad6456931d8008be016b4ff31c3c60022f805ad2a86a13d8008be016b59131cc060023b805ad530ff2198008bdad530ff1f41a60022f8054c3fcba0c58008be016b59131c456
  | 6, 4, 10 => 0x22f6b54c414c7069a2f805e66b54c3fcaa70022f881ad520ff31d8008be01530ff1f43160022f805ad530ff3298008be016b54c444ff6002016b54c3fcaa0298008be017354c2946a60022f805f6530ff31d800805ad5310331c0a60022f805ad644c713d8008be01759ad530c760022f805ad531121d98008be196b54c4c0ff60022f805ad530c71b18008be016b54c2a8376
  | 6, 4, 11 => 0x22f805da530e42a98008be01769ad5312060022f855ad530ff31d8008be196b54c31c6a60022f885ad4ecff31d8008be04530ff31c2d60022f6b59d3fcaa13d8008be016b54c3fcce60022f805ad530e531da4a8be017b1913fcc770022f869ad530fb31d8008be017914c3fcc768be2d799ad530ff31dc008be016b54c4c8f860022f805ad530aa1dda3a8be016b570530ff7
  | 6, 4, 12 => 0x22f6b54c3fcc72b18008be016b4ff31c1f600233805ad530c719d8008bdad5f94c3fcaa60022f805ad5c94c1a98008be01530ff31c1e60022f6b591530830698008bd4c3fcaa0c41a6002017654c3fcc70298008be016b54d3fcc768be01715ad530ff31dc008be01701ad530ff69162f805a9530ff31dc008be016b5914e0c7691e2f805ad6454c31dc0093a2f6a54c3fcaa6
  | 6, 4, 13 => 0x22f805ad530ff105a498be016b591530c770022f6754c3fcc702d8008bdad530c70dc1a60022f80591530830c58008be286b591530c760022f805ad530ff3218008be016b54c2bc6a60024e85dad530ff31d8008bdb0530ff31c1a60022f81dad530ff31d8008be207a94c3fcc760022f6b4c71a84f0698008be0179dad644c760022f805ad5994c3fd8008c22f6b54c3fcaa6
  | 6, 4, 14 => 0x22f8054c31c370c58008be017a8ff31c4f60022f705ad5d54c3fd8008be016fd4c3fcaa60022f6b4ff3444f069a2f805ad530ff31c0f70022f805ad6654c2a98008be016b5914cc9e60022f805ad3fcd731d8008be0131c6a13c3160022f805ad530fe31d8008bdad530ff3341a69162f805f86b4ff31dc006b54c3fcc70680a60022f805ad530f831d8008be016b59a530ff6
  | 6, 4, 15 => 0x8be016b54c40cc760022f805ad3ecc713d8008fa2f805da530c7600245805ad508ff31d800805ad530831a80a6
  | 7, 0, 0 => 0x22f885ad530ff31c1a70022f6b54c3fcc70680a7002348be016b54c3fcc770022f805f96b54c31c6a70022f805ad4ecff31c4f70022f805ad530ff390aa70022f805ad530ff31c5278be016b54c3fcc72a88380022f805cd6b54c31c6a7000008be016b54c3fcaa6000008054c3fcc70c40a60022f805ad531383fcc770022f805ad530f1390c77002016b54c3fcea31c0a78be016b54c3fcc720c1a80023b8be016b54c3fc837
  | 7, 0, 1 => 0x22f805ad531333fc9e70022f805ad6754c3fcc770022f88601530ff31c3170022f8054c3fcc70c40a70022f805ad530ff31c4d70022f805ad6454c31ca570022f805ad6914c3fc8370000092a016914c3fcc760022f805ad531123fc837000008be017654c3fcc76002458be016b5423fcc770022f805ad530ff31c5d70022f805ad3fcc720c4f70022f805ad6454c31c6a70022f805ad530ff20c8170022f805e76b54c3fcc77
  | 7, 0, 2 => 0x24a8be016914c3fcc770022f6b54c3fce431c1a78be01769ad530ff31cbd80022f805ad531403fcc77000008bdad530ff31c1a60022f805ad531423fcaa70024e805f96b54c3fcc770022f81a016b54c31c6a70022f805ad530ff31c4b70023e8be016b54c3fcc770022f84a016b54c3fc8370022f805ad3fcd631c4f70022f805ad531303fcc770022f805ad530ff3c48370022f8054c3fcc70c42770022f805ec6b4ff31c4f7
  | 7, 0, 3 => 0x22f805ad5f4ff390c770022f82a016b54c3fcc770022f805c36b54c3fcc77002016b54c3fcc72f40a70022f6b54c3fcc7068157002016bdad530ff31c0a7000008be01530ff31c3160022f805ad6894c3fcc770022f805ad531443fcc770022f805ad530ff3a8c77000008be016b57d3fcc76000008be016b54c20c6a60022f805ad5313331c9870022f805ad3fcc72784f79162f805ad6914c3fcc78002016b54c3fcc7028077
  | 7, 0, 4 => 0x2458be016b54c31c6a70022f805fb6b54c3fcc770022f8a6016b54c31c6a70022f805ad3fcc713c457002408be016b591530c770022f805ad531203fcc770022f805ad530ff344c770022f805ad530ff31c9b70022f86a016b54c31c6a70022f805ad530ff31c1d7000008be016b54c3fcb4693a2f805cd6b54c3fcc780022f805ad530ff31ca270022f8054c3fce431c317002398be016b54c3fcc77000008bdc16b54c3fcc76
  | 7, 0, 5 => 0x22f8054c508ff31c3170022f805ad530ff31cba7002016b575530ff31c0a70022f805ad530ff2a89870022f805ad531163fcc770022f805ad6714c3fcc770022f8a5ad6754c3fcc778be016b54c3fcc720c6a8000008be016b579530c76002016b54c4d8ff31c0a70022f6b54c508ff31c1a70022f805ad530ff2a81a7000008be016b54c48cc760022f805ad531283fcc770022f805ad530ff3a4c770022f805ad530ff2a8317
  | 7, 0, 6 => 0x22f8a6016b54c3fcba70022f805af6b54c3fcc770022f869ad530ff3a8c770022f805ad530ff31ca4700201735ad530ff31c0a70024e8be016b54c3fc837000008be017354c3fca560022f8a6016754c3fcc770024f8be016b54c3fcc770022f805ad530ff31c7d70022f805ad530ff31c0770022f805ad530ff31c5670024a8be016b591530c770022f805ad5754c3fcc77000008be016b4ff2a84f60022f805cd6b575530ff7
  | 7, 0, 7 => 0x22f805ad5c14c3fcaa70022f805ad531483fcc770022f805ad3fcc713c4d70022f805e36b54c3fcc770022f805c76b54c3fcc77002016b591530ff31c0a7000008be196b54c3fcc760022f805ad6454c37cc770022f805ad6454c31c3770022f805ad531133fcc770022f6b54c3fcc70c41a7000008be016b54c4b0c76002017e5ad530ff31c0a7002448be016b54c3fcc770022f805da6b54c390c770022f805ad530ff31cbd7
  | 7, 0, 8 => 0x22f805ad3fcc713c4b70022f805fd6b54c3fcc770022f89a016b54c3fcc770022f8054c3fcc70c41a70022f8ba016b54c3fcc7793a458be016b54c3fcc78000008be016b572530ff60022f6b54c3fcc72601a70024e8be016a54c3fcc770023b8be016b54c31c6a70022f805ad64585530c770022f805ad5313331c6a70022f805ad6454c4ecc770022f805ad674ff31c4f70022f6b54c3fcc72a81a70022f805b36b54c3fcc77
  | 7, 0, 9 => 0x22f805ad5d54c3fcc770022f805da6b54c3fc8370022f805ad530ff384c770022f8054c3fcc72603170022f805b76b54c3fcc770022f87e016b54c3fcc770022f805ad5614c3fcc770022f805ad5311a31c9e70022f805bf6b54c3fcc77002308be016b54c3fcc770022f805ad530ff2a8a37000008bdad3fcc713c1a60022f805ad6454c31c8370022f805ad5f94c3fcc770022f8054c3fcc72a83170022f805ad531363fcc77
  | 7, 0, 10 => 0x8ee016b54c3fcbd60022f805ad530f131c6a7000008be126b54c3fcaa60022f805ad530ff39cc770022f805cd6b54c3fcc770022f805ad6194c3fcc7700000805ad530ff20c0a60022f805ad6914c31c6a7000008be013fcc713c3160022f805ad3fcea31c4f70022f805ec6b591530c770022f805ad66d4c3fcc778be016b54c3fcc71a84f80022f805ad531303fcf170022f805ad5311a3fcc770022f805ad530ff31c967
  | 7, 0, 11 => 0x22f805ad6454c3fcc7700229805ad530ff31c0a70022f805ad530ff3b8c770022f805b56b54c3fcc770022f805ad5c94c508ff70022f805cf6b54c3fcc770022f805ad530ff31c7670022f805ad530ff2a86a70022f805ad6454c31c9e79162f805da6b54c3fcc780022f84a016b54c31c6a70024a8be017694c3fcc77000008be016b54c3fc8b60021a805ad530ff31c0a70022f805f96b54c3fcc770022f805ad531463fcc77
  | 7, 0, 12 => 0x22f805ad530ff38cc770022f805ad6454c31c4f70022f805ad5312c31caa70022f805ec6b5753fcc770022f805a46754c3fcc770022f805ad644ff37cc7700000902016b54c3c4c760022f805d56b54c3fcc770023b8be016b54c3fcbd70022f805ad6214c3fcc770022f805ec6b5363fcc770022f886016b54c3fc83700245805ad530ff31c0a70022f805ad530ff20c0a70022f805ad5311b3fcc770022f805ad530ff2a8a57
  | 7, 0, 13 => 0x22f805ad6854c3fcc770022f805ad530ff31c577002338be016b54c31c6a7000008be016b54c3fc836002378be016b54c3fcc770022f6b54c3fcc71a81a70022f886016b54c3fcb770022f8054c3fcc70c42b70022f805ad3fcc72f44f70022f805ad530ff31c8d70022f805ad530ff3d8c77002518be016b54c3fcc770022f805ad6453b3fcc770022f81a016b54c3fcc770022f6b54c3fcc7068197000009162f805ad644c76
  | 7, 0, 14 => 0x22f8a6016b54c3fcc770022f805ad531083fcc770022f805ad530ff31c7a70023b8be016b575530ff70022f805ec6b5913fcc770022f8054c3fcc71a83178be016b54c3fcea31c6a80022f86a016b54c3fcc77002408be016b54c3fcaa7000008be016b591530aa60023c8be016b54c3fcc770022f6b54c3fcc72941a7002408be016b54c3c4c770022f885ad5313b3fcc770022f805ad530ff3908370022f805ad5d4ff31c9e7
  | 7, 0, 15 => 0x23b8be01735ad530ff70024a8be016b54c3e0c770022f862016b54c3fcc770024e8be016b54c31c6a70022f805ad530ff31c0070022f805cd6b54c4ccff7000008be016b54c3fcb760023b805ad530ff31c0a7002458be016b54c3fcc770022f805ad4d8ff31c4f7002016b54c4ccff31c0a70000093a2f6b54c3fcaa6000008be016a54c3fcc760022f8054c3fcc72943170022f805ad68d4c3fcc770022f805ad530ff3ecc77
  | 7, 1, 0 => 0x22f805ad530ff2a88b70022f805ad530ff31c14700245805ad531423fcc770022f805ad531423fc8370022f882016b54c3fcc770022f805c86b54c3fcc770022f805ad5814c3fcc770022f805e06b54c3fcc770022f805ad67591530c770022f805ad5b54c3fcc770022f805ad530ff31c2f70022f805ad644ff31c9e70022f805ad530ff31c1c70022f805ad5d4ff31c4f78be016b54c3fcc72788380024b8be016b54c3fcc77
  | 7, 1, 1 => 0x22f805ad644ff31c4f70022f805d66b54c3fcc770022f805b56b4ff31c4f7002016b54c3fcf131c0a70022f805f96b4ff31c4f7002408bdad530ff31c1a7002016b5a4530ff31c0a7000008bdad6454c31c1a69162f805ad6a14c3fcc780022f805cd6b4ff31c4f70022f805d26b54c3fcc77002488be016b54c3fcc770024a8be016b54c3fcaa70022f805ad5312331ca578be016b54c3fcea31c7080022f805ad530ff31c947
  | 7, 1, 2 => 0x22f805ad530ff31c9d7002458be017b1ad3fcc770022f805ad530ff20c3170022f805ad5313b3fcaa70022f805ad6454c31ca27002016b54c3fcc70280670022f846016b54c3fcc770022f805da6b54c31c6a700212805ad530ff31c0a7002408be01530ff31c3170022f805c96b54c3fcc770022f805ad5313f3fcc770022f805ad530ff37caa7000008be016454c31c3160022f805ad530ff31c0170022f805ad6454c3a8c77
  | 7, 1, 3 => 0x8be016b4ff20c4f60022f805ad530ff31c8170022f805ec6b54c3fcaa70022f8a2016b54c3fcc770022f805ad530ff348c770022f805ad530ff2608370022f805ad530c71a86770024a8bdad530ff31c1a70022f805ad530ff3c0c770022f805ad530ff31c1670022f805ad530ff2a88370022f8054c3fcc70c42d70023b8be016b54c3fcc770022f805ad530ff20c1a70022f805ad531333fcc7700000805ad530c71a80a6
  | 7, 1, 4 => 0x22f805ad530ff31c2970022f86a016b54c3a8c770022f86a016b4ff31c4f70022f805ad530ff3e0c77002528be016b54c3fcc770022f805da6754c3fcc770022f805ad6914c3fcc770022f886016b54c31c6a70022f6b54c3fcdf31c1a70022f805ad531123fcc770022f852016b54c3fcc770022f805ad530c71a80a7000008be016b580530c760022f805ad5f54c3fcc770024a8be01530ff31c3178be29805ad530ff31c1a8
  | 7, 1, 5 => 0x22f6b54c3fcc720c1a7002458be016b4ff31c4f70022f805ad530ff31c0670022f805ad5ad4c3fcc770022f84a016b54c3fcc770022f805ad6454c31cbd70022f83e016b54c3fcc77002328be016b54c3fcc770022f83a016b54c3fcc77002408be01769ad530c770022f8054c3fcdf31c3170022f8a6016b4ff31c4f70022f805ad530ff3c4c770022f805ad530ff2a89e7000008be016b54c4c0ff60022f6b54c4ecff31c1a7
  | 7, 1, 6 => 0x8be016b5a4531423fcc780022f805ad530ff2a84f70022f805ad530ff31c4270022f832016b54c3fcc770022f8054c3fcc720c3170024e805ad530ff31c0a70022f805ad530e431c6a70022f7b1ad530ff31c1a70022f8aa016b54c3fcc770022f805ad530c71a8637000008be016b54c31c6a60022f805ad531393fcc77000008be016b54c4cc9860022f805b96b54c3fc8370022f81201530ff31c3170022f8054c4ecff31c317
  | 7, 1, 7 => 0x2338be016b54c3fcc770022f805ad66d91530c770023b8be016b54c4ccff70022f805ad530ff31c7270022f80554530ff31c3170022f6b54c3fcc72781a70022f805ad64575530c770022f805ad530ff31c7570022f805ad531203fce470022f6b552530ff31c1a70022f805ec530ff31c3170022f86e016b54c3fcc770022f805ad6457e530c77000008be016b54c480ff60022f805ad6454c4d8c77000008be016b54c3fcd16
  | 7, 1, 8 => 0x23b8be016b4ff31c4f70023f8be016b54c3fcc77002318be016b54c3fcc770022f805ad530ff2948370022f805f96b591530c770022f805ad4ccff31c4f70022f805ad530ff31c977000008be016b54c3fcba600201769ad530ff31c0a70022f805ad5314231c6a70022f805cd6b591530c770022f805ad530ff20c6a70022f8054c3fcc7278317002016b54c410ff31c0a70022f805c96b5a4530ff700000939f96b54c3fcc76
  | 7, 1, 9 => 0x22f805ad530ff31c3e7002418be016b54c3fcc778be12805ad530ff31c1380022f805ad530ff388c770022f8054c3fcc713c3170022f805ad531233fcc770022f805ad530ff370c778be016b54c3fcc72f48380022f805ad6754c3fcaa70024e8be016b54c3fcc770024e8bdf96b54c3fcc770022f805ad530ff20c7c78be016b5a4530ff31caa8000008be016b54c3fc7d60022f6b54c3fcc713c1a70022f8054c42cff31c317
  | 7, 1, 10 => 0x22f805ad5cd4c3fcc770022f805ad530ff31c9570022f805ad530f13a8c770022f805ad3fcf131c4f70022f805ad530ff31ca970022f805ad530c71a81a700221805ad530ff31c0a70022f805ad530ff31c6e70022f805ad530ff31ca770022f805ea6b54c3fcc770022f805ad530c71a83170022f805ad5e54c3fcc77000008bdad530ff2a81a60022f822016b54c3fc8370023a8be016b54c3fcc770022f805ad690ff31c4f7
  | 7, 1, 11 => 0x8be016b4c71a84f68be016b575530ff31c8380022f805da6b54c3fcc770022f805ad530ff31c9c70022f805ad530ff3441a70022f805ad531043fcc770022f805ad530c72606a7002408be016b54c3fc837000008be016b59153083692a2f805ad6454c3fcc78000008be01530ff2a83160022f805ad530ff3a8aa70022f84a016b4ff31c4f70022f805ad530ff31c177002328be016b4ff31c4f70022f805ad530c72a86a7
  | 7, 1, 12 => 0x22f896016b54c3fcc770022f805ad530ff31c547002016b54c3fce431c0a70022f816016b54c3fcc770022f805e66b54c3fcc770022f8a1ad6914c3fcc7700000805ad530ff31c0a60022f805ad3fcc713c4270022f8a6016b591530c770022f805e76b5a43fcc770022f6b59d530ff31caa70022f805ad5312c3fcc77000008be016b54c31c376000008be296754c3fcc760022f6b59d530ff31c1a70022f86a016b591530c77
  | 7, 1, 13 => 0x22f805ad530ff31c0a7000008bd4c3fcc70c41a60022f805ad530ff31c0470022f6b54c3fcea31c1a70022f805d46b54c3fcc77000008be017694c390c760024a8be016b54c3fc8370024e8be296b54c3fcc77002016b54c3fcc70280570022f805ad530ff31c6770022f805ad530ff31c9370022f8059d530ff31c3170024e8be1a6b54c3fcc7700202805ad530ff31c0a78be01735ad530ff31c838002458be016b591530c77
  | 7, 1, 14 => 0x22f805ad5313a3fcc77000008be016b54c4b0aa692a458be016b54c3fcc78002016b54c508ff31c0a78be01769ad530ff31c2080022f805ad5994c4d8ff70022f805ad530ff2f4aa78be016b5a4530ff31c6a80022f805ad530ff37c8370022f8054c3fcea31c3170022f6b54c3fcd131c1a70022f805ad531353fcc770022f805ad530ff31c277002488be016b591530c770022f886016b54c3fcc770022f805ad530ff31c347
  | 7, 1, 15 => 0x23b8be016b591530c770022f80a016b54c3fcc770022f805ad530ff31cc370022f805ad530ff31c3670022f805ad6454c4ccc770022f85a016b54c3fcc770022f805ad530ff390c77000008be016b5753fc9e60022f805ad530ff31c637000008be016b54c3fcc760022f886016b53b3fcc770024e8be016b4ff31c4f70022f805ad530db31c6a70022f805c76b54c3fcaa7000008be016fd4c3fcc760022f805ad5313b3fc837
  | 7, 2, 0 => 0x22f805ad69d4c3fcc77002016b54c3fcc70c40a70022f805e56b54c3fcc770022f805ad530ff378c770022f805ad530ff2a896700240805ad530ff3c4c770022f805ad5d54c3fcaa78be01769ad530ff31caa80022f805ad530c72946a7000008be016b54c31c4560022f805ad530ff31c1570022f805ec6b54c3fc8370022f805ad530ff31c0570022f805f86b54c3fcc770022f805ad531363fcaa70022f805fe6b54c3fcc77
  | 7, 2, 1 => 0x22f6cdad530ff31c1a7002016b54c3fcc72600a70022f8b2016b54c3fcc770022f8054c3fcc72f43170022f805cd6b54c3fcaa70022f805da6b54c3a8c770022f805da6b4ff31c4f70022f88a016b54c3fcc770022f805ad530ff2788370022f805ad69191530c77002016b54c3fcc72a80a7002458be016b5913fcc77002016b54c3fcc70680a79162f805ad530ff31c8380022f805ad6a14c3fcc770022f6b54c3fcc72f41a7
  | 7, 2, 2 => 0x22f6b54c4d8ff31c1a70022f805ad530ff3a0c770022f816016b4ff31c4f70022f805ad6454c3fcaa70022f84a016b591530c7700000805ad3fcc713c0a692a3b8be016b54c3fcc780022f805ad6454c3c4c770024a805ad6914c3fcc770022f805d96b54c3fcc770022f805ad531423fcc7792a2f805ad531333fcc780022f805f96b54c3fcaa7000008be017b1363fcc769162f805ec6b54c3fcc780024a8be017b14c3fcc77
  | 7, 2, 3 => 0x22f805ad3fcc713c0a70022f805ad5093b3fcc7793a2f805ad530ff31c6a8000008be01725ad530ff60022f8054c4d8ff31c3170022f805ad530ff3d4c770022f805ad530ff20c4f7002408be016b54c31c6a70022f805ad5994c3fcc770022f6b575530ff31c1a70022f805ad5d94c3fcc77002308bdad530ff31c1a70022f86a016b54c4ccc770022f805ad530ff31c2070022f87a016b54c3fcc770022f805d06b54c3fcc77
  | 7, 2, 4 => 0x22f805cd530ff31c3170022f6b591530ff31c1a79162f805ad530ff31c4f80022f805ad530ff31caa70022f805f16b54c3fcc77000008be206b54c3fcc768ee2f805ad530ff31c8380022f805ad530ff31c1370022f805ad530ff31c1a70022f7e5ad530ff31c1a78be016b54c4ccff31c8380022f805ad5310e3fcc770022f805ad530ff31c3170022f735ad530ff31c1a70022f80575530ff31c3170022f886016b4ff31c4f7
  | 7, 2, 5 => 0x8be01769ad530ff31c6a80022f805ad3fce431c4f70022f8a6016b54c3fcaa70022f80591530ff31c3170022f805ad530ff31ca87000008be016b4ff31c4f60022f805c16b54c3fcc770022f805ad5e54c4d8c770022f86a016b54c3fcaa70024a8be016b54c31c6a7002348be016b54c3fc837000008be016b5693fcc760022f805f9530ff31c3170022f735c16b54c3fcc770022f805ad530ff31c9870022f805ad6014c4ecc77
  | 7, 2, 6 => 0x22f805d66b5a4530c770022f805cd6b54c3fca570022f805ad620ff3c4c770022f805ad531343fcc77002016b54c3fcc72940a70022f881ad531423fcc770022f805ad5c14c3fcc77000008bdad530ff20c1a60022f805ad5313b31c6a70024e8be016b591530c77002016b54c3fcc71a80a70022f805ad530df31c6a7002438be016b54c3fcc77000008be016b4c713c4560022f805ad6754c3fc837002458be016b54c3fcaa7
  | 7, 2, 7 => 0x22f8a5ad530ff31c1a70022f6b54c420ff31c1a70022f805ad530ff31ca37002498be016b54c3fcc770024e8be016b5483fcc770022f805ad508ff31c4f70022f805ad6014c3fcc77000008be01530ff20c3160022f805ad530ff3a8837000008be286b54c3fcc760022f869ad530ff31c1a79162f805ad6754c3fcc78000008be0179dad3fcc760022f805ad530c720c6a70022f805ad531313fcc770022f805b96b54c3fcc77
  | 7, 2, 8 => 0x22f805ad530ff31c197002016b54c3fcc70280870022f805ad530ff36cc770022f805ad531333c4c770022f805ad530ff31c2b70022f8a601530ff31c3170022f805da6b591530c770022f86a016b54c3fcb47000008be1a6b54c3a8c76002458bdad530ff31c1a70022f86a01530ff31c3170022f85e016b54c3fcc770022f805ad530ff31c0b70022f805ec6b54c31c6a70022f805ad530ff31c0270022f805ad530ff31cb47
  | 7, 2, 9 => 0x22f8054c3fcc70c42f7002016b54c3fcc931c0a70024c8be016b54c3fcc770022f896016b591530c770022f805ad530ff31c6a70022f805ad531333fc98700240805ad530ff31c0a70022f805ad530c71a860700000805ad6454c31c0a60022f805ad530c71a86570022f805ad530c72786a70022f6b54c3fcc70681470023b8be016b54c3fcaa7002458be01530ff31c3170022f805ad531333fcaa70022f866016b54c3fcc77
  | 7, 2, 10 => 0x22f805ad530ff20c7d7000008be016b558530c760022f805ad6914c3fcaa70022f805ad5854c3fcc770022f805ad6994c3fcc770022f805ec6754c3fcc770022f805ad3fcc72a84f70022f805ad5754c3fc837002358be016b54c3fcc770022f805ad3fcc713c1a70022f805ad530ff31ca570022f89e016b54c3fcc778be016b54c3fce431c6a80022f805ad438ff31c4f70022f805ad3fcc713c3170024e8be016b54c3ecc77
  | 7, 2, 11 => 0x23b8bdad530ff31c1a70022f84a016b54c3fcaa70022f6b54c4ccff31c1a70024a805ad530ff31c0a70022f805ad530ff31c7070022f805ad530ff3c4aa70024e8be016b54c3fcc370022f805ad530c71a84f70022f886016b591530c770022f805ad530ff2f4837000008be016b54c468c760022f805ad6454c31c0a7002016b54c3fcc70280970022f805cd530ff31ca570022f805ad530ff31c7c70022f805ad3fcc72604f7
  | 7, 2, 12 => 0x2468be016b54c3fcc77002408be016b54c3fcc77000008be016b591530c76002016b54c3fcdf31c0a70022f805ad531363fc8370022f805d9530ff3c4c770023b8be01530ff31c3170022f805ad5c94c3fcc77000008be016b54c2a86a60022f8054c4ccff31c3170022f805ad530ff31c0870022f6b54c3fcc70681670022f805ad5312f3fcc770024e8be216b54c3fcc77000008be016b586530c760022f822016b54c3fcc77
  | 7, 2, 13 => 0x2016b54c3fcc720c0a70022f805ad530ff31c2d70022f6b54c3fcf131c1a70022f805ad530ff31cbf7000008be016b59137cc76000008bdad6754c3fcaa60022f805ad530c71a85d70022f805f86b591530c770022f805ad530ff31c497002016b54c4ecff31c0a70022f8054c3fcd231c3170022f6b5a4530ff31c1a70022f805ad5d54c3fc8370022f805ad530ff31c1070022f805ad530ff324c770022f805ad6454c390c77
  | 7, 2, 14 => 0x22f8054c3fcf131c3170022f805ad530ff31c8b70022f805ad530ff31c0370022f805fc6b54c3fcc770022f805f96b54c3fc8370023b805ad530ff31cbd70022f8054c3fcc70c42970022f849ad530ff31caa7000008be016b5914ecc760022f805ad6194c508c770022f805ad530ff31c0970022f805cd6b54c3fc8370022f849ad530ff31c1a7000008be016b5483fcc760022f805ad6754c31c6a70022f805a4530ff31c317
  | 7, 2, 15 => 0x22f805ad530ea31c6a70022f805ad3fcc71a84f7002016b54e530ff31c0a70022f805ad530ff31c2370022f805ad6454c508c770022f805ad5d54c3fc9e70022f805ad6454c3fc8370022f805ad530ff31c8670022f84a01530ff31c3170022f805ad531263fcc770024a8be016b54c3fcc77000008bdad530c71a81a68be017b1e66b54c3fcc780022f805ad6a54c3fcc77002017b1ad530ff31c0a70022f805ad530ff20c767
  | 7, 3, 0 => 0x22f805ad531413fcc770022f805ad60d4c3fcc770022f805ad3fcc72944f7000008be016b54c3ecc760022f805ad64576530c770022f805ad530ff37cc770024e8be016b54c3fcaa70022f805ad530ff31c377002016b54c3fcc72780a7000008be017a94c3fcc760022f805ad5a4ff31ca57000008be017b1ad644c769162f805cd6b54c3fcc78000008bdad530ff3441a6000008be01530c71a83160022f805da6b54c4ccc77
  | 7, 3, 1 => 0x22f805ad6454c31c1a7000008be016b54c3fcc368be016b5a4530ff31cbd80022f805ad530ff2a8a970022f805ad6454c31c3170022f805ec531363fcc770022f805ad530ff31c8370022f805da530ff390c770022f805ad530ff374c77000008be016b59131c9e60023a8be016b54c3fcaa70022f805ad6154c3fcc770022f812016b54c3fcc770022f842016b54c3fcc770022f805ad5313b3fcc778be01735c86b54c3fcc78
  | 7, 3, 2 => 0x24e8bdad530ff31c1a70022f805ad5514c3fcc770022f805ad530ff358c770022f8a6016b54c3fc8370022f805ea531423fcc770022f805ad6454c31c9870022f805da6b54c3fcaa70022f876016b54c3fcc770022f805ad530ff2a89c70022f805ad530ff20c7a7000008be016b5883fcc760022f805ec6b54c3fcc770022f86a016b54c3fc8370022f805ad6454c31caa7002016b54c3fcc713c0a70022f805ad531453fcc77
  | 7, 3, 3 => 0x805ad530ff2a80a60022f805ad5394c3fcc770022f805ad5494c3fcc770022f805ad530ff31cb77002408be016b4ff31c4f70022f805ec7354c3fcc770022f865ad530ff3c4c77000008be016b59131c4f60022f805ad530ff31c917000008be01759ad530c760022f805ad5312c3fcaa7002458be016b54c3fc8370024e8bdad530ff31caa70022f805bf530ff31c9e70022f805ad530ff3bcc77002318be01530ff31c317
  | 7, 3, 4 => 0x22f805bc6b54c3fcc770022f805ad5c54c3fcc770022f6b54c3fcc70681770022f805ad5310b3fcc77000008be216b53b3fcc7692a2f805ad530ff31c1a88be016b54c508ff31c8380022f805ad530ff31cc170022f805ec6b53b3fcc770022f805ad530ff31c6070022f805ad530ff31c6570022f805ad3fcc713c4970024e8be01530ff31c3170022f805ad530ff31c9e70024d8be016b54c3fcc770022f805ad530c72f46a7
  | 7, 3, 5 => 0x22f805b76b54c31c6a70022f805ad5614c31c6a70022f805cc6b54c3fcc770022f805ad530ff31c4f70024a8be016b4ff31c4f70022f805e16b54c3fcc770022f805ad5313631c6a7000008be016b566530ff60022f769ad530ff31c1a70022f805ad5a54c3fcc77002016b59d530ff31c0a70022f805ad530ff31cc070022f886016b54c3fcaa70022f805ad530ff2a80a70022f805ad530ff31c457002508be016b54c3fcc77
  | 7, 3, 6 => 0x22f805ad3fcdf31c4f70022f805ad531333fc83700000916016b5423fcc760022f805ad530c713c4570022f805da530ff31c317000006b54c3fcc70680a6000008be016b54c3e0c760022f805ad5d54c31c6a70022f805ad530ff31c0d7
  | 8, 0, 0 => 0x8be016b54c4ccff31de458be016b54c3fcc778be29805ad530ff31de2f86a016b54c3fcc770022f805ad530ff20da2f805ad6454c3fcc778be017e5ad530ff31de2f805cd6b54c3fcc778be016b575530ff31de2f805ad531363fcc778be016b54c3fcc72f5c008be01530ff31c3168be016b54c3fcea31dc008bdad530ff31c1a68be016b59d530ff31dc008be016b54c3fcaa6
  | 8, 0, 1 => 0x8be016b54c3fcc72a9e2f805ad530ff31c1a78be016b54c3fcc70c5e2f805ad531423fcc778be016b54c3fce431dc008be016b54c3fcc768be21805ad530ff31de2f805ad530ff31c0a7002016b54c3fcc7029a2f805da6b54c3fcc7793a2f805ad530ff31dc008be016b54c31c6a68be12805ad530ff31de2f805ad530ff3c4c778be016b5a4530ff31de3b8be016b54c3fcc77
  | 8, 0, 2 => 0x22f805ad530ff31c4f78be016b54c3fcc7279e2f805ec6b54c3fcc778be016b54c3fcc720de2f805ad5313b3fcc778be016b54c3fcdf31de4a8be016b54c3fcc779022f805ad530ff31dc008be016b591530c768be016b54c3fcc7295e2f805ad530ff31c6a70022f805ad3fcc713da2f805ad530ff31c987
  | 9, 0, 0 => 0x8be016b54c3fcc76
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
  | 0, 0 => 0x1f807f80fc0001c7c7878e30000073e666da001ff8c199925001e38387871c001e07f807f030001fff8000ff00000007fffff
  | 0, 1 => 0xe00000181040fe00007fffff0fe0000007f030fe00007fffff0fe00000000ff001ffffffffff001ffff800000001e0007fff00
  | 0, 2 => 0x7fff0000000007f80fc00000007878e30f000006666da00e000019992500e00000000000fe00007fffff0fe000007871c
  | 0, 3 => 0xfffe07f807f03ffe1fff8000ffffe007f8000030ffffffffffff0ffffff8000000fe00007fffff0fe00000000000f000007fffda
  | 0, 4 => 0xf000738000daffe1fff800027ffe1f8c7ffffff0fff8c199925f0e1f8c000025fffe38387871cffe1fff8000ffffe038380001c
  | 0, 5 => 0xffe0000000000f01ffff800000f001fff8000000001f807f80fc0001f800000fc0001c7c7878e30001c7c0000e30f00073e666da
  | 0, 6 => 0xfffe003800700ffe1ffffffffff001fffffff00ffffffffffffffffe0007fff00ffe1fffffffffffe1fff8000ffffe1fff800000
  | 0, 7 => 0xf0fff8c199925f0fe00c001901fffe38380071cfffe07f800703fffe00387871cfffe38387871cfffe07f807f03fffe07f800703
  | 0, 8 => 0x7c7878e30001c7c7878e3000007c0078030f000738066da0f00073e666da0f00073806602f0fff8c001925fffe07f801903
  | 0, 9 => 0xfffe07f807f03fffe07f800000ffe0000000000f01ffff800000f01e07f800000001e0007fff00001e000007f000001c7c0078e3
  | 0, 10 => 0xf0fe380018104fffffff807fff001ff80007ffcfffe07ffffffff01e07fff80fcfffffffffffffffe1f807f80fcfffe07fffffff
  | 0, 11 => 0xf000738606da0f00073e666da0f00003860618fffe383818704f0fff8c018125fffe38381811cfffe38007871cf0fff8c199925
  | 0, 12 => 0xffe0000000000f01ffff800000f01e383800000001e0007fff00001e0000787000001f800780fc0001f807f80fc000038007801c
  | 0, 13 => 0xf01e383f878e3fffffffffffffffe1c7c7878e3fffffff8787fffffe383fffffffffe38387871cfffe383800000fffe000078700
  | 0, 14 => 0x1c0c7878e30001c0c181821fffe3ff87ff1f00003fc07f81ffffe38f879f1dfffffff8787ff001fc7c0787e3fffe383ffffff
  | 0, 15 => 0xf01ff8c198024f01ff8c181821f01ff8c000000001e0001999000001f801980fc0001f801980240001c7c1878230001c7c1818e3
  | 1, 0 => 0xfffff8c1999fff0ffffffffffff0e0073e666daf0fff8c7ffffff0fff8c199925f0fff8c000000f0e0000000000f01ff8c199900
  | 1, 1 => 0xf01ff399e626fffff8f999f25fffffff9999ff0f1e0739999dafffff8c7fffffff1ff8c6666dafffff8c1f9f3dfffff8c19ff27
  | 1, 2 => 0x70000000000000060600000000006000c0fffff8f9f9f3d0f01c0f9e1e39fffffff99ff27001e00019ff00
  | 1, 3 => 0xffe1fffe600ff00000006600d8000000000000000000000000000000000660000f0fe3f061e1c6000007c6078c300000706060c2
  | 1, 4 => 0x706666c2f0e1f8c66662500000006666000000000000000000000000000000000706660daf0fe00c6619d90f00003e606d8
  | 1, 5 => 0xf000738606180f000738066020f000738000da001ffff8000000000073e666da0000073800000000000000000000000006666d8
  | 1, 6 => 0x73e600d800000738000000000073e600000000073e060c200000738000000000073e060000000073e000c000e0073999925
  | 1, 7 => 0xf000706060c20f1ff8c1999250f000000000000000073e666d80000073e666c20000073e6660000000738000000000073e660da
  | 1, 8 => 0xf00073e666da0f00073e666000f00073e600d80f00073e060c20f000738000000f000006666d80f000006666000f000006600d8
  | 1, 9 => 0xf00073ffffda0f00073ffe6fe0f00073fe7efb0fe0073e7e7de0fe0073e67fdb0fe0073e666ff0f1ffffffffff0f00073ffffff
  | 1, 10 => 0x3806780dcfffe07fe67fdbfffe07fe67f030f0007fe67edb000007f807803ffe1fffe666ff0fe0073ffffff0fe0073e666da
  | 1, 11 => 0x1c007800e000000000000000001c000000000000000780000fffe3f3e7e7defffe3f387871cfffe383e7e71cfffe383e787dc
  | 1, 12 => 0x707878c2ffe0383f8781c000007c7878030000000787800000000000000000000000000000001c707860e2ffffc03f807e0
  | 1, 13 => 0x1c7c7800e00001c7c6060c20fe1c7c07871c0001c7c0078030001c7c0000e30001c7c00000000000000000000001c007878e0
  | 1, 14 => 0x1c007800e000000706060c20001c0c181821001e38387871c000007c00780300000000000000001c7c787800
  | 1, 15 => 0x1c7c7878e30001c7c7878000001c7c7800e00001c7c6060c20001c7c0000000001c007878e000000707878c20000000787800
  | 2, 0 => 0xfe00007fffff0001c7c7fffe30001c7c7ff8ff001ffffffffff0001ffc7ff8ff0001c7ffe7efb0001ffff878ff0001c7c7fffff
  | 2, 1 => 0x1ffc79f8e7ffffc7ff87fe3fffe07f807f03fffe07ff87f03ffe1ffff878ffffe1fff8000ff0001ffc7878ff0fe1c7c7fffff
  | 2, 2 => 0x1c7c7e78e30f01c73fe66fa0f00073e666da0f00073fe66da0001c007e00f8f0ffffc79f9e7f0fff8c199925f0fff8c79f925
  | 2, 3 => 0xf00073e666da0000073f878000f00073e666da000007380000000000007e7e000001c7c7e78fb0001c7c7878e30001c7c7878e3
  | 2, 4 => 0xf00073e666da0001c7f80000000000738000000001c7c7e7efb0001c7c7e7ee30001c7c7878e30001c7c7878e30f00073fe7eda
  | 2, 5 => 0xf000000000000001c7ffe7ee30001c7ffe78fb0001c7ff878e30000073f878000001c7c7878e300000738000000f01c7fe666da
  | 2, 6 => 0xffe007fff800300000007f8000000000000000000000000000000f01c7ffe7efb0f00073fe7eda0f01c7c7878e30f00073e666da
  | 2, 7 => 0x1f806600d80001f8007801c0fe1f80007f030001f800000fc0001f8000000000000000000000001c007f80e000000007f80d8
  | 2, 8 => 0x7f80d800000007f80000001c007800e000000006600d8001e07f807f0300000000000000001f807f80000001f807800e0
  | 2, 9 => 0x1f807ff8ff001ffffffffff0001f807fffff0001f807f80fc0001f807f80000001f807800e00001f806600d80001f80000000
  | 2, 10 => 0xfffe38387871cfffff8387871cfffe383ff871cffe1fffff80ffffe1fff8000ff0fe1f807fffff0fe00007fffff0001f807ffffc
  | 2, 11 => 0x1f807f80fc0001f807fe0fcf0fff8c7f99fdf0fff8c199925f0fff8c7f99250001f8c7ff8ff0001f8c7f98fdfffff83ff87fc
  | 2, 12 => 0x1f807f80fc0f00073ffe6da0f00073e666da0000073ff80000f00073e666da000007380000000000007fe6000001ff07fe0fe
  | 2, 13 => 0x1f807f80fc00000738000000f01ff3e666da0f00073e666da0001ff380000000000738000000001f807fe6fc0001f807f80fc
  | 2, 14 => 0x1c7c7878e300000007ff8000f01ff3ffe6fe0f00073ffe6da0f01f807f80fc0f00073e666da0f000000000000001ff3ff80fc
  | 2, 15 => 0x1c7c7878e30001ffc0000000001f807ff8fc0001f807f80fc0001f807f80fc0001c7c7ff8fb0001c7c7ff8e30001c7c7878e3
  | 3, 0 => 0x1c7c7e78fb0001c7c7878e300000000000000001ffc7ff8e30001ffc7f80fc0001f807f80fc0001ffc7e78fb0001ffc7878e3
  | 3, 1 => 0x1ffc7878e30001ffc0000000001f807ff8fc0001f807f80fc0001c7c7ff8e300000007ff8000001f8c7f98fd0001f807f80fc
  | 3, 2 => 0x1fff8000000001ffc7ffeff0001f807ffefc0001c7c7ffee30f00073fffeda00000738000000001ffc7ff8ff0001ffc7f80fc
  | 3, 3 => 0x1e000007f000ffe0000000ff001e00000000000000000000000f01ffffffeff0f00073e666da0001ffffff8ff0001ffff878e3
  | 3, 4 => 0x78780000000006666000001fff8000ff0000000000000001e0007f8000001e000787800001e000666600001e000078700
  | 3, 5 => 0x1ffffffffff001e0007fffff001e0007fff00001e0007f8000001e000787800001e000666600001e00000000000000007f8000
  | 3, 6 => 0xfffe383ffff1cfffe38387871cfffe07fffff03fffe07f807f030ffe0007fffff0fe00007fffff001e0007ffffc001e0007fffe3
  | 3, 7 => 0x1e0007fffd8001e0007fff00001e0007fff00001e0707fffc2001e0007fff00001e0007fffc0f0fff8c7fff25f0fff8c199925
  | 3, 8 => 0x1e073ffff00001e0007fff00000007380000000000000000000f1e073e666da0f00073e666da001e0738000000000073800000
  | 3, 9 => 0x1fc007fffe0001e0007fff000f1e073ffffda0f1e0007fff000f00073ffe6da0f00073fe7eda0f00073e666da0f00000000000
  | 3, 10 => 0x1c7c7e7ee30001c7c7878e30000000000000001fc7c7fff00001e0007fff00001fc7c7878e30001c7c7878e3001fc7c000000
  | 3, 11 => 0xf00073e666da001fc7fffffe30001c7ff878e30001c7c7878e3001fc7f800000001fc7c7fffe3001e0007fff000001c7c7ff8e3
  | 3, 12 => 0x1f807f80fc0000000000000001ff807fff00001e0007fff00001ff807f80fc0001f807f80fc001ff800000000f1fc7ffffffb
  | 3, 13 => 0x1f807f80fc0000073800000001fff3800000001ff807ffffc001e0007fffd8001e0007fff000001f807ff8fc0001f807fe6fc
  | 3, 14 => 0x1ff807ffffc001e0007fff000001ffc7ff8ff0001f807f80fc0001c7c7878e300000000000000f1fff3fffffe0f00073e666da
  | 3, 15 => 0xf01e073800000f01e000000000f001f80000000f001c7c000000f000073800000f0000007ffffff000000000000001fffc7fffff
  | 4, 0 => 0xf0fffff800000fffffff87871cfffffff807f03fffffff8000fff0fffff800025f01fffffffffff01ffff800000f01ff80000000
  | 4, 1 => 0xff00000000000f01ffffe66600f01ffff800000f01ffffe600d8f01ffff800000f01ffffe060c2f01ffff800000f0fffff999925
  | 4, 2 => 0xf000000000000f01fffff87800f01ffff800000f01fffff800e0f01ffff800000ff1ffffe666daff1ffff800000ff00073e666da
  | 4, 3 => 0xf001f807f80fcf000000000000f01ffffff8000f01ffff800000ff1fffffe7efbf01fffff878e3f01ffff800000f001c7c7878e3
  | 4, 4 => 0xf01e0007fff00f000000000000f01fffffff8fff01ffff800000f000000000000ff1ffffffe6fef01ffffff80fcf01ffff800000
  | 4, 5 => 0xffe0000000000f01fffffffffcf01ffff800000f01ffffffffe3f01ffff800000ff1ffffffffdaf01ffffffff00f01ffff800000
  | 4, 6 => 0xffe00006600d8ffe0000000000ffe00706060c2fffff8c199925fffe38387871cfffe07f807f03ffe1fff8000ffffe00007fffff
  | 4, 7 => 0xffe1c7c000000ffe0000787800ffe0000000000ffe1c007800e0ffe0073e666daffe0073800000ffe0000666600ffe0000000000
  | 4, 8 => 0xffe00007ff800ffe1ff3ffe6feffe1f807f80fcffe1f80000000ffe00007f8000ffe0000000000ffe1c7ffe7efbffe1c7c7878e3
  | 4, 9 => 0xfffffffe666dafffffff800000fffff807ffffcffffc7c7fffe3fffe073ffffdafffe0007fff00fffe000000000ffe1ffc7ff8ff
  | 4, 10 => 0xfffffffffff00fffffffff80fcffffffff878e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8d90aa80480004c3428284000024b1a22248000c904088800000a1818282080006025002a0000004908000480000000000000
  | 0, 1 => 0xc000001010405a000000550305a000000550303600000000b703600000000b7000edb5aaaa48000edb5aaaa48000e9252aaa00
  | 0, 2 => 0x48000055550002400005500b401200005050a3070000044449200e000011112500e000011112506c000005051406c0000050514
  | 0, 3 => 0x392606f002a0339204da80004b392004a00000307eedb5ffffff07eedb5ffffff07e00005555b707e00005555b70780000555592
  | 0, 4 => 0x1b004d28000da796124a00002767e12085555b7606db0c08882560612080000255a4a38382821c5a4069280005c5a4028280001c
  | 0, 5 => 0x7b6124a0000b7780ffffaaaa4878016da8000484249f90aa80fc42416908000fc2125c7c2828e321214580000e31b024f3a222da
  | 0, 6 => 0x9c920030007007fe16dad555ff7c816dad555487b6ffffaaaaff7b6fb6f2aaab77b616da8000ff7b616da8000ff7b616da8000ff
  | 0, 7 => 0xa0bc90c089901a0b400c001901ded228380071cbdb204b0007039ed20030507149c9a1838287089c96027002f009c92003000700
  | 0, 8 => 0x212406c5078a32124c7c287843212406c0078031f024f38066da1d024f3a2664a1d02063006602e0f520c001925b9b404e001903
  | 0, 9 => 0xbdb606f007f03bdb606f007f03bdb004a005503b81edffaaaa48b81606f002a00849e9252aff008496025007f00212547c0078e3
  | 0, 10 => 0xc0d8300018104fff76ff807fffc6d76b5807ffcbff606f557fb7ba5606f552ab4bdbedffaaff4bbdb8ddaaad54bbdb606f007f03
  | 0, 11 => 0x1f024d38606da1e024b3a626581e02083860618dcda303018704e0f9308018125dad838281811cc6d8300058514c0dcb04098904
  | 0, 12 => 0xded0202050514d81efb7aaaa48d81a383828208849e9252faf00849a10107870042497908780fc4248f90af805c424838087801c
  | 0, 13 => 0xd93a383d2d2abdedefb7afaf5cded4e362d2d54deda79387875cdeda38387871cdeda38387871cdeda38387871cdeda303078714
  | 0, 14 => 0x212580c5858a3202580c181821fffe3ef87ff1f636c3ec87f81ffefe38f879f1dfffb7db8787ffa5bb5590787e3dffa383d7d7bf
  | 0, 15 => 0xe05db0c198824e03db0c189821e01db0c088800809c9041999004249f909980fc4049b00198024212586c1878232125c5c1818e3
  | 1, 0 => 0xe3fdb0c1999b7e0fffbdbbbb6de0f36b9b3336de0fdb0c199925e0fdb0c199925e0fdb0c199925e0f1208111125e09db0c199900
  | 1, 1 => 0x5d4bb6319e626fcffb0f199f25fbfdfde9999ff9b9cdd69999dae7fdb0c5dddb7e71db0c4ccc92e6fdb0c1d9d35e5fdb0c19dd27
  | 1, 2 => 0x1000404040820000470202040000002060600000004106000c0feffb8f9f9f3d3e2788f9e1e39fdffb6f19ff27849e92519ff00
  | 1, 3 => 0x7b616dae600ff0200490e600d802000004400900000490a200480000000660000c1d877061e1c6212447c6078c301004706060c2
  | 1, 4 => 0x5024716666c2646322966662504020216666000400000444400000202122220003004f0e660daa2b449ce619d91e02493e606d8
  | 1, 5 => 0x1e024f3a626581d024f3a2664a1b024f3a222da180edf7aaaa4818024f3a2224818024f3a22248180004200000006024b1e666d8
  | 1, 6 => 0x1a024f3e622d81a024f3e622d818024f3e6224819024f3e262ca19024f3e262ca18024f3e2624818024f3e222c818e24f3b3336d
  | 1, 7 => 0x1f004726464d21f0c9464ccc921f000424444921e024f3e666d81d024f3e666ca1c024f3e666481c024f3e666481b024f3e662da
  | 1, 8 => 0x1f024f3e666da1f024f3e666da1f024f3e666da1f024f3e666da1f024f3e666da1f024f3e666da1f020636666921f004d2e644da
  | 1, 9 => 0x1f824f3f777da1f424f3f766fe1f224f3f676fb1fc24f3e767de1fa24f3e677db1f624f3e666ff1f0edf7eeeeda1f024f3e666da
  | 1, 10 => 0x4248790e780dcbfb64ffe67fdbbdb606f667f033f264ffe67edb39264ffa27a4b7f636fbe666ff1fe24f3f777ff1fe24f3f777ff
  | 1, 11 => 0x1c107800e000010005000a00001c102800400000800780000dfda7f3e7e7dededa7f3a7a75cdeda3a3e7e71cdeda793e787dc
  | 1, 12 => 0x104c747878c25a44aa6f8781c212486c7878030004824787800000000050500000048242828000101c707860e29c93c137807e0
  | 1, 13 => 0x2005c7c7828e02105c7c6868c226c5c7c2d2d542125c7c2878432125c7c2828e32005c7c28284020010480000000005c347878e0
  | 1, 14 => 0x212586c7878a32121c587850e321214787070e3212584c5858a3212b1c9d2d2ab212506c5078a321210485050a32005c7c787840
  | 1, 15 => 0x2125c7c7878e32125c7c7878e32125c7c7878e32125c7c7878e32125c7c7878e32125c7c7878e32125c7c7878e3212586c7878a3
  | 2, 0 => 0x27e10485555b725a5c7c7d7de32365c7c7d78f7212fdfdfafaeb212ddfcfaf8eb2127cfdfa7aeb2125cfcf878eb2125c7c7878e3
  | 2, 1 => 0x616df7c79f8e7bdb7c7f787fe3bdb706f507fa3bdb686f787f037b65efef878ff7b616dad050ff6365efcf878ff27e5c7c7d7df7
  | 2, 2 => 0x2125c7c7e78e31f03cf3fe66fa1f034f3f666fa1f02cf3fe66da0201c90fe00f8e1fdf7c79f9e7e1fdb4c59d9a7e0fdb2c79f925
  | 2, 3 => 0x1f024f3f676da1806cf7fa7a481f06cf7ee6eda1806cf7aa2a4804068257e7e002325cfcfe78fb2325c7c7c78f32125cfcfa78eb
  | 2, 4 => 0x3f034fbe666da3807cffaa2a4838034fba222482727cfdfe7efb2527c7d7e7ee32525c7c7c7ce32127c7d7a7ae31f06cf7fe7eda
  | 2, 5 => 0x3f2104a5454b33d27cfffe7eeb3b27cfffe7afb3927cfffa7aeb3927cfffa7aeb3925c7e7878e339234fbf272eb3f07cffee6eda
  | 2, 6 => 0x392894a7f800300089007f8000000000055000000089002a80003f27cfffe7efb3f27cfffe7efb3f25c7e7c7cf33f234fbf676fb
  | 2, 7 => 0x4209f90ee80d84249f90af805c45a9f90aad54b4249f90aa80fc4009f90aa804840012000000000009d107f80e00208d90ff80d8
  | 2, 8 => 0x4249f90ff80fc4249b007f80b44241e107d00f44241690f700fc4247225552ab442412005500b44009f90ff80484009f90fa80e8
  | 2, 9 => 0x4369f90ffd0ff424ffb5ffaafc4249f90ff80fc4249f90ff80fc4249f90ff80fc4249f90ff80fc4249f90ff80fc4249f90ff80fc
  | 2, 10 => 0xdedb383d787bcdedbf93af875cdedab83ff871c7b69fdaff80ff7b616dad500ff47e9f90ffd5ff47e12005555b746c9f90ffd5fc
  | 2, 11 => 0x4349fd0ffc0fe4249fb0ffe0fce2fdf9cff99fde2fdb0c5d99b5e0fdb0c7f9925636df9cffd8ff626df9cff98fddedbf93ff87fc
  | 2, 12 => 0x424bfb1ffa2fc1f0adf3ffe6da1f024f3f766da180adf3ffa2481f0adf3eee6da180adf3aaa248040a9217fe6004349ff0ffe0fe
  | 2, 13 => 0x5a49fd2ff80fc5a436f3f722fc5f0bff3eee6da5f036f3e666da580bff3aaa24858036f3a22248464bfb1ffe6fc4649f90ffc4fc
  | 2, 14 => 0x212dd7c7af8e3000c9247ff8005f4bff3ffe6fe5f4bff3ffe6fe5f49fd2ffc4fe5f436f3f766fe5f412425544b65a4bff3ffa2fc
  | 2, 15 => 0x6125e7c7878e3600dffcaaa848424dfb4fff8fc4249f90ffd0fc424dfb4ffa8fc232ddfcfff8fb212dd7c7ff8e32125c7c7d78e3
  | 3, 0 => 0x6365efcff78ff6365e7c7d78f763612485550b7612dffcfff8eb624dffcffa8fc6249fd8ff80fc632dffcfef8fb612dffcfaf8eb
  | 3, 1 => 0x636dffcfff8ff636dffcfff8ff636dffcfff8ff636dffcfff8ff636df7c7ff8f7636db6c7ff8b7636dfdcffd8ff6369fd8ffd0ff
  | 3, 2 => 0x780ffffaaaa48676fffdfffeff464ffb5fffefc252fd7d7ffee31f0edf7fffeda180edf7aaaa48636dffcfff8ff636dffcfff8ff
  | 3, 3 => 0x849e9252aff00837e9252aaab7801e9252aaa0080100000000007f6fffffffeff7f636fbf776ff7b6fffffffaff792fffffafaeb
  | 3, 4 => 0x84948247d7d0084920217777008490490d555488490000555500801e9257faa00801e9257afa00841e9256eee00849e9252faf00
  | 3, 5 => 0x849edb5ffff48849e9257fff00849e9257fff00849e9257fff00849e9257fff00849e9257fff00849e9257fff0084989007fd500
  | 3, 6 => 0xdedeba7ffff1cdeda383d7d71cbdbe96f7fff03bdb606f557f0387fe9257fffb787f00005555b786de9257fffb485be9257fffa3
  | 3, 7 => 0x869edb5ffffd8869e9257fff90849edb5ffff48859ed757fffc2859e9657fff82849ed357fffc0e4ffb2d7fff25e4fdb0c5ddd25
  | 3, 8 => 0x9c9edf7ffff489c9e9677fff009c924f3f777489c900425555009f1edf7eeeeda9f124f3e666da981edf7aaaa4898124f3a22248
  | 3, 9 => 0x849fd357fffe0849f9257fffa09f9edf7ffffda9f9e9677fff929f9adf3fff7da9f96cf7ff7fda9f924f3f777da9f90042555592
  | 3, 10 => 0xa5b7c7d7f7fe3a5b5c7c7d7de3a5b10485555a3a49fd7d7fff40a49f96d7fff00a13fd7d7afae3a135c7c7878e3a01fd7d2aaa40
  | 3, 11 => 0xbfb34fbf777fbbdbfdffffffebbdb7cffff7febbdb5c7e7d7de3b81fdffaaaa48a5bfd7d7fffe3a5bf96d7fffa3a5bdd7c7ffde3
  | 3, 12 => 0xc6d9f90ffd5fcc6d12005555b4c49ffb5ffff48c49fb257fff00c25ffb5ffaafcc259f90ff80fcc01ffb5aaaa48bfbfdfffffffb
  | 3, 13 => 0xded9fd2ffd5fcded36f3f777fcd81fff7aaaa48c6dffb5fffffcc6dffb5fffffcc6dfb257fffb4c6ddfb4fffdfcc6dbfb1fff7fc
  | 3, 14 => 0xe7ffffdffffffe7ffb6d7fffb7e7fdffcfffdffe7f9fd8ffd5ffe7f5e7c7d7df7e7f12485555b7dfdfff7fffffedfd36f3f777fe
  | 3, 15 => 0xf81ffffaaaa48f81fb6f2aaa00f819fdaaa8048f815e7e282840f8136fba22248f81124a000000f81124a000000e7ffffdffffff
  | 4, 0 => 0xf8fffffbbbb6dfedffffafaf5cfdbffffaaff4bfb7ffffaaaafff87ffffaaaa6df81ffffaaaa48f81ffffaaaa48f81ffffaaaa48
  | 4, 1 => 0xff1124a444492fc1ffffeeee48fc1ffffeeee48fa1ffffeeaad8fa1ffffeeaad8f91ffffeaeacaf91ffffeaeacaf8fffffbbbb6d
  | 4, 2 => 0xf93124a5050a3f81fffffafa48f81fffffafa48f81fffffaaae8f81fffffaaae8ff1ffffeeeedaff1ffffeeeedaff136fbe666da
  | 4, 3 => 0xfa59fdaff80fcfa5124a5500b4f81ffffffaa48f81ffffffaa48ff3fffffefefbf93fffffafaebf93fffffafaebf935e7e7878e3
  | 4, 4 => 0xfc9fb6f7fff00fc9124a555500fb7fffffffafffb7fffffffafffb7124a5550b7ff5ffffffeefefa5ffffffaafcfa5ffffffaafc
  | 4, 5 => 0xfff124a5555b7fedfffffffffcfedfffffffffcfdbffffffffebfdbffffffffebff9ffffffffdafc9ffffffff48fc9ffffffff48
  | 4, 6 => 0xfff16daf755fffff16daf755fffff167a7575f7fffdb4e5dddb7fffb3cbd7d7bffff726f557fb7fff16dad555fffff124a5555b7
  | 4, 7 => 0xfff5e7e7d7df7fff5a6e7d7db7fff5a6e7d7db7fff1e5a7d55f7fff36fbf777fffff36fbf777fffff326b7777b7fff326b7777b7
  | 4, 8 => 0xfffdb6e7ffdb7fffbffbfff7fffff9fdaffd5fffff9fdaffd5fffff9b4a7fd5b7fff9b4a7fd5b7fff7effff7ffffff5e7e7d7df7
  | 4, 9 => 0xffffffffffffffffffffffffffffffffffffffffffff7f7ffff7fffffffffffffffffb6f7fffb7ffffb6f7fffb7fffdffefffdff
  | 4, 10 => 0xfffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 595 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 595 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 19 576 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_595 : ∀ i, 384 ≤ i → i < 595 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_595 : ∀ i, 0 ≤ i → i < 595 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_595
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 595 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_595 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 595 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 13 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := z4_b0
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
private theorem z5_c6 : span (Z 5) 10 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 202 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 202 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 202 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 202 → Z 5 i = true := z5_m2_0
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
private theorem z6_c39 : span (Z 6) 21 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1269 → Z 6 i = true := span_ok z6_c39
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
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1269 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1269 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1269 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1269 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1269 → Z 6 i = true := z6_m5_0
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
private theorem z7_c27 : span (Z 7) 9 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 873 → Z 7 i = true := span_ok z7_c27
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
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 873 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 873 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 873 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 873 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 873 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462585824870400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462585824870400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462585824870400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113015__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (49 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (21 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113015__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446462585824870400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446462585824870400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113015__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113015__k11

theorem PEqualNP.Outside.V_meta_113015__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586822181571782508544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113015__k11.Seven.upper, PEqualNP.Outside.V_meta_113015__k11.Seven.lower⟩
