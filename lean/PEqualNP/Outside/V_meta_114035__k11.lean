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

namespace PEqualNP.Outside.V_meta_114035__k11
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
def goal_63 : Nat := 0xfffffff0fcecf800fffffff0fcecf800fffffff0fcecf800fffffff0fcecf800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (3, 11), (3, 19), (4, 12), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (16, 18), (16, 48), (17, 19), (17, 21), (17, 49), (20, 21), (20, 22), (20, 28), (20, 52), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 16, 16, 17, 17, 17, 20, 20, 20, 20, 24, 24, 24, 25, 25, 25, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [18, 11, 19, 12, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 40, 11, 13, 41, 11, 14, 26, 42, 18, 48, 19, 21, 49, 21, 22, 28, 52, 26, 28, 56, 27, 29, 57, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [38525976448040, 22020466281237, 38590617881611, 7847326066724, 27638283511856, 22097775299349, 27518443398156, 27638234354992, 7739867403531, 7804376191506, 11145559935784, 22140976637988, 7804124140053, 27573860436757, 22098196571148, 7847075648036, 27638451279115, 38526192981259, 7804545410069]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 7
  | 5 => 163
  | 6 => 1119
  | 7 => 859
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc4dd5b07b5e481eda5c969687ac71f284dd1aa294caf7d5d093bed70
  | 5, 0 => 0x57bccbeb57ae17235791d49a515079bc4fdce8604f42038b4f29cdb14f0bf22e4c79119f4bb6d0324b5936a548ea7d82489d43b54770f2ed454ea1a44469100c42f355cf425eba374251db9040acdd033e400e993e3c1dca3c9cb2633c885bd83b45ff923a0212f738259d9137bd0871356c98eb342031972e37b15c2d01f4252c805f2c27d7402122ebc41022d30a88225419d72170df6a210111c120e0019220751fcd1fcacef91f44884e1f139f521de7a0f81b34c3a414e4a4a914d62553144a1c851357a2b60ff81a5f0f5aef2c0ef666ae0e3702290cdabeaa0bb891de0b7a246b098012db086d10a40524cb040300865902d548cf0208b0e3003d7b26
  | 5, 1 => 0xcc451d00c6d74192c50eb80fc45106bcc3158424c2f49a6ec1c6d95ec0e147c6c06563b3bf70c85bbe72e73fbb7c5740ba1ee1c6b7d063b9b0b68054b074513aaf500badae1e0779ab732be0a94ac580a905a175a84ab352a7d8ed6da6bb0a37a59ff28aa34232a39f50d3879bfd86389baa36099915c6eb971b7c83965462169488f8608e9a77c58e293b888bcc6c4d895d143c890583728292c9a581c3dadf7ee1d4d97e0612dc7c53ff687b95da3477bed80c76c66b177659f05b74821ff4700d18096e0a6d276b2692806466d1c563a4d82d625c16aa62531cc85fd9e9c25e56b7345d024ebc5c9e57a35b2dede75a6a6e3759cd39f659a79ba05980e3ff
  | 5, 2 => 0xfcf3676ffcbe428afbf6cee1fb3701ebf8f716baf725a9d9f3d8d1aef2f2f485f2f2dc26effa58a6ece17079ec3a8acaebbef9e8e7e6273ce727e803e6c5d8b6e53e010de48fc11ee1528627e0fde185df6e8a14dec61852de305198dda88785dd914d75da95dc61da382e1bd769ce4bd725962cd6bde892d5e5f376d23f55f8cfb3eadbce17ad3acd629f71
  | 6, 0 => 0xdff27980ddef9b40dd920b80da72ba50d8980780d4965320d17f10f0cee109c0ce0e7820cb26ec30c8aade10c65614b0c3031440bed97cd0be956c10bb5193e0b38ebe60a608e050a450ed2094735c2093cf1d708e47bb5088fc13e087edc3e084de90c084b23b00846951a07f028d407beb4b1076544d3073d06f207317183071e494006fc084b06aa428206a973f7067c6af705a0c981053de0eb04acf974049ba3aa048fdbd9045dd3cc041f8c9a041ed5b403e3b5790397f222032c26c1032bb4cc0282d72b02620266025e508401f6967501d1a7a201cfc98501bb348101915bcb017d502f0170127f015e878b00d2cec2007a657e003c3fae00151d28
  | 6, 1 => 0x1bc53cee1b69c04a1b34c3a41aea0eee19ffae0b19c2bfe619801457195d11de195ba19d191cdc0d18f7901a18a57000189f1aee1801d73117febdff17b577ad17a4fc3a177c84401768039c17616bc016e7c4d316c82cb91692fa08168272041642b0ca15dab27a15c7d8c51575aca91501900414d9ca7014b67c2e144353ac14390a691426d7f9141710ed140620381388ab8e13416f15130cc59b1300680312e4520812948a1e125b452f12529928123d766411647fb01101255510db8f9d10ce1ec310b44504108d6dfb107ccc2b105afeac10583fa810306e620ff81a5f0f6adb3d0f3e842d0f1d4f220e696beb0e62efad0e5f270a0e3db8130e38b01a
  | 6, 2 => 0x2a5da1ce2a348fdd2a14711329faa0ef29e98c4a29765569293ab39029136dc028ea49a228a600a2287524372841f54c27bc766a27bc7131271c0af926b686352686b2d4264d853d263971db262c23dc25ffa1a825d5c2eb256c4bf0254d644324f23b8224de8535241d190b2418bf8f23e1773223c362392391042423844d1822ed074d22d30a88229ddbd8227d76022251ff6822094a8b220256a921c625b8215529a2209e212c208757682080c8032012dee12001fb171faaa9621f64e1d01f5043851f1208151f01a0ae1eac8e6b1e647e261e2da6641e2b10ba1e19c6431df8574c1de9dcf51d9f53961d9998ed1d5b138f1d3d16731c5e45b51c37c981
  | 6, 3 => 0x3974e3e6393106fe38c5fb863882791f383c03dd381b167138167ae637f3088337866f1137334e0e372947ae370d76eb36a75b373687f2d83600bce335bd6091355c5a4935470857353ea5f835073c9e348f7f2d34477e94343038db33bb875633a982f933a554dc339ae0f83386b1233334e2be333277b333292e07331d4d4f3214d910321213ce316ac36031466763312eb67a30cbe07c30ca8a8030a56afb30843acc306914e63058c0652fbb95322f7d3f242f085c782edb52a32ec5bb312e672da42e61a2d32e5ce8c32df5eb342d7c113b2d15b2c82c6fcbe02c1706cb2bdc6d1a2bc607db2ba593ef2b2d316e2afeb9f82ae09e972add4adb2a5e4fbe
  | 6, 4 => 0x497971f74974297e49363034490a157348dc2ce3489c81144866a60f4827a5e4481a46ba47abf32c4768e3644712f207462fc52f46073f5145c0774645963613456a0da9455c568f455665ca454a8f0c45178d904471ded4444ca6ac4444bb3743a44fc6433b7a23430b75894251db9042504f2d41f6af7241eccbc241d0b38c417e354b411f391140e4399240d5c5d34069bbff3fc061a43fa6ae2d3f6dc2573f658c073f580b5b3f4d2ac13f446f073f349da03eb96c723e2197f13e1787fc3d988b833d2eaa173d0964093ce31c9c3c9b23ae3c998df33c32255f3bebdee63b1828e53ae911df3ae7d0a73aa20b103a8941343a7849183a3ec4f9397c2e23
  | 6, 5 => 0x56d28a065694a4925672e7af56301aa355b4877655b13bb6557ba261556673e8550abdec54d6aa0e54d5521f54d31b00548d40e65485cacc5448f6175415a57f53ea0d6b53d9e84553b1508852e5fe1d52e4d99e52d83cd95290449e52163a0151d9883e51d53b5d518c985251572cdc50cd2aad50a658f450800a0a50723bfc4ffd24aa4fe0b0b34fbb12c84fb1818e4fa8ae874f7b00dd4edf59054edd7c414ed27bb44ea3ff434e7fb2404e6a39784e11a42f4dddbd3a4dd581524d9404604d5425494d4ed8184d386b3a4d3086114ce105324c973cc44c41a5474bdf93bd4b43fc064b1775224aef72714ae856074ae52d904a923ef74a2417a449d4a192
  | 6, 6 => 0x6521132164e4416864cf1649649790ec648dba39646784596466d1c56403955063cf922163a95cdc63767e4c6361f6766354f84262d7517862d042456294f66f6269df1162697a54624a6bf461e2753e615ffae861313ef861104d2d606cdbc5605f8d496023d3335ff46bb55fce5da45fb4ab965f634dc05f23304a5efa38285ee1a3815dc0b3195d842e965d06d9565c76ef205c22b63d5c1c1f025bbfac375b8cab0a5b6021595abdb0d15a9fccc95a6d8e545a4a351359deb6dd59d783b5599f16e6598f40cb597009a059417320592ec8b7592e0344592bda1e591381dd58c3bd3f581edb6c57e4acff579e8b14578abe425770157457561487571c7232
  | 6, 7 => 0x7237ac4e722597be7206a3bd71f8f1c7715b5fcd71406e9870e8ab1970caec6670be493a7094df4c7071a95d703d8e666ff6330b6fde726c6fbb97076fa29ee66f8047b06f7dafcd6ebaee2e6ea524106e9c42ba6e67fb316e0726606e01243e6db1567c6daaa4176d622dac6d07e3fc6ce2255c6ce044256c73f9c46c6c52136c6352d66c0345aa6c02236f6bdd55766bbc49556b9577d26b8e682c6b7366416b50fa1b6b07f70d6ae811116ae617c06ae2d1656adfeef66a937e0a69eb9c1569ba27f2692ce4c4690ea340690203f568fc125968d60ea468b4214d6846f5ca6710b3c066aa094c662d86e865aebaaf65a6801c6581a161657d22846564cbee
  | 6, 8 => 0x8057d6ee803226f5802683fb7fb6138e7f8677f87e82cb177e7cbed17e758d677e685c9b7e14bd517dfc55fd7de4a6ad7dca7efb7d92c6597d7440407d4e4dd27d36d36a7cd341457ca64ce07c696c817c6735be7c26f14c7beb928d7bbcc2a87bb688c17afe9a907ae098ff7a9a8e2f7a8f08de7a2ddffc79fd4a7279e4883279cbbf4879baccb279134aa078ef740f78eaae9c788e6d497838b888781ab06d780195037730f7cf771adf5076ed538b76bfe6e5766b6d2c7617859876105e9075db4fb375c9bd8f75b70d8475b1bfe5750ac3d87503fbea74fb71a5748df5c57461430f74257fe573aa2f2d738a315a737d9e1e737be10372e4e7ad727e8ec5
  | 6, 9 => 0x8d7d9de38d5331338d1134728ce0feb48cc53a928c66b7398c22ca0a8bf354c18bcca44d8ba2c4018b7127fa8b67f2148b0dc3298af03ffe8ab939c98a90f3578a4f60428a27aab289f38b8489e2b31789b7e9ab88a54dd588659a438847cad287fd623e87be881287b7621e876e5c8d87613c02875c9fc4874a71048733c817872a8f3187253b7a86ee53f2868aded186188c4c85e9caac85a6dfa285972e5d859703a08587a68e84f91ec584bd147584a4658f846abfbb841486a683cd53da83b2c97183ae8fff8398f88d833ea17782e5648582b5cbb582435bd38215202f81f8d22381e036f781831c8581759f608115ff0681029ce380fb55b9808bda1d
  | 6, 10 => 0x9b1f412b9afc5c499af1a6d19aefcbe29adba4889a9475c89a91fdfd9a6f9d909a0a3a4a99e249eb9970388c996f2f4d9941429c993d5a91990f3f6698af361998594b84984507759838bfd697eb23e597620dce974441f39716d45f970528f3969ade58962ced2c9601fc7395b72b5d9569885d952d84f894f5fefd949861fc945f04c8945ed84393a3241d938889679387f313935857999355f9bb932a29bb92f8097f92e3794a9294944c92509aa3924beaa0923b4d4391d02bb991c45f66919d30bc9183b6729171fda3913376dd90dff35d901276278ffae1398f867e048f516c018f42f14c8f2c0d788f1b5b5b8ef934e88ee7445a8ebfe1518e03bf88
  | 6, 11 => 0xabffa768abe6bf91abcf7370abc22377aba085baab6263abab32ee62aaef81dbaabbbd70aab6fb82aa4d5ccaa9f65c2ca9f38682a92955a1a8a440b8a8860ce2a850ef07a7f96cc7a791a954a7876473a74832bda7417e96a7402b2ea719dc19a6f02346a6dedfa7a6d91a4fa688a08aa6402e78a60e9a5ba5e78c65a5860be7a52d92a2a42185e1a3fe34c4a34e9104a2f7c798a2a03069a2845312a254cebaa252df2ba20f3a61a107b81fa0e6f21aa05598a7a04686a9a032b4f99fd456449fac97f89f9589c69f90bdbe9f5d440c9eb5cfe19eaaeba99e7a808a9e687bc49d4c0f8b9d07c8ca9ccb56669c64f7779c45082f9c3e1d799be5e6819b50b54e
  | 6, 12 => 0xbb7f30e1bb678bc3bb1d02e4baed8d9bbae1668cbad8f08dba7213bfba07fc03b93a79d0b8d98466b8b723fbb88b60e6b849f3e0b80183a2b7ed4b8fb7e9bb8ab7d870d8b784a116b77da585b74203acb6043ba0b5ad79c7b5a988f9b5a724e5b587f407b50d9322b5058be7b4e6876ab47b17fab46aa33fb4124c57b3e0e9fdb33b6ccfb2f301d6b2e55436b2ac420db2a3dd4cb297f13ab23e9c82b1ff7126b1d533d4b1acf4cfb18b9d34b17ffef1b111525ab1072594b0c28d96b04949e8b01037e0aff18c23afe7dc87afbff875aef5f4e9ae761a3eadfdd08badd15b64ad5e3b4dad41bf5ead3d4463ad0ef62bacf202e9acb904a5ac37cd3bac0ec2d1
  | 6, 13 => 0xcbf8d5b8cbc4ce88cb852d28cb7d45eacb6d6a53cb222afccac03323c9e53fd7c9b252a3c9973af8c91682c8c8f46d55c8d6c0e0c8ce6585c861adecc83637e1c828ca87c81f4512c7b194f6c7aa2df0c73f404fc7261422c71c2625c709aed7c6c4477bc6b6768ac65e3ff9c61599d2c606effbc5938cacc4fb1a9ec4bce472c48f42f4c4573584c455af83c444b9b7c441f0d2c43dfe9ac4300942c3b221dbc2cf8e29c26fd132c2529073c237e3f0c1c6e78bc19962dac183ea12c10baab8c07d2ccfc003e921c0039cb5bfd040cabf818b26bf2582a5bee49a65bebc6f96be4b7f02bd62c6a2bcfc5e97bcb51456bca2df68bc3e367fbbf3f222bbdb6806
  | 6, 14 => 0xd99fdf10d98198e2d8f6c28dd8d5c53bd8af0c8ed88dc970d884918bd833f3e3d801cf71d7ecf578d7a547b1d775e161d775d268d75a51cbd732f190d6e942bbd694bbb3d6859cf8d643a811d634439fd62dfe99d5f2bbd5d5c70b38d5becfc7d5620d4dd5218509d503671cd49a26f2d48eede0d3ca4879d3bb1c89d3b30d2cd3988779d36cc114d3011eefd2b9bc7bd2a19f05d27b0670d276c3c5d2594467d2534c70d24421bfd21c960ad1d895e8d15bca1bd1370472d123383dd0fec72ed0c35eacd069b8bfd046bf35cffa1ddccfee193acf7e45bacf3c2a5fcf2d77d2ceff9216cdfd96b0cdc435e4cd4d26edcc807bc5cc679555cc5fb16fcbf93cb1
  | 6, 15 => 0xe908ee1ce8e2d05ee7eb92a8e7aa6fc9e754bd06e74fbb2ce731a210e6fe4692e6dc491ce6bd83fde6a3e1f4e689cb6ce66b32cee598f35be559ea99e546899ce5401f32e50916fee507d126e5004e88e4d0671ae4c5bc9de4162ea8e4109370e3433d8ae33301d0e3120e08e2cf14f5e251336be235a5a9e21c3aa4e1933521e16d968be14a12a0e11ef245e1091038e106812ce0d50d09e0c609b9e0580566e047c9dbe03b2f70e0015e6edfb2d70adf6e8a14df662fe0df580298df31e557df0a453fdedad540deba314fde534426ddee4a8cddb835e9dd2e1100dcfa0dd1dc8c2deedc68c8a8dc3bf838db8c67d2db15c103dafe01e9da85435ad9bcaa44
  | 6, 16 => 0xf90f4729f8e35ce1f8ce71c0f8c43d05f8c23d90f88ed988f821d21ff7759eb3f73066ddf71b773df719df12f6d32e34f6782336f6561caff58341b2f55a79e4f5516cfcf50128d5f4e73e58f496cb4af48d1ed8f486daccf3fdc3b5f396de6ef3521ca4f2ef1263f23fb4abf219efbff1b57346f19d343af16f0b5cf118a607f0c12065f0afaa15f08fac42f0026914eff505e1efeea7d8efde14fdef924ed6eec1b166ee1892baee086729edd0674eedaed38decfa83f3ece3ed54ecb4ad0aec765e07ebf69771ebf5631aebc46f2cebbdf64febb054daeb6d7619ead0603ceaaf5f6aea9bc983ea973e5aea8e0162ea04092de9ffccc4e9f56816e9eff5dc
  | 6, 17 => 0xffbed04cfface7a9ff982a3aff6cf4caff63f199ff62afe9ff549f7cfecbe3f2febdea76fe29f2fdfe1b79eefe08e54afdd331f3fdd2ea63fd337163fd12f81efcf7cf8afc9d3e49fc606629fc194883fbb00253fb42761cfac74616fa4e3850fa407ab6fa3df938fa0a95c6f9ba6bfdf964ae18f92c6c34f91f1a54
  | 7, 0 => 0x1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270ff961120f1d4f220efed3900ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cee109c0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b3298160ad3837a0ab417a50a4423ee0a37662809559fcd092efea2090f95ba08b8aa74089f33cb086460ee07fa652907ca88f70758a4b0072cc77206fc084b06edc88306beed7b068b880005fd5b980580a2f7053de0eb04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c027df79d024753ff0170127f0143c50100fce9f100d2cec200c6acbb00bf5a2e00a9b6ee00276699
  | 7, 1 => 0x24fc49b024de89592458c7552452cdc42427675d241d4e53241544ca23e17732237d110b233e2fb2228477082264100422517fac21bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fce3c3a1face0891e268b4a1e19c6431dc4750a1d96888e1cbeb3591c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d5019ffae0b18fbccf41872376216beacff16be2ba416a993be1660a9ab14ba503714b33fef148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a117a6ebe
  | 7, 2 => 0x3702131135ee7aef35a0434c359a0ff735847f2a3542839334ee3c503499b06f33cfe40333c0338b33ab47e9337bd49d32dbd398328c7aad3237c45431fb38f831b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2c08f66c2be958a62b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a867271c0af926e9630d269d98d625f1c52f255d20cc25277898
  | 7, 3 => 0x49f314bd49d7509b49a63be64926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c4769b008473ddc2347262b3a46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d442d74538425f623e423d6f4541d1bbf641b38e97416bc30e40f7b01940cf7f42405b27603ffd25853fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c9f70d03c87552c3bca0a203bb48dc83b51c5b73b4b41b53b2b78583ae7d0a73aca590b38ed93633882791f3800e7bd37f376e33728610b3726a6e3
  | 7, 4 => 0x5e099f4d5df407db5d1606c25cf912485c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675bf09d825acdc93c5ac0007d5aa9db335a9fccc95a2630c359faba28598f40cb592ec8b758f343c758e8093e58c48c98589acb7d584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755a748a75597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe95004196a4fed32064f7b00dd4e7fb2404e0075444cf333df4ce293504c7f67984c2c42b44c06b8254afeec724a3abaf449f69353
  | 7, 5 => 0x7202970771c04099717442d67147ddb070caec66709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d9d83796d2c97716c1b06786bdd55766bd916aa6b61244d6b528ff76b51130e6af728886ae617c06a7a24be6a108697698ccbd569312ed5672bcafc6710b3c06645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d863cf922162ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba461613b70c660f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f91d6cf5f634dc05ee98ae25ea5d7675e98b8775e3d3ec5
  | 7, 6 => 0x84b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff06804e352d800c08e37f49f9f97ed86a567ec4ae837e584d187df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5793b92217925775679039b2278ed8fab78e5caf77838102878247a4177c869c377a4d5ec7778a69a7733446677161f9976d6d9ae75a50a60758f9198753e177d74cbf73074bf20bf73cc3af873c9d6b4738a315a7333f1ae72e29b577220167d720dae27
  | 7, 7 => 0x9949cbf999330d2b98c0fff498995e8e983672d69794ee85978f8c23977d3d9c9716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994ae89c3945f04c893d864889387f3139306df01922d4f2d9224dfdb904ea41b9014d36690127627900c538b8f8d1c798f2ae6e28ee8e5178dc45a808dc125a48d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8bd40c478b7127fa8b5ee6068b5e8acf8af4ea418aba63368ab939c989b7e9ab899b077d898ed1d7896d46be893bd29b88a54dd58865dea0884a1a7e879233e5871cce66868fea9e8654e00086304c0485a4aeb3856bdd258533794e851cbea0850f19b0
  | 7, 8 => 0xacfa5fb3abf8c158abd1ce00abadfb45aba085baab280454aaca9169aab824efaab6fb82aaa2ac27a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea732e9f7a66b02e7a5e78c65a5bbe715a5499956a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3bb02e7a33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea0da3fd3a0ca0feca08bd44aa05598a79fa82ea49f58456f9f4d40e79f47bbb29e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d4c0f8b9cd679fa9cc9eb919cb62c479c172ec79afd85b69afc5c499ab8b7ce9aabdc7e99eeea2499e249eb99a208f7997ef51b
  | 7, 9 => 0xc1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c0579f48c021465fc003e921bf8b44f0be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc770586bc67b668bc434c84bc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b676c421b511a1d5b43a8cbdb4368c92b32ec8b4b1928328b1679528b151fdb6b0d55eebb01eb719b01037e0afa94676af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadbee75dad0ef62bacfc9db3
  | 7, 10 => 0xd4a036c4d3c8b82fd37a265ed36cc114d3460116d29d4c98d228d5a5d1fce127d1f178f1d14559c6cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070cc898f34cc576b08cba5222acb54035dcb222afccafd6bbdcaf3b50fcadffcb6caae8294ca5cc39cca472c2aca3c7572c927175ac9202378c8fa9c71c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc60e06e4c5dfd410c5c1d921c5c14d79c54ce7a6c54bd80dc5475b0fc51cb283c4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c300d66fc2605d6dc2529073c216fef1c200fca8
  | 7, 11 => 0xe3b8f07de3638e9fe334c597e27d7739e26bf825e235a5a9e1ca123de1933521e16a1d4de15485dbe1470e65e117b3d2e1077c27e04f2be7e0015e6edf033558deee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfc72eadbfb497ddbacb6aadbab524fdb44c7a0db399693dafbf2fedab80af6daa1994bda86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed78e28cad70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5067746
  | 7, 12 => 0xf6a2d07af6782336f672b767f62e76c6f5fb4910f54dc236f5013eedf50128d5f4e98e04f48b452bf36c26d6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1b57346f101ad9ef0e60ae7f0cdc61bf0c12065f08fac42f066946ef050fcfcf002dfd9f0026914efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ecb4ad0aec8750edebfb57f7ebf69771ebcf3f33eaf7c09eeae4bbcbeaddbe6fe909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e7c27ad4e6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3c2c3b4
  | 7, 13 => 0xffbd0a64ff9b4bc7ff7b92f2ff63f199fd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8dd09adf8d00aecf874f9abf7d55f41f78bea83f76d0a1a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000055555555000000003333ffff0000000033333333000000000fff0fff000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 2 => 0x55555555555500005555000055550000333333333333000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055ff000055ff
  | 0, 4 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xaa00aa00aa00aa0055555500555555005500ff005500ff00550055555555550055005500550055003300ff003300ff00330033333333330033003300330033
  | 0, 6 => 0xff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 7 => 0x303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00000000
  | 0, 8 => 0xaaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a055505550555055505050505555555550505050505050505033303330333033303030f0f03030f0f
  | 0, 9 => 0xf0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c
  | 0, 10 => 0xfff0fff000000000fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f
  | 0, 11 => 0x22222222222222221515151515151515131313131313131311115555111155551111111155555555111111113333333311111111111111110fff0fff0fff0fff
  | 0, 12 => 0x33330000333300003300ff003300ff0033003300330033003030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222aaaaaaaa
  | 0, 13 => 0x3333777733337777333333ff333333ff33333333ffffffff33333333cccccccc3333333333333333333333330000000033333300333333003333222233332222
  | 0, 14 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333ffff000000003333cccc3333cccc
  | 0, 15 => 0x555500005555000055505550555055505500ff005500ff005500550055005500545454545454545450505050505050504c4c4c4c4c4c4c4c44444444cccccccc
  | 1, 0 => 0x5555777755557777555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555555555555555555550000000055555500555555005555444455554444
  | 1, 1 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55ff000055ff000055aa55aa55aa55aa555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa
  | 1, 2 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 1, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa88888888cccccccc88888888aaaaaaaa
  | 1, 4 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a88888a8a88888a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaa
  | 1, 5 => 0xaaa0aaa0aaa0aaa0aaa0aa00aaa0aa00aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00ffffaa00ffffaa00aa00aaaaaaaaaa00aa00aa00aa00
  | 1, 6 => 0xaaaa8888aaaa8888aaaa8800aaaa8800aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8
  | 1, 7 => 0xaaaaaaaa88888888aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0
  | 1, 9 => 0xaaeeaaeeaaeeaaeeaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaafafaaaaafafaaaaabbbbaaaabbbbaaaaaaffaaaaaaffaaaaaaaaffffffff
  | 1, 10 => 0xb3b3b3b3b3b3b3b3afafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaaff00ffaaff00ff
  | 1, 11 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbb33333333bbaabbaabbaabbaabb33bb33bb33bb33
  | 1, 12 => 0xcc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0
  | 1, 13 => 0xcccc0c0ccccc0c0ccccc0000ffffffffcccc0000cccccccccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33
  | 1, 14 => 0xccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888cccc8800cccc8800cccc3333cccc3333
  | 1, 15 => 0xcccccccccccccc00cccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000
  | 2, 0 => 0xccff0000ccff0000ccccffffccccffffccccffffccccccccccccfcfcccccfcfcccccddddccccddddccccccffccccccffccccccccffffffffcccccccccccccccc
  | 2, 1 => 0xdddd5555dddd5555d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcf0f0fcfcf0f0fccffccffccffccffccffccffccccccccccff00ffccff00ff
  | 2, 2 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdddddddd55555555
  | 2, 3 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececccccececa8a8ececa8a8eccceccceccceccc
  | 2, 4 => 0xeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaa
  | 2, 5 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeaeaeeeeeaea
  | 2, 6 => 0xf0a0f0a0f0a0f0a0f00ff00ff00ff00ff000fffff000fffff000ff00f000ff00f000f000fffffffff000f000f000f000f000f00000000000f0000000f0000000
  | 2, 7 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 9 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0ffffffff
  | 2, 10 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f555f555f555f555
  | 2, 11 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaa
  | 2, 12 => 0xfafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 2, 13 => 0xfcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcecfcecfcecfcecfcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00
  | 2, 14 => 0xfcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000
  | 2, 15 => 0xff00000000000000fefefefefefefefefefefefeccccccccfefefefeaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcecececec
  | 3, 0 => 0xff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000
  | 3, 1 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00cc00cc00
  | 3, 2 => 0xff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff00ff0fff00ff00ffffff00ffff
  | 3, 3 => 0xffaaaa00ffaaaa00ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff00ff88ff00ff55ff55ff55ff55
  | 3, 4 => 0xffaaffaafaaafaaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 5 => 0xffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaff00ff00
  | 3, 6 => 0xffccffccffccffccffccffccff00ff00ffccffccfcccfcccffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffcccccc
  | 3, 7 => 0xfff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeffeeaaaaaaaaffeeff00ffeeff00ffeeaaaaffeeaaaa
  | 3, 8 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0faa0faa0fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 3, 9 => 0xffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafffaaaaaaaaa
  | 3, 10 => 0xffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000eeee0000
  | 3, 11 => 0xffff8800ffff8800ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff3300ffff3300ffff0f0fffff0f0fffff0f0f0f0f0f0f
  | 3, 12 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888
  | 3, 13 => 0xffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaeeeeaaaaffffaaaacccc8888
  | 3, 14 => 0xffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 3, 15 => 0xfffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeecccccccc
  | 4, 0 => 0xffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffafaaaaaaaaafffffa00fffffa00fffff0f0fffff0f0fffff0f0fffff000
  | 4, 1 => 0xffffff00fffff000ffffff00ffffaa00ffffff00ffff0000ffffff00ffccff00ffffff00ffaaff00ffffff00ff00ff00ffffff00cccccc00ffffff00aaaaaa00
  | 4, 2 => 0xfffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaaffffff00ffffff00
  | 4, 3 => 0xffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000
  | 4, 4 => 0xffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000ffffffff88008800
  | 4, 5 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0
  | 4, 6 => 0xffffffffeaeaeaeaffffffffccccccccffffffffcccccc00ffffffffcccc8888ffffffffcccc8800ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 7 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff0a0f0a0fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeeeaaaaffffffffecececec
  | 4, 8 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffcccfcccfffffffffafafafafffffffffaaafaaafffffffffa00fa00fffffffff8f8f8f8
  | 4, 9 => 0xfffffffffffff000ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffffaaaaaa
  | 4, 10 => 0xffffffffffffff00fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x869e86914748cde56a94748f1d470d00486a0e51100486a0b51cfe486a0b51cf248f1d4715004
  | 5, 0, 0 => 0x24c8258d51cc750023f751c631c6b50021a7b1a451d0050021a795a451d00500247751c4400835002468da1051cc750021a7398d51cfe50021a7398d51cf25001e56a9474000c50023e8da01634c759323c84147400c760021a7518d400a250021a7518d4008f50023c8d9d471cc75001d461947400c75001ec691474000c5
  | 5, 0, 1 => 0x21a7b1a44005050021a7514731c7350023f8b1ff6350050023c751c7400c750023f8d9d4718c750021a751c34c90050021a63547400b55002327d98d5d0c750021a751a451cf250021a7518d51c9150021a75136400c750021a7518d51c9b50021a751875110050021a795aa51d0050021a7959d51d0050021a6a947400185
  | 5, 0, 2 => 0x93e3c84147400c760021a841a151cf550023f751c6400c750023e8b2016350050021a635474008850021a841aa51cf250024c8d9fe634c75002428f1d471d0050021a7518d5711c50023c8b1d471d0050024886a1051d0050021a795aa40050500247751c431c6b50024c8b1fd635005002337518d51cc750021a7518a505005
  | 5, 0, 3 => 0x21a51d0031c3c50021a809aa51d0050023f7510031c2650021a60547400c750021a7b1a451cf250021a8419f51d0050021a6354731c7050021a7958d51d1c5869e56a9474006b60021a7edc75acc750024c8da0a51cc750021a7510031c5550023c7510031c2550023f7fd8d5dcc75002478da0d51cc75002478d9d4710c75
  | 5, 0, 4 => 0x24c7f5f4634c75002327c58d51cc75906367518d51cc7600247751c4400c750021a7418d51c9750024c8da0c51cc750021a6353b400c75001d46354731c6c50018d51d0031c235002337958d51cc750021a73d8d51cb750021a7418d51cfa50023f7fdc6400c750021a691474001650021a685474000d50023f8b1d4719005
  | 5, 0, 5 => 0x23c751c7400af50021a7418d51cbf50021a795aa51cf1500247835c4400c75002327518d51cb750023c751c756500500247859d4400c750021a7cd8d51cec50021a839aa51d0050023f751c65dcc750023f85dd4400c75002478b1d4711005002327d9b251cc7500247751c4699005001d4635474008458d21a8418d51cc76
  | 5, 0, 6 => 0x1d4635473e4c750021a7518d51d195001cd63547400c750023c751c75acc750021a751473a0c750021a7518d388c75001d471d0031c0350021a7d9b25d0c7591e347518d51cc76002477510031c2750023f7fd8d58d0050023c71d0031c225002368b1ff6354750024d86a0b51d0050021a7b1474002d50024986a0e51d005
  | 5, 0, 7 => 0x21a795474002b50021a7b1b951d0050021a7518d31c7550024c7f5e7635005001d463547400be5002448f1d471cc7500247835b451cc7500247751c46d0c750021a781a451d0050023686a106854750024c829f451cc750023f7190031c225001d47190031c0250024c829fd400c75001d451d0031c3a50021a841a151c6b5
  | 5, 0, 8 => 0x21a7b1a451c6b50021a841a151d0050023c7edc7400c75002327518d51ca550021a841ea51d005002477110031c225002368618d51cc750021a82dec51d0050021a6350031c535001d47110031c015002358b1d46354750023f751c658d005002368b1d471947500210685474000c50021a841a951d0050023c751c7400835
  | 5, 0, 9 => 0x236869e56a94750021a841a251d0050021a841474002e50023c751c731c6b5001d46350031c5150021a751474008b500236869ec6914750023f751c64008350021a795aa51c6b50023f8d9ff634c750021a841b851d0050021a635473c0c750021a73d8d51cc550021a7a18d51cb25002368add46354750021a75147400ac5
  | 5, 0, 10 => 0x24c8d9fd634c75001d463540400c750021a841a1400505
  | 6, 0, 0 => 0x21a7cdd4635474018007518d51d002dc0c60021a751b46998d51d8008fdfc7518d400c76002207518d51d0031d8008b1d4635472f46b60021a6dd47398c708980086a1863547400c760021a7518d3bcc71418008698d51d07400c760021a7518d51cc7021800869ec635472c86b6001d451d0031c39031800869d451d08400c7686a108058d51cf531dc008da1a751aa51ca86
  | 6, 0, 1 => 0x236869d46356351d80091dd461547400c760022c7518d58947401800869d46354731c4960021a7518d51cf131d800869d4635474008760021a7518d51d002bd800869d471d594c90060021a69147400c7089a3f86a108058d400c77002367518d51d2a3e1a36869d46918d51cc770021a7518d51d2b20d8008da2c8698d51c2269021a7518d51d0031dc00869f47518d31c506
  | 6, 0, 2 => 0x21a7518d5510031d8008da1a7a5d4635476001d46356b51cc70318009320a73147400c76002368698d31c500898008b1d4635470300860021a7518d5a94731d800869d4635001400760021a84dd46354731d800869d463547414c760021a7518d51cda31d8008b21a751b251d006002368b21a751470e5800869d463547400cf60021a7518d51d284018008b21a751b4635476
  | 6, 0, 3 => 0x21a7518d51d001798007518d51ced31c0c60021a75147400d20bd8008b21a7518d51cf560021a635674009f089800869d46c90031c50600236869d431c500e580087a1a7518d51cc760021a7518d51d244018008698d51d0031c2260021a751b4634c71418008e6327518d51d0060022c86a016353a401800869e77518d51c6b6002327518d51ce631d8008ae1a7518d51d006
  | 6, 0, 4 => 0x2368b1d4635472f5800869d4635474550060021a75147400c70e5800869d471d89400c7600236869ec635472c9800751aa51d002a00c60021a751c74c9002bd8000021a7b1a451d0050021a7518d400c710180086a1074d47400c760021a7518d51c831ad8008da1a829d451cc760021a751be6350031d8008d9d46354720c0c6001d4634c71400c02180086a1051d0031c3d6
  | 6, 0, 5 => 0x21a751a451d002a18008b18d51d000880c60022c87dd4635474018008d98d51cc70882160021a7c58d51cec31d8008f1d46355951d0060021a63574400c7089800869d4634f531c5060023f869ff6350031d800869d451d0031c2d60021a7518d51d00329800869de635474007f60021a7518d51d002dd800869d459d0027c3960021a841d4565474018008d9d46cd8d51cc76
  | 6, 0, 6 => 0x21a71d32400c70898008fdff6353f400c760021a835b46354731d8007518d58d474000c60021a75174400c70e5800869e463547400c760023f8b1d46353f401800869d4711b4634c760021a7518d56500141800869e87518d51cc760024c79dcc635474018008c9d4635474008360021a751946354731d800869d46355a51d0060021a7658d400c7135800891d463547400c76
  | 6, 0, 7 => 0x2318b1d46354740180086a106b947400c7600000869e56a9474014008da1a79dd46354760021a7518d5ad4731d800869d467547400a860018d400c714022031800869d463547400b9600247751a661547401800931cf63547400c760024c7318d51d0020d80087dd4635474008260022c869d4635470218008b1d451d000e40c60021a7518d5ed1331d800869d463547400a16
  | 6, 0, 8 => 0x21a63d8d51d0031d800869a6635474002260021a7b98d51d0031d800829d451d0031c0c60021a7519951d0031d800869df63547400c76002478b1d4615474018008da1a7518d51c8360021a7518d31c50021800869d47197751cc7691e1a7518d51cf231dc00869d4635473b4c76001d4400c714039031800869f66c9473b0c76002367518d51cfd31d80086a1775147400c76
  | 6, 0, 9 => 0x21a751a651d000e58000023c751c7400c758fe1a7518d51d002e9c00869d46355b400c760021a7518d400c70d5800869d46a95651d0060021a751aa61d47401800869d4635002bc50600237869d4635474018007b18d51d002c80c60021a75147400c7131800869fb6354731c6b60021a751aa51d002a1800869e263547400c760021a7f9d46350031d8008d9d46354731c006
  | 6, 0, 10 => 0x21a7518d51d001f98007518d51d003200760023c63547400c7089800869d463547400c360021a8398d51d0031d800869d4635474949760023686a0c7514731d800869d463547400d160021a751c75ad3231d8008c9d46354731c9760022c87a1a7518d51d8009321a7f58d400c760022c8698d51d00089800869d46354731c2960021a7518d51d0036580091dd46150031c506
  | 6, 0, 11 => 0x21a7518d51cc70fd80087e1a7518d51c6b60023c75147400c70e58008f21a751c7400c76001d463548400c702580087a1a7518d31c5060021a6350031c50089800869d4635474b4c760021a8419e51d0031d800869ff51d0031c3960021a7518d51cdc17d800869ec69147400b260022c869d451d000e5a1a7518d51cf531c6b70021a7518d58d47401800869d46354720c046
  | 6, 0, 12 => 0x21a829d451d0031d80091e0d61547400c76001d463547400830318008b9d463547400c7600247751c46150031d800869d4400c71403960021a8418051d0020d800869d4635474005b60021a7518d5110031d800869d46ad47400c760021a7518d20c6b14180079dd4635474000c6869d46355951d001adc00869d463547400d460021a7518d51cdb1ad800869e97518d51d006
  | 6, 0, 13 => 0x1d463547400c700d800869d46554731c6560023e8b1d46354740180086a107516b51cc760022c869d46356b51d8008b1d463547400bd60021a751b25ed4731d8008fa1a8058d400c760021a7518d59947401800869d4635474a86b60021a7b18d51d002c9800869e563547400b2600236869fb6354731d80091dd470947400c760021a7518d51cec2dd800869d4635002dc506
  | 6, 0, 14 => 0x24686a1051d0031d800869e5635473c4c760021a761d46350031d8008e61a7518d51d00600236869d06354731d80086947400830e42260021a7b19e63547401800869d47218d51d00600244869d46354731d800869d46354731c5d60021a8058d5150031d8008f1d46356b51cc760021a751b751ce620d800869c46350031c2260021a7519c51d0031d800869fd7d1d4634c76
  | 6, 0, 15 => 0x249869d461d474018008da1f869d463547600236869d462d4731d8008d9d4635473e0c760021a8058d5c10031d800869d45310031c3460021a7518d51ca51ad80086a0d51d0031c3960021a805d16350031d800869d46858d51c6b6001d563547400c702d800869d47110031c3960021a7518d51d2631d800869d46356b31c5060021a751a451d0020d80091dd451d0031c3b6
  | 6, 1, 0 => 0x1d463547400ee31d8008b21a8398d51d0060021a7d9473b0c70e5800869d4635474946b60021a751aa400a8141800869d4635474bc9260021a75147400c70a98008c9d46354731c6b60023f7518d5dd3f31d800869d46818d51d0060021a79dd4635474018008da1a7518d20c506002367518d51cc7021800869d4635474709760021a7518d51d00185800869d463547400a46
  | 6, 1, 1 => 0x21a63547400c71398007518d51cf831c0460021a7518d51d171ad800869d4635473c8b260022c8698d400500898007ed8d51d0031c0c60021a7518d54547401800931cc6354731c6b600236869d4635474a9800869e551d0031c396001cc63547400c700180086a0f63547400c760021a7fd8d58d47401800869f6635473b0b760021a7518d51cc7055800869d463547400836
  | 6, 1, 2 => 0x21a831d451d0031d800869d46354740cc760021a7518d51d2131d80088dd463547400c76002477518951d0031d800869d4635744008360021a63547470c70898008b21a751001403960021a7518d58d001418008c9d4635474950060022c869d4635444018000023f751c6400c750021a751b951d0031d8008698d51d0031c0e60024e869cf6354731d800869d4635472e86b6
  | 6, 1, 3 => 0x23f869d47190031d80087dd4635474000c60021a7518d51d00229800869d471d324008360021a63547418c706da1a841d451d43400c770021a6357751cc7089800869d451d1c31c3960021f7518d51d00019800869d46e98d51d0060021a7518d400d41418008da1a7518d51ca5600236869d46858d51d8008da1e7518d51cc760021a7518d51cd731d8008b21a829d451d006
  | 6, 1, 4 => 0x22c7518d400bd141800869d46354725c59686a107718d51d0031dc009123c7518d51cc760021a7b18d400b21418008698d51cf231c2260021a7517751cc70e58008da1a7518d51d256869d46356b51cc71adc00869d451d34400c760021a829d4400c71418008da327518d51cc76001d46350020c50031800869d46dd473d4c76001d4635470300801d8007518d51d2b31c0c6
  | 6, 1, 5 => 0x21a7518d5d9474018008da1a7518d51d1760021a7518d51d003398008da2c7518d51cf86001d4635474a900031800869fb63547400c760021a8018d51d0031d800869e56a947400a8691e1a8420151d0031dc00879d46354731c0460024c8d9d46354731d800932367318d51cc760023f751c64fd0031d800869d46350b400c760021a63547400c704d800869d463547400476
  | 6, 1, 6 => 0x21a7518d51d1c2a18008698d51cec31c1460021a751b251cf531d80086a106014731c6b68da1a841ec6354731dc008edd463547400c760021a7518d51d1831d8008da297518d51cc760021a6357b380c70898008698d51d0031c5660021a7518d51d00189a1a751aa51d002a06b700236869d4635472e9800869d46355051d006001d463547400c71c5800869d451cf231c396
  | 6, 1, 7 => 0x21a7518d51d2e40180086a1063147400c76001d46858d51d00031800869ff635474008360021a7517b380c70e580086a0b75147400c760021a7518d51d000c58006354740022030076002367518d3e0c7141800869d46a58d51d006869d463547400d91adc007518d51cc71ac0c60021a7418d51d0031d80086a106858051d006001d4635474bc970318008d9d46354731c6d6
  | 6, 1, 8 => 0x21a7518d5ed3831d800869d4635474acc760021a7518d51cc71bd80075147400390300760021f869d4635474018008b1d46958d51d0060021a7f58d400c70898008c1d463547400c760021a7518b51d0031d8009361a7398d51d0060021a63547400220198008f1d4635474008360021a751474009a0e5800869e77518d400506001d463547400a5031800931d46354731c046
  | 6, 1, 9 => 0x1d463547400a0031800869d46355751d00600236751c26354731d800869fd7510031c3960021a751a451cc71ad8007518d51d254000c600243869d463541401800869d451d000e40660021a7518d51d2f3e9800869c651d0031c2260021a51cc71ac39089800869d46350020c5060021a7edc74c90031d800869d4635473d8c760021a7518d51c0801d800869d463547400db6
  | 6, 1, 10 => 0x21a7b18d51d23401800869f87518d51cc760021a7518d5710027d8008da1a8418051cc760023f7518d400c7149800869ec63547400896001d463547400ba031800932368418d51cc768fe1a7518d5710031dc007518d51d174000c60021a7518d5ecc71d9800869f46354731c2260021a751b751cc71d1800869d4635474a90060021a8418051d002e9800869d463547444836
  | 6, 1, 11 => 0x21a635474002201d8009320763547400c76001d463547400bd019800869d47118d4008360021a7518d51cc71ad800869ea7518d51d0060000091dd47110031d400869d4635474bc976002367518d51cc7031800869f47514731c39600247751b46154731d80086a117518d51d0060021a7518d51d0f401800869d46350d31c4860021a7518d5dd6351d8008d21a7518d51cc76
  | 6, 1, 12 => 0x2368694731c39089800869b46354731c2260021a7518d51d002018008f1fb63547400c760021a751474003901d800869d468d47400c760021a751a451d002e98007518d51d002cc0c60021a7518d51d002958008b21a7ed8d51d0060021a751a163547401800932368b1d46354760022d7518d51d0031d8008698d4e90031c1060021a8358d51d0020d800869d46356727c6b6
  | 6, 1, 13 => 0x21a775d463547401800869fb6350031c5060022c7518d51c6b031800869d4635474950060022c869d063547401800869d4635474008e600247869d47110031d8008da1a751a451cc760021a7518d51d0010d800932367518d31c5060021a7518d5d0c71ad8008c9d463547400c760021a7518d5b14731d8006354731c220300860021a7d98d51cec20d800869b251d0031c226
  | 6, 1, 14 => 0x21a751c74c8c71ad800869d470d8d51d006001d451cc70e40c021800869d46e18d51d0060021a7518d51d00281800931cc63547400c760021a7518d51d003318008d9d57518d51cc760021a63547400cb0898008698d51d0031c8c60023c751c751d0031d800869d46d14731c3960021a7958d51d0020d8008b21a82dd451d0060024786a0d51d0031d8007518d51cc7030046
  | 6, 1, 15 => 0x21a7518d5d1254018008418051d0031c0c60021a8053a400c70e58008a21a7518d51d006001d4634c71ac500318008c9d463574400c760021a7518d51d002c1800869d463547400ba60022c869d4635474ad8008b1e67518d51d0060021a751b56354731d800869ec635473c8b260021a7518d5e14731d800869d46354745d0060021a7518d51cab1ad8008698d51cf531c226
  | 6, 2, 0 => 0x21a7518d51d002d9800869d47196351d0060021f869d463500141800869d4635474708360021a815d46354731d800869da6354731c6b60021a7518d51d00355800869d46a947400ba600236869d46356727da3f869e563547400c770021a7518d51d0931d8008da1a7518d51cc760021a751473d4c70e5800869f77518d51d0060021a6355951d000898009321a82947400c76
  | 6, 2, 1 => 0x21a7518d5dd4720d8007518551d0031c0160021a7518d5354731d800869d463547410c76001d46dd47398c70318008fd8d4fd0031c2260021a751a459d4740180086a106858d51d0060021a7518d51d002cd8007518d4fd0031c0260021a7518d51d002d1800869d46998d51c6b60021a7515951d000e5800885d463547400c760021a7518d4acc7141800869e5635474009f6
  | 6, 2, 2 => 0x21a7d98d51cc71c98008ca1063547400c760021a7fd8d51cc71ad8008fdd44fd0031c39600236869d463547315800869d46354731c0460021a7518d4a9001418008b21a7518d51c6b6001d469147400c70318008da2c7518d51c0c60021a829fd7510031d8008698d51cc708808686a108058d51d002e9c008698d51d002c816600147400c70e4220318008da1a7518d5d0c76
  | 6, 2, 3 => 0x2367518d31c50031800869d46356b5654760024761547400c7089800869d46898d51d0060023a869d4635473e98008694741d0031c39600236869d471d3231d800869d451cc70e40860021a63547400af0898008f1d46354731c6b60021a7518d51cf220d800869d4635474002e60021a8418d51d2540180088a1a7518d51d2f60021a841d468547401a3686a108058d51cc77
  | 6, 2, 4 => 0x21a7518d51cc71e5800869d4635473b0a560021a7518d400a5141800869d46357b3808360021d7518d400c713d800869d46858d4005060021a75147400af0e58008ca2c7518d51d0060021a7518d51d1e40180086a1060147400c760021a829f47514731d8008698d51d0531c2260021a7518d31c6b1418008698d51d003341960021a821d463547401800869d46352f25c506
  | 6, 2, 5 => 0x21a7518d51cf227d8008b21a7518d5e14760021c75147400c70e18008da1a7518d5914760021e8698d51cc70898008da1a751a66354760021a7518d57947401800869d46354747d0060024c8b1cc63547401800869d46357151cc760021a7518d51cc71a58009318d51d0031c246001d4635674009f031800869d451d0033c3969321a841474c90031dc007518d51d0031c0c6
  | 6, 2, 6 => 0x21a841a151d0031d8007518d5d10031c0c60021e869d451cc70e5800869d46b147400c760021a51d0031c39089800869d46dd47398c760021a7518d495001418008698d51c831ac2260023a869d46354725d8007518d51d33400c760021a7514b51d0031d8008c9d46350031c5060021a7f5e77518d401800869d4634e031c3e600236869d26354731d8008698d51d35400c76
  | 6, 2, 7 => 0x21a751b76214731d800869d4635002e85060023c8d9d46354731d8008fdd471947400c760021a751c651d0020d800869d4635174005060021a7514720c6b0e580086a0d6354731c6b60021a7d9cf6354731d8008da1a7fd8d51cc760021a751a451d0031d8008698d51d002dc2260021a751c4634c71ad800931cc6350031c506002368b21a7518d51d800869fd7518d400836
  | 6, 2, 8 => 0x21a7518d51d2725d800869d4635003545060023f7518d50d0031d800869f47518d51c8360021a63547400a10898008da1a7518d31c5060021a7818d51cec31d800869d463547430c76002368b1d4635474fd800869d451d002dc3969323c7518d51d0031dc007518d51d0031c5760021a7518d51d2f2fd800869fa63547400c76001d471d32400c7031800869f479dd4635476
  | 6, 2, 9 => 0x21a7518d59d0027d80086a016350031c5460021a7518d400b4141800869d471d0031c5860021a7518d51d0031d800869e56354731c6b60022c869d4635470118008698d5ad4731c2260023f7518d58d3f401800869d464d0031c4b60021a63547400c7045a1a7519551d0031c6579061a7518d51d0031dc00869d4635674009060021a75147400c7081800869d46c947398c76
  | 6, 2, 10 => 0x21a7d98d51d253b18008b21a7518d1ac5060021a7518d400c7049800869d46a98251d006002327d98d51cec31d8008da1a6354720c2260021a751b75a14731d800869d45ad4731c396002367c9d46354731d800751a6635474000c60021a7518d51d0231d800869d451d0031c7d60021a751aa51d00235800869d46355851d006002468d9d46354731d800869d46bd8d51cc76
  | 6, 2, 11 => 0x236869d451c830e58008b1d4635474000c6002367d5d46354731d8008da1a8358d51cc76002367518d51cc7085800869d46354731c6e60021a751b46354720d800869d4635474b100600236869d47118d31d800869d463574400c760021a7518d51d000c1800869d463547468c760021a7b1ce63547401800869aa51d002a02260022c86a1060147401800869d4634c7140046
  | 6, 2, 12 => 0x91e3f841d451d0031dc00869e563547400ba60021a8058d4e90020d800869d46c547400c760021a7518d51d002ad800869d463547470a560021a751c74c90031d80086a106010031c50686a108058d51d0031dc00869d463547400ae60021a7518d51cc7169800869d463547400c56001d46354720c0c021800869dc6354731c676001ff63547400c7031800869d46c947400836
  | 6, 2, 13 => 0x21a751b7398c7141800869d458d474003960021a7698d51d0031d800869d4635474390060021a7518d59d374018008b21a751a451d0060021a7518d51cc70cd8008da1a7958d51cc760021a75147400d10e5a1a7518d51d002e86b70021a7518d51cf520d8008b21a51d000e4226001d46350031c500318008698d58d474002260021a7b18d51d002e98008b21a751b751ce66
  | 6, 2, 14 => 0x24c8da016354731d800869d46910031c5060021a82947400c708980063547400830880c60021a7498d51d0031d8008da2c869d46345060021a7518d5cd0031d800869d471d43400c760021a751926350031d8008b1d4635474000760021a7518d51d16401800869d46356451d0060021a400c714039089800869d4635474005c60021a751a663547401800869d462947400c76
  | 6, 2, 15 => 0x21a7518d51c83021800869d46357b51d2560021a8418d5d10031d800869d463547494f260021a7fd8d51d0031d80075147400830e40c60020d63547400c70318008c9d46357b51cc760021a75147398c70a18008b21a7518d51d006001d47118d400c70318008b18d51d002f42260023f7518d4fd0020da36869d46355651cc770021a7b1a4635474018008d9d4635474a4c76
  | 6, 3, 0 => 0x21a7518d400c7141800869d463547400d360021a7518d5ed4745d800869d4635471ac06600247751c451d0031d800869d4635473d0c760021a7b1d4691474018008b1d451d002f43960021a7b147400b20e58007518d51c6b03007600242869d4635474018008f1d463547400c760021a7519851d001f1800869d4635474008160021a7518d5ece0295800869d46350c31c506
  | 6, 3, 1 => 0x21a751c651cc71ad8008ea1a7518d51cbf60021b63547400c7085800869d46356750500600236869d4635473058007958d51d0031c0c60021a7518d5550027da1a841d462547400c77001d463547400c70158008d98d51cf831c226002477518551d0020d800869d451d0031c6660022c869d463574401800869fd7518d31c6b6001d463547400a90318007d98d51cec31c0c6
  | 6, 3, 2 => 0x21a759d451d0031d8008b1d4635001400c60021e869d46354720d8008698d51d0020c2260021a7519663547401800869fb6355951d0060022c869d471d32401800855d463547400c7600236751473e0c70e5a47871d463547400c770021a7518d5ed173818008698d51d0031caa68b21a8420163547401c00869d463547444c760021a79d8d51d00089800869e56a98d51d006
  | 6, 3, 3 => 0x23c751c76350031d8007518d51d1c31c0c60021a75147400830e580086a0d63547400c760024c7f5cc6350031d800869ec69147400c760021a7518d51d001ed800869d47118d400c760021a795d46a947401800869d46354731c1c60021a63547400c70dd8008c9f67518d51cc760021a8418251d0031d8008f1d471d32400c760021a79dd451d000e5800869d46356751d1c6
  | 6, 3, 4 => 0x21a7518d51d002a5800869f6635473b0c7600236869fd7518d31d800869d46354731c786001d46357751cc70318008d9d46357551cc7600248869d4635474018008da1a7518d51c066001d463947400c702980086a1061147400c760021a7518d51c6b01d8008b21a7518a51d0060021a7518d51d002f18008d9d4635470300760021a63547400c70618008aa1a7518d51d006
  | 6, 3, 5 => 0x21a7518d5ad4720d800869d463547400c660023c841d451d0031d800869d44c90031c2560021a51d34400c70898008f22c7518d51d0060021a751ca6354731d8007518d51cf231c0c60022c869ff63547401800869d46998d4005060021a7958d51d0031d8008da1a751c651cc760021a751b251cc71ad800931f47518d51cc760024c7d1cc6354731d800869d4635474002c6
  | 6, 3, 6 => 0x21a7fd8d400c71418008c9d46c947400c760021a6354951d0031d800932366354731c2260022c869d46350014180089a1a7518d51d0060021a7518d5a54731d800869ed63547400c76002428f1d4635474018008d61a7518d51cc760021a7d98d5d0ec31d800869e56a947400c760021a8058d4e8c71ad800869d4635474001a60021a751aa635473c9800869d46356744d006
  | 6, 3, 7 => 0x236869d46354701d80086a107b1aa51d0060024c8d9d451cc70e5a3c86a1075147400c770021a6354a400c7075800869d463547470c760021a7518d565471ad8007518d51cc72640c693e3c7518d51d0031dc008f1d46350031c5060021a751b251d254018007518d5ece031c0c60021a7518d51d1b31d800869d463553400c760021a75147428c70c9800869d4635474bca56
  | 6, 3, 8 => 0x236869d46c94731d8008fdd46353f31c6b6001fd7518d400c7031a1a7518d51d002ac6b70021a7519151d0031d800869d46354731c4a60021a7518d5dd4731da1a7518d51d00360c77001d4635474000c0198006354731c6b0880c6002478da2c7518d51d80086a0d6998d51d0060021a7ed47400c70e5800869d4711a66350060021a7518d400d6115800869d4635674709f6
  | 6, 3, 9 => 0x21a7518d5b90031d800869d4635473c8c760021a7518d5190031d8008698d51d2b31c2260021a7518d51d00305800751c651d0031c0c60024a869d46214731d80087e1a635474002260024781dd451d0031d800869d4635474008660022c86a0d635474018007514731c6b0e40c60021a7518d51d002ed8008b21a751c46350060021a75147400a80ad800869d46356d400c76
  | 6, 3, 10 => 0x21a751474acc70e5800869d46354731c6860021a7518d51caf1ad80087e1a751474003960021a7518d51d00181800869fb6356b51cc760021a829e775147401800869d465d8d51d0060021a7518d5810031d800869d4635474004660023686a016353a31d800869d463547400a360021a7518d51cfe31d8008698d400831402260021a7518d51cf52e980086a037518d51d006
  | 6, 3, 11 => 0x21a7518d51cc72658008b21a7958d51d0060021a829d451d0020d800869e5635474bd0060021a7518d5ece031d8008698d51d2a4002260021a7518d5f54731d80086a167518d400c76002477518551cc71ad8008699051d0031c1f60021a7510020c500e5800869d4635524007a60021a8358d400c714180086a097518d51cc760022c869f6635473b18007d1d46354731c0c6
  | 6, 3, 12 => 0x21a7518d53cc718d800869e56350031c5060021a7518d51d00019a3c7518d51d0031c6b70021a7858d51d0031d8008698d51cc71ac2260021a635474bc970898008d98d51cc70880c60021a7d98d3b0c7141800869d451d2a400396001d4635474000c01d800869d46ed8d51cc76001d463547384c70318008fdd47198d400c760021a7518d51d002698008da1a7518d565476
  | 6, 3, 13 => 0x21a835c46350031d800869d46354731c4160021a7518d51d2f38d800869d451d2f25c396001d46c947400c70318008d9d451cc70e40c60021a7818d51d002c9800869d46357b508c76001d46d18d51cc70318008698d51d002942260021a7f5d46350031d8008b1d4635474a50060000086a10685474014008fe367518d4fcc760021a6858d51d00089800931fc63547400c76
  | 6, 3, 14 => 0x236869d4635472bd800869d4635473bcc760021a6354749500089800869d46357b3ccc760021a8418051cf531d8008fdd47098d400c760021a75147400a50e58008c98d51d0031c2260021a7518d51cb71ad800869d468547400396002367518d51cf820d8008e21a7518d51cc760022c869d463547471800869d471947400c760021a7518d4009f109800869d451cc71ac396
  | 6, 3, 15 => 0x21a6354745d00089800869d451d254003960023275147400c70e5800869d46351c31c5060021a7fd8d5dd4731d800869d46357a51cc760021a63547400cc08980091e367518551cc760021a7519b51d0031d8007518d51cf531c0c60021a7d1d46354731d800869d4635474001760022c869d46357751d8007518d51d0131c0860021a8418d51cf231d8008058d4e90031c0c6
  | 6, 4, 0 => 0x21a75191400c7141800869d463547400076001d46354739cc7031800869d46357731c5060022c869d4635473f9a3d869d463547400c770024c73147400c70e5800869d463547384c76869d4635473c8c7059c008b21a7518d51cf260023689dd46354731d800869d451d00340c760021a751a7635474018007518d565474000c60021a63547400ba089800869d4635474bcf26
  | 6, 4, 1 => 0x21a751b251d0031d800869d451d0931c39600236869d451cc70e5800869d46d18d51cc760021a7518d3c8c7141800869d4635474487760022c869d46357b381800869d4635474510060021a7518d5394731d8007518d51d002600c60022c7518d51d00215800869d451d002e83960021a7b1d463547471800869d46354748c9760021a7514745d000e58008da1a6354731c226
  | 6, 4, 2 => 0x21a6354731c2201180086a016353a400c760022c8698d51c6b089800869d4635473646b60021a75d47400c70d9800869d463547400cb60021a8058d4f90031da1a7958d51d0031c6b70021a7518d51cf731d800869d470147400c7600236869d4635472dd8008698d51d0431c226001d46354731c0c021800869d463547400c960021a7518d51d10401800869d46a9472a06b6
  | 6, 4, 3 => 0x24c8d9d46354720d800869d46350031c2760021e7518d51cc71a98007518d400500300760022c869d451c6b0e58009161a7518d508c760021a7518d58d471ad800869d451d0031c2660022c869fd7518d401800869d46c974400c760021a76dd46354731d8008b1d4635474acbd60021a7518d51cf531d800869d46350031c1e6001d463547400af031800869f063547400c76
  | 6, 4, 4 => 0x247751c46350031d80063547400c70880c60021a7518d5f147401800869d4635474004460021a60147400c7035800869d46354739cc760021a7518d40050019800869d4691474009760021a7fdc651d0031d8008698d31c6b1402260023e8d9d46354731d800869fb635474008360021a7518d565474018008b21a751c651d0060021a7514731c390118009323673d8d51cc76
  | 6, 4, 5 => 0x869d451d0031c0f600236869fe7518d31d800869d46350031c6460021a829d451cc71ad8008fdd46353f400c76001d46354720c6b031800869d46355551d2f60021a8098d51d0031d800869d47190031c506002478fdd471d0031d800869d431c6b1403960021a7518d51cff31d800869d4635474009860022c869f47518d51d800879d46354731c0c6
  | 7, 0, 0 => 0x21a7518d51d0020c8270021a751c463547400c770021a8058d51d0031c2270021a63547400c70880c70021f869d463547400c770022c869d471d8d51d0070021a751cc6354731c6b70021a7518d4e90031c50700000869d46354731c0860021a7518d51d0031c5270021a751aa6354731c6b70000075147400c70e40c600236869d46354731cbd70021a7518d51d37400c77001d463547400ec31c0c70022c869d463547400837
  | 7, 0, 1 => 0x21a751c76350031c50700236869d4635474c8c770021a7518d60147400c770021a805d451d0031c3970021a75147400c70e40c70021a7518d51d0031c4f70021a7518d5ed47400a570021a7518d615474008370000091dd461547400c760021a7518d51d124008378fe1a7518d51d2f400c780023f869d46353f400c770021a7518d51d0031c5f70021a7518d400c720c50700000869d463547400af60021a7518d5ed4731c6b7
  | 7, 0, 2 => 0x21a63547400e631c2270021a7518d51d3d400c770000087a1a7518d51cc76000008698d51d0031c2260024c751cc63547400c770021a771d46354731c6b70021a7518d51d0031c4d700231869d463547400c770021a7b1d46354740083700236869d46356751cc779321a7518d51d32400c780021a7518d400d631c5070021a7518d51d2a400c770021a7518d51d003e08370022c869d4635474009f70021a75147400c70e42f7
  | 7, 0, 3 => 0x21a781d463547400c770021a751a163547400c77001d463547400c72f40c70021a63547400c70881b7001d46398d51d0031c0c700000869d451d0031c3960021a7518d60d47400c770021a7518d51d41400c770021a7518d51d003b0c7700236869d46a98d51cc7700000869d46354720c6b691e1a7518d51d0031c6b80021a7518d51d2f31c9770021a7518d400c727c507001d463547400c703009700247869d461547400c77
  | 7, 0, 4 => 0x21a751ce63547400c770021a7b1d4635474009f70021a841d46354731c6b70021a7518d400c714048700236869d46357b51cc770021a7518d51d20400c770021a7518d51d00334c770021a7518d51d0031c9c70021a7d9d46354731c6b70021a7518d51d0031c25700000869d463547400b760021a7518d51d0031ca570021a75147400e631c3970022c869d46354740050700227869d463547400c7700236869d47318d51cc77
  | 7, 0, 5 => 0x21a7518d54947400c770021a751aa6356751d0070021a751474fd0031c3970021a7518d51d0031cba7001d46356751d0031c0c70021a7518d51d002c89770021a7518d51d17400c770021a7518d5fd47400c770021a8418d60147400c7700000869d46356b51cc76001d4635474c90031c0c70021a635474fd0031c2270021a7518d5d1003b0c770021a7518d51d25400c770021a7518d51d003acc770023f869d46354731c6b7
  | 7, 0, 6 => 0x21a751b763547398c770021a7518d51d0031cbd70021a841d463547400ba70021a7518e63547400c770021a7d98d51d003b0c770021a7518d51d0031ca77001d46a98d51d0031c0c70024c869d46354740083700000869d46a947400a860021a841d460147400c770024d869d463547400c770022c869d46358051d0070021a7518d51d0031c7f70021a7518d51d0031c097000008da1a7518d51c8360021a7518d51d0031c587
  | 7, 0, 7 => 0x21a63547400c72c82270021a7519063547400c770021a7518d51d45400c770021a7518d400c71404f70021a751bf63547400c770021a751a463547400c77001d46357b51d0031c0c7000008b21a635474002260023686a107518d51cc770021a7518d5ed47380c770021a7518d51d13400c770021a63547400c70e42270021a8418d51d003b0c77001d47318d51d0031c0c700236869f67518d51cc770023e869d463547400c77
  | 7, 0, 8 => 0x21a75147400c72c83970021a7518d51d32400c770021a7518d400c71404d70021a751d163547400c770021a81dd463547400c770021a75147400c70e4227000008b21a751474003960022c869d4635475050070022c869d463547400ec70021a865d463547400c7700000869d46356351d0060021a63547400c725c2270022c869d46354731c6b70021a7518d51d2f31c6b70023f8da1a7518d51cc770021a7518d6010031c507
  | 7, 0, 9 => 0x22c869d47398d51d0070021a7518d51d2a400f870021a7518d51d1c400c770021a7518d51d0031c9570021a7518d59d47400c770021a751b7635474008370021a7518d51d0038cc770021a75147400c725c3970021a7519563547400c770021a7f5d463547400c770021a7518d53d47400c770021a7518d51d1c31c9f70021a7519d63547400c770021b869d463547400c77000008698d400c71402260021a7518d5c147400c77
  | 7, 0, 10 => 0x1f67518d51d0031c0c70021a751cc63547400c770021a7518d51d43400c77000008b1d463547400bd60021a7518d51cf831c6b700000869ec63547400b260021a7518d51d003a4c770021a751aa63547400c770021a7518d5dd47400c770000086a0a75147400c76000007518d51d0020c0c60021a7518d6154731c6b700000869d4400c71403960021a7518d400ec31c5070021a7518d5f947400c77002458da1a7518d51cc77
  | 7, 0, 11 => 0x24d8b21a7518d51d0070021a805d4635474008370023f7518d51d0031c0c7002368b21a7518d51cc770021a7518d51d0020c0c70021a7518d51d1d400c7700236869d4635474bcc770021a7518d51d002c8a870021a7518d5ed47400c77002107518d51d0031c0c70021a7518d51d003c8c770021a7519363547400c770021a7518d58d474fd0070021a751ad63547400c770021a7518d51d0031c7770021a7b1d46354731c6b7
  | 7, 0, 12 => 0x21a7518d400c72f450700236869d46358551cc770021a7518d51d0031c8d70021a7518d51d003ecc7700250869d463547400c7786a10805d463547400c780021a771d463547400c770021a63547400c708821700000869e77518d51d0060021a7518d51d00394c770021a7518d5ed00380c77000008d9d4635473e0c760021a751b363547400c770022c869d463547400bd70021a7518d5e547400c770021a751c763532400c77
  | 7, 0, 13 => 0x236869ec7518d51cc770022f869d463547400c770021a63547400c72a02270021a841d451d32400c770022c869d4635474c900700236869d4635473e0c770021a8058d51d3a400c770021a7518d51d003988370021a7518d59d0031c9f70021a7518d60947400c770021a7518d51d0031c5970021e869d46354731c6b700000869d46354740083600225869d463547400c770021a63547400c71ac2270021a75147400c70e4347
  | 7, 0, 14 => 0x21a7518d51d0031c0070022c7518d51d0031c0c70023f869d463547400c770021a7518d4c90031c507001d4635474bd0031c0c70021a75147400c72a03970021a7518d61147400c770021a7518d51d003f4c770021a841d463547400c770021a7518d51d06400c770021a7518d51d0031c7a70022c869d46356751d0070023c7518d51d32400c770021a75147400c71ac3970021a7518d59d474bd0070021a7d9d463547400c77
  | 7, 0, 15 => 0x23f7518d51d3f400c770021a7518d51d3f4008370021a7fdd463547400c770021a751a563547400c770021a7518d55547400c770021a751bc63547400c770022c869d47318d51d0070021a7518d57d47400c770021a7518d51d0031c3870021a7518d51d0031c2470021a7518d59d0031c50700249869d463547400c770021a841d46a947400c770022c869d46a98d51d0070021a7d1d463547400c770024c869d46354731c6b7
  | 7, 1, 0 => 0x21a7518d5ed473b0c770021a7518d5ed0031c5070021a751b463547400c770021a751936350031c507001d463547400f831c0c700000869fb63547400c7600000932367518d51cc760021a751cc6350031c507002368698d51d0031c227001d46358551d0031c0c70021a751aa6350031c5070021a751b063547400c7700245869d463547400c770022c869d46357b51d0070021a7518d51d0031c9370021a7518d51d0031c197
  | 7, 1, 1 => 0x22c869d463547400c770021a7518d51d0020c2270021a7518d51d2f400c77000007518d51cc71ac0c60021a7518d51d0031c9e70023f869d471d8d400c770021a7518d51d0020c3970021a7b1d46a98d51d007001d463547400c70300870021a7add463547400c770021a751b76354731c6b7001ec7518d51d0031c0c700236869d451d0031c3970021a751a663547400c770021a7518d51d3c400c770021a7518d51d0031c017
  | 7, 1, 2 => 0x21a7518d51d0031c827869d4635474c90031c6b800000869d4635474acc760000087e1a7518d51d0060021a835d463547400c770023a8da1a7518d51cc770021a7518d51d00348c770022c869f67518d51d0070021a7518d51d0025c8370021a7518d51cc71ac6a7002478698d51d0031c2270021a7518d51d003d4c770021a7518d51d0031c1d70021a7518d51d002c88370021a75147400c70e43670024c8da1a7518d51cc77
  | 7, 1, 3 => 0x21a7d9d4635473b0c770021a7d9d46350031c5070021a7518d51d003f0c7700251869d463547400c770021a7518d61547400c770023f8b21a7518d51d0070021a805d46354731c6b70021a63547400e031c2270021a7518d51d12400c770021a7bdd463547400c770021a7518d51cc71ac0c7869d46558d51d0031c6b80021a7518d5bd47400c7700247869d451d0031c3970022c86a107518d51d00700000869d46350020c506
  | 7, 1, 4 => 0x21a7518d57547400c77869d46a98d51d0031c6b80021a7b1d463547400c770021a799d463547400c770021d869d463547400c770021a795d463547400c7700236869d46dd8d51cc770021a75147400e031c3970021a841d46350031c5070021a7518d51d003e0c778fe1a7518d51d0031c97800000869d4635474a90060021a635474e90031c2270021a7518d51d0031c327002498b21a7518d51d0070021a751c763547400af7
  | 7, 1, 5 => 0x24c7518d51d0031c0c70021a7518d51ce631c6b70021a71d8d51d0031c2270021a849d463547400c770021a7518d51cc71ac65700000869d46354731c6b60021a7518d51d38400c7700000869d4635474bc9760021a7519863547400837000008d9d46354731c0c60021a75dd451d0031c3970021a751474e90031c3970021a63547400c720c2270023f869d46350031c5070021a7518d51d0031c0870021a7518d51d0027c977
  | 7, 1, 6 => 0x869d4635474950060021a7518d51d0031c7470023686a017518d51cc770021a7514c51d0031c3970021a63547400c727c22700236869d46354731c0c7000008c9d463547400c760021a7518d51d0031c7670021a6354a51d0031c2270021a751c751d0031c3970021a7e5d463547400c770021a7518d51d0031c45700000869d463547400a560021a78dd463547400c7700000869d46858d51d0060021a75147400c720c397
  | 7, 1, 7 => 0x21c869d463547400c770021a7518d51d002a08370021a7518d4bd0031c5070021a7518d51d0031c96700000869d463547400ba6001d46dd8d51d0031c0c70021a7518d51d3f31c6b700000869d46354745d0060021a7518d51d0020c6b70021a75147400c727c397001d4635474050031c0c70021a751a66358551d00700000931cc63547400c760021a751b251d003b0c770021e869d463547400c770022c869d4635474bd007
  | 7, 1, 8 => 0x21a7b1d4635474bd0070021a7518d51d22400c770021a7518d51d00374c770022c869d463547400f870024c869d463547400c770024c869cc63547400c770021a7518d51d0020c7c700236869d463547398c7786a107518d51d0031c6b80022c869d46358551d0070021a63547400c7140227000008da1a7518d51cc760021a751474290031c3970021a841ec63547400c770022c869d46350031c50700232869d463547400c77
  | 7, 1, 9 => 0x21a7518d51d0031cad70021a7518d51d002a09f70021a751c663547400c770021a7518d51cc71ac3970021a7518d5ad47400c7700236869d46358851cc770021a779d46354740083700229869d463547400c770021a7518d6150031c5078fe1a7518d51d0031ca880021a7518d51d0031c4270023a869d463547400c77869ec7518d51d0031c1680022c869ec7518d51d0070021a7518d51d00390c770021a75147400c7140397
  | 7, 1, 10 => 0x236869d4635474008370021a7f5d47318d400c770021a7b1d46350031c507869d46a98d51d0031c2b80021a7518d51d0031c1f70021d869d46350031c5070021a7518d51cc72c86b70021a7518d59547400c770021a7518d51d0031c9470021a7518d400f831c50700000869d46354731c0460021a7518d51d0031cb170021a7518d51cc71ac227000008b21a7518d51c6b6002017518d51d0031c0c70021a7518d51d0031c6d7
  | 7, 1, 11 => 0x21a765d463547400c770021a751c263547400c770021a7d1d47318d51cc770021a8358d61547400c77000007518d51d0031c0c60021a7518d400c71404570021a751c463585400c770021a7518d51d27400c770000086a1060147400c760021a6358051d0031c22700000869d4634c71ac5060021a751b763547400c770021a7518d51d0031c9d700236869d4635474fcc770021a7518d51d01400c770021a7518d51cc725c6b7
  | 7, 1, 12 => 0x21a63547400ec31c2270021a751b263547400c7700236869d46354731c39700000869d46dd47398c76002478fdd463547400c7700247869d4635474008370024c86a1063547400c77001d463547400c70300770021a7518d51d0031c6a70021a7518d51d0031c927869d4635474bd0031c6b80021a7518051d0031c397001d57518d51d0031c0c70021a819d463547400c770021a7518d51d0031c547001d463547400e631c0c7
  | 7, 1, 13 => 0x21a7518d51d0038083700236869d46354731c9770021a75147400ec31c3970024c8b21a7518d51d0070021a63547400cd31c2270021a7518d51d31400c770021a7518d51d0031c2f700236869d46354731cb2700000869d469147400c760021a805d463547400c770021a7518d51d0031c3b70021a7518d51d0031c0c700236869d46354731c227000008da2c869d46354760000086947400c70e42260021a7518d51d0031c067
  | 7, 1, 14 => 0x21a7c5d463547400c770021a7518d51d00398c7786a107518d51d3e400c7800000869d4635674009f60021a7518d51d0031c65700000869d463547400c760021a805d46353a400c770024c869d46350031c5070021a7518d51cdc31c6b70021a7518d51d3a4008370023a8b21a7518d51d007000008da1a7518d31c5060021a7518d51d39400c77001d4635474fd0031c0c7869d46dd8d51d0031c2880021a7518d565474c9007
  | 7, 1, 15 => 0x21a751c163547400c770021a7518d51d0037cc77002367518d51d003e0c770021a7518d59d47400b270021a7518d51cc72a06b70021a841d46dd47400c770021a7518d51d0031c1b70022c869d46dd8d51d0070021a751c7635474008370021a7518d51d0031c0770021a751cb63547400c770021a751d363547400c770021a755d463547400c770021a7518d51d0031cc470021a7518d51d0031c3d70021a7518d5ed474bcc77
  | 7, 2, 0 => 0x1d463547400c725c0c70021a851d463547400c770021a75147400c72f43970021a8420163547400c770021a751b76350031c5070021a811d463547400c770021a7518d51d0027c837001d463547400c72c80c7001d463547400c70880c7000008b1d4635474000c60021a7518d62547400c7791e1a7518d51d0031c0180021a63547400c72f422700000869d463574400c760021a7518d62147400c77001d463547400c70e40c7
  | 7, 2, 1 => 0x21a751ae63547400c770022c869d4635474000c70021a635474c90031c2270021a7518d51d003a8c770021a765d46350031c5070021a7b1d4635473c8c770022c869d463547400067869d463547400c725c928000007518d400c71400c6002477518d61547400c770021a751b663547400c770021a751aa635474009770021a7518d51d3f400c7700000869d471d32400c7600247869d471d47400c770021a6418d51d0031c227
  | 7, 2, 2 => 0x236869d46354731ca870021a841d4635473d4c7700000869d46998d51d0060021a751474c90031c3970024a8da1a7518d51cc770021a7518d51d003e8c770021a7518d51d0020c50700236869d46354731c6b70021a7518d56547400c770021a6356751d0031c2270021a751a451d0031cb270021a7518d5a147400c770021b8698d51d0031c2270022c86a017518d51d0070021a7518d51d0031c2870021a7f1d463547400c77
  | 7, 2, 3 => 0x21a6357b51d0031c2270022c869d463547400e670021a7518d51d0031cb270021a751c963547400c7700000869ff63547400c7691e1a7b1d463547400c780021a7518d51d0031c1670021a7518d51d0031c227000008b21a7518d51d0060021a7318d51d0031c2270021a7518d51d0d400c770021a7518d51d0031c3970021a6a98d51d0031c2270021a7516751d0031c3970021a805d46350031c5070021a7518d400c71400c7
  | 7, 2, 4 => 0x21a7518d60147400837869d46dd8d51d0031c6b80021a7518d51cec398c770021a7518d400e631c5070021a7517b51d0031c3970021a7518d51d0031caf700000869d46350031c5060021a7519e63547400c770021a7518d5ad474c8c7700247869d46354731c6b70024c8d9d463547400c770021f869d4635474008370021a751cc51d0031c3970021a7518d51d0031c977000008f1d463547400c760021a751aa51d0031c397
  | 7, 2, 5 => 0x21a7518d51cc720c6b70021a7518d51d2b400c770021a7519863547400c770021a751b46358551cc770021a751aa63547400a8700236869d46354731cbf70021a7518d51d30400c77001d463547400c72a00c70021a7fd8d51d3f400c770021a7518d58547400c77000008698d51d0020c2260021a7518d51d3a31c6b70022c869d4635474fd007001d463547400c71ac0c70021a7518d51ce031c6b70023c869d463547400c77
  | 7, 2, 6 => 0x21a7518d51d0031c0270021a7518d51d0031cb770021a8418d51d0031c2270022c869d463547400fa700236869d46354731c0470021a635474190031c22700236869d473d8d51cc770021a7518d51d0031ca6700246869d463547400c770021a7518d4fd0031c5070021a7518d5c947400c7700000869d451d0020c3960021a7518d51d003b08370000086a0d63547400c760021a7d98d51d0031c22700000869d47118d400c76
  | 7, 2, 7 => 0x22c869d463547400227001d463547400c70300a70021a7518d51d00370c770021a7518d51d0031c3470021a841d451d0031c3970022c869d4635474003970021a751b76357b51cc770021a7d9d463547400b7700000869f6635473b0c760021a7518d51d17400e070023f8698d51d0031c2270021a7d9d451d0031c3970021a7c9d463547400c77002478da1a7518d51cc770021a7518d51d0031c0d70021a751c76354731c6b7
  | 7, 2, 8 => 0x24a869d463547400c77869d463547400c71ac6580022c869d4635474009770021a7518d51d0031c6b70021a7518d51d2f400977002367518d51d0031c0c70021a7518d51cc71ac6370021a7518d51cc71ac67700236869d463547380c770021a7518d51cc727c6b70021a63547400c70881970022c869d463547400b270023f869d451d0031c39700000869e563547400c760021a7d5d463547400c770021a7518d51d0031c217
  | 7, 2, 9 => 0x21a7518d55947400c770021a7518d61d47400c7700236869d46354731c8370021a7518d400c72c85070021a7518d5494740083700222869d463547400c770021a7518d400c7140227000008b21a7518d4005060021a7518d51d0031ca870021a829d463547400c77869d463547400e631c6b80021a7518d4350031c5070021a7518d400c714039700236869d4635474e8c770021a75147400c70e4387001d463547400c831c0c7
  | 7, 2, 10 => 0x21a7b1d463547400b270021a635474bd0031c227002477518d51d0031c0c70021a7518d51d0031c72700236869d471d8d51cc770021a829d473147400c770021a7518d51cc71ac5070021a7518d51d002f483700000869d463547470c76001d463547400c70300b70021a751aa51d0031ca8700236869d463547508c770021a7518d51d0031c7c70021a7518d51cec31c9770021a7518d400c725c5070021a7518d51d0020c7f7
  | 7, 2, 11 => 0x243869d463547400c7700236869d463547400c77001d463547400e031c0c700000869d4635473c8c760021a7518d51d324008370022c869d451d0031c39700236869d46354731c9f70021a7518d58d47400c770021a751474bd0031c3970021a7518d51d0031c0a70021a63547400c70881d70021a7518d51d29400c770024c86a0163547400c7700000869d46357751cc760021a779d463547400c770022c8698d51d0031c227
  | 7, 2, 12 => 0x1d463547400c720c0c70021a7518d51d0031c3670021a79dd47318d51d0070021a63547400f831c2270021a7518d51d0031cbf700000869d46357b380c760024e8da1a7518d51cc770021a7518d51cc71ac5f70021a7518d51d0031c4b7001d4635474e90031c0c70021a75147400d231c3970021a6358551d0031c2270021a7518d59d4740083791e1a805d463547400c780021a7518d51d0031c1470021a7518d51d00320c77
  | 7, 2, 13 => 0x7518d51d000300760021a751cf63547400c770021a751cc63547400837869d463547400c71ac2280022c869d4635474006b70022c7518d51d0031cbd70021a75147400c70e43270021a751a16358051d0070021a7b18d51d0031cb270021a7518d5dd474fcc770021a7518d51d0031c0b700236869d46354731c5070021a751aa635474008370021a7b18d51d0031c2270021a7518d6014731c6b70021a7518551d0031c397
  | 7, 2, 14 => 0x21a7518d59d474009f700000869d4635474000660022c869d463547400a870021a7518d5ed474008370021a7518d51d0031c8570021a7b1d451d0031c3970021a7518d51d23400c7700247869d463547400c77000008698d51cc71ac2260021a7518d51d2f400a870021a7518d63147400c77001d471d8d51d0031c0c70021a7518d51d0020c7770021a75147400f831c3970021a7518d51d0031c8970021a7518d51d0031c047
  | 7, 2, 15 => 0x21a7518d400c72a05070021a7518d51d000300770021a7518d51d00380c770021a7518d51d0031c3e7001d463547400c727c0c700000869d471947400c768fe1a751aa63547400c7800000869d451cc71ac3960021a7518d51cec31c6b70021a7518d400c71ac507001d46354851d0031c0c70021a805d46357b400c770021a7518d51d0031c2b70022c869d46358751d00700000869fd7518d400c76869d463547400c725c6b8
  | 7, 3, 0 => 0x21a7518d51d0031c8370021a751b751d00398c770021a7518d51d25400ec700236869d46358051cc770021a7518d51d00378c77002327518d51d003b0c770021a7518d51d2b31cbd700000869f47518d51cc760021a7518d5d547400c770021a75dd463547400c770021a79dd463547400c770021a7518d51d3a400c770021a7518d51d3e400c770021a7ed8d51d32400c770021a7518d5d147400c7786a107518d5ed47400c78
  | 7, 3, 1 => 0x24c8698d51d0031c2270021a7518d53147400c770021a7518d51d00358c770021a841d4635474008370021a751c651d3f400c770021a7edd463547400c770021a7518d51d0020c7a7000008da1a6354731c2260021a751c763547400c770021a7d9d46354740083700000869d463547400076002438b21a7518d51d007002368b21a7518d51d007001d463547400c71400c70021a7518d51d42400c770021a751c751d32400c77
  | 7, 3, 2 => 0x21a7518d51d0031c9f70024b869d463547400c770021a7518d51cc72f46b7000007518d51cc70300860021a7518d52147400c770021a7518d52947400c770021a7518d51d0031cb8700000869d46c947400c76000008da1a7514731c39600236869d4635473b0c7700236869d46350031c5070021a7518d51d0031c90700000869d46d18d51cc760023f869d4635474008370021a7518d51d003ccc770021c869d451d0031c397
  | 7, 3, 3 => 0x21a7518d58947400c7700000869d4635473d4c760021a63547400c70881f70021a7518d51d0a400c770021a7958d51d0031ca878fe1a841d463547400c780024786a1075147400c770000086a016353a400c76002478b21a7518d51d0070021a7518d51d0031cc2791e1a7518d51d0031c3980021a7518d51d0031c6370021a7518d51d0031c6770021a7518d400c71404b70024c869d451d0031c3970023f86a017518d400c77
  | 7, 3, 4 => 0x21a751a863547400c770021a7518d51d0031c5070022c869d463547400e0700247869d46350031c5070021a751bd63547400c770021a7518d51d3231c6b700000869d46355951d0060021a6dd8d51d0031c2270021a7518d57147400c77001d46358051d0031c0c70021a7518d51cc70300870021a7518d51d0031cc07869d463547400c72a06b80021a7518d51d0031c4870024e869d463547400c770021a7519a63547400c77
  | 7, 3, 5 => 0x21a7518d400e031c507869d4635474bd0031c5980021a7518d51d2f400837000008fdd46353f400c760021a751b751d0031c3970000063547400c70880c60022c869d4635474e90070021a7518d59d4731c6b70021a7518d51d0031c1070021a751956354731c6b70021a7518d53d4731c6b7
  | 8, 0, 0 => 0x8b21a7518d51d0031de1a7518d51d2f400c778fe1a7518d51d0031de1a841d463547400c77869f67518d51d0031dc00869d463547400836869d46357b51d0031de1a751cc63547400c77869d46a98d51d0031de1a7518d59d47400c77869d4635474c90031de1a7518d51d0031cbd70021a75147400c70e5a1a7518d51d003b0c770021a63547400c7089a1a7518d60147400c77
  | 8, 0, 1 => 0x869d463547400c7089c008b21a7518d51d006869d463547400c70e5e1a7518d51d3f400c77869d463547400e631dc00869d463547400c7686a017518d51d0031de1a7518d51d0031c0c7001d463547400c7031a1a751b763547400c779321a7518d51d0031dc008da1a7518d51cc760021a7518d51cc71ada1a7b1d463547400c77869d463547400f831de1a7518d61547400c77
  | 8, 0, 2 => 0x21a7518d51d0031c507869d463547400c727de1a751c763547400c77869d463547400c720de1a7518d51d3a400c77869d463547400e031de47869d463547400c778da1a7518d51d0031de1a7518d51d0031ca87869d463547400c71adc00869d46350031c506869d463547400c725de1a7518d51d0031cb27
  | 9, 0, 0 => 0x869d463547400c76
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe0381ce3980007f1f8c719000fffffffffc003fff87c0f8000fffffffffc003f0fffc00700003fe00fffc0000007fffff
  | 0, 1 => 0xfff03fe00ffffffc0007ffffffff000000fffc003fffffffff000fffe000000003f007fc00000003c000ffe0000000783f07
  | 0, 2 => 0x1c71fc7e31c6471c00078c71903ffffe1f03e00fc00007c0f8fff0001ffffffffff0fffc007fff0001ffffffffc0007fc007
  | 0, 3 => 0x1ff00000000f0003ff8000000000ffe3f00000783f07fc00001e0fc1f8e380e0738e6e3800001ce39bffc00078ffff
  | 0, 4 => 0xffffc3fff001fffc0ff803ffffff003e00001fffffffffffffffffffe000003ffc0007ffffffff0000000000003f007fc000
  | 0, 5 => 0xe38003800e39871c0f1f8c719fff03c600fffc71c7f1f8c7191c703c6001c67ffc0ff803fff03ffffe1f03e00fc0ff8000f8
  | 0, 6 => 0xfffe0000000000ff80000000003c000ffe00000f0003ff8fc00001e0fc1ff00000003f07e3800381ce39b8e380e0738e6
  | 0, 7 => 0x3ffffe1f03e00fff0f87c000fff03fffffffc0000ffffc000fffffffffffffffff007fc000fff03fe00ffffffc000000000
  | 0, 8 => 0xe38e0381ce39b8e380e0738e6e38e0381c001871c7f1f8c7191c71fc7e31c6471c701f8c00103ffffe1f03e3ffff0fffc007
  | 0, 9 => 0xfff0000000000003fff800000000fc3e000000003f007fc000000fc01ff0003f00000783f07fc00001e0fc1ff00000780007
  | 0, 10 => 0xfff0000000000003fff800000000ffc1ffffe3ffff0fffffff000fc3e00ffe3fffffffffffffff03c000ffe3ffff0fffc007
  | 0, 11 => 0x38e0381c038071c7f1f8c01903ffffe1f006071c7f1f8c7190071fc7e31c6401ffff87c0f80071fc6030063ffffffffffff
  | 0, 12 => 0xfffe000000003f007fc000000fc001f00000000f0003ff800003c00003e38e380e0700e6e38e0381ce3980e380e0738e6
  | 0, 13 => 0x1ffffffff1fe7ffffff87ffff03ffffffffffc0fc000783f0703ffffe1f03e00fc000000000000fffe1f00000e3fff8700e0
  | 0, 14 => 0x1c00001e01c07ffffffffc0fffc003c1e003ffffffff87fffffc0fc001ffc1ffffffffffffffff0000000003f03ffff83f07
  | 0, 15 => 0x1fc60000000007f078c7180001c01ff000000070078c0001c003c1e01c640000f0000718fc00001e01c1c700000783f07
  | 1, 0 => 0x1ff1fc7ff1fe7ffc7f1f8ffff1c7fffffffffc71f80e0738e61c71fc7e31c6471c0000000000001fc7e300007007f1f80701
  | 1, 1 => 0xe38e3f81c1c787fffffffc719fff1fffe3fffc0007ff800000e381c39e3e39bffc7fff8c71ffff1fc7ffffff8e07f18738e6
  | 1, 2 => 0xe00000000e01b8000000000000000000000000000000000000000000000e0007fffffffc7f91f8e039fc1f87ffffffffc71f
  | 1, 3 => 0xe3800000000000000000000000000000000000000e071fc603e07b8e000e0038e6e000001e0fc1f80380e0738e6
  | 1, 4 => 0x3800000000e00000000e39b800000003806000000000e38071c701f8f8e1e3800001ce39800380e0738e6
  | 1, 5 => 0xe0001ce380003800070000e00e0001ce01871f8f1870719038e0381c0383fff8007fffff000e0381ce398003800070000
  | 1, 6 => 0xe00e03800e01800380e0000001c7e039e31c678e380e070006000e0381ce39800380e00000000000000000038038000738e6
  | 1, 7 => 0xe38000000e01b8e07f1f8c719e38000000000000380e0738e0e00e0381ce01800380e070000e00e03800e39800380e0038e0
  | 1, 8 => 0xe38e0381ce39b8e380e070000e38e03800e01b8e380e000000e38e0001ce3838e3800070000e38000000e39b8e00000038e0
  | 1, 9 => 0xff8e0381cff9ffff80f8738e7fffe039fffffffff80e0738e6e38e0381cfffb8ff80e07f8fefffe0381cffff8e3fffffffff
  | 1, 10 => 0x3ffffe1fe3e3ffff0ffff8e7fffe0381ce39b8e3f0f8738e6e3ffc3e1fe39bfff8ff873ffffffe0381ce39bfff8ff803fff
  | 1, 11 => 0x38fffff87f8fee3fe0381ce39b8fffff87c0f8e38fc381fe3980fffff87c0f8
  | 1, 12 => 0x1e0fc1c0000007800000000000000000000000000000e00000000fc180fff0f87ff000000001e0fc1c000000003f00
  | 1, 13 => 0xfc00001e0001c003fffffffff0000001e0fc1c0000000000000000000000000000000783f00e000001e0e0180fc0fff800f8
  | 1, 14 => 0x1e0fc038000007838060000001e00003800000003f06000000000fc0380000000380600000000000000fc00007c0f8
  | 1, 15 => 0xfc00001e00003f00000003806fc00000000003f00000780000fc0000000fc03f00000003806fc0fffe1f03e3f00000000000
  | 2, 0 => 0x3fe000003ffc0007ffffffff0001e0fc1ff00000783ffffc70001e3fc7fffc000783ffffc0fffffffffff00000783f07
  | 2, 1 => 0x1c71fc7e31c6471c7f1f8ff19ffffc3ffffc1fffc000783f07ffffc3fff001fffc0fff83ffffff0001e0fc1fffc0ff803fff
  | 2, 2 => 0xe38e0381cff9b8e380e0738e6e38e0381ce39b8e380e0738e6000000000ff83f1c7f1f8ff1ffc70001e0fc1ff1c7f1f8c719
  | 2, 3 => 0xe38e0381ce39b8e380e0738e6000e001fc0003f00000783fe7fc00001e0fc1ff00000783f07e00000000e39bf00000783f07
  | 2, 4 => 0xfc0e039e0fc1ff00000783f07e38e0381ce39b8e380e0738e6000e038000003f038007f3f07fc00001e0fc1f8e380e7f38e6
  | 2, 5 => 0xff8e039fcff9ffe380e0738e6ff80001e0ff9ffe380e073fe6ff80001e0fc1ffe380e0738e6ff800000000038e380e073fe6
  | 2, 6 => 0xe383ffc00f800007fff0001fffffc0000007fc000000fffffffffc0000000000000000000000000000000000000
  | 2, 7 => 0xf000000000003c000fc000000f00038e0fff03c1ff001c0000f00000000000000000000000000003f00
  | 2, 8 => 0x3c000ffe00000f000000000003c00000000000000038e00000000000000000000003f00000000000e380003f0fffc007
  | 2, 9 => 0x3ffffe1fffe00fffff87c0f803ffffe1f03e3ffc0ff803ffffff03fe00ffffffc0f07ffffffff0001fffffc003fffffffff
  | 2, 10 => 0xe38e0381ce398003800070000e0003c000fff80000f0003ff800003c000ffe071c7f1f8fff91c71fc7e31c6471c7f1f8c719
  | 2, 11 => 0xe38e3f81ce39b8e380e0738e6000e3f80000000038f0073ff800003c000ffe38e380e073fe6e38e0381ce39b8e380e0738e6
  | 2, 12 => 0xe38e3f81cfffb8e380e0738e6e3803c000ffe38e380e073fe6e38e0381ce39b8e0000000000000e3f800ffe00000f0003ff8
  | 2, 13 => 0x3c1e0ffe00000f0003ff800003c000ffe3f00000783fe7fc00001e0fc1ff00000783f07fc00001e0fc1c000000780000
  | 2, 14 => 0xfc00001e0fc1ff000000038e6fc000000000000000f0003ff800003c000ffe3f000f0783f07fc00001e0fc1c0000f0000000
  | 2, 15 => 0x3fe38fe7f3fffff80001e0fc1ffe380e0738e6fc003c1e0fffff00000783f07fc003c000ffe3f00000783fe7
  | 3, 0 => 0xe0001c00000000ff803fff0000000000000003f00000000000fc01e00000003f00070000ffffc0000fffc003f00000000
  | 3, 1 => 0xfff0001fffffc003fffffffff000fc01ff0000003f000000000000001e000000038000700000000000000000000000780000
  | 3, 2 => 0x1c71fc7e31c6471fff1f8c71903fffffff03e00fffff87c0f8ffffc3fff001fffff0fffc007000fc3fff0003ffff007fffff
  | 3, 3 => 0xfc381c0000003f0e000000000fc01ffe380003f007fc000000fc01ff0003803f007ff806000fc01ff000071fff1ffc719
  | 3, 4 => 0xe38e0381ce39b8e380e0738e6e380000000000003f0e7fc000000fc01ff00038e3f0e0738e6e38fc381ce39b8e380e0738e6
  | 3, 5 => 0xfc00001e0fc1c003f00000000000fc01fffc00003f007fc000000fc01ff00038e3f0e7ff8e6e38fc381ce39b8e3f007fc000
  | 3, 6 => 0xfc0fc01fffc1ff03f007fc000fc00001e0fc1ff00000783f07fc00000000000003f007fc000000fc01ff0003f03f00783f07
  | 3, 7 => 0xffc000ffe00000f0003ff8000ffc0000003fe3f0e7fffe7ff80001e0fc1ffe380e0738e6000fc39ff00038e3f0e0738e6
  | 3, 8 => 0xffc1ffffe0003f007fc000000e0001ce3800000f0003ff8000e0001ce380000000000000000ffc1ff0000003f007fc000
  | 3, 9 => 0x380e0000000000001fffffc000000000000fc0ffc1fffffff00000783f07e38fff9fffffb8e380e0738e6
  | 3, 10 => 0xffffffe00ffffffc0ff803fff000fffffffffc003fff800000000fc000000000000f000000000003c000000000380e000000
  | 3, 11 => 0xfffe00000071fffff8c7191c71fc7e31c640fffff87c0f803ffffe1f03e0003fff87c000fffffffff001fffff0fffc007
  | 3, 12 => 0xe38e0381ce39b8e0000000000000fffe1c0000003fff800000000fffe00e380003fff800000000fffe000003803fff803806
  | 3, 13 => 0xfffe00fc00003fff800000000fffe0000038e3fff8738e6e38fffe0000038e3f0e0738e6e38e0381ce39b8e0000003806
  | 3, 14 => 0xff8e0381ce39bf03ffff83f07fc0fffe000003f00000783f07fc0e03800e01bf00000000000000ffffe00000003fff800000
  | 3, 15 => 0xfffe0000000000f0003ff800003c000ffe0000000000000000fffe000000003fff800000ff8fffffcff9ffe0000783f07
  | 4, 0 => 0x3f03ffff83ffffc00001e0fc1f8e3fff873ffee38e0381ce398003fff870000000fffe00ffe0003fff800000
  | 4, 1 => 0xfffe000000003fff870000000fffe000000003f007fc000000fc39ff0000003f007fc0000000001e0000000380e070000
  | 4, 2 => 0xfc01ff00000000f0003ff80000000000003f03fffffff07fc00001e0fc1f8e3ffffff8e6e38e0381ce398003fffffc000
  | 4, 3 => 0xfff1fc7e31c67ffffff87c0f8ffffc3fff001fffc0ff803ffffff0001ffffffffc000000000000ffffffffe0003fff800000
  | 4, 4 => 0xfffe0001c0003ffc0000038e6fff000000e383ffc000000000fff0000000003ffc000003806fff0000000003ffc000000000
  | 4, 5 => 0xfff000000fc03ffc000000000fff0000000003fff80e0738e6fffe0381c0003fff80e003806fffe038000003fff8000738e0
  | 4, 6 => 0xfffe0381cff9bffc000783f07fff0001e00003ffc000003806fff0000000003ffc000000000fff0001e00003ffc000000000
  | 4, 7 => 0xfff03c000ffe3ffc0f0000000fff000000e383ffc000000000fff0000000003fff80e7f3fe7fffe0381ce39bffc000783fe7
  | 4, 8 => 0xffffc01ff0003ffff00000000fff03c1e0ffffffc000783f07fffe3f81cfffbfff80e0738e6fffe0001c0003ffc0f0003ffe
  | 4, 9 => 0xffffffe000003fffffff83f07ffffffe1ce39bffffff800000fffffc1ffffe3ffff007fff07ffffc39ffe39bffff0e0738e6
  | 4, 10 => 0xfffffffff0003ffffff803ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60582c6198000360b0430900049506d25a800125402406800024daa4491c000902a9000700000da0049140000001b492a
  | 0, 1 => 0x24900da00db549240001b6dba2490000009240001b76bb5b6f0006dda804914001b403b492a00049d0496da0000922b91b07
  | 0, 2 => 0xc30d83c31c6430c00050c51801b49501b03e006c00006c0b86db0001369249248902ed800749200017f24a92480004d8002
  | 0, 3 => 0x49200017f24a8925274127ff8249000049b6e1b00922f93f076c0000164b4098618160f38e661800003ca288b2c00050e598
  | 0, 4 => 0x924242ea4001e49003f801245924002e000015b6db76ffffff6db6ddb92db55b6c0005fedba6db0001129241249b407fc92a
  | 0, 5 => 0xa28007800c31071c0a1d0c71934d0286009a445143e1b0471914502860018449b409d0024d002d4b740903e00b409d0000d0
  | 0, 6 => 0x9246ffe8049164900bf8012452494bd049ffe09240b40036d0b40248ae4fc1ed00022803605e3800783ce39a8a181e0b38e6
  | 0, 7 => 0x36d9741b01a00da409048000fff02ff7fffff6d80bfdfdb6fb6d6ffeedfffedb5bc93b6dbab6d02fe00db56db4089002490
  | 0, 8 => 0xe38a07834c31b0c381e0f1866c30a02834001871c5a1e086111861d87c30c24618501e0800103f92741203412da4094d8002
  | 0, 9 => 0xdb69025120002493f7fa01245924b42e80001524bf407fc92a492b401b6000bf00922e93607d80248be46c1f600902e90007
  | 0, 10 => 0xfff9225129242492dbfa012456dbb6d1b6db4bffed0bffedbfb6db42ec9b6f76dbf7fffdb6fdb6d9f55b6da36dad0bed8007
  | 0, 11 => 0x38c07018038061c7c1e0c0190379b2413006031c6c150c5180071f86c30c6401d6d502c0780071b04030063ffedbfedb6d7
  | 0, 12 => 0x24db7400010124b6405fc92a012d9001b00a09252d4126df80094b500903e30e381e0f00e6638c0703ca3880e381e0f18e6
  | 0, 13 => 0xffdb755b17e09ff6dd06e4f803ffffeff6ffc0fedabbd9b9703fdb741b03e00fe489048090036db741b01a00f36dd0600e0
  | 0, 14 => 0x1c00483c01c076fffdfefc0ffd896f5bad03fedff6ff86f6fdb52d98a1bd8b5bff6dd5fedfa6ff9225129241b936dd592d42
  | 0, 15 => 0x1041f8680080430c7e070c7184921d01ff24a820874070c1081c10f83c11c641042e0104718dc0248be41c1c700922f91f07
  | 1, 0 => 0x1df1f87db1ee4f3c7e1f0e7991c77fdfef7dfc71dc974b9c761c71f87c31c6471c4814084101861f87c30c247107e1f00701
  | 1, 1 => 0xc71aba8751c787de7e9f4c719bef1fffc3df764907ffa01245aaa1d79c3c73279c7ebf0c71d7df1f87ffbeedc707e1af2aa3
  | 1, 2 => 0xe00200824e01b8000000020008002008004011000800090802200000000e0007ff7fdf6c7f91f8c4f3d81f877defebfdc71f
  | 1, 3 => 0x208405008e3808200000020800004050004100001000020820e073b0c27e07b8a081e0938c6e00248ae4ec1f8018160b3866
  | 1, 4 => 0x4108000100000003800000000e0860582ce39b80181609384660860502ce388e39515e2b8e161840503ce3888218160b38e6
  | 1, 5 => 0x618e0503ce3890438140f1862e10e0083ce0995578a18f0e33438e0703c2389b6f8005fedba410e0583c61990438000f0822
  | 1, 6 => 0xe20e07824e11b08381e0918468e3e0794355730c381e0d1046820e0782c619a08381e00104482080200000038638160f38e6
  | 1, 7 => 0xe38a02834e21b8e2368b46389e3880201082038e381e0f38e6e30e0783ce19b0c381e0f1866e28e0782ce39a8a381e0238e4
  | 1, 8 => 0xe38e0783ce39b8e381e0f38e6e38e07834e31b8e381e0430c4e38e0703ce38b8e38080f28a2e38e0783ce39b8e301c0638e0
  | 1, 9 => 0xf78e0fa3cfb9fcf381f8f38e7efbe0797ff7fbbef81e4fbcf6e79e0787df7fb8ef81e0ff8fee79e0783cf3db8e3b7ebf7bef
  | 1, 10 => 0x23fdb741be3e3efbd1fefb8e7fbef07d3ee39bcf3d1faf38e7e3ef07c3ee39bdf78bf8f3ef7f7de27c3cf3dadb78bf8036d5
  | 1, 11 => 0x240000000900000002000120000000004024038ffedf0ff8fee3ff27c3ee3db8ff6dd06e0f8e3af9783fe3b90ffedd0fc8fa
  | 1, 12 => 0x480248be46c1d2009007909024800001000000000900200000e40208864fc189da42914bf00240248ae4fc1c900020103f00
  | 1, 13 => 0xd80248ba4481e401b76bb5b6f900248ae46c1e400922a012059000000000001b00920793f02e802409e4e4192b499d7909d2
  | 1, 14 => 0xfc0248be4fc1fe00922f93b07d80248be46c1fd00922b93f07b40248ac0fc17c00922a93a07d00248aa4681e46c922a6d2bd
  | 1, 15 => 0xfc0248be4fc1ff00922e93e07fc0248b80d817f00900792d02fc0008140fc03f00802493c06fc049510991a3f00000402400
  | 2, 0 => 0x92426fe804917f6c922ffffbffdb248bf6fe5ff24922fb7fbffc3248be7fc7ff24922f93f97fc06ddbedfdbff00922f93f07
  | 2, 1 => 0x9c73f8fc35c74f1c7e1f0ff19ff6b4aff6fc1ffdad2bfdbf07db6b4afb6481ffb49bff93fd7fed26afe4fe5edb49bfa036d5
  | 2, 2 => 0xe78e0f87cff9b9e381e0f3ce6e38e0f83ceb9b8e381e1f39e624840d048ff83f1cfe3f9ff1ffc7368fe6fc5ff1c7e1f0e719
  | 2, 3 => 0xeb8e0793ce39b8e391e2f38e6490e401fc248bf21936fb3fe7fc8248be4fe1ff01936f93f47f0864daaceb9ff01922fb3f27
  | 2, 4 => 0xfe0e4fbe4fd1ff8292af93f07f38e4fabceb9fce381e0f38e6920e4fa804917f43922ff3f27fd0a48bf4fc1fae391e7f39e6
  | 2, 5 => 0xff8e4fbfcff9ffe393eef3ee7ff8e4fbfcff9ffe383e5f3fe6ff8a4abf4fe1ffe381e4f3ce6ff88021109203de393ebf3fe7
  | 2, 6 => 0x208495049e7a249124b92492d6db49017fb6e92492405fc92a0006ddaed6dbc0012401249280000000000000001240000000
  | 2, 7 => 0x24902000092400012f4125b682404bd040fd008212f4023ae04924bd13649080012f40012400000200000000901260127f28
  | 2, 8 => 0x2494bd049ffe09252f4127ff82494bd000db409252d4127df82494b0049b6e09240a0103f90249425008f3c0924982a92497
  | 2, 9 => 0x27fdbf45bffe09ff6dd06e4f803fdb745b27e2db52ff927ffdb6d02fe00db55b6d2f45ffffa6db02017fb6e8925bf6bb7fff
  | 2, 10 => 0xe38e9783ce399043a401f492ae496bd86dfffa925af6127ffc6496bd06dffe8f3d7f5f2fff93cf1f87c39e6471d7e1f2cf39
  | 2, 11 => 0xe38ebf83ceb9b8e389e0f38e6820ebf8004911967af41f7ffa659cbd059ffe39e3a7e1f7feee38e9787de7bb8e381e0f38e6
  | 2, 12 => 0xe79ebf87dfffb9e7ade1f7dfee79cbf059ffe39e78be1f3ff6e79e2783cf3db9e6088042490a69ebf849fff29a72fc127ff8
  | 2, 13 => 0x6c96fd1edffe9b252f4527ff82496fd0c9ffe3f21b76fb7feffc06d8bedfcbff00922f93f07fc06d8be4fc1d201b407b492a
  | 2, 14 => 0xfc9268be4fe5ff258964b3cf6fc90201009242d25bf6b27ffdb494bd049ffe3f01bf6f93f47fc0268be4fc1e401bf6a01245
  | 2, 15 => 0x9000000003fe7bfeff7fffff9a6abf4fe5ffe789e4f3cf6fc96fdbedfffff25be2fb7fbffc94bd149ffe3f259b6fb3ff7
  | 3, 0 => 0x492f0013e208924a436c492454929001120000003f40324928480fd01e42409043f402f0822249fd00809240003f40200000
  | 3, 1 => 0x6db90017fb6e924bf76ffdb6f492fd01ff24a924bf40648000492fd01ff24a924be405fc92a492d9015b24a124ad007d8902
  | 3, 2 => 0x5d79f87d31c6471ffe1f0c7194bfff75ff27e92ff6dd46c0f8db6fd2fff24bf6dad0bed8007db6fd2fff24bdb6ff407fedba
  | 3, 3 => 0xc30fd78bc619a083f5e20104469afd51ffe7a9a6bf407fe9aa492fd51ff65aba4bf427ff92ec92fd09ff64b975ffe1ffcf3b
  | 3, 4 => 0xebaf9797fe7bbaebc1e4fb8e6eba90211282032cbf5e7fd96ecb2fd21ff24ab8e3f5e3f79eee38fd78bce39b8e3c1e0f38e6
  | 3, 5 => 0xfc0b48be4fc1e403f62a012056d2fd81fffca9b4bf407fed2a492fd81ff6cabaebf5e7ff9eeebafd79bee39baebf487fe9aa
  | 3, 6 => 0xfd2fd8bfffcbff4bf407fed2afd2fd8bfffcbff4ad22fdbf07fd2900112900364bf62ffdb2fd92fd01ff24abf03f62f93f07
  | 3, 7 => 0x249ffd0c9ffe09276f4127ff8000ffd0804903febf7effffefffab4abf6fe1ffebc1e4fbce6db2fdfbff6dbfce3f7eaf3ae7
  | 3, 8 => 0x6dbffd1ffffe9b6ffc07fedba6dbfb517ff7e9b6f6f456fff86dbf2513ef3c9b6e48044a490492ffd1ff6da924bfc07fc92a
  | 3, 9 => 0x924b6ae804816493c9f00104492492246d24aa492489000000fdbffdbfffffff6eda2fdbf97efbfff9fffffbbefc9e4fbcf6
  | 3, 10 => 0xb6dfffe80db56db64bf8036d5924fffeed6dbe493fffa01245924ff24800002493fffa01245924dbf4004902493dbfa01245
  | 3, 11 => 0xd24fffea4691e79fffff0d75d9e79fa7c31c664fffffa6d2fd93fdb741b03e24dbfffa6d26ddb6ffffb6491f6dad8bed8007
  | 3, 12 => 0xf3cf27c3ce39bcf2489042080d34fffebc699f4d3fffa41245b2cfffe88eb96cb3fffa032c5924fffe886997c93fffa93a47
  | 3, 13 => 0xb64fffec0fd16d93fffa03645924fffec06d17cf3fffaf3ae7f3cfffe90cb17cf3fdf2f38e6f3cf6febceb9fcf2dabad3a87
  | 3, 14 => 0xffcf27d3cf39bf93ffff93f47fe4ffff80d917f92dabf93f07fe4f27d24f11bf92489402400da4ffffe46d1f693fffe01245
  | 3, 15 => 0xb6dfffe80db56db7fffb27ffdb6ddbf449ffe2db6489002490924fffec96db6493fffa01245ffcfffffcff9fff2dabfd3f87
  | 4, 0 => 0xdb69225120003fb7ffffb7ffffedb6afe4fe5fdf7fffbf7ffff7df27c3cf3db4d3fffbf5b6fb6dfffec9fff6db7fffb27ffd
  | 4, 1 => 0xdb6ffffdb6db76dbfffef9a67db6ffff9249176dbfebffdb2fdb6ff7dff65bb6dbfc97fc92adb6b6aff66c1f6dbc9f4f9866
  | 4, 2 => 0xfffff25ffb6ebfff6fd56fff8fff9225129243fdbfffffff6fff6b6aff6fc1fefbffffffbeffbef27d3ee39b6dbfffffdb6f
  | 4, 3 => 0xfff9fa7d39e67fff6dd46e4f8fffb62fb6925fffe4bfc4b6d5fff92257fb6ebffe48944a490fffffffffffffffffffe4b6d5
  | 4, 4 => 0xffff2253eb2cbfffc9f4fbcf6fffd2751af3c3fff49d44b4d0fffd2251ab2c3ffec8b4dbc96fffb22d12d253ffec894dac92
  | 4, 5 => 0xfff92a552fe43ffe4a944b690fff922552b643fffc9f4fbcf6ffff27d3ef3dbfffc9f4dbcd6ffff27d12d353fffc9d4fbcf2
  | 4, 6 => 0xffff2fd7effdbffedabfdbf97fffb6aff6fe5fffedabedbe97fffb6afb6fa5fffedabe4b695fffb625f6b64bffed8964a490
  | 4, 7 => 0xfffdbf55bffe3fff6fd44b6d0fffdb755bf7e3fff6c956edb8fffdb25129243fffdbfffbff7ffff6ffbefbdffffdbfffbff7
  | 4, 8 => 0xfffff25ffb6ebffffc964a490fffffffffffffffffebffffbfffffbfd7ffffbfffedf5ffdfeffffb257fb6ebfffeff5ffffe
  | 4, 9 => 0xfffffffdbfff7fffffffdbfd7fffffffbefbdfffffffe4b6d5ffffff5ffffebffffebffffbffffff7dfff7fbffffdf6fbcf6
  | 4, 10 => 0xffffffffffffffffffff6fffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 594 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 594 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 18 576 = true)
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
private theorem wjoin_384_594 : ∀ i, 384 ≤ i → i < 594 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_594 : ∀ i, 0 ≤ i → i < 594 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_594
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 594 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_594 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 594 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 7 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 3 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 163 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 163 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 163 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 163 → Z 5 i = true := z5_m2_0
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
private theorem z6_c34 : span (Z 6) 31 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1119 → Z 6 i = true := span_ok z6_c34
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1119 → Z 6 i = true := range_split z6_m0_16 z6_b34
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1119 → Z 6 i = true := range_split z6_m4_0 z6_m1_8
private theorem z6 : ∀ i, 0 ≤ i → i < 1119 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 27 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 859 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 859 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 859 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 859 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 859 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744009233463296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009233463296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744009233463296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114035__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (11 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114035__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744009233463296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744009233463296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114035__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114035__k11

theorem PEqualNP.Outside.V_meta_114035__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365731564563350440967410953486336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114035__k11.Seven.upper, PEqualNP.Outside.V_meta_114035__k11.Seven.lower⟩
