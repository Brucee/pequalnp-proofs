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

namespace PEqualNP.Outside.V_meta_113241__k11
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
def goal_63 : Nat := 0xffffeea0fc000000ffffeea0fc000000ffffeea0fc000000ffffeea0fc000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (7, 39), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 48), (33, 37), (33, 41), (33, 49), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 52), (38, 39), (38, 46), (38, 54), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [5, 7, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44]
def r2sG : List Nat := [37, 39, 41, 26, 42, 27, 43, 28, 29, 45, 30, 46, 31, 47, 48, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 26, 28, 56, 27, 29, 57, 48, 37, 41, 49, 42, 50, 39, 43, 51, 37, 52, 39, 46, 54, 41, 42, 56, 45, 46, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [25452230613552, 25396731259164, 16682075560490, 38672525829417, 38547754064933, 16600789556250, 38581944723760, 38590669462057, 25478386690588, 25477999502640, 41846254672426, 25353781915676, 38582113344549, 27552956166170, 27677359613212, 27638502270249, 48542461012517, 48477885771802, 27552805561628, 27651253869616]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 121
  | 6 => 1261
  | 7 => 902
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe92556e7cf6357529b5ce3f8998f759587da05064ff94f35
  | 5, 0 => 0x7659f05b75911177754c60f37477ff1070098a8b6ea3427864be07b6641402c76397e6a162531cc85fd9e9c25fa488a95e56b7345d8b86d65c37d74458344f8957bccbeb5526ebc8515079bc4f29cdb14e4fa5914a879aa748ea7d82474f3221460bd1c64291572e418de9ad3e400e993ddb701d3b2872a13b0adc883aacdafb35cd7e0b35bb1c2e31b5e3ce30202cf62ff224112a25f61d27d74021214bbc94210111c11fe7f6c91fcacef91fc611111f44884e1f139f521932d761145dcb03137abb8d11d2a6140f1c85250eef54830c3635040c0a7b060a91f6ac09eeb55a09783828062a347b0524cb0404b3680f0394f2be0300865902512b980208b0e3
  | 5, 1 => 0xfe762c60fe42249cfcbe428af98957b0f90af676f2f4bb6af2f2f485f2f2dc26efbb0b16ef8bfb7ce8054e1be727e803e2ec10e5e2b4f8a8e1528627ddfb9bfedabc1bc7d769ce4bd75bc975d685fb20d5ea9b37d156ae94d06ec6e9d044ec4dce208c75cd217ba3ca18c020c916fdd0c50eb80fc3158424bf3463cebe72e73fbcc6d318bbbbd2deb7d3f60eb68ffeabb0b68054af500badad58c121ab732be0aa87f783a95b701ca905a175a84ab352a38cbafea20f5a8da0a58d469638524995f26da195e98a6693fb258a925d53118c7bdfd8854bb0b083ac1cfc826868957ee4b7c8
  | 6, 0 => 0xce0e7820ce094770cb26ec30bed97cd0be3ffc30ba0a2210b9a8fd50b9658c30b38ebe60b3716a109d6c38109d3a31009534d29094735c209308a8508df58de08d010fd08cea77508896db00885999c0846951a0730c5e9072c380e06fc084b06c56c7d06b2503006b19df906aa83e806a0f18c0625450a05d1bf9105d132ca05c3a14205929b2f0591e87b0578b830055c00da053de0eb04d91b35049ea0660425e619041fddb2041ed5b40411e618033acba0032c26c10328857a028e06ff0276de4e0268e32c025e5084025da04a01d1a7a201cfc98501b0da2c01b052b5015e878b00d2cec200847360008406df0083fc0b0081e9510044de7a00094a57
  | 6, 1 => 0x18f7901a18f74e6218a57000184038d518206c8b17febdff17b577ad17a4fc3a178dd166172c9edc16e7c4d316e6d74716c82cb9169a44a5167e16f31631d04915f582e615c7d8c515ad4233159eeed11584d33a15231f5a14b67c2e148964fb14800fa2147ca2171478c2a51388ab8e130cc59b1300680312f56ad9125720661252992811912a05117c6c9f11647fb011304a0f10c2d2d710b4450410b0d6d4108d6dfb107ccc2b1065cf8310583fa81045747f103ea61810306e62100d1aec0f78671a0f7157fb0f6b3a320f6adb3d0f3e842d0f1d4f220f1a6ba10ec97f570e62efad0e38b01a0ddbb0630dd920b80dc9ed240d8980780d4d0ee80ce5d9e6
  | 6, 2 => 0x25826ef3257f8c19256163b2250324b124d092db247d35e9243361de23df3e7a23b8b18123b7c92e23844d1823708f7423657fba235f77532332c8b522ff1e5d22fc112422e375f822cbf1f5227d76022253b8b02251ff6821f09a2a21c625b8215bed4a20f75b5a209e212c20232cb22012dee12001fb171ffca32d1fddb2491fc1d7dc1faaa9621fa9db7a1f87832b1f84781b1f64287e1ef4fbe41eac8e6b1e19118e1d5b138f1ca879d21c72435c1c7200081c1b380d1c1389a81ade1e521ab036231a8473661a7543dd1a749d371a6b01df1a04909619f39cb519c2bfe619801457195fc4ba1939724f1932d761190f85b21904cbc71903006a18ff53d0
  | 6, 3 => 0x3255c253321213ce315a4b08315627e83146f45730f2750030edaa9e30cbe07c306858f4305a5ddd3058c065302c86de2f7dafa62f7c77152f5ab2ba2f3f17542ed712c62e672da42e63948d2e5ce8c32e4760012e4278472e2738662dd3b0c72d7c113b2d15b2c82cd4fb9f2c6fcbe02c4ad57d2c3046c52bdc6d1a2bce28e12ba593ef2b2d316e2b0586a02ae09e972abb28ac2a9e467e2a6c60c92a5e4fbe2a25a11829e98c4a2988b0dc2986c81e293ab39029136dc028be973528b1ed9b28752437286fd6452860e3f22849e90d2822d4a227e052b627b20afd27581f012703204026d994be26b7adad269a6d5e2686b2d4265f084e264d853d262c23dc
  | 6, 4 => 0x3e8f91103e7307f63e5889e93e3495853e2197f13e1787fc3d9d43143d0964093ce31c9c3c9b23ae3c998df33c0eb80e3beae5fe3b5429933b4ee8fa3b1b117c3ae911df3ae7d0a73ae588ec3ae393553ad0183e3a3ec4f939efcfc439d94ba639d5d0ac3882791f383c03dd381b167137afc7eb37866f113738c8fc37334e0e372ec033372947ae370d76eb36f346ac36a75b3736a04e4a35bd60913582136a356243c9355a3f8f353ea5f834ecdbd434cd8b4b34c87da2348b3214344a042034477e94343038db33cadee933a554dc3399ddb3336f1c143335b1f23334e2be333277b3332e550833292e0733201ef3331d4d4f331a168c32cb4ea932b211fe
  | 6, 5 => 0x4dddbd3a4da210a14d5425494d4ed8184d0522bd4cf673834ce105324c90df3d4c0777b84be88e4d4bc75c214b9a13a24b86fea84b367c5a4b31b3d74b1d9a554aef72714ae52d904a811f3f4a5bf59449d4a19249aa6efd49363034491b744b490a157348dc2ce348d5c2c74827a5e447b6759a479c8220479bd6974768e364476695b34760095c475d3b6c475281cd46e95f6c46c276fb46ade5e545c07746455665ca44a77b0d44a080a444920245447fdc734471ded4444ca6ac43f18ef842bb22d842ba73a242afd5434182f41341676f024158d7a8411f39114114ea4140bba6ab40af2504407f84da4018fc263f7dbf8b3f6dc2573f4d2ac13ef81979
  | 6, 6 => 0x5b419de15b0f21b05b0b3b045b0306465af6aeb75abdb0d15aae4c025aaab28c5a9fccc95a4a35135a3ab9d0598f40cb592bda1e5918e547591381dd58c3bd3f58732acb584542ad57d2d9175799dad3577015745742853b5733760b5717daa556cf1f1956b8adc256afd6175672e7af5626864455b48776557ba261550abdec54d31b005485cacc546fa0ed5448f6175415a57f53d9e845539b2a7152f41fe152e5fe1d52d83cd9529fba645290449e5205b3f851d9883e51c3ae41511376e151042cd050f3d63550c3a0645048999650222280501631724fdd36e14fbb12c84fa863c04fa25b594f6cd6a04f4337e44ebb874b4ea54b154e24dc4f4def34be
  | 6, 7 => 0x679aee0e6734239e671e27a766d0fe6c6659dae1664c1a9c6632b3ca662d86e86628f90d65d63a9a65ccf43a65acf1296581a1616564cbee65471c3365382343652973c364dfbe9564cf1649649790ec648dba396486675a64678459643bdc2a6403955063f4179363cc1f8063b5c28c63a95cdc63a192d26371a4396354f8426343286f62d751786269df1162697a54624a9f34624a6bf4615ffae8614757af61313ef8612fbfda60cd62da60bfcbf3604a91e85ff46bb55ff120485fce5da45fc9a70c5fb4ab965f686caa5f472e985e4ce12b5df0df425de3ef3e5dc0b3195d9d2f0e5d06d9565c7be4695c6f92b05c22b63d5c2041e55bd17a025b95b021
  | 6, 8 => 0x76178598760d33a87601fb9d75f1962675ebc90875e3984675b1bfe57546442574fd45bd749da263749bc67a74207a3273aa2f2d73a01f72737d9e1e733edaf172870d327237ac4e722597be7206a3bd7202062f71642a39715b5fcd71482fdc70e8ab197094df4c70778bd6704b9525701b844b6fc8760f6fa29ee66f8047b06f511f086f0038e16ea524106e75901b6e67fb316e3f9ba66d327b946cba84516c81ad396c6352d66c57425e6c138ede6c08eb346bdd55766bb1c1956b6be00d6b00f3086ae811116a937e0a6a7784b66a77798b6a5b304c69ecb1ed69d1a48669c6c71a69b1d897695fe4d2692d3cc668d60ea468d3848068b085336814ae6b
  | 6, 9 => 0x833ea1778338e4aa832abff283013f3182e5648582b5cbb582b13dda82435bd381f8d22381f7e2f181e036f78193a21c818f83b581831c858115ff0681049d6f81029ce380d625bd80cad57e809fa5f5808bda1d804b21bb802683fb801533007f4fc0ba7f26fb997e9d8cbd7e685c9b7e2258b27de4a6ad7dce46727dad8b947d36d36a7cef36237cd6dda47c696c817c3def1e7c1ffd6f7c1be95c7aecbf2a7ae098ff7acce3327aa4dedb7a9eb5eb7a808d847a3223ef7a2ddffc79fd4a7279dcfad579baccb279715e3679283445791436eb78eaae9c78c8c111788e6d49784b952477c9e2ae77c33c6177b8fdbf779a4025775fc3917730f7cf76e3448f
  | 6, 10 => 0x8eed27798ebfe1518ead54228e24b6c48e03bf888dd4abe98db529bc8d4421008d06cd4f8c6e553a8c22ca0a8c1fe6898bcca44d8b1bebc08b0dc3298af03ffe8ae92c2b8a90f3578a27aab289fb9d2b89b7e9ab896921c8893e7ae08921a23c88f8e66888a54dd588a00abd88659a43885142da8847cad287c9e39987bb5834878245b78764f81d87613c02875f26c0875c9fc48759805b8735fe30871a62ca86ee53f286dc3e6986b25e3c868d76868654e000863550b885e4d3c685d58be585add12885a6dfa285972e5d8587a68e857160bf855bc94d854bb0b084f91ec584f622e584c50b8584bd147584a4658f848e1e578459391a83cd53da83b2c971
  | 6, 11 => 0x9b3834b99a9475c89a17d27b99e249eb996f2f4d9941429c993d5a9198fb09d698f44544988bdc3d98594b849838bfd697eb23e5977a19f697707cc79758a7fa972b49bc971f9756970ee74596f8976096cdb80d969ade58965db8e5960467d69601fc7395efeff195a935f69569885d956870619545b3bd94e88503949861fc94649efa945f04c8945ed8439456a94c944c28d993ec522f939d8a4c93957d8f938e4bc9938889679387f313930eec5892e3794a92d70566926bdd13923b4d439211fbaf91d02bb991c45f66915b5115915639819144d80e913376dd90f4a3c290dff35d90a217fc90958dd790571a8c901152f78f8e1b0a8f5b1dec8ef934e8
  | 6, 12 => 0xa7402b2ea7362f47a72b1c00a728840ba6fe2c77a6f02346a6b33699a69dbdd1a67597d1a66f52c2a659fc6ba6411feca6402e78a60e9a5ba5f1f7dda5b76883a53c8a08a52d92a2a512dde6a46cdf88a3a2a797a3501cc8a30fd076a2f6125ca2875fbea2822732a25f8e54a258083ca22be5fda210f606a1dc694ba1d60dc3a18745e0a138dcc6a137312ea107b81fa1050649a0ecfa3ca0c89a53a074ef02a067309aa05598a79f90bdbe9f8abb5c9f5d440c9f5933989f15bd259eaceaa39e7a808a9e687bc49e14409d9dfb0e8b9d8c520f9d704a089d6fc8f59d5ddd8e9cee21cd9ce920829ccb56669c64f7779c63a1369c3e1d799c2f7d309b6f75cd
  | 6, 13 => 0xb51561aeb4de47eeb4a9ac4fb4124c57b3487eb5b2f9fbd7b2e55436b2cad819b27834beb24c9dceb1fb0419b1acf4cfb190acfcb18b9d34b184f7d2b17f4a1cb168b1abb141e519b1072594b0b4d9f3b09f589bb0819fafb075012cb04949e8b043c4f8b03a8612b02599dbb01037e0af455a95aeffabe2ae1a46bfadd15b64adb5adc4ad84b975ad7dd02fad5e3b4dad0a27c7acf202e9acc45963ac9ed1a0ac8845bcac4a9aa3ac44923cab6263abab326613ab31f666aad92bafaacf6b57aabbbd70aa4d5ccaa9f65c2ca9f38682a93f0c6fa91c932fa8e18891a8dcee9ba8b72938a8860ce2a7ff474ca7af5e17a791a954a7876473a76714d6a74832bd
  | 6, 14 => 0xc183ea12c1161de2c107291bc0c6fdd0c0b01f8ac0365962c013db1cc003e921bfd040cabea96116be4b7f02be43ef97be251f1ebe1a6529bdd1f6bdbdcb9d46bd84ffc2bd50df20bd1e8435bcbad3a3bca2df68bc6ef27cbc526b07bc51f8d3bc254964bb9e01f2bb6e40e0bb678bc3bb1e73e5bb1d4f73bb1d02e4bb0ab1c1bae1668cbace3b01ba3f65f1ba07fc03b9f80dc2b9cb3344b94377d6b923ab8cb8f060e6b8dffdc6b8d98466b8a0601eb87c9882b8391510b7ed4b8fb7d870d8b7cc6bbeb7bdb280b7b29f24b74203acb709cdf7b630370ab62a24beb6149ba4b6043ba0b5ac9716b5a724e5b58fea87b587f407b57af67cb53933beb51e74c3
  | 6, 15 => 0xcfe7f674cfdad3d4cf6a6ca5cf6027c4cf2736a8ced6efc8ce7d85b8ce2d2e4bce18f1c9cdfd96b0cdce783ccd7e04c3cd380d04ccb36bd2cc5fb16fcc5a1f5acbf93cb1cbcd9f62cb6d6a53cb386321cb28e019cb2697e6cb222afccaf4afa6caae8294ca3df291ca30b0e2ca0f04f8c9b52c9cc92249cbc8ff8727c8fd91fbc8f46d55c8e55ee7c8d75c1bc8d6c0e0c8ce6585c861adecc849b849c83637e1c7f3b449c7af3e81c71c2625c719b06ec6afe9e5c65e3ff9c606effbc5a0bc33c59c8622c5938cacc536a0dfc52444d2c4f8b4ddc4f14d59c4e4b0cdc4573584c444b9b7c413ad8fc3eeda54c3d57869c33b7b66c2e24138c2d4eaadc25d03a1
  | 6, 16 => 0xdc3b3906dc0f5572dbeb0fa8db9a336ddb6c606cda80909dda5e0d86da537008d9f7de8ad9c9a431d99b76ead8f6c28dd8e398f2d8da3da0d8d3c869d8bcdf9bd8af0c8ed8997d34d84718c9d833f3e3d801cf71d7ecf578d7b0afd5d7a547b1d775e161d75cce08d72b0c30d70c055fd6e942bbd6c76f17d694bbb3d643a811d5c70b38d5620d4dd539e455d48eede0d46c1991d4235df4d41d558dd3ce8daad3ca4879d3a02b02d3988779d38a77c7d301a9bdd3011eefd2ce36d3d2b9bc7bd2a19f05d29ce071d2534c70d234dbe3d1d895e8d1cf1f7dd17e3002d15bff66d123383dd0fec72ed0ef8261d069b8bfd046bf35d0425655d01d21abcff0f89b
  | 6, 17 => 0xe957ad7ee945fffbe8ee5800e8e2d05ee89f1598e880ea3de83d2b9ce83b3bdfe832a85be7aa6fc9e7879311e6c6a498e6bd83fde6a3e1f4e689cb6ce6742d63e632b7aee6063958e5d8ff68e5c296c6e5aaba0ee59f57d4e598f35be58a3785e55cd9d3e546899ce507d126e5004e88e4d0671ae4c5bc9de37aaf6be3451700e33301d0e32e73f5e329ffcae3120e08e29091b2e2863314e28233c5e21c3aa4e1fe0030e1bf96cce1933521e1446d3ee12b4448e1091038e0e62142e07e4a0ce0015e6edf580298df5374bddf332520df1ac6fddf0a453fde32a814de2b48bdde29729cde0a3a45ddb835e9dd7a362cdd2e1100dca9a128dc94a494dc8c2dee
  | 6, 18 => 0xf71b9671f719df12f6d32e34f6cbef38f6782336f66aa5d1f6561caff58341b2f582fd0ff55a79e4f551100cf5392904f50128d5f4e4012df48d1ed8f4289207f3dafe7ff3521ca4f308f2f9f2ef1263f2ecd598f2e9132ef2a9ca3cf29a4b4bf2993c92f296c63cf27da12cf15b797df14485cff1385405f118a607f0c74a18f0afaa15f0354225f02f1c02f026f925efeea7d8efd04255ef924ed6ef370ff6ef0e13f6eef273bfee8adc09ee70bfd5ee484ac1ee086729edf63508edaed38ded7399e7ed3b2b25ed1ce0b4ecf0a546ecd5745bec793d68ebf5631aeba47f2aeb735b7feb70c905eb6d7619eaadadfeeaa23a4dea58f01aea18acbfe9eff5dc
  | 6, 19 => 0xffe9bb3bffe1985effcdf4f6ffcd5bcdffc422c2ffbed04cffacf1c7ff982a3aff6cf4caff63f199ff62afe9fee8feb7fed977edfe9bfe03fe94fe9dfe858f6efe3526a8fe24131dfe22bd51fe216f82fe1b79eefe08e54afcf7cf8afcd77fedfc7258b5fc564cc2fc194883fbdff09cfbb00253fba30bcafb7326b3fb3bb51ffb2b683efb07ce0cfac1ce00fa407ab6fa1c2448fa16c0def9b7b4c1f9276cabf923d1ecf8e35ce1f8ce71c0f7f7cad5f777e805
  | 7, 0 => 0x107e9cd91073d4a310645627103ea6180f1d4f220f13f97e0ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cdc55ab0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0b1211600ab417a50a4423ee0a37662809d6c381092efea2090f95ba08a9cc26089f33cb0889bb03086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc883068b88000625450a05fd5b9805c16e280580a2f7053de0eb050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee50298d1d7027df79d024753ff01f8b0d30143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee00472e2600276699
  | 7, 1 => 0x21bd913e21929846216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d51ade61d2c03951ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac2518fbccf418cba8c418723762184038d518195e9a16e6d74716beacff16be2ba416a993be16a849611660a9ab162b893614ba503714b33fef148099ea145da40e13d3d5aa13b45aae137a88fd1318f67212f56ad912718a341252c7fe12518a1a11f189ee11cf33d111bc967a11806bee1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb
  | 7, 2 => 0x317830773155c7bc30f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c6225072bf829422be3a8ff2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28b1ed9b28a752cd2844556e27f476ae27bd9fd727b687b82783a86726e9630d26c4925a269d98d625f1c52f25d677f72527789824fc49b024de895924d092db2458c7552452cdc4243361de2427675d241d4e53241544ca23c76841233e2fb22284770822641004
  | 7, 3 => 0x42d74538425fb33342401eb9422a5d574203767241f7bc0441d1bbf641a8a422416bc30e4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413cc5ed543c87552c3beae5fe3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b39084ce838ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e33635668a35f3c47c35ee7aef35a0434c35847f2a3542839334ee3c50348b321433efb1fa33cfe40333c0338b33ab47e93399ddb3337bd49d33201ef3331a168c32f0feb8328c7aad3237c45431fb38f831b123d5
  | 7, 4 => 0x539eb8de529f66c25283cb5c51f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4ea184244e0075444def34be4dbd02604cf333df4ce293504cd50d014c7f67984c2c42b44c06b8254bbb63f04b4314be4a3cd3554a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47df652a47cd49bb47b89e9c479702754769b008470a126f46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c4435117054318d0d4
  | 7, 5 => 0x648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62a9da606222d9da61e3275261ae995461959945613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5ee98ae25ecc520e5ea5d7675e6e6bde5e3d3ec55e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c3598f40cb596a63ac58f343c758c48c98584e7c465800af935795b1c45717daa556e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d53a382e3
  | 7, 6 => 0x79a3ccf5793b92217925775678ed8fab78e5caf778247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f9198753e177d74cbf73073c9d6b4734110bf7333f1ae72b011097220167d720dae277202970771c040997189da48717442d67147ddb0709395f4704d82d86f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36dba8b396d508f746d2c97716c6028536bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d384806833eab167e78b16672bcafc6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae
  | 7, 7 => 0x8b9539878b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87d0b47b871cce66871a62ca86c24e33868fea9e8654e00086304c0485a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc9831d3b79831a15d582859975823479d081e036f781c9af7b81a360e581752d298115ff06804e352d800c08e37f29db1a7ed86a567ec4ae837ebdc4967e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e0
  | 7, 8 => 0x9f58456f9f47bbb29f15bd259e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c296cd39c172ec79ba29a059afd85b69ab8b7ce9a14481b99eeea2499e249eb99a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff4983672d69831b2f1978f8c239716e5d696d76d9f96a2744c95fd810195efeff195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893dd017f93d864889387f3139329d65f9306df01926bdd13922d4f2d9224dfdb90ec1f3a904ea41b901a8c90900c538b8fcdd41e8f8d1c798e2d73338dc45a808d8a8fee8d69d10f8d13ca228ca504ad8c2ce74c8c2983ba8bbdd766
  | 7, 9 => 0xb43a8cbdb4368c92b32ec8b4b20d9da0b190acfcb1679528b151fdb6b141e519b0d55eebb01eb719b01037e0afa94676af455a95aec04cbbae9f33ceae7dab5fadeb8e97adbee75dadb5adc4ad8192d2ad78ba00acfc9db3acfa5fb3acc109e7abd1ce00abadfb45aba19132aaca9169aab824efaaa2ac27aa5c6920a9a272cca98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6efb4ada6e9585ba6b33699a66b02e7a659fc6ba5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a79fb13b5a9fa82ea4
  | 7, 10 => 0xc60e06e4c5dfd410c5c1d921c5906acac5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc05c9a54c0162ac8c003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658b665dce9b645ef01b630370ab6245d62b6149ba4b5ac9716b511a1d5b4b799af
  | 7, 11 => 0xd93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed3460116d29d4c98d29ce071d27b6f78d1fce127d1f178f1d14559c6d0fa61ccd04b8feecff0f89bcfcea77fcfab6502cf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccd974070cd5739facd44cd80cc576b08cc35c40ccc3398d0cbc63ce5cba5222acb54035dcb222afccafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c9b9ab2ec927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fd
  | 7, 12 => 0xeaddbe6fea3a2400ea18acbfe9e711a8e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e758e99fe6cbbc2ce6c6a498e6a3e1f4e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e47e11c5e4716d0fe3b8f07de3451700e334c597e27d7739e26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edf1ac6fddeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb44c7a0db399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71
  | 7, 13 => 0xfd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af69b10b1f6782336f672b767f65560c0f62e76c6f5ef3d0af5013eedf50128d5f500897ef48b452bf42f49e8f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7eafad8feeae4bbcb
  | 7, 14 => 0xffe9bb3bffc22430ffbd0a64ff7b92f2ff63f199fda0718a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000000000005555ffffffff0000555555555555000055550000ffff000055550000555500005555000000000000333333333333
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x33003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff00
  | 0, 5 => 0xff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa00555555005555550055005500550055
  | 0, 6 => 0xffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00000000
  | 0, 7 => 0xa0a0a0a0a0a0a0a050555550505555505050505555555550505050505050505030f030f030f030f030333330303333303030f0f03030f0f0303030303030303
  | 0, 8 => 0xf0f0f0f000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa
  | 0, 9 => 0xf0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f00
  | 0, 10 => 0x1111555511115555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 11 => 0x303030303030303022aa22aa22aa22aa2222aaaa2222aaaa2222222222222222151515151515151513131313131313131155115533ff33ff1155115511551155
  | 0, 12 => 0x33333333000000003333330033333300333300003333000033303330333033303322332233223322330033003300330030f030f030f030f03030f0f03030f0f0
  | 0, 13 => 0x333333ff333333ff33333333ffffffff33333333cccccccc3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300
  | 0, 14 => 0x373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc3333777733337777
  | 0, 15 => 0x5550555055505550550055005500550050505050505050504c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 0 => 0x55555555555555555555555555550000555555555500550055555555505050505555555544444444555555550000000055555500555555005555000055550000
  | 1, 1 => 0x5555aaaa5555aaaa555577775555777755555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff
  | 1, 2 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa555f555f555f555f5555ffff5555ffff
  | 1, 3 => 0xa000a000a000a00099999999999999998888aaaa8888aaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 4 => 0xa8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 5 => 0xaaa0aaa0a0a0a0a0aaa0aaa000000000aa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 1, 6 => 0xaaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00
  | 1, 7 => 0xaaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00
  | 1, 8 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080
  | 1, 9 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000
  | 1, 10 => 0xaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa
  | 1, 11 => 0xafafaaaaafafaaaaaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaaaaaffaaaaaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaaaffffffffaaaaaaaaffffaaaa
  | 1, 12 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaab3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0afafafafafafafaf
  | 1, 13 => 0xcc00cc00cc00cc00cc00cc00cc000000cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000
  | 1, 14 => 0xcc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00eeaacc00eeaacc00cccccc00cccccc00cc00cccccccc
  | 1, 15 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00cc88cc88cc88cc88cc88cc88cc00cc00
  | 2, 0 => 0xcccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333
  | 2, 1 => 0xcccccccccc00cc00cccccccccc000000ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0c0c0c0ccccccccc00000000ccccccc0ccccccc0
  | 2, 2 => 0xccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88
  | 2, 3 => 0xccddccddccddccddcccfcccfcccfcccfccccffffccccffffcccceeeecccceeeeccccccffccccccffccccccccffffffffccccccccfcfcfcfcccccccccccffccff
  | 2, 4 => 0xcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fccffccffccffccffccffccffccccccccccffccccccffccccccfcccfcccfcccfccceecceecceeccee
  | 2, 5 => 0xec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddd5555dddd5555dd55dd55dd55dd55
  | 2, 6 => 0xeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00cc00cc00ececececececececececececccccccccececccccececcccceccceccceccceccceca0eca0eca0eca0
  | 2, 7 => 0xeecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaeca0eca0eeaaeeaacc88cc88eeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000
  | 2, 8 => 0xeeeeeeaacccccc00eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000
  | 2, 9 => 0xf000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeececececeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaa
  | 2, 10 => 0xf0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0a0a0f0a0a0a0f00ff00ff00ff00ff000f0f0f000f0f0f000f000f000f000
  | 2, 11 => 0xf0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000
  | 2, 12 => 0xf0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f000f0f0f000
  | 2, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 2, 14 => 0xf0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0fff0f0f0fff0f0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0fcfcfcfcf0f0f0f0f0fff0fff0f0f0f0f0f0ffff
  | 2, 15 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f55555f5f55555f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3f3f33333f3f33333f0fff0fff0fff0fff0fff0f0f0fff0f0
  | 3, 0 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0
  | 3, 1 => 0xfafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000
  | 3, 2 => 0xfcf0cc00fcf0cc00fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fc00cc00fc00cc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaa
  | 3, 3 => 0xfcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcf0eca0fcf0eca0
  | 3, 4 => 0xfe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcfcf0fcfcfcf0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0
  | 3, 5 => 0xff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefeaaaafefeaaaa
  | 3, 6 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00ee00ff00ee00
  | 3, 7 => 0xff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00
  | 3, 8 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffff
  | 3, 9 => 0xffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00
  | 3, 10 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 11 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcccccccccccccc
  | 3, 12 => 0xfff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff0aaa0f0f0a0a0fff00000fff00000ffeeffeeffeeffeeffeeaaaaffeeaaaa
  | 3, 13 => 0xfffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00
  | 3, 14 => 0xffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 3, 15 => 0xffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000
  | 4, 0 => 0xffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0f
  | 4, 1 => 0xffffaaa0ffffaaa0ffffaaa0ffff0000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff5555ffffffff
  | 4, 2 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000
  | 4, 3 => 0xffffcc00cc00cc00ffffc0c0ffffc0c0ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000
  | 4, 4 => 0xffffeeaa00000000ffffccccffffccccffffccccffff0000ffffccccfcfcccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 4, 5 => 0xfffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeeeccccccccffffeeee00000000ffffeeaaffffeeaaffffeeaacc00cc00
  | 4, 6 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0fcfcf0f0
  | 4, 7 => 0xffffffff00000000fffffff0fffffff0fffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffaaffffffaaffffffaa00000000ffffff00ffffff00
  | 4, 8 => 0xffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 9 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 10 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 4, 11 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8fdfb64cb148fdfb60d30489dfb6f59b48fdfb5513548d5cd5bd1648fdfb6b5984
  | 5, 0, 0 => 0x23f829bd6451650023f881bd66cd050023f7edad574ef50023f7edbd6853d50023f7edbd5bd3b50023f7edbd66d2c50023f871fb6f59850023f839bd5bd165001fb6f56f4e80a50024c881bd5bcd050023f7edbd458a650023f7edbd66d385001f76c96f458ba50023f7edbd4589450023f7ed9b4f4325001fb6cd6f458d05
  | 5, 0, 1 => 0x23f8a1fb6f56f50023f7edbd4e84a50023f7ed94458b15002107edba5bd165002127edbd5bd0950023f8adfb6f55d50023f7ed6f3407550023f7edbd5754b50023f6f56f458b55002277edbd5bcef50023f7edbd5bc965001f16e56f458ba50023f7ed52458d050023f7edbd5bc9e50023f7edbd5bd3a50023f7ed554d9165
  | 5, 0, 2 => 0x23f5bd163403650023f8be186f51650023f6b16f458d050023f6f56f3407150023f7edc85bd4b50023f861bd6351650023f7ed163405350023f7ed553bcaa50023f7edbd6653d50023f7edbd5bcf25002356ad6f458ba50023f6f56f4588f50023f7edbd6013d50023f829bd5bd4b50023f831d45bd1650023f7ed833bca25
  | 5, 0, 3 => 0x1fb6f56f4588c5001fb6f59b4f40a50023f7edbd5bd3c5001f76c968458d050023f7edbd6894858fdfb6f56f4e88760023f7ed503f0b150023f8a5fb6f59b50023f7edbd4f43b50023f6f55b458d05001fb6f56f3406d5002107edb95bd165001bd5bd16340235002167edb25bd1650024b885bd5bcd050023f7ed503bcb15
  | 5, 0, 4 => 0x2397edad5bd1650023f7ed6f3d0d050023f7edbd3a8d050023f8da185bd1650023f7edbd66d3950025b87dbd5bcd050023f7ed6f4e832500235861bd5bd1650023f7edbd66d3a5001f16e56f458cc50023f6f56f4e82150022a7edbd5bd0250023f7edbd66d3d5001f16e56b458d050023f7edbd678b15002277edbd5bd165
  | 5, 0, 5 => 0x23f7edbd5514b50023f7edbd6493050023f7edbd66c5850023f7edbd340785001fb6f56f458bf50022a7edbd5751650025b8da235bcd050023f8c9bd62d1650023f6f56f3c82150023f7eda7458a258fdfb6f59b4f46a6001fb5bd16340345001fb6f56f42cd050023f7ede36f5165001f26f56f458d050023f8e1cd5bd165
  | 5, 0, 6 => 0x2107edbd5bd1350023f7edbd660d050023f6f56f400d050023f7edd45bd3550023f7ed553e4aa50023f7ed6f458ac50023f861d05bd1658fdfb6f59b4f48760023f6f516340505001f76c96f458c950023f7edb057516500237841bd5bd1650023f7edbd5554b50023f7eded64cd050023f7edbd5714b50024b7edbd5bd3d5
  | 5, 0, 7 => 0x23f6f59b4f4215002107edbd5bd125001fb6f563458d058fdfb6f56f4f52860024c7edbd5bd3850023f7edbd5bd475001fb6f5163404d50023f7ed6f4589250023f7edbd5bc595
  | 6, 0, 0 => 0x23f7edbd6995e3418008fdfb6f56f458c26002538b9fb6f5163418008fe0a6f56f458ba6002497edbd5bcba1a98008fddf5bcef3402160023f7edbd5bd162c18008fdfb6f5895bd1660023f871bd5bcb41a98007ed6f458d00c80a60023f8ca186f56f4598007edbd66d163400a60023f6f56f3c4d00858008fdfb6f516340a360023f871bd5bc6a0858008fdfb6f56f458c56
  | 6, 0, 1 => 0x23f7edbd685093418008fdfb6f57c4588768fdfb7b550458d0129c008fe366ad6f458d060023f7eddf66cef3418008fdfb6f56f458b160023f7edbd619162e98008fdfb6f572458d060023f7edbd5bc8d1a98008fe1c7ed6f1a83260023f7edbd5bd4b21d8008fdfb6f56f340746001fb5bd24340320298008fe237edbd3404a6002357edbd5bd162e98008fe2f871fb6f5166
  | 6, 0, 2 => 0x23f7edbd5bd163718008fdbd5bd163402060023f8c9fb6f59e3418006f56f4582105c0a60023f7edbd5bce43418008fdfb739bd5bcef6001fb6f56f3bcba02980095dfb6c96f458d060023f7edbd6b55d459a3f7edbd66cef3408770023f7edbd55d163418008fdfb6f56f458de60023f7edbd458cc1298008fdfb6f55d458d060023f871fb6f56f4498008fdfb6f59e5bc876
  | 6, 0, 3 => 0x23f7edbd5bd424598008fdfb6f56f510ef60023f6f56f458d00858008fe117edbd5bc6a60023f7edbd5bd43459a3f7edbd555163408770023f7edbd5bcd01d98008fdbd458ba1282160023f7edbd605163418008fdfb6f56f4581160023f7edbd5bd3d3bd8008fe077edbd5bd0160023f871fb6f56845980096e367c56f458d060023f88e1c7edbd5bd8008fdfb6f56f458bc6
  | 6, 0, 4 => 0x8fdfb7a9bd458d021dc008fdfb458ba1283260025b7c5bd5bcef3418008fdfb6f5163403960023f8e1f75bd163418008fdfb6f56f21c6a60023f6f56f490d00858008fdfb6c16f458d060023f7ede56f5163418008fe385bd163403760023f7edbd458d013d8008fdfb5bd163742a60023f7edbd615162898008fdbd649162882160023f7edbd5bd4b2898008fdfb6f559458b16
  | 6, 0, 5 => 0x23f81dbd5bd162018008fdfb72dbd5bd1660023f7edbd5bd162958008fdfb649162883260023f7edbd689163418008fe367ed6f458ba60023f7edbd5bd2d4598008fdfb6f4f33404a60023f7ed6f458d00c98008fdfb7b5b7458d060023f7edbd5f91621d8007edd55bd162a80a60023f865fb6f56f4598008fdfb6f59b458d060023f7eded541162c58008fdfb6f58c575166
  | 6, 0, 6 => 0x23f7edbd5bcba18980096e117c5bd5bd1660023f7edb95bcd01a98008fdfb6f4d01d86160023f7edc85bd162e98008fdfb6e96f458d060023f805bd458d0115a3f7edbd5bd123406a70023f7ddbd458d01298008fdfb6f56f458406002077edbd5bd160298008fe216f56f3fcd060023f6f5a1458d00858008fdfb6f5063404a60023f7ed6f490d00c98008fdfb6f56f460d06
  | 6, 0, 7 => 0x25b7c5bd5bd1621d800871fb6f55d4580a6002447edbd5bd162098008fdbd5bd160841760023f7edbd495163418008fdfb6f5a64acd060023f7edbd5bd162918008fded541163402160023f8ca1c6f5594598008fdfb6f56f4589d60023f7eda1458d00c98008fdfb6f56f3bcba60023f831bd5bd163418008fdbd6316f4582160023f7edd46f56f52da3f7edbd5bd163403d7
  | 6, 0, 8 => 0x23f7edbd5bcc91a98008fe1c7ddbd5bd1660023f7ed8c5bd160c98008fdfb6f56f4e8ef6001fb6f56f458d90298008aa1c7edbd5bd1660023f7ed5a458d00c98008fdfb7256f458aa6001bd458d0128210298008fdfb6f50f3404a6002467edbd5bd162e98000023f7edbd5bd3a50023f7edbd5bd053418008fe1c7edbd5bd0660023f7edbd5bd452e98008fdfb7b594458d06
  | 6, 0, 9 => 0x21d7edbd5bd160298008fe307edbd458d060023f7edbd5bd1620d80096df16e56f458d060021c6f56f458210298008fe1c7edbd5bd0f60023f7edbd5bcc61a98008d9fb5bd163400a6001fb6f56f458c30298007ed163404a0c80a60023f7edbd5754d4598008fdfb6f59e588d060023f7edbd4584a0498008fdfb5bd160c8176001fb6f56f458d7029800939fb6f56f424ba6
  | 6, 0, 10 => 0x23f7edbd5bd373bd8008fe386ad6f3bcd060023f7edbd5bd3d2718008fdfb6f586458d060023f7edbd5bd213418008fdfb6f5163402e600253871fb6f5624598008fdfb6f5162c44a60023f7edbd5b5163418008fe186f56f458b460021c6f56f458b40298008fdfb6f55f458d060023f7edd55bd162a98008fe0a6f56f458d060023f7edbc5bd163418008fe186f56f458216
  | 6, 0, 11 => 0x23f7edbd5bd162eda3f7edbd5bd283bcd078fdfb6f56f3e4d021dc008fdfb6f56f458d36001fb6f56f3bcd00298008fdfb6f56f458e360023f81dfb6f56f4598007edbd5bcd01880a60023f861fb5bd160c98008fdfb6f56f404876002577edb2458d01298008fdfb6f56f3f0ba6001fb6f56f4588d029800871fb5bd160c80a60023f7edbd458de1298008fdfb6f56f458c06
  | 6, 0, 12 => 0x23f7edbd5bce51718008fdbd5bd162082160023f7ddb25bd163418008fe107edbd5751660023f7edbd340761298008fdfb6f56f4c0d060023f7edbd5bd3e2e9a3f7edbd5bcef3409770023f7edb95bd162e9a3f7edbd5bd163407770023f7edbd5bd162118008fdfb6f56f4e4ef60023f7edbd5bd161fd8008fdfb6f53d3bc4a6001fb6f56f458d90158008fdfb6f56f458cb6
  | 6, 0, 13 => 0x23f7edbd21c6a129800845fb6f56f4580a60023f7edbd6a16f4598008fdfb6f56f458df60023f5bcef34032085a3f7edbd5bcef3400470023f6f59b3bcd00858008fe137edbd5bd1660023f7edbd5bd163658007edbd5cd1634007600257871fb6c96f4598008fdfb6f56b448d060023f6f5163404a0858008fdfb6f56f530d060023f7edbd5bcef1798008fe1c7edbd575166
  | 6, 0, 14 => 0x23f841bd5bd160858008fe367ed6f458d060023f7ed6f458d00cd8007edbd5bd1621c0a60023f7ed9b3bcd00c98008fe0f7edbd5bd1660023f871fb6f56f1d98008fdfb6f56f458c36002577edea6c9163418008fdfb458d01283260023f7edec541163418008fe386ad6f4588760023f7ed6f458820c98007edbd5bd4b2e80a60023f7edbd5a5163418008fdfb6f56f458d76
  | 6, 0, 15 => 0x23f7edbd60d162898008fdfb70d6f340626001fb6f56f3f0d00298008fe1c7edb05bd1660023f7edcd6f56f4598008fdfb739bd54d1660023f8b1fb6f55d459800925fb6f56f458ba60023f871fb6f51613d8008fdfb6f56b458cc60023f871bd5bd162d18008fdfb6f59b4f4d060023f7ed243404a0c98008fe1d7edbd5bd1660023f6f555458d00858008fe1c6f56f458216
  | 6, 1, 0 => 0x23f5bd1621c320858008fe1c729bd5bd1660023f7edbd5bd2f3418008fdfb6f56f3405a60023f7edbd5bcd01898008fdfb6f4ef2e84a60023f7ed55458d00c98008fdfb77d6f3bc8760023f7a9bd458d00858008fdfb6f56f3406b60023f7edc85bd163418008fdfb6f56f4588d60023f8be237edbd3418008fe1c7ed6f4583260023f871fb6f59b4598008fe107ed6f458326
  | 6, 1, 1 => 0x1fb6f56f2e86a0298007f5bd5bd163400960023f7edea458d00c98007edbd458d91280a60023f7edbd5bd453418008fdfb6f516340526002577ed6f458d00d58008fe1c7ed6f4903260023f7edbd648ef2898007edbd5bd162e88260023f801fb6f5163418007edb95bd163400a60023f7edbd5bcf73418008fdbd4584a0841760023f7edbd5bcef3418008fe167edbd5bd166
  | 6, 1, 2 => 0x23f7edcc6f56f4598008fe117edbd5bd1660023f7edbd684ef3418008fdfb7596f3bcd060025c841fb6f56f4598008fdfb6f56f4585d6001fb6f56f458c90298008fdfb6f56f4f46a60023f7edbd5bd12331800939fb6f56f424d060023f8c9bd671163418008fdfb5e5163402d60023f871fb6e96f4598008fe327d5bd458d060023f7edbd5bcf63418008fdfb739bd5bc6a6
  | 6, 1, 3 => 0x23f7edbd3bcd01858008fdfb6f58c5bcef60023f7edbd5bcd01098007edbd5bd163180a60023f7edbd5bcd00418008fdfb6f56f4588760023f7edbd6796f2e98008fe265bcff3403260023f7edbd5bd441a98008fdfb755162a84a60023f7edbd5bd4d25d8008fdfb6f56f470d060023f7edbd5bd4b2e98008fe367ed6f410d068fe377edbd5bd162e9e3f7edbd5bd3d3bc6a7
  | 6, 1, 4 => 0x23f7edd5555162a98008fdfb6f59f574d060023f871fb6f55f459a3f7edbd66d163406a7002397edbd5bd163418007edbd3bcd01280a6001fb6f56f424d000d8008fdfb6f56f3f0d060023f81dfb6f5161298008fe256f56f3fcd060023f7edbd5bd2421d8008fdfb6f56f3bc1760023f7eded540ef34180096df16f56f3406a6001f16f56f458d00018008fdfb6f555458aa6
  | 6, 1, 5 => 0x23f891fb6f56f3418008fdfb6b56f3bcd060021c7edbd5bcef0298008fdfb6f591458a160023f7edbd5bcba1a98008fdfa6f56f458d060023f7edbd458d91298008fdfb6f56f388d060023f7edbd5bd3e3418008fdfb6e56f458d060023f7edbd5dd163418008fdf16e56f458d060023f7edd45bd162a58008fdfb6f5a14588760023f6f56f4d0d00858008fdfb6f567458d06
  | 6, 1, 6 => 0x23f8d9fb458d01298007edbd458871280a68fe35871fb6f56f459c008fdfb6f51630c4a6001fb6f56f52cd00298008fdfb6f56f458c960023f7edbd5bd162458008fdbd5bcf93402160023f7eded5411621d8008fdbd5bd1d3401960024e8fdfb6f56f4f58008fdfb5bd343403260023f861fb6f56f3bd8008fdfb6f56f4701760023f8a5fb6f56f4598008fdfb6f51637c4a6
  | 6, 1, 7 => 0x23f7edbd499163418008fdfb6f56f3bc586002497edbd458ba1298008fdfb6f56f2705560023f7edbd5c5163418008fdfb5bcf93403260023f871bd458b41298008fdfb6f56f45cd060023f7eded540fc341a3f7edbd5bd063408770023f871bd4584a085800931fb6f56f3b4d06001fb6f59e5bcd00298008fdf76f568458d060023f7edd05bd162e98008fdfb755bd5bd4b6
  | 6, 1, 8 => 0x23f7e5bd5bd163418008fe36871fb5bd1660025b7c5bd5bd162e98008fdfb6f56f3bc8260023f7edbd340621298008fdfb6f56843cd060023f7edbd541162c58008fdfb6f56f458db60023f7edbd4588d1298008fe1c7ed161283260023f7edbd5bd163298008fdfb73dbd5bd1660023f7edbd5d1163418008fdfb69d6f458d060023f7edbd5bd0e3418008fdfb6f56f458c66
  | 6, 1, 9 => 0x1fb6f56f3406a0298008fe38739ab5bd166002487edbd5bd162e98007edbd5bd4d2700a60024e7edbd5bcd01b98008fdbd5bcff3400f60023f872076f56f4598008fdbd5ad163402160023f8e1ab5bcd01a9800941fb6f56f458d060023f7edbd5bd484598008fdfb6f56f4c4d060023f7edbd5bd163058008fdbd698e93402160023f879fb6f5a63418008fdfb6f4ef3404a6
  | 6, 1, 10 => 0x23f7edbd52cba1298008fdbd5bcef21c2168fdfb7196f458d01f9e3f7edbd5bd163408170023f845fb6f5161298008fdfb6f59b3b4d060023f7edbd554ef3418008fe1c7edbd5bcef60023f7ed6b458d00c98008fdfb6f57a5bcd060023f841fb6f56f3bd8007edce6f56f4580a60023f871fb6f56f1898008fdfb698e93403260023f7edbd5bd160ad800939fb6f5093404a6
  | 6, 1, 11 => 0x23f7edbd6796f34180093a1c7edbd5bd0960023f7edea6f4ef3418008fdfb6f57c458d060023f7edbd699162c58008fd6f3406a0c82168fdfb6f56f458b121dc008fdfb6f5935bcd060023f7edbd458871298008fdfb6f56f41cd06002577edb25a1163418008fdfb6f56f52cd060023f8bdbd458d00858007edbd5bd3d4580a60024b7edbd5bd163418008fdfb6e16f458d06
  | 6, 1, 12 => 0x23f7edbd5bd160f98008fdfb77d6f3407660023f7edbd5bc8d1eda3f7edbd5bd3d3bc8770023f7edbd54d163418008fdfb77d6f4f4ef60023f899fb6f59b3418008fdfb6f5845bd1660023f7edbd3f0d01298008fe2f7ed163403260023f7edd55bcf92a98008fdbd5bd12340216001fb6f56f511160298008fdfb5bcef21c3260023f7edbd66cef21da3f7edbd57516340877
  | 6, 1, 13 => 0x23f6f56f458cc0858008fdfb6f5273404160023f871bd5bd404598008fe2b7edbd5bcd060023f7edbd590d01a98008fdfb6f587458a26002537edbd458d01398008fdf76f56f43cd060023f871bd5bd162418008fdfb6e5163404a60023f7edbd5d5163418008fdfb6f5554588760023f7ed6f448d00c98008fdfb6f5a63407960023f6f568458d00858008fe236f56f340216
  | 6, 1, 14 => 0x23f7edbd6798c5bd8008fdfb6f56f458166001fb6f56f458ba0118008fdfb7a9bd4588760023f7edbd5bcd01a98008fe337edbd5751660023f85dfb6f56f4598008fe386ad6f458ba60023f7edbd5bd4d2718008e61c7edbd5bd1660023f7ed68458d00c98008fe1f7edbd5bcd060023f88dfb5bcd00c98008fe1c7edbd5bcfc60023f7edbd2e86a1298008fdfb6f56f4a5166
  | 6, 1, 15 => 0x23f7edbd5bd143418008fe1c7edb95bd1660023f7ed6f458cc0c98008fdfb6f56f5051660023f8d5ab5bd163418008fdfb6f56f4588b60023f7edbd458c91298008fdfb739bd5bd166001fb6f56f458ba0298008fdfb6f57e458d068fdfb6f56f458b1245c008fdfb6f56f3406860023f6f559458d00358008fdfb6f5922886a60023f871fb6f59f5758008fdfb5e116340326
  | 6, 2, 0 => 0x23f7eddf5bcef2e98008fdfb6f5a13406a60023f899bd5bcff21d8007edbd5bd163580a60023f7edbd458c61298008fdfb6f56a458d060023f871fb6b56f3bd8008fdfb6f5803bcd06939fb6f56f424d01a9c008fdfb7b5bd678d060023f7edbd5bd162198008fdfb6f56f488d060023f7edd05bd163418008fdfb6f56f4f51668fdfb6f56f458ba25dc008fdfb6f56f2f86a6
  | 6, 2, 1 => 0x23f7edbd678d02898008fdfb6f56f52ca160023f7ede06f56f4598008fdfb6f58c5bc6a60025b7c5bd5bd16341800945fb6f562458d060023f7edbd5bd1604d8008fe187edbd5bd4b6002538fdfb6f5162c58008fe057edbd5bd1668fdfb6f56f3bcba21dc008fd6f458ba0c82160023f7ed6f458d00c58008fdfb6f56f5111668fdfb6f56f3bcd01f9c0095df76c96f458d06
  | 6, 2, 2 => 0x23f7edbd575160498008fdfb6f5a1511166002386ad6f458d00298008fe32565163403260023f7edbd664ef3418008fdfb6f59b534d06001fb6f4d01a84a0298008fe1c7edbd5d11660023f7edbd5bd162c9800926107edbd5bd1660024c7edbd5bd0934180095dfb6c96f43cd060023f7edbd5bc6a05da3f861fb6f5b25bd1670023f6f56f418d00858008fdfb7b5503406a6
  | 6, 2, 3 => 0x23f7edbd52cd01298008fdfb6f56f3403a60023f6f56f43cd00858008fdfb6ed6f458d068fdfb6e56f458d01a9c008fdfb6f56f458ba60023f7edbd5bd3421d8008fdfb6f551458d060023f7dd6f458d00c98008fdbd5bd162ac2160023f7edbd668ef3418008fdfb6f5a2418d060023f7edbd5bd233418008fe1c7edbd3bc4a60023f7ed6f418d00c98008fdfb5bcd01d8626
  | 6, 2, 4 => 0x23f7ed6f43cd00c98007edb25bd163400160023f7edbd5bd3a4598008fdfb6f56f404d060023f6f56f458210498007eddf5bcef3400a60023f7edee6f56f45980094dbd589163402160023f7edbd5bd242e98008fdfb6f59e3404a60023f7edbd5bd163218008fe187edbd5bc6a6002107edbd6c96f459800871fb6f56f1a80a6001fb6f562458d00098008fdf86f56f458d06
  | 6, 2, 5 => 0x23f899bd5bcd01c98008fdfb5bd160c81260023f871fb6f56f41d80094dfb589163403260023f7edbd685162e98008fdfb6f59b424d060023f871fb6f56f52d8008fe216f56f3b0d060023f8da2f7ed163418008fdfb6f56b3bcd06002107edbd5bd164258008fdfb6f56f4a0ef60023f7edbd5bcf921d8008fdfb6f56f458d660023f6f56f458b40498005bd16340320840a6
  | 6, 2, 6 => 0x23f6f56f458da05d8008fdfb7b550458ba60024c8fdfb6f56f4f5a3f7edc56f56f458d070023f7edbd5349c1298008fdfb6f56f2086a6002576c96f458d00858008fdfb6f5163404460023f6f55d458d00858008fdfb6f56f2e85660023f7edb95bcee3418008fdbd5bd162c42168fe1c7edbd5751621dc008fdfb6f56f4582960023f871fb6f59e5bda3f7edbd5bcef340907
  | 6, 2, 7 => 0x23f7edbd698e921d8008fdfb7b16f3bcd060023f7ed5d458d00c98008fdbd5bd3d3bc216002427edbd458d011d8008fdfb739bd4584a6001fb6f5162e84a0298008fdfb5bd162c43260023f7edbd5bd374598008fdfb6f56f4588a60023f8e1ab5bd163418008fdfb6f57e4588260023f7edbd5bd203418008fe3688dfb5bcd060023f7edbd3406a1298008fe2f7edbd3bcd06
  | 6, 2, 8 => 0x1fb6f56f458d80298008fdfb6f58a5bd1660023f7edbd5bd394598008fdfb6f59d5bcd060023f7edbd5bd3d3fd8008fdfb6f53d4584a6000008fdfb6f59b4f54008fdfb6f56f3406660023f8ae1c7edbd5bd8008fdbd5bcd01d82160025b6f56f458d00918007edbd649162880a60023f8ae107edbd5bd8008fdfb6f56b458876001fb6f56f458d00298008fdfb6f56f3407c6
  | 6, 2, 9 => 0x23f7edbd5bd162158007edbd458d928c0a60023f8be117edbd4598008fdfb6f5163404960023f7edbd3a4d00e18008fdfb6f56f3c4d060023f7edbd554d01a98008fe1c7edbd5bc6a6002417ed6f458d00c18008fdfb5bd3d3bc3260023f841fb6f56f1a98008fdfb6f59b4f4ef68fdfb6f56f458d025dc007edbd5bd243400a60023f7ed6f458bc0c98008fdfb5bd16370326
  | 6, 2, 10 => 0x23f7edb95ad163418008fe2f7edbd458876001fb6f5a1458d0029a3f7edbd5bcef3408770023f5bd16340320858008fdbd66d163402160023f7edbd5bd383bd8008fdfb6f56f458d260023f7edbd5bd1f3418008fdfb77d6f3bcd060023f7ed6f340760c98008fdfb6f5444584a60023f7edbd66cd01d98008fdbd5bc871a82160023f7edbd5a0ef3418008fdfb6f56f4585e6
  | 6, 2, 11 => 0x23f7edbd575162a98007eded541163400a60023f7edbd698e83418008fdfb7556f4d91660023f88e117edbd5bd8008fdfb6f56f448876001fb6f58c5bd160298008fdfb66d163403268fe1c7edbd5bd161e5c008fdfb6f56f52c9b60023f7ed6f21c6a0c98008fd6f490d00c82160023f899f46f56f3418008fdfb6f56f3bccc60023f7edea6f4d01a980096df16f5163404a6
  | 6, 2, 12 => 0x23f811fb6f56f4598008fdfb5bd163401e60023f7eddb5bcef341a3f7edbd5bd4b2e88770023f7edbd5a11621d8008fdfb6f564458d060023f88dfb6f56f21d80096e1c7c5bd5bd1660023f6f56f458a408580096e107edbd5bd1660023f7edbd5bd2c3bd8008fdbd5bd162742160023f6f56f3bcba0858008fdfb6f4ef3403b6001fb6f56f458170298008fdfb6f56f534c36
  | 6, 2, 13 => 0x23f7edb95bd123418008fdfb6f592458a260023f8c9bd458d01458008fdfb6f554458ba60023f7edbd5f56f4598008fdfb5bcef2e83260023f7edbd66cef2e98006f56f458d90840a60023f7edbd66ce63418008fdfb7b5163405460023f7edbd5bd163418008fdbd5bd163402260023f7edc2458d010d8008fe367dd6f458d060023f7edbd458ba1298008fdfb6f592458956
  | 6, 2, 14 => 0x23f7f1bd5bd163418008fdfb6f516364a360023f7edbd5bd162f9800861fb6f56f4580a60023f7edbd698fc34180093a227edbd5bcd060023f881bd5bcef3418008fe326f5593bcd060023f7edbd5bd1b3418008fdfb6f56f490d060023f7edbd6a5162898008fdfb7556f4589360023f7edbd5bd163618008fd6f458320841760023f7edbd5bcf521d8008fdfb761bd5bcd06
  | 6, 2, 15 => 0x23f7edb95bd163318008fdfb6f56f3406f68fdfb6f56f4f5161a9c008fdfb6f5a1458d060023f7edbd5bd323418008fe1c7cdbd5bd1660023f7556f458aa0858008fdf76f56f3bcd06002227edbd5bd162e98008fdfb6f555458ba60023f899bd5bd443fd8008fdfb6f5163400e60023f7edd56b56f4598008fdfb6f55c458ba6001fb5bd16364320298008fe376ad6f458d06
  | 6, 3, 0 => 0x23f7eded541163418008fe386ad163404a68fdfb6f5b45bd16341c006f56f3bcd00840a60023f7edbd458d01858008fe076f56f4581260023f7edbd6316f4598008fe076f56f4582160023f7edbd569163418008fdfb6f568458c960023f7edbd5bcd01598008fdfb6f56f458cd60023f7edea6f5162e98008fe036f56f3406560023f7ed6f3bcd01898008fdfb6f56f3e8d06
  | 6, 3, 1 => 0x1fb6f59b3bcd00298008fe077ed6f4583260023f7edbd5bd162258008fdfb6f56f4188760023f7edbd5bd352e98008fdfb6f56f3bc1260023f7edbd5bd162f58008fdfb6f56f410d06002537edbd588ef3418007edbd458d01280a60023f8c9bd5651621d8007edbd5bd162080a60023f7edda5bd163418008fdfb5bd213403260023f7edbd5bd1605d8008fdbd5bd162ec216
  | 6, 3, 2 => 0x23f7edbd5bd3d3e58008fdfb77cef3404a69123f7edbd5bcef341c008fe38871ab5bd1660023f871fb6f46a1298008fdbd5bd163642160023f7edb75bcef3418008fe1c6f55d458b460023f7ddbd5bd1621d800915fb6f56f458ba60023f899bd5bcff2e98008fdfb6f56c458d060023f7edbd5bcba1ed8008fdfb6f96f458d060023f871bd575160858007ed6f3bcd00c80a6
  | 6, 3, 3 => 0x23f7edbd68116341a3f871fb7a5bd5bd1670023f7ed6f458d90c98008fdfb6f55d3bcd060023f6f56f458c30858008fdfb705bd458d060023f861fb6f56f4598008fe187c5bd5bd166001fb6f555458d00298008fdfb6f56f4e8ba60021c7edbd5bd160298008fdfb6f56f3bcb160023f458d0128320858008fdfb6f56f458576002107edbd5bd160298008fe1c7ed5d458326
  | 6, 3, 4 => 0x23f7ed6f3bcd009d8007edea6f5163400a6002496f56f458ba08580094dfb6f5624588760023f7edbd5bd16221a3f871fb6f56f4586778fe1c7edbd5bd1625dc008fdfb6f5a65bd3d60023f7edbd458d012d800939fb6f56f524d06002577edb25bcef3418008fdfb7796f3bcd060023f8d96f458d00858006f56f458870840a60023f7edbd5bd0f21d8008fdf66f56f458d06
  | 6, 3, 5 => 0x23f6f56f3bcd00858008fdfb6f58b5bd1660023f7edbd5bd342e98008fe1c5bd162d03268fdfb6f56f458ba1f9c008fdfb7196f4587e60023f6f56f340620858008fdfb6f56f4585868fe1c7edbd5bcef21dc008fdbd5bd162342160023f8716f458320858007ed6f458870c80a60023f7edbd5bd332e98008fe1c7eddf5bcef60023f7ed6f458c30c98008fdfb6f56b3406a6
  | 6, 3, 6 => 0x23f885fb6f59b3418008fdfb6f59b3bcd060023f8bdfb6f4d01a98008fdfb6f55d4588760023f7ed6f340620c9a3f7edbd5bd163408e70023f7edbd58516341800899bd5bcff3400a60023f7edbd5bd113418007edbd5bd16364ba60023f7ed6f4588d0c98008fdfb6f5163404a60023f7edbd5bd16209a3f7edbd5bd4b3408770023f7ddbd5bd16325800925fb5bd162e8326
  | 6, 3, 7 => 0x23f6f56f52cba085800959f16f56f458d060025b7c5bd5ad163418008fe116f56f4582160023f8c5bd565163418008fdfb6f56f43cc96002406f56f458d007d8008fdfb6f56f3f0b160023f7edbd490d01298008fdfb6f56f3e4ba60023f7edbd55116341800939bd5bd093402160023f7ed6f3bcd00c980095dfb6c96f4588760023f855fb6f56f4598008fdfb6f58c458a26
  | 6, 3, 8 => 0x23f7edbd5a0d01a98008fdfb6f58d458ba60023f7edbd5bd162bd8008fdbd5bd1621c2160023f7edbd458d01318008fdfb6f555458d060023f7edbd5bc871d98008fe1c7edbd5bd1660023f7edc46f56f4598008fe107edbd5bd1660023c7edbd5bd163418008fdfb6f56f5210660024e7ed6f424d00c98008fdfb6f5ae5bcd060023f6f56f470d00858008fdfb6f55c458d06
  | 6, 3, 9 => 0x25b8bdf16f5163418008fdfb6f59b4588760023f6f56f3f0d00858008fdfb7a9bd458d060023f7edbd6311612980094dfb6f562458c660023f6f56f3bc2105d8008fdfb6f5253bcd060023f7ed6f52cba0c9a3f7edbd5bd163405b70023f7edbd5bcd00698008fe38861bd5bd1660023f871fb6f56f4918007edbd5bd163540a60023f845fb5bd160c98008fdfe7ed6f458d06
  | 6, 3, 10 => 0x23f7ed6f490870c98008fdfb6f5162f44a6002577edb25bd163258008fe326f59e564d060023f7edbd5bd162e58008fe1c7edbd6851660023f7edbd5bcd018d8008fdfb6f56f428d060023f7edbd5ad162e98008fdfb6f516128176001fb6f56f3bcd90298007edbd5bd343400a60023f7edbd5bccc1a98008fdfb6f5744581260023f7ed6f458870c98008fdfb6f5a63a4ba6
  | 6, 3, 11 => 0x25b88df16f56f3418008fdfb7556f3bcaa60023f871fb7b5504598008fdbd5bd1c0841768fdfb6f56f3bcd0201c007edbd5bcf93400a60023f6f56f2e86a0858008fe266f56f3fcd060023f7edbd5bcd01ed8008fdfb6f56f4d4d06001fb6fd6f458d0021a3f7edbd5bd3d4588770025b7c5bd5bd123418008fdfb5bcfc3403260023f6e56f458d00858008fdfb6f59b3f0d06
  | 6, 3, 12 => 0x23f7edbd5bd163118008fdfb6f56f4581860023f81dfb6f56f3bd8008fe087edbd5bd1660025b7c5bd5bd16331a3f871fb6f56f4582770023f871fb6f56c4598008fdfb6f56f458cf60023f7ed50458d00958008fdfb6f56f4e8d060023f7ed6f2e86a0c98008fe1b7edbd5bd1660023f861fb6f516129800871fb6f5161280a60023f6f56f458c90858008fe2f7edbd458ba6
  | 6, 3, 13 => 0x1fb6f5a63a4d00298008fdfb6f56f52c9c60023f85df76f56f4598008fdfb6f56f4ccd060023f7edbd601163418008fdfb5bd243402c60023f861fb6f55c4598008fdfb6f56f534a760023f7edbd5bd163558008fdfb6f56f458ce60023f7edbd6556f3418008fdbd5bd163182160023f7ed6f458c90c98008fe266f5a13fcd060023f8c9bd564d01a98008fdfb6f56f448ba6
  | 6, 3, 14 => 0x23f7edbd649342898008fdfb6f5162084a60023f6f576458d006d8008fe127edbd5bd1660023f7edbd5bcef365a3f7edbd685163406a70023f7edbd5bd343418008fdfb5bd163183268fdfb6f56f458d01f9c008fdbd3bcd01282160023f7edbd5bcd01918007edbd5ad163400a60023f871fb6f55d3bd8008fdfb6f568458ba60023f88dfb6f56f2e98008fdf76f56f3406a6
  | 6, 3, 15 => 0x23f82dbd565163418008fdfb6f59b5bd3d60023f8d9fb5bcef3418007edbd5bcef21c0a60023f7edbd384d01a98008fdfb6f56f3bcc360023f871bd5bd1605d8008fe31871bd5bd1660023f7ecef3404a0c98006f56f3406a0840a68fdfb6f56f4f4ef161c008fdfb6f56f3b8d060023f8e9fb6b56f4598008fdfb6f5555351660023f7edbd458e00fd8008fdfb6f516340486
  | 6, 4, 0 => 0x23f7edbd5bd1631d8008fe1c7edbd4584a6002578d5fb5bd163418008fe107edbd4584a6001fb5bcd01a832029800925fb6f56f3bcba60023f7ed835bcef3418008fe1c6f56f3bcb460023f7ed6f458aa0a18008fdfb6f599458d060023f7edbd5bc6a04980094dfb6f5623406a60022f7edbd458d00298008fe1c6f56f3bc2160023f7edbd67d6f3418008fdfb6f56f3e4d06
  | 6, 4, 1 => 0x23f8da117ed6f4598008fdfb6f58d458d060023f7edeb6f5163418008fdfb6f56f44cd060023f6f59e5bcd00858008fdfb6f56f3bc8d60023f871fb5bcef0c98008fe1c7edbd66cef60023f6f51621c4a0858008fdfb6f56f3e0ba60023f7edbd669163418007edbd5bd123400a60023f871fb6f5614598008fdfb6f56e458d060024e7edbd5bd0930d8008fdbd5bd4b340216
  | 6, 4, 2 => 0x23f7edbd698e93418008fe266f59c5bcd060023f7ed9e5bcd00c98008fe3d7edbd458d06002577edb25bcd01a98008fdc05bd163401d60023f7edbd5bd163518008fdfb458871283260023f7edbd5fd161f58008fe326f559458ba60023f7edbd574d01a98007edbd5a1163400a6002237edbd5bcd0029800935fb6f56f424d060023f7ed6f52cd00c98008fdfb6f56f2c46a6
  | 6, 4, 3 => 0x8fe1c7edbd5bd161c1c008fdfb6f5163404660023f845fb6f56f3bd8008fdfb72550458d06002527edbd589163418008fdfb6f56f478d06001fb6f56f458cc0298008fdf76f56f458ba60023f6f575458d00858008fdfb6f56b458d060023f7edbd5bd284598008fe367ed6f4588760023f7ede46f56f4598008fdfb6f50a3404a60023f7edbd5bd062e98008fe1c7edbd555166
  | 6, 4, 4 => 0x23f8bdfb6f5163418008fdce6f56f458216001bd5bd162e8210298008fdfb6f56f43cba60023f7edbd5bcef21d8008fdfb6f57b3405f60023f7edea6f5162bd8008fdfb6f56f4581560023f7edbd5bc871898008fdbd5bd160841660023f6f56f3406a0858008fe37871bd5bd1660023f6f56f5349c0858008fdfb6f56f3407360023f871fb7a9bd4598008fe266f4ff3404a6
  | 6, 4, 5 => 0x23f7edce5bd160c98007ed6f458ba0c80a68fdfb6f56f448d01adc00939fb6f56f4248760023f89a1c6f56f3fda3f7edbd66cef3406a70023f7edbd5bca51a98008fdfb6f5162883c60023f6f56f4f51608580094dfb6f562458ba60023f7ed6f3406a0c98008fdfb6f59b3406a60023f851fb6f56f4598008fdfb5bd4d2703260023f7edbd5bd3d1d98008fdfb6f56f340696
  | 6, 4, 6 => 0x23f7ed6f488d00c98008fdfb6f5975bcd060023f7ed6f4f5160c98008fe1c6f5885bd1660023f7edb95bcef3418008fdfb6f591458a26001fb6f56f468d00198008fdfb6f59b4f5166002567edb25bd163418008c9bd565163400a60023f6f56f511160858008fdfb6f5a640cd060023f8e1ab5bd0634180094dfb7a5bd458d060023f7edbd5bd4c3198008fdfb6f56f448d06
  | 6, 4, 7 => 0x2577edb25bd162e98008fdbd5bc6a0841760023f7edbd5bd103418008fdfb5bd444583260023f8a5fb6f56f3bd8008fdfb6f55d458ba6001f76f56f458d00298008fdfb6f56f4e11660023f7edbd5e1163418008fdfb6f5343404a60023f899fb6f5a13418008fdfb6f568458d06001fb6f56f418d00298008fe237edbd5bcd060023f7edbd5bd160518008fdfb6f56f534f96
  | 6, 4, 8 => 0x23f819fb6f56f459a3f871fb6f56f4587e7001fb6f56f43cd002980091dfb6f56f458ba60023f7edbd5bd3d3b18008fdfb6f4f93404a6001fb6f56f3c0d00298008fdfb6f56f3f08760023f7edd45bd162a98007edbd5bcd91a80a60025b7c56f458d00c98008fdfb6f56f3bcc960023f7edbd5bce42e98008fdfb6f56f3d4d060023f7edbd5bd163318008fdfb6f56f535026
  | 6, 4, 9 => 0x23f7ed6f48cd00c98008fdfb6f56f3ecd06001fb6f56f458120298007edbd5bd193400a60023f7edbd5bd2a1e98008fdfb6f56f3406c60023f7edbd5bd2c4598008fdfb6e56f4588760023f6f56f458ba0858008fdfb6f56f3bcc660023f7edbd458d00ed8008fdbd545163402160023f869fb6f56f459800925fb6f56f4588d60023f7edbd5bcba1d98008fe1c7edbd5bd346
  | 6, 4, 10 => 0x23f7edbd5bd4b30d8008fdfb6f56f420d060023f7edbd5bcef3058008fdfb79d6f458d060023f7edbd6495d4598008fdfb5bd162e83260023f871fb6f59f5bd8008fdfb6f59b458ba60023f7edbd554f93418007edbd5bd162348260023f871fb6f56f3e58008fdfb6f56f4f49960023f7edbd5bcf83418008fe186f56f458b360023f7edd55bcaa1a98007edbd458d028c0a6
  | 6, 4, 11 => 0x23f871fb6f56f44d8008fe027edbd5bcd06002497edbd5bd4b2e98008fdfb6f570458d060023f7edbd5bd063418007edbd575163400a60023f7edbd458d00718007edbd5bd162c40a60023f7edbd5bce31a98008fe206f56f458d060023f7ed6f490ba0c98008fe077edbd5bc6a60023f8c9bd565163418007edbd5c9163400a60023f7fd6f458d00bd8008fdfb6f56f3ccd06
  | 6, 4, 12 => 0x23f7edbd3bc871298008fdfb6f56f458ab60023f871fb6f5a63a58008fdfb6f56f3646a60023f7edbd6854d3418008fdfb6f56f458d160023f6f4d01a84a0858007edbd5bd3d3bc0a60024b7edbd5bcef3418008fe1c7edbd5746a60023f7edbd5bd4b2358008fe0c6f56f458ba60023f7edbd458d009980090dfb6f56f3406760023f7ddbd5bd163418008a9fb6f56f458d06
  | 6, 4, 13 => 0x23f871fb6f5161198008fdfb5bd203403260023f7ed6f490ef3418008fe2c7edbd5bd0260023f7edbd6994d2898008fdfb6f56f458ae60023f7edbd458e13418008fdfb3406a1283260023f7edbd5bd153418006f56f458d00840a60023f7edbd5bd0f3418008fdfb6f56f3f4d060023f871fb6f56b4598008fdab5bd163400b6001fb6f56f340760298008fdfb6f56f3c0d06
  | 6, 4, 14 => 0x8fdfb6f56f4581260023f7edbd5bd193418008fdfb6f56f1d85e60023f7edbd448d01298008fdfb71d6f3bcd060023f7ed6f458d00318008fdfb6f59b3a4d060023f7edbd458d01818008fe367ed6f3406a6002537edbd589163418007edbd5bc871a80a60023f8c9bd631594598008fdfb6f56f30c6a6
  | 7, 0, 0 => 0x23f7edea6f56f458d070023f8c9bd5bd163402170023f6f56f458d00840a7002448fdfb6f56f458d070023f7edbd5bd162e8a970023f7edf16f56f3406a70023f7edbd565163404a70023f871fb6f56f3bcd070023f7edbd5bd163404e70023f7edd56f56f3406a7000007ed6f458d00c80a60023f7edbd5bd55458d070023f7edbd5bd093bcd07001fb6f56f458ff3400a7002578fe1c7edbd5bd167002498fdfb6f56f458877
  | 7, 0, 1 => 0x23f8c9fb5bd163403270023f871fb6f56f5651670023f7ed6f458d00c80a70023f7edbd5bd163404770023f7edbd6c96f4588770000095dfb6c96f458d060023f7edbd5bd2a458877002538fdfb6f562458d07000008fdfb6f55d458d060023f7edbd5bd163405c70023f871fb6f56f458e970023f7edbd458d021c4a7000008fdfb6f56f458b1693a3f7edbd5bd163406a80023f7edbd6996f3406a70023f7edbd5bd1621c827
  | 7, 0, 2 => 0x25b7edf16f56f458d070023f80dfb6f56f3406a70023f7edbd5bd163404570024c8fdfb6f56f458d07000008fdfb6f56f3407660023f871fb6f56f4588770023f7edbd5bd50458ba70023f7edbd458e03404a70023f7edbd5bd4a458d070023f7edbd5bd16424877000008fdfb6f56f4f4ef60023f7ed6f458d00c82a70023f7eded6f5163404a70023f7edbd5bd4d458a270023f7edbd6ad6f458d070023f7c5bd6ad6f458d07
  | 7, 0, 3 => 0x23f7edbd6bd6f458d070023f7edbd5bd65458d070023f7edbd5bd163fcd07000008fdfb6f59b458d06000008fdfb6f56f21c6a60023f871fb7b5bd5bd1670023f7edbd5bd4d3409c78fdfb719bd5bd163408780023f7edbd458d02884a7001fb6f56f458d0028077002578fdfb6c96f458d070023f6f56f458ef3402170023f7edbd6496f458ba70023f7edbd5bd5e458d070023f7edbd5bcef340767000008fdbd5bd16340216
  | 7, 0, 4 => 0x23f7edbd5bd16368d070023f7edbd5bd163409f7000008fdfb5bd243403260023f899fb6f56f3406a70023f7edd56f56f458ba70023f7edbd5bd163402570023f7edbd5bd16340a770023f7ed6f458ef340327002478fdfb6f56f458d070023f7edbd66d163bcd070023f825fb6f56f458d070023f7edce6f56f458d07001fb6f56f458d02e80a70023f6f56f458d0084197001fb6fdbd5bd163400a7000008fdfb5bd16340326
  | 7, 0, 5 => 0x23f6f56f58916340217000008fdbd5bd160841760023f7edbd5bcef398d07000008fdfb6f56f3bcba60023f7edbd685163fcd070023f7edbd5bd44458d070023f7edbd5bd163f8d070025b8fdfb6f56f3bcd07002538fdfb6f56f3406a70023f7edbd6996f458ba70023f7edf36f56f458d070023f871fb6f56f458a270023f8e1fb6f56f3406a70023f7edbd458d01284170023f7edf16f56f458ba70023f7edbd5bd3d458d07
  | 7, 0, 6 => 0x23f7edbd5bd163400770023f7edbd5bd163405470023f7edbd5fd6f458d070023f7edbd5bcef3409970023f871fb6f56f4584a78fdfb6f56f458d02a88780023f7ed6f589163403270023f7edbd5bd16340b87001fb6f5925bd163400a70023f7edbd5bd2e458d070023f7edbd6a96f458d070023f8e1bd6ad6f458d07000007edbd5bd163640a68fdfb6f56f458d021c6a8001fb6f56f541163400a70023f7edbd5bcef3b0d07
  | 7, 0, 7 => 0x1fb7c5bd5bd163400a70023f7edbd5bd163640a70024e8fe267edbd5bcd07002528fdfb6f56f458d070023f7eddf6f56f3bcd070023f7edbd5bd16340ba70023f7edbf6f56f458d070023f899bd5bd163fcd070023f7edbd5bd16340a97001fb755bd5bd163400a70025b8fdfb6f56f4588778fdfb6f56f458d021c7e8000008fdfb7556f458aa60023f8e1fb6ad6f458d070025c8fdfb6f56f458d070023f7edbd5bd16340807
  | 7, 0, 8 => 0x23f7edbd5bd4d3406a70023f8e1fb6f56f458ba70023f7edbd6ad163404a70023f6f56f458d02d02170023f7edc06f56f458d07000007edbd5bcef3400a60023f7edbd5bd6b458d070023f7edbd458d0128477000008fe077edbd5bd1660023f7ede66f56f458d070023f7edd16f56f458d07001fb6f5a65bd163400a70023f899fb6f56f458ba70023f7edbd6996f3a4d070023f7edbd5bd2b458d070023f6f56f458d00c8217
  | 7, 0, 9 => 0x23f7edc96f56f458d07002408fdfb6f56f458d07000008fdbd458d01282160023f7edbd6716f458d070023f7ed6f458d02d03270023f7edbd5bd50458d07000008fe1c7edbd5751660023f7edbd458d01284570023f7edf56f56f458d070023f8d5fb6f56f458d070023f7ed6f458d00c8217002538fdfb6f56f458ba70023f8f9fb6f56f458d070023f6f56f458d02702170025b8fdfb6e56f458d07002498fdfb6f56f3406a7
  | 7, 0, 10 => 0x23f7edbd6a56f458d070023f8c9fb6f56f3bcd070023f7edbd5bcef3400a78fdfb6f56f458d01a84a80023f7edbd5bd34458d070023f7edbd5bd163409a70023f7edbd6496f458d070023f871fb6f5ab5bd1670023f7eddf6f56f4588770023f7edbd5bd163acd070023f7ed6f458d02703270023f7edc36f56f458d070023f8bdfb6f56f458d070023f7edbd5ed6f458d07000008fdfb6f56f458d960023f7edbd5bd34340a27
  | 7, 0, 11 => 0x23f7edf16f56f458d070023f7edbd5bd68458d07002578fdfb6f568458d0700000925fb6f56f458ba60023f7edbd5bd093406a7000008fe1c6f56f458b460023f7edbd5bd163e4d070023f7edd56f56f458d070023f7edbd6916f458d07000008fe1c6f56f458216000008fe367ed6f458d06000007edbd5bd1621c0a6000008fdfb6f56f458c360023f7edbd6c96f3406a7000008fdfb458d01283260023f7edbd458ff3404a7
  | 7, 0, 12 => 0x23f7edbd5bd36458d070024e8fdfb6f56f534d07000008fdfb6f56f3bcd060023f861fb6f56f458ba70023f7edbd6996f458d07002387edbd5bd163400a70023f7edbd5bd16408d07000008fdfb6f56f3406260023f7edc26f56f458d07000008fdfb6f56f4588d6000008fe1c7ed6f4583260023f871fb6f56f458ff70023f7edd66f56f458d070023f7edbd5bd163407a70023f871fb6f56f3406a7002267edbd5bd163400a7
  | 7, 0, 13 => 0x23f6f56f458d00841f7000008fe117edbd5bd1660023f7edbd5bd163b4d070023f7edb26ad6f458d070023f7edbd699163a4d0700000939fb6f56f424d060023f7eddc6f56f458d07002498fdfb6f56f458ba70023f7edbd5bd4d458ba70023f7edbd6956f458d070023f7eded6f550458d070023f7edbd5bd162e8a170023f885fb6f56f3bcd070023f8c9fb6f56f458877002537edbd5bd163400a70023f7edbd5bd1621c0a7
  | 7, 0, 14 => 0x23f7edbd64916340a270023f7edbd6b56f458d070023f7edbd6c96f458ba70023f7edbd5bd16340557002438fdfb6f56f3406a7000008fdfb6f56f458876002468fdfb6f56f458d070023f6f56f458d01a82170023f7ed6f458d00c82d70023f7edbd458d02e84a70023f7edbd54116340a270023f7edbd5bd16340937000008fdfb6f56f52cba60023f7edbd5bd16434d070025e8fdfb6f56f458d070023f80dfb6f56f458d07
  | 7, 0, 15 => 0x23f7edbd5bd163407d70025c8fe1c7edbd5bd1670023f7eded6f5a6458d07002578fdf76f56f458d070023f7edbd5bd16424ba78fdfb7b5bd5bd163408780023f7ed6f458d01a83278fdfb6f56f458ff3406a80023f899fb6f56f458d07000008fdfb6f56f3f0d060024a8fdfb6f56f458d070023f6f56f458d02a82170023f7edbd5bd623bcd070024e8fdfb6f56f424d070023f8c9bd5bd59458d070023f7edbd5bd163bc877
  | 7, 1, 0 => 0x8fdfb6f56f2e86a60023f88dfb6f56f458d070025b8fdfb6f56f3406a70023f7edbd5bd163400070023f7edd56f56f535167002497edbd5bd163400a7002538fdfb6f56f458d070023f7edbd541163404a7001fb6f56f535163400a7000008fdfb6e56f458d060023f7ed6f458d02a83270023f7edbd6c56f458d070023f7edbd5bd16448d070023f8e1fb6f56f458d070023f871fb6f56f458ba70023f7edbd5bd1d458d07
  | 7, 1, 1 => 0x23f7edbd5bd16340177002537edbd5bd62458d070023f7edbd5bd62458877000008fdfb6f56f458c960023f8c5fb6f56f458d070023f7edd26f56f458d070023f7edbd6096f458d070023f7ede16f56f458d070023f7edbd6316f458d070023f7edbd5bd163403070023f7edbd69916340a270023f7edbd5bd163402470023f7edbd649163404a78fdfb6f56f458d0288878002588fdfb6f56f458d07002578fdfb6f56f43cd07
  | 7, 1, 2 => 0x1fb6f56f459093400a70023f7edbd5bcef3409c78fdfb6f56f458d02889580023f7edf16f5163404a7000008fdfb6f56f458c660023f871fb6f5925bd1670024e8fdbd5bd16340217001fb6f5b25bd163400a70023f7edbd5bcef340b470023f7edd56f5163404a70023f7edd96f56f458d07002558fdfb6f56f458d070023f7edbd5bcef3402170023f871fb6f56f5411670023f7edbd5bcef3403270023f7edbd5bd16340987
  | 7, 1, 3 => 0x8fdfb7b5bd5bd163404a80023f7edd56f555458d070023f871fb755bd5bd167001fb6f56f458d00280670023f861fb6f56f458d070023f7eddf6f56f3406a70021c7edbd5bd163400a7000008fdfb6f4ef3404a60024e8fdfb5bd163403270023f7edd36f56f458d070023f7edbd5bd5d458d070023f7edbd5bd163400170023f7edbd699163404a70023f7eddd6f56f458d078fdfb6f56f458d021c4a80023f7edc26f5163404a7
  | 7, 1, 4 => 0x2578fdbd5bd163402170023f7edbd5bd16418d070023f7edbd5bd163401b70023f7edbd5bd162d08770023f871fb6f5a65bd1670023f871fb6f56f4590270023f7ed6f458d00c82f7002498fdfb6f56f458d070023f7edbd5bd1621c2170023f7edbd5bd4d458d07000007edbd5bcd01a80a60023f871fb7c5bd5bd1670023f7edbd5bd16340a17002538fdfb7b5bd458d070023f7edbd5bd1621c3270023f7edbd5bd162e89b7
  | 7, 1, 5 => 0x23f7edbd5bd2a458d070023f879fb6f56f458d070023f7edbd5bcd01a80a7000008fdfb6f59e5bcd060023f7edbd66d6f458d07002578fdfb5bd16340327000008fdfb6f51621c4a60023f7edbd5bd16340827000008fdfb6f56f52cd06002538fdfb6f516340a270023f8ddfb6f56f458d070023f7edbd5bd16374d070023f7edbd5bd162708770025b8fdfb6f56f458ba70023f7edbd5bcd01a8677000008fe1c7edbd5bcef6
  | 7, 1, 6 => 0x23f835fb6f56f458d070023f7ed6f458e93403270023f8e1fb6f5163404a70023f7edbd5bd16424d070023f6f56f565163402170023f7edbd6456f458ba70023f7edbd5bd163402c70023f7edbd5bd162e8b370023f7eded6f56f458b170023f899fb6f56f3fcd070023f899fb6f5163404a70023f7edbd5bd1643cd070025f8fdfb6f56f458d070023f7edbd6c96f458d070023f8c9fb6f56f3406a70023f6f56f458e9340217
  | 7, 1, 7 => 0x8fdfb6f56f3406a60023f7edbd5bd56458d07000008fdfb6f56f5349c60023f89a1c7edbd5bd1670023f7edc66f56f4588770023f7fdfb5bd163403270023f7ed6f565163403270023f7eddf6f56f458ba70023f6f56f458d021c217002538fdfb6f5163404a70023f7edbd5bd163400670023f871fb6f5ad5bd1670023f7edbd6216f458d070023f871fb6f56f458d070023f841fb6f56f458d07002428fdfb6f56f458d07
  | 7, 1, 8 => 0x23f8b1fb6f56f458d07000008fdfb6f56f4f51660023f7edbd5bcef340aa7002538fe1c7edbd5bd1670023f7edbd5bd163403f70023f82dfb6f56f458d07000008fdfb739bd5bd166000007edbd5bd162e80a60023f8e21c7edbd5bd1670023f7ed6f458d021c3270025b7edbd5bd163400a70023f7edbd5bcef3406a70023f7b5bd5bd163402170023f8e9fb6f56f458d078fdfb6f5a65bd163406a80023f7edbd5bcd01a8627
  | 7, 1, 9 => 0x23f7ed6f458d0288327001fb6f56f469163400a70000096df16f56f458d060024e8fdfb6f56f458c370023f8c9fb6f56f458ba70023f7edbd5bd162e80a7002438fdfb6f56f458d070023f7edd56f56f3e4d07000008fdfb6f56f5111660023f7edbd5bd163407670023f7ed795bd163403270023f6f56f458d02882170023f7edbd5bd163407970023f7edbd5bd3d458ef70023f6f5765bd163402170023f7eded5bd16340327
  | 7, 1, 10 => 0x23f7edbd5bd1621c7e70024e8fdfb6f56f3bcd070023f6f56f458d01282170023f871fb6f56f5751670023f7ed6f491163403278fe267edbd5bd163406a8002498fdfb6f5163404a70024d8fdfb6f56f458d07002418fdfb6f56f458d070023f7edbd5bd162a88770023f7edbd5bd4d3fcd070023f7edbd535163404a70023f7edbd5bd163409b7001fb77dbd5bd163400a70023f7edbd5bd623406a70023f7edbd5bd1621c6a7
  | 7, 1, 11 => 0x23f81dfb6f56f458877002488fdfb6f56f458d070023f7edbd6c9163404a70023f7edbd5bd163403c70024f8fdfb6f56f458d07002498fe1c7edbd5bd1670023f7edbd5bd163b0d070023f7ed6f458d01283270023f871fb6f56f5351670023f7edbd5bd3f458d070023f7edbd5bd163bcba70023f7edbd5bd16398d078fdfb6f56f458d02e8878000008fdfb6f56f458ba60025b8fdfb6f56f458d070025b8fdf16f56f458d07
  | 7, 1, 12 => 0x23f7edbd5bd163401d7002428fdfb6f5163404a70023f7edbd5bcd02d06a70023f7edbd6456f458d070023f7edbd5bd163409970023f7edbd5bd093fcd070023f7edbd459093404a70023f7edbd5bd16340b370023f7edbd5bcd01a8217002327edbd5bd163400a70023f7edbd5bd163406e70023f7edbd5bd16340ad70023f7edbd5bd162a8a270023f7edec6f56f458d070023f7edbd5bcd01a83270023f7edbd6596f458d07
  | 7, 1, 13 => 0x23f7edbd5bd46458d070023f871fb6f56f459097000008fe386ad6f458d060023f6f5ab5bd163402170023f7edbd5bd62458ba70023f899fb6f5a65bcd07000008fdfb6f4d01a84a60023f7eddf6f56f458d070023f7edbd5bd16340a070023f871fb6f5b25bd1670023f7edbd5bd1a458d070023f7edbd5bcd02706a7002578fdfb6f56f3bcd070024e8fdfb6f56f4588770023f8bdfb7c5bd458d070023f871fb6f5163404a7
  | 7, 1, 14 => 0x23f7edbd5bd163409778fdfb6f56f535163406a80023f7edab5bd16340327001fd7edbd5bd163400a78fdfb755bd5bd163408780023f8d1fb6f56f458d070023f7edbd5bd16340517001fb6f56f458ef3400a70023f805fb6f56f458d070023f7ede96f56f458d070023f88dfb7c5bd5bcd070023f7edbd5bcef3a4d07000007edbd5bd163400a60023f7edbd458d01283f70023f7edea6f5b2458d070023f872107edbd5bd167
  | 7, 1, 15 => 0x23f7edbd5bd162e83270023f8c9fb6f56f458d070023f7edbd5bd163403570023f7edbd5bd163400a70023f7edbd5bcef340877000008fd6f458d00c82160023f7edbd5bd163400470023f6f56f458ff3402170023f7eddb6f56f458d07000008fdfb77d6f3bcd06002578fdfb6f56f4588770023f8ea1c7edbd5bd167001fb6f56f458d0028057000008fe1c7edbd5bc6a60023f7edbd5bd593bcd070023f7edbd5bd16340677
  | 7, 2, 0 => 0x23f7edbd5bce53406a78fdfb6f56f459093406a80023f7edbd5bd594588770023f7edbd5bd162e89c70023f7edbd5bd58458d078fdfb6f56f541163404a8001fb6f56f589163400a70023f7edbd5bd162e8b470023f7edbd5bd163a48770023f7eded6f56f3bcd070023f7ed6f458ff3403270023f7edbd5bd162e82170023f6f56f458da3402170023f7edbd5bd4f458d070023f7edbd5bd163402a70023f8b21c7edbd5bd167
  | 7, 2, 1 => 0x23f7edf76f56f458d07000008fdfb6f56f490d060023f7f5fb6f56f458d070023f7edbd5bd16340cc70023f7edbd5bd163403770023f7edbd6996f534d070023f885fb6f56f458d070023f7edbd5bd163bcd07000008fdfb6f592458a26002578fdfb6f56f458c970023f7edbd5bd16340627000008fdfb6f56f458d060023f7edbd5bcef340a270023f8c9fb6f559458d07000008fdfb6f5162e84a60025b8fdfb6f5163404a7
  | 7, 2, 2 => 0x23f7edbd6dd6f458d070023f7eded6f56f3f0d070023f6f56f458d02e8217000008fdfb6f5a1458d060023f7edbd6d96f458d07001fb6f56f458d00c80a70023f7ede86f56f458d070023f7edbd5bd163a0d078fe387edbd5bd163408780024e7edbd5bd16424d070023f7edbd5bcd02a86a70025b8fe1c7edbd5bd1670023f7edbd5bd163401970023f7eded6f56f4588770023f7edbd5bd163400570023f7edf06f56f458d07
  | 7, 2, 3 => 0x23f7edde6f56f458d070023f7edbd5bd62458d07000008fdfb6f56f458176000008fdfb7b550458d060023f701bd5bd16340217001fb6f56f458d02700a70023f8edfb6f56f458d070023f7ed6f458d02e8327000008fdfb6f58c5bd1660023f7eddf6f5163404a70023f8cdfb6f56f458d070023f7edbd5bd162888770023f7edbd5bd4b458ba7001fb6f56f458d02d00a70023f7edbd5bcef3404a7001fb6f56f458d00840a7
  | 7, 2, 4 => 0x24e8fdfb6f56f3406a70023f7edbd6156f458d070023f6f5925bd163402170023f7edbd6516f458d070023f871fb77dbd5bd167002408fdbd5bd163402170023f7edbd5bd163402770023f8b9fb6f56f458d070023f7edd76f56f458d070023f6f56f541163402170023f7edbd5bd163f0d070023f805fb6f5163404a78fdfb6f56f458d0270978000007edbd458d01280a60023f7edbd6996f424d07002577edbd6c96f458d07
  | 7, 2, 5 => 0x23f7edbd5bd162e8aa70023f7edbd5bd27458d070023f7edbd5bd163403270023f755bd5bd163402170023f7ed925bd163403270023f8c9fb6f5163404a70023f7edbd458d01280a70023f7edbd5bd162e86a70023f7edbd58959458d0796e3f7edbd5bd163406a8000008fe187edbd5bd1660023f8e1fb6f56f418d0700000871fb6f56f4580a60023f7ed6f541163403270023f7edbd5bd16430d070023f7edbd5bd1621c4a7
  | 7, 2, 6 => 0x23f8ca1c7edbd5bd1670023f7edbd5bd163409c7000008fdbd5bcef3402160023f871fb6f56f4580a70023f7edbd6796f564d070023f7edd55bd163403270023f6f5a65bd163402170024c8fdfb6f56f3bcd070023f7edbd5bd16340b470023f7edef6f56f458d070023f7edbd5bd243403270023f7edbd5bd163401270023f7edbd5bd163402170023f7c5bd5bd163402178fdfb6f56f535163408780023f7edbd6ad6f3bcd07
  | 7, 2, 7 => 0x23f7edbd5bce93406a7002518fdfb6f56f458d070023f7edbd6ad6f4588778fdfb6f5b25bd16340878000008fdfb5bcef3403260023f7edbd5bcff3bcd070023f7edbd458ef3404a7000008fdfb6f59b3bcd060023f7eda65bd163403270023f7edbd5bd16340b17000008fdfb6f5163404a60023f7edca6f56f458d07000008fdfb6f56f458826002578fdfb6f56f3406a7002448fdfb6f56f4588770023f7edf15bd16340327
  | 7, 2, 8 => 0x23f7edc66f56f458d070023f7edd56f56f458aa70023f7edbd5bd4e458d07001fb6f56f458d02a80a70023f871fb6f56f458ef70023f7edbd6396f458d07000008fdbd5bd1621c2160023f7edbd5bd593406a78fe1c7edbd5bd163408780023f7edbd5bd16084177000008fdfb6f555458d060024e8fdfb6f56f458ba7000008fe1c7edbd5bd166000008fe107edbd5bd166001fb6f56f458d01a80a70023f7edbd5bd3d3bcd07
  | 7, 2, 9 => 0x23f7eded6f56f3406a70023f7edbd5bd163400270023f7edbd5bd16340b670023f8e1bd5bd163402170023f6f56f475163402170023f7edbd5bd16340a87002568fdfb6f56f458d070025b8fdfb6f56b458d070023f7edbd589163404a70023f7edbd6796f458d07000008fdfb5bd1621c3260023f7edbd5bd163fc8770023f899bd5bd16340217000008fdfb7a9bd458d060023f7edbd5bcd021c6a70023f7edbd5bd4b458d07
  | 7, 2, 10 => 0x23f895fb6f56f458d070023f7edbd5bd163401f70023f871fb6f56f5891670023f7edbd5bcef340ba7001fb6f56f458d00280870023f7edbd5bd16394d070023f7edbd5bd163402d70023f8e1fb5bd163403270023f7edbd5bd162e88d7002578fdfb6f56f458ba7000008fe266f56f3fcd060023f8ce1c7edbd5bd167002538fdbd5bd163402170023f899fb5bd163403270023f889fb6f56f458d070023f7edbd5bd163400b7
  | 7, 2, 11 => 0x8fdfb6f56f458ef3406a80023f7edbd49d163404a70023f7edbd458d01283270023f7edbd5bd163a4ba70025b8fdfb6f56f448d070023f7ed6f458d00c8307001fb6f56f458d93400a7002598fdfb6f56f458d070023f7edbd5bd163406a70023f7edbd5bd4d4589c70024e7edbd5bd163400a70023f7edbd5bcd01a85f70023f7edbd5bcd01a86570023f7edbd5bcd02886a70023f6f56f458d0084177002538fdfb5bd16340327
  | 7, 2, 12 => 0x8fdfb6f56f4d0d06001fb6f56f458d00280970023f7edd55bd16340aa70023f7edbd5bd163407e70023f7edbd458d02704a70023f7edbd5bd1621c8070023f7edbd5bd503bcd070023f7edbd60d6f458d070023f7edbd6d56f458d070023f7edbd458d02d04a70023f7edbd5fd6f4588770023f7edbd5bd59458ba7002458fdfb6f56f458d070023f7edbd458d01282170023f7edbd5bd16340aa70023f8d9fb6f56f458d07
  | 7, 2, 13 => 0x23f7edbd5bd49458d070023f81dfb6f56f458d070023f7eded6f56f458ba7002498fdbd5bd163402170023f871fb6f56f458b470023f6f56f53516340217002577edbd5bd163400a70023f7edbd5bd163407270023f871fb6f56f4581270023f871fb6f56f4582170023f8d9fb7c56f458d070025b8fdfb6f56f458cc70023f7edbd6496f3bcd070023f871fb6f56f4583270023f7edbd5bcd01a84a70023f7edbd5bd162e8877
  | 7, 2, 14 => 0x2548fdfb6f56f458d070023f7edbd5bd162e8a270024e8fdfb6f56f458d070023f871fb6f55d458d07001fb6f56f458e93400a70023f7edbd5bd50458877002498fdfb5bd16340327000008fe1c7edbd4584a60023f7edf16f56f3bcd070023f7edbd6416f458d070023f7ed6f535163403270023f7edbd5bd163400870023f7edd56f56f3bcd070023f871fb6f56f4589c7000008fdfb6f56f3e4d060023f6f56f458d00841b7
  | 7, 2, 15 => 0x1fb6f56f458d021c0a70023f7edbd5bd163402f70023f845fb7c5bd5bd1670023f6f56f459093402170023f7edbd5bd16340c37000008fdfb6f5a63a4d060023f7edbd5bcd01a85c70023f7edbd5bd16340437001fb6f56f565163400a70023f8c9fb6f550458d070023f7ed6f458dd3403270023f6f5b25bd163402170023f7edbd6496f4588770023f7edbd5bd163400f70023f7edbd5bd16364d070023f7edbd6996f3bcd07
  | 7, 3, 0 => 0x23f7ed6f459093403270023f7edbd5bd163409070023f7edbd5bd163400370023f7edf46f56f458d070023f7edf16f56f4588770023f7edbd5bcef3b4d07002497edbd5bd16340ba70023f7ed6f458d00c82c70023f7edce6f5ab5bd1670023f871bd5bd16340b470023f7edbd5bd163400970023f7edd56f56f4588770023f871bd5bd16340217000008fdfb6f56b458d060023f7edbd6ad6f3406a70023f7edb25bd16340327
  | 7, 3, 1 => 0x23f8c9fb6f5a6458d070023f7edbd5bd16340287000008fe2f7edbd458d06000008fdfb6f56f3bc8760023f7edbd6496f458a270023f7edbd6996f4588770023f7edbd5bd163408d70023f871fb5bd163403270023f7edbd5bd40458d07002578fdfb6f56f458d07000008fdbd5bcd01a82160023f7edd46f56f458ba70023f7edbd6e56f458d070023f7edbd5bd162e84a7001fb7b5bd5bd163400a70023f7edbd5bd1621c7a7
  | 7, 3, 2 => 0x23f7fdfb6f56f458d070023f845fb6f56f458d070023f7edbd5bd59458d070023f7edbd5bd60458d070023f8e1fb6f56f3bcd070023f7edbd6856f458d070023f7edbd458d02a84a7000008fdfb6f56f448d060023f7edbd5bd163a4d070023f7edbd5bd163403870023f899fb6f56f3bcd07001fb6f56f458d02880a7000008fdfb5bcd01a83260023f7edbd5bcff3406a70023f7edbd458d01a84a7001fb6f5735bd163400a7
  | 7, 3, 3 => 0x23f7edbd5bd66458d078fdfb6f56f458ef340878000008fdfb6f56f458cc60023f7edbd58950458d070023f871fb6f56f458aa70023f7eded5bd50458d070023f7edbd5bd163408770023f7eddf5bd163bcd070023f7edbd5bd44458ff70023f7edbd5bd1639cd070023f871fb6f56f4586a70023f7edbd5bd4b340ba7000008fdfb6f568458d06000008fe237edbd5bcd06002538fdfb6f56f3bcd070023f7edbd68d6f458d07
  | 7, 3, 4 => 0x23f7edbd5bd16340957002538fdfb6f56f4588770023f7edbd6316f5651670023f7edbd5bd1640cd07000008fdbd5bd162e8216002418fdfb5bd163403270025b8fdbd5bd163402170023f7edbd5e56f458d070023f7edbd5bd16380d070023f8e1fb6f56f4588770023f8b5fb6f56f458d070023f7edbd5bd1621c7d70023f7eded6f56f458d070023f899fb6f56f4588770023f7edbd6ad6f458ba7001fb6f56f458d01280a7
  | 7, 3, 5 => 0x23f7edbd5bd16340c970023f7eded6f559458d070023f7edbd5bd163405f7000008fdfb5bd162e83260023f7edbd5bd163fcba70023f7edbd5bd163406570023f7edbd458d01284370025b8fdfb5bd16340327002538fe327edbd458d070023f7edbd5bd16340a270025a8fdfb6f56f458d070023f7edbd5bcd02e86a70023f7edbd5cd6f458d070023f7edbd5d96f458d070023f7edbd5bd16340b770024e8fdfb6f5163404a7
  | 7, 3, 6 => 0x1fb6f5ab5bd163400a70023f7edbd5bd16340c67000008fdf76f56f458d060023f7edbd5bd163404170025d8fdfb6f56f458d070023f7edc76f56f458d070023f7edbd63d6f458d07002498fdfb6f56f3bcd07000008fdfb6f56f418d060023f6f56f458d00841d70024e8fe1c7edbd5bd1670023f7edbd5bd24458d070023f7edbd5bd4d3bcd07002578fe387ed6f458d07000008fe326f559458d060023f7edbd69962458d07
  | 7, 3, 7 => 0x23f7eddf5bd16340327000006f56f458d00840a6000008fdfb6f56f43cd060023f7edbd6496f3406a70023f7edbd5bd163400d70023f7edbd66d6f3bcd070023f7edc36f56f3406a70023f7edbd5ed6f3406a70023f7edd46f56f458d070023f7edbd5bd163404a7002578fdfb6f5163404a70023f7ede26f56f458d070023f7edbd56516340a270023f7edbd5bd503406a70023f77dbd5bd163402170023f7edbd61d6f458d07
  | 7, 3, 8 => 0x8fdfb6f56f458126002538fdfb6f56f458c670023f7edbd458e93404a70023f7edbd5bd4d4588770000094dfb6f562458d060023f7edbd6c96f3bcd07
  | 8, 0, 0 => 0x8fdfb6f56f53516341e538fdfb6f56f458d078fe387edbd5bd16341e3f899fb6f56f458d070023f7edbd5bd1621d8008fdfb6f56f3bcd068fdfb6f5a65bd16341e3f7edf16f56f458d078fdfb755bd5bd16341e3f7edbd6496f458d078fdfb6f56f54116341e3f7edbd5bd16340ba70023f7ed6f458d00c9a3f7edbd5bd163fcd070023f6f56f458d0085a3f7edbd6ad6f458d07
  | 8, 0, 1 => 0x8fdfb6f56f458d0085e3f7edbd5bd163403278fdfb6f56f58916341e3f7edbd5bd163bcd070023f7edbd5bd16341a3f8c9fb6f56f458d078fdfb6f56f458d0029c007edbd5bd163400a68fdfb77dbd5bd16341c008fdfb6f56f458ba696e3f7edbd5bd16341c008fdfb6f56f3406a68fe1c7edbd5bd16341e3f7edbd5bd16424d078fdfb6f5b25bd16341e498fdfb6f56f458d07
  | 8, 0, 2 => 0x8fdfb6f56f458d0129e3f7edbd5bd16340a278fdfb7b5bd5bd16341e3f7edbd5bd163408778fdfb6f56f56516341e3f7edbd5bd163a4d0795e3f7edbd5bd16341e4e8fdfb6f56f458d078fdfb6f56f458d02a9e3f7edbd5bd163406a70023f871fb6f56f4598008fdfb6f5163404a68fdfb6f56f458d0271e3f7edbd5bd16340b47
  | 9, 0, 0 => 0x8fdfb6f56f458d06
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
  | 0, 0 => 0x3fc0fe0c000000f0f3c7a00000e3332cd9c0000073334c9800000fc3c30e1400003f00fc07c0000003fff000c0000000003fff
  | 0, 1 => 0xfc60f000000e14707fff00fc07c1c1ff0000001f00fffc0fffc00303fff00000000c00003ffffffff00000fffff000000003f0003ffc
  | 0, 2 => 0x1ce00000cd9c0073800000000ffe31fffffffffff8c473334c98ffe3100000ffffff8c400000c98ffe31000000003f183ff0f0c385
  | 0, 3 => 0xfffff000000003f0003f0003ffcfc00000000fff38f8000ff03f83e3e0000000fe0c0e7c00f0f3c7a039f000000f1e80073b8cccb367
  | 0, 4 => 0x60f003c30004007fff00fc07c001ff0003f0003fffffffffffffffffffffff0003ffffc0ffffffffffff00000ffffffffc00003ffc
  | 0, 5 => 0x3fff00000f8000ff03f8303e0003fc0000c0e7c00f0f0002001ce03332cd9c007380ccc8003ffe3100ccd32600f8c403334000
  | 0, 6 => 0xfffff03ffffffff00000ffffffc03fffffffffffc0fffff0003ffc03fff03ffffffc0fffc0fffc00303fff03fff00000fffc00000000
  | 0, 7 => 0x1cee00320193ff8c470034c981c0311cccd3260700c4700340181c1fffc03f0013f183ff000c3851c1fffc00301f07003ff000c004
  | 0, 8 => 0x1c1ff0000000000073bf00fc06400000fc03f00007073bf00c807c1c000fc00001f00e7c0000f3c7a001f00003c01e00073b800cb367
  | 0, 9 => 0xffffffc03f33f0707ffffffffff1c1ff03fc0fe0c707ffffffc07f1c1fffc03ffffc707fff00fc07c1c1fffc03f0000707fff000007c
  | 0, 10 => 0xffe311c0c13263f1807f0f0c385fc6011c0c102007ffffffffc07f1fe00fffc001fc7fffff33fc07cffffffc03fffff8f803f00fff83
  | 0, 11 => 0xe0600003c00e040073b8ccc8307001cee0302cd9c0003b80c08305fc6311c0cd0263f183ff030c084ffe31fffff0e1fff8c473334080
  | 0, 12 => 0xfc60f000000003f0003f0f0c38400000fc3c30003f1803f0f00385fc00efc3020e17f0003f0000384e3e0003fc00e0f8f80000f03f83
  | 0, 13 => 0xffffffc3c30e1ff183ffffffffffc60f03c3cf1ebf183fffffc387fc60ffc3c3fffff183ff0f0c385fc60ffc3c30003f183ff0000384
  | 0, 14 => 0xfc63ffc3cf0e77fffffffffc387ff9f0ffc3c0e1bff8fff3f3c385fc7fffc3ff0e17ffffff0f0ffff039f0fc3c3f1ebff8fff0f0cf9d
  | 0, 15 => 0xffe001ccc03263f000070000c98e3e0000cc032000e7c0030f0c780383003c3cf1e80e0c003030c18fc7fffc3ff0ff781fc000ff03f9
  | 1, 0 => 0xffe311cccd3263ff8c473334000ffe311c0003263ff8c403300c80ffe3100c0c3063ff8c400000000fc0001cccd32600000073334000
  | 1, 1 => 0x1ce1cccdcd9fff8fc73334f9dffe31fffffffffff8c78cccb367ffe31fcfcf3e77ff8c7f33fccfcffe311ffff326fff8c473337fff
  | 1, 2 => 0xffe3ffcfcf3e740e0fb83c38f1dffffffccff33f38ff3b833c8ce4fffff1ffff326ff07387ccc8c9bfffff1ccff3263ffffc73337fff
  | 1, 3 => 0xcc03f1f047c3c70e2001ce03030cd9c007000c0c3062001c0000000000000000c0c00000000000000c180000000c003002
  | 1, 4 => 0x1c003330cd8c700c47cc3731b0000ee3302cc1c007380cc033670000003fc0fe0c000000cc0330300000000000000000000cc00000
  | 1, 5 => 0x3300cc0c0000000000000001c0e3030cd980f8c783337364001cee0000cd9c0000380003364000000000000000000380000000
  | 1, 6 => 0xe3332cc0c007038cccb062ffe31e33323260000038ccc800000000000000000007038ccc336700000e3300cd9c0000380003364
  | 1, 7 => 0x1ce1cccd32600073b80c08305001cee00320190007380ccc8003001ce00000cd9c007380000000000000e3332cd9c000038cccb364
  | 1, 8 => 0x1ce03330cd8c007380cc03303001ce0330000000073800003300001ce03030c188007380c0c0000001ce00000c180007380c003002
  | 1, 9 => 0x1cee3332cd900073b8cccb303001cee3332c1880073b8ccc8000001cee3300cd9c0073b8c0c3366001cee0000cd900073b80000000
  | 1, 10 => 0x1ceff332fffc0073b8ffcbfe7001cee3f3efdfc0073bfcfcf3e7001ceff33fcdfc0073b8ffff367001cee3332fffc0073b8cccb367
  | 1, 11 => 0x1ceff33fcd9c007fb8ccfb37f03fffe3fffcd9c0073b8ffff367001ffe333fcd9ffffff8cccbfff001ceffffffffc0073bfffff367
  | 1, 12 => 0x3c0000000000000003c00fc7cfff3f3cf9ff1f3ff0f0c385001ceff3f3cd9ff183ffcf0f387e0600033c0ce0c707fffccff37f
  | 1, 13 => 0xf1e00000000000000000000000000000000000000000039c003c30f1887e03fff00fc060380003c00f0080e00000000000
  | 1, 14 => 0x3030f1e0000000c003c7a0383000c0cf1e00183c00f0fc79001f00003cf1e00073800003f7f039f000000f1e8000000f0f3c7a
  | 1, 15 => 0x3c3c00000000000000000039c003c30f1e80e0000f003c7a0380000000f1e0000000f003c78001c003030f1e80070000003c78
  | 2, 0 => 0x1c003c3cf1e8000000f0f3c780000003c3c00000000000003c780380003c3cf008007000f0f30620383003c3c3063f183c0f0f0385
  | 2, 1 => 0x39f000000f1e00e7c000000000039f003c00f0080e7c00c0c3062039f0fc3c30e140e7c0000f0078039f00000000000e0000f0f3c7a
  | 2, 2 => 0x39f003c3cfffc0e7c00f0f3c7a039f003c3cf1e00e7c00f0f3c02039f003c3cc1880e7c00f0f0000039f003c00f1e80e7c00c0c3c7a
  | 2, 3 => 0x3ff103cfdf1e80e7fc0f0ffc7afffff03c3cfffc0e7f80f0f3f7f03fff03c3cf1ec0e7c3ffffffff039f003ffcffec0e7c00ffffc7b
  | 2, 4 => 0x1f9ffffc3ff1f8707ffff0fc07c1c1fffc03ff1f00fffc0ffffc7b03fff03c3cf1e80e7c00ffffc7a03ff003ffcf1ec0e7f80fcfbc7b
  | 2, 5 => 0xfde00e73b8fccbf67001cee3f32cd9c0073b8cccbf670380003f00fc0ffffc47f3f7cfaffe311fcfd3263ff8c473337cf8
  | 2, 6 => 0x1cee3332cd9c0000380003f7c0000000000f1e00e7c00fcf3f7b039f003c3cf1e80e7c00fcf3c7a039f003c3cfde8000000cc03f7b
  | 2, 7 => 0x39f0e3c3cfdf80e7c00f0f3c7a001cee3332fdfc007380cc03f7b001ce03030f1e80073800003c78001cee3332cd9c0073800000000
  | 2, 8 => 0x1ce03c3cf1e00e7c38fcfbc7a039f003c3cf1e80073b8fcfb367001ce03c3c00000073b8cccb367001ce000000000000038fcf8000
  | 2, 9 => 0xe00000000000000000000000000039fee3f3efdfc0e7f80fcf3f7b039fe03c3cf1e80e7fb8cccb367039fe0000000000073b8fcfbf7f
  | 2, 10 => 0xe380003f00fe0f8e0000f003f82e000003300fe0f8000000003f800000003300cc0f807fc000fff80e3e0000000fe0f8000000003f80
  | 2, 11 => 0x380003fc0fc0c0e0000ff03c020000003fc0cc0c000000ff000001c1ff03fc001f00f8000ff000030000003fc000000000000000000
  | 2, 12 => 0xe3e000000000038f8000f003c02e3e0003300cc0f8f80000f00381e3e00fc03f01f38f80000000000e000003fc0fe0f800000ff03f80
  | 2, 13 => 0xe3e0003fc0fe0f8f8000ff03f80e3e0003fc0f00b8f8000ff03303e3e0003fc000038f8000f003f82e3e0003300fe0f8f80000003f80
  | 2, 14 => 0xe3e3103fcdfe0fffffc0ff03fffffe0003fc0ffffff8c40ff03f9be3e00fffffffff8f8000fff3ffbe3e0003ffffe0f8f8000ff03fff
  | 2, 15 => 0xffe311ffcdfe6fff8c40ff03f83ffe311ffcd32638f8c00ff33f9bffe0ffffc3fe1ff183ffff0c385e3fff03ffffe0f8f8000fffff83
  | 3, 0 => 0xe3e00e3fc0ff9f8f8000ff03f83e01cee3332ff9c0073b8cccb367e0000e0000ff938ff000ffc3fe3e3e0003ff0fe0f8f8000ff03fe3
  | 3, 1 => 0xe3fce0000000038f8038ffcbf83e3e0003fc0fe0c0073b8ffcb367001ce03fc000000073b8cccb367001ce000000000000038ffc8000
  | 3, 2 => 0x3fc0f1e38e7c00f0f3ffa039f003c3cf1eb8000000003ff80000000000f1e38ff3b8ffcbfe7e3fce03fc0fe0f8ff3b8cccb367
  | 3, 3 => 0x39f003ffcfdec0e7c00fff3c7a039f003c3cf1e8000000fff0000e3e0003fc0ffef8f8000ff03f83e3e0003fc0fe0c000000ff03f7b
  | 3, 4 => 0xe0000e0000fff38ffc00fff3ffbe3ff003fc0fe0f8ffc00f0f3c7ae3ff00000000038f8000fff3ffbe3e0003ffcfe0f8f8000ff03f83
  | 3, 5 => 0xfc000f1e00000000003c7800000fc000cd900fffff000000300000fc00000000000000000000e3ffee3ffefffc0073b8fffb367
  | 3, 6 => 0xfc00000000fe03f000000003c78fc000e0000cd93f000070000c98fc00003fff000ff000000000000e0000fc000fe0000003f0003f7c
  | 3, 7 => 0xfc000ffffffffff0003f0003ffffc000fc000fff3f0003f0003f80fc000fc000f1e3f0003f0003364fc000fc0000003f000000003ff8
  | 3, 8 => 0xfc1c0ff030fffbff8c7f3337ffcffe311cccd3263ff8c7f3334c98fc60ffc3c3fff7f07fff00ffffcfc1fffc03f01f3ffffff0003fff
  | 3, 9 => 0x1ceff332fdfc0073bfcccb367001cefc00000000073b8cccb367001ce00000000000003fccc8000fc000ff300fffff0003f0003ffc
  | 3, 10 => 0xffc3c0003fe003ff003ffefc1ceff332fffff073bf0003ffcfc1cee3332cd9ff073800000000fc000ff332fff3f0003f0003ffc
  | 3, 11 => 0xff9f0ffc3cfffbfe7c3f0003ffcff9f003c3cf1ebfe7c000000000fc000ffc3cfff3f0003f0003ffc039f0ffc3cf1e80e7c00f0f3c7a
  | 3, 12 => 0xfc000fc000fff38f803fff03f83e3e0003fc0fe0c00003fff033670000003fc0cc0c00003fff00000ff9fefff3efffc0073bffcfb367
  | 3, 13 => 0xfffceffff2fffc0073bfffcb367ffe00fffc0ffffff803f0003ffcffe0003fc0ffefff8000ff03f83ffe00000000003f0003fff03ffc
  | 3, 14 => 0xfc0000000000000fff00000000003fc00000000000f0f000000000e333200000000000003fff00000000000003fffc3ffff3fff
  | 3, 15 => 0x3ffffffff000c0fffc0fffc00300000ffffffffc00003ffffc00300000fffff000000003fff0000000000ffc3c000000003fccc8000
  | 4, 0 => 0xffe31fffff3263ff8c7ffffc000ffe311cccd3263ff8c400000000fc60ffffff0e17f183ff0f0c3851c1fffffff01f0707fff00fc07c
  | 4, 1 => 0xfffffcd9c00003ffffc00000000fffffcd9000003ffffc00000000fffffcc0c00003ffffc000001c0fffffc18bff8c7ffffffff
  | 4, 2 => 0x1ceff332cd9c0073bf0003364001cee3ff2cd9c007380ff03303001cee3f3ecd9c007380f0f3062001cee3332cd9c0073800000000
  | 4, 3 => 0xf1e00e003fffffc02001ceffffffffc0073bfffff367001cefffffcd900073bfffff303001cefffffc1880073bffffc000
  | 4, 4 => 0x1ce0000000000e7c3fffffc7a039f0fffff00000e7c00fff3c7a039f003c3cf1e80e7c00000000000000ffffff1e000003ffffc000
  | 4, 5 => 0xe3e0003fc0fe0f8f80000000000e0000ffffffe000e7fbffffff7f039fe03c3cf1e80e7f800000000001ceffffffdfc0073800003c78
  | 4, 6 => 0xfc000fffff0003f0003f0003ffcfc0000000000038ffc3fffffffbe3fcefffffff9f8f803ffffff83e3e00fffff00038f8000fff3f83
  | 4, 7 => 0xfffff000000003ff803ffffffffffe0003fc0fe0fff80000000000ff9f0ffffffffbf073bfffffffffc1ce000000003f0003fffffffc
  | 4, 8 => 0xfffffe0000cd93ffffc0cc03303fffff03030c18bffffc73334c98ffffffc3c30e17ffffff00fc07cfffff03fff000fffffc00003fff
  | 4, 9 => 0xfffffe3f3efdffffffc0f0f3c7afffff03c3c0003ffffc00003c78fffff000000003ffffc0f003c02fffffe3332cd9ffffff8ccc8000
  | 4, 10 => 0xffffffc000fff3ffffff0000000fffff03ffcffeffffff8ffcbfe7fffff03fc0fe0fffffc0ff00000fffff00000fe03ffffc00000000
  | 4, 11 => 0xfffffffffffff3fffffffffff83fffffffffff1ebffffffffff367ffffffffff0003ffffffff03ffffffffffc3cfffbffffffcccbfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4954056000000095051428000006111044800000031110488000004814006000000090050028000000000000000000000000000
  | 0, 1 => 0x24206000000814302509005007c0c094000000150029080000000300a4200000000c00001b55515a8000006d55456a000001b55515a8
  | 0, 2 => 0x24ac600000891c92b1800002247490106d55476e12404031110c98490100000020412404000000810490100000020409081920500385
  | 0, 3 => 0x6dad600000a95db4251b5553ffc6d09400000a9518690925503f8361a4200000a80d2634095053c7a498d000000a14892b1984443367
  | 0, 4 => 0x60b002830004004a4900fc028001290002b0001b6b59b5553fff6dad66d554fffdb6b5800002a576dad600000a95db6b5800002a57
  | 0, 5 => 0x252902aab00000b9092ff0158302e4202a80000c0a5800a0a000224bce02222891c02d28088880034b4310088920400908402224000
  | 0, 6 => 0x6ffff02aaba95dbd6f40aaaea5402f6b6ffff56ac0bdadbfffd5ab02f6b02aab000c0bdac0aaac00302f6b02aab000c0bdac0aaac003
  | 0, 7 => 0x418ca00320191640c450034818180311c44d1260600c4500340181412d9002b0010d083e4000c2051c09d900030150500364000c004
  | 0, 8 => 0x1c1bd9002b0150506b6d00fc06c10129b403f00a070672d00d807c1c094b401401f1267c0900f287a081b02403c01e092f3a800ca267
  | 0, 9 => 0x5d1bdb403f21f0706f7f55fd5fc1c1bdd956b5750706f6d00fc07c1c1bdb403f01f0706f6d00fc07c1c1bdb403f01f0706f6d00fc07c
  | 0, 10 => 0xd9411180c12242410056070418090401180c102007bffedaafc07f1eed6b6a9401fc796f6d22fc07c7dbffb403fa9fdc6daed00fea2b
  | 0, 11 => 0xa0602483c00e0492d3b08c8830724acec03028d1c9083b00c08305984311c0cd0262510366030c08492421589c906024908462324080
  | 0, 12 => 0xb460f902830816d103760f0c38490409d83c30602d181b60f00385b420ed83420e16d001360500384a2e424abc00e0f8790920f02b83
  | 0, 13 => 0xb4e4fd83c30e1ed183ff5f5d7adb460fb569758b6d183f60f0c385b460fd83c30e16d183f60f0c385b460fd83c30e16d183f60f0c385
  | 0, 14 => 0xbc63fdc3cf0e76dbdbf6afac387b6964da9680e1ad98bf62f2c385b472fd83eb0e17f7b7f60f0ebd7d9cd9d83c3a74bf587f60f0cb95
  | 0, 15 => 0xdb4101ccc432636404071110c98c340008cc032012c6c0930f0c784b03025c1c70e12c0c013030c18bc7bffc3ff0ff6a1ec9b0ff03f9
  | 1, 0 => 0xdb4311cccd32636d0c473334c98db4311cccd32636d0c463324c90db43114c8d30636d0c442224810db4311cccd32624908473334488
  | 1, 1 => 0xb6ee71cccd9b3ffd8dc73334e9ddb4317dddd76e36d0c5c6665930db4315cdcd36636d0c4f3374cb8db4311cccd32636d0c473334c98
  | 1, 2 => 0xff63fdcfcf3e75bc8fb13c38f1ddf5bdbccff33f31d632a33c8ce4dbf7b1eeef326f66d6879998c9bdb5391ccef3263ffbdc73336edf
  | 1, 3 => 0x2000041100cc0243704ec3c70e224bc623030c99c027008c0c3062009c0020208108004008c0c10200008021010c180021000c003002
  | 1, 4 => 0x20bc263330cd8ce29cd5cc3731b24a4ec3302cc1c92b190cc0334720a424b740de0c829090cc0330320a4202200880c000010cc01100
  | 1, 5 => 0x24ac6c3300cd1c92b1a08802247249c4e3130cd98992978666736424ac6e1110cd9c9021384443364240848000089100000384441120
  | 1, 6 => 0x20b4ae3332cc8c027238cccb16249118e333264c0004238ccc91200010882222000092f1b8ccc336724ac6e3310cd9c92b1b8cc43367
  | 1, 7 => 0x24bce8e6669b3c92f3b08c8a34724bcea2232899c92f3a0888a24724bce82222891c92f3a0888a24724bcee3332cd9c906338cccb364
  | 1, 8 => 0x24bcee3332cd9c92f3b0cc8b34724bcec3322cd1c92f3b0cc8b34724bcea3232c99c92f3a8c8cb26724bcea3232c99c92f3a0c88b247
  | 1, 9 => 0x24bcee3332cd9c92f3b8cccb36724bcee3332cd9c92f3b8cccb36724bcee3332cd9c92f3b8cccb36724bcee3332cd9c92f3b8cccb367
  | 1, 10 => 0x24bceef776dfbc92f3baddcb7e724bcee7736ddbc92f3bacdcb3e724bcee7336cdbc92f3b8cccb36724bcee3332cd9c92f3b8cccb367
  | 1, 11 => 0x34beff733fcdbcb2ffb9ccfb37f26fefe3bbbcd9c9bfbf8eeef36724befe333bcd9db6f7b8cccbb7724bceef776dfbc92f3bbdddb7ef
  | 1, 12 => 0x200003c0050010400005003c00b4fcffb3f3cf9ed3f3f68f8e3c7b4fcffb3f3cf9ed393f6cf0f387a0e424b3c0ce0cf2fffdccff37f
  | 1, 13 => 0x4909025414f1e12424095053c784909000000a1400000095051428439c023c30f1895e1364f00fc064384003c00f0090e1000a002802
  | 1, 14 => 0x4919027434f1e1263409d053c7a4b0b025c1cf1e125a6c95a5fc79491b02543cf1e1b6b5895053e7f498d025414f1e92424095053c78
  | 1, 15 => 0x212027c3c50a0084800a0a00004b9d027c34f1e92e3409f053c7a4b8d027c14f1e92c2409f053c78499d027434f1e9267409d0d3c7a
  | 2, 0 => 0x4b9f027c3cf1e92c6c09f0f3c784b1b027c3cf1e12c6c09f0f3c784396027c3cf0a80a7809f0f346a4b13027c3c70e098c989f0f162d
  | 2, 1 => 0x4b9f027c3cf1e92e7c09f0f3c7a4b9f003c28f1492e7c08e0e38724b9f04a968a7492e7c09a0f287a4b9f002828a1492e7c09f0f3c7a
  | 2, 2 => 0x4b9f027c3cf1e92e7c09f0f3c7a4b9f027c3cf1e92e7c09f0f3c7a4b9f027c3cf1e92e7c09f0f3c7a4b9f027c3cf1e92e7c09f0f3c7a
  | 2, 3 => 0x4bdf127cbdf1e92e7e49f0ffc7a6fbf627c3cf9fdbefd89f0f3e7f4bbf227c3cf1ed2e7c1bf5f3dfa4b9f06fd7cf7e92e7c09f0f3c7a
  | 2, 4 => 0x5f9fdb7c3ff1f8786f6df0fd47c5d1bdb543ff1f12ffec9faffc7b4bffb27ebff1ed2f7e49faffc7a4bff227ebcf1ed2efe89f8fbc7b
  | 2, 5 => 0x6909065514fde19ef3b8fccbf6726bcee3f32dd9d96f3b8dccbf6763a4243f00fc0f6f7c4ff3f7cfadb5313fcfd72e36d2c4f7377cf8
  | 2, 6 => 0x24bcee7736ddbdb425395453f7c6d094a5414f9f1aefc99fcf3f7b6bbf227e3cf9ed2e7c19fcf3d7a6b9f067d3cfde9a6b499dc53f7b
  | 2, 7 => 0x6f9f4e7d3cfdf9be7d29f0f3e7e6dbdee7736fdfdb6f7b9dcdbf7f6dbdea7636f9fdb6f7a9d8dbe7f6dbdee3332edddb6f7a0888aa57
  | 2, 8 => 0x6fbfea7e3ef9fd2e7e39fcfbd7a4b9f8a7e3ef1e89afbb9fcfb76f26beea7e3ed9bc9afbb8eceb36726bee82a2a891c084a39fcf9528
  | 2, 9 => 0xe100000000a80200001255015806fbfee7f3efdfdbeffb9fcfbf7f6fbfea7e3ef9fdbeffb8ecebb776fbfe82a2aa95dbeffb9fcfbf7f
  | 2, 10 => 0xe3a424bf40fe0f8e1012f503f82e1a424b740fe0f869092dd03f83a0a424b740de0f844a5255aff80e1a4249540fe0f8400125503f80
  | 2, 11 => 0xe3e424bfc0fe0f0f1012ff03d82a2e424bfc0de0e8b9092ff037838e4944bfc057520b9092ff01583824004bfc05602090000aa00000
  | 2, 12 => 0xe3e424bfc0fe0f8f9080fa03e03e3e4243b80ec0f8f9092af02b83e3e4226a94a8af8f9080aa02a03e3e424bfc0fe0f8d0012ff03f80
  | 2, 13 => 0xe3e424bfc0fe0f8f9092ff03f83e3e424bfc0fe0f8f9092ff03f83e3e424bfc0fe0f8f9092ff03f83e3e424bfc0fe0f8f9092ff03f83
  | 2, 14 => 0xe3e634bfc9fe0fbfb592ff03fd7efed64bfc0ff5faf9492ff03f93e3e426ffd4feaf8f909bff53fabe3e424bfc0fe0f8f9092ff03f83
  | 2, 15 => 0xfbe735ffcdfe6fef9cd6ff27f93db4315ffcd7663af9c93ff33f9bf7e4fdbfc3fe1ed983f6ff0d785e3f6b4bfebfe0f8fdad2ffaff83
  | 3, 0 => 0xe7ec6ebfd0ff9f9fb1b2ff03fc7e5bceeb772ff9e92f3baddcb7e7e5084e9550ff938ff09affc3fe3e3f426bff0fe8f8fb09aff43fe3
  | 3, 1 => 0xe7fce82aa2a91f8fd2baffcbfa3e3f4acbfe2fe0e9bf3baffcb7e7a6fcecbfe2df1e9bf3b8eecb367a6fce82aa2891e09423affc95a0
  | 3, 2 => 0xcb4906ffd4f7e3ae7c1bf5f3ffacb9f06fd7cf7eba4241b5553ff8c90906d554f7e39ff3baffcbfe7e7fcecbfe2ff1f9ff3b8eecbb67
  | 3, 3 => 0xebff26fffcffef2f7c1bfff3dfacbdf027ebcf1ea09481bfff15a8ebed26ffd4ffefafb492ff03fd3e3e426ffd4feafafb49bff53ffb
  | 3, 4 => 0xed094ed554fff3affc9bfff3ffbebff24bfe8ff4faffc89faf3e7bebff202aa8a94faffc9bfff3ffbe3f626fffcfeaf8fd892ffa3f83
  | 3, 5 => 0xd9090fd554f7e364242d5053c78b4084fd554dfb24290bf55515ab90000fd55456a24000240000000efffeefffefffe9bfbbbfffb7ef
  | 3, 6 => 0xfd094d9540ff53f4252d5053e7cfd094f1110edd3f425271112edcfd09490000a953f425240002a54f1000fd554fea3f4253f5553ffc
  | 3, 7 => 0xfd094fd554fff3f4253f5553ffcfd094fd554fff3f4253f5553ffcfd094fd554fff3f4253f5553ffcfd094fd554fff3f4253f5553ffc
  | 3, 8 => 0xfd9d4ff574fffbfd2d7f7777ffcff4b59cccdbb736d0c7f7775db8fd69ffd7d7fff7f46f7f55ffffcfd1bdb403fa9f3f6b5bf5553fff
  | 3, 9 => 0xfdbdeff776fffed2f3bfdddb7efb4bceff776dfbed2f3bccccb367b4bce92222891e40423fddd95a8fdad6ff754fffff6b5bfdd53fff
  | 3, 10 => 0x92120ffd7c56a3fe353ff553ffefdbdeff776fffff6f7bfdddbffffdbdef3332eddff6f7a4888aa57fd19cff776fff3f4673fdddbffc
  | 3, 11 => 0xff9f4ffd7cfffbfe7d3ff5f3ffeff9f4b7c3cf9fbfe7d24a0a2a56ff1b4ffd7cfff3fc6d3ff5f3ffcdb9f0ffd7cf7eb6e7c2df0f3c7a
  | 3, 12 => 0xff494fffd4fff3cf90bfff53fabf3e42dbfc0fe0edbb1bfff537efb6ec6dbfc0df1e49003fff515a8ffbfefff7efffedafbbffdfb7ef
  | 3, 13 => 0xfffdeffff6fffedbf3bfffdb7efffed6fffd4ffffffb5bfff53fffffed6fffd4ffffffb5b6ff03fd7ffed692a80a95ffd253fff53ffc
  | 3, 14 => 0x92529fffff56a2494a7ffffd5a892529dbfeb5602494a6dfafd42892529f3bbb4482494a64aaac0009252992aab0003fffdbffff3fff
  | 3, 15 => 0x92f6bfffff56ae4bdae4aaac00392529fffff56a2494a7ffffd5a892529fffff56a2494a7ffffd5a892529fffff56a2494a7ffffd5a8
  | 4, 0 => 0xdb539fffff76e36d4e7ffffddb8db5399eeef32636d4e64aaac810b672ffffff5eb6d9cbf6afac3859e5bdfffff57f2796f6daafc07c
  | 4, 1 => 0xb6feffffffdfbedbfbffffff7efb65adfffffdfb2d96b7fffff7ecb2f6bfffffdeaecbdaffffff7ab92de9fffffd7ab6d4e7ffffddb8
  | 4, 2 => 0xb6feffffffdfbedbfbffffff7efb6feffbffbdf9edbfbf6ffaf7c7b6feff7fbfddbedbfbedfaff66fb6feff3bbbcd9edbfbe4aaae247
  | 4, 3 => 0xdb5b9b7ebff1e34f5a7fffffdaab6feffffffdfbedbfbffffff7efb6feffffffdfbedbfbffffff7efb6feffffffdfbedbfbffffff7ef
  | 4, 4 => 0xfffff92aaba95f6f7e7fffffdfadbdf9ffffff7eb6f7e7fffffdfadbdf9b7ebff1eb6f7e64aaae852db5b9ffffff7e36d6e7fffffdf8
  | 4, 5 => 0xf3f6bdbfebfe0fcfdae4aaaea03f3529ffffffea3ffffffffffffffffffb7ebff9ffffffe4aaaea57ffffffffffffffffffedfaffe7f
  | 4, 6 => 0xff5bdffffffff3fd6f7fffffffcff5bd92aaba953effeffffffffbf7feffffffffbfcfdafffffffabf3f6bffffffeafcfdafffffffab
  | 4, 7 => 0xfffff92aaba95fffffffffffffffffffdbfebff5fffffe4aaaea57ffdfdffffffffbffffffffffffffffff92aaba95ffd6f7fffffffc
  | 4, 8 => 0xffffff3bbbeddffffff4eeafb57fffffb3abbe9dfffffe7bbbeedffffffdabebaf5fffffedaafea7ffffff92aaba95fffffe4aaaea57
  | 4, 9 => 0xffffff7fbffdffffffedfaffe7ffffffb7ebff9ffffffedfaffe7ffffffb7ebff9ffffffe4faafe57ffffff3bbbeddffffffceeefb77
  | 4, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffeffefff7fffffdbfebff5ffffff6ffaffd7fffffdbfebff5ffffff6ffaffd7
  | 4, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 608 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 608 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 600 = true)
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
private theorem wjoin_576_608 : ∀ i, 576 ≤ i → i < 608 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_608 : ∀ i, 384 ≤ i → i < 608 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_608
private theorem wjoin_0_608 : ∀ i, 0 ≤ i → i < 608 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_608
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 608 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_608 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 608 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 6 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := z4_b0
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
private theorem z5_c3 : span (Z 5) 25 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 121 → Z 5 i = true := span_ok z5_c3
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 121 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := z5_m1_0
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
private theorem z6_c39 : span (Z 6) 13 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1261 → Z 6 i = true := span_ok z6_c39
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
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1261 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1261 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1261 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1261 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1261 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 6 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 902 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 902 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 902 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 902 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 902 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446724973922877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724973922877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446724973922877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113241__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (36 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (26 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113241__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446724973922877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446724973922877440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113241__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113241__k11

theorem PEqualNP.Outside.V_meta_113241__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627684543579196554337058816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113241__k11.Seven.upper, PEqualNP.Outside.V_meta_113241__k11.Seven.lower⟩
