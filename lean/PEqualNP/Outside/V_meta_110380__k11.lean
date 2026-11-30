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

namespace PEqualNP.Outside.V_meta_110380__k11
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
def goal_63 : Nat := 0xfffffffefcc00000fffffffefcc00000fffffffefcc00000fffffffefcc00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 35, 36, 37, 22, 38, 23, 39, 40, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 26, 28, 56, 27, 29, 57, 33, 34, 36, 40, 48]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [20998449272346, 21028413905968, 35249217744930, 35274887403044, 16630467538984, 20998634219546, 20981454479894, 35249217873956, 16630433849896, 35249151284770, 16583408756764, 35266229575984, 35274819772976, 35292100437032, 35291999379760, 21028514567714, 23197472858401, 16557353218074, 27625482756641, 35274988985380, 16600588624406, 35266397614114, 27625550584360, 21028413905456, 20955684941846]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 30
  | 5 => 744
  | 6 => 2285
  | 7 => 1073
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf71a7a33eefce9f3d75befa1bba3f85eb96b38eeb3c8345dad5bd135ac9db50099a8947e8f6b1a827d5d5fb3793fc85e6d7efb676c9d037b69c860175142d1654facb8794afd33ec49e8b3a1499cdba14352a75134f218ff31d031f81fcc84121b81835117b9e7151671a84a07a3dde204e94fc2048028a5
  | 5, 0 => 0x11f0e3c01144972611282bf110dbedb61027a05f0f8adb620f701e900f24a69d0f05e1ae0ed150cc0ea4a1dc0e72c5050e335cc80d786e810d3b0df90d16ac030cf90f3d0cad10e70bb96cbc0b69ed1b0b60cf190b5d775e0b4f8bc00af2b6a30ae691c30a705bc50a585d900a498ed10a40ed2f0a23c6aa096d338908ee3e1808c67b3d08ad806d088516fb080bf3ac07d16d0507d07aef07bfb5710787c6cf0723d2620641f6a60563b2c6054b1893052b0b760524cb0404440e3d041ed5b4041a3b0404062e71035376770300865902fcfb730208b0e301fae5b801d1df3601acecbb014e9b4a01422a43010a4a9000ecfc62004af456002b2f390022b480
  | 5, 1 => 0x26a1ee7d267ef4ae2670a5372633a8f12630aa9f258aab002535c53a2508abe32425393c240c91f923ab366923a6a1682370322b235284fc22f36aee22227fd521dfee1a21d296a021a3749021404ed2213a7f59210111c120f0f26b20bb03121fe2df191fcacef91fa20f7d1f44884e1f36166f1f139f521ea87b601e5a4a631de91c241dca6f101dbfce541c5c38861c4310941c2b873e1bf9464c1b1b13771a9d6fcc1a8a69231a2d7b811a0d4ae919aa57f61975e1531943d8a4190d465718eb915f1881394e181e4714181426421813849d17a841ed178a093b157b2601144518e3140eeee813a00de4138b3fbb137abb8d1325a0ff12fd39ce12e7a25c
  | 5, 2 => 0x3e425dda3e400e993e082e813dfc4e3a3deac3013dcb89a63da3ed8c3d4d62083ce03a823b82aa353b2872a13b0adc883ad358133a927ca53a53575139ea303438de12ee38cf264038203b8336d9a0a3354bb45834f5ce2434d0e682348e1f0e348155e733df84e4337118dc32c0b95831eea4433158cad130f51e9230b31fd630ab91a43032c26c2f6089592f2d895d2ed4c08a2ec936022e89b6ea2e10ea6d2da3bb5d2d4171812c99501e2c8944e92bfb39952bb3e5852b7c022e2b651da22b3f87b52b0762b62a201bad28e3ab1b28524eb427fcff4527d8e64d27d81fc327d7402127c4b3a527a5ee65273cab9e272a00ac2705625826e0a25d26a6e395
  | 5, 3 => 0x56243986561eef8255fd3b7955b4cff95526ebc854074e1a5315a1cb51cfd9ed515079bc4f29cdb14eef318b4e9c48574e8e3c2a4e79a5064e5c26aa4e4fa5914e2757fb4dd499e84dc9508b4d7d635f4d33d6714d0801414cef16c94c3240504bcfc8a64bba490d4bb976d94b726d194b3d496e4a879aa74a6483c34a2c002a498da52e4938846148ea7d8248b973d248a490d04853f894484bdb76483c2a52480d04fd480ccce747c0ce914770f2ed46c025d146699a4d45eb0e3b455d852944d330d64461b7b944612b1a4444aae64413d23043ef9058439855ad42c7a34d425985bd41ddcf3140b9934f406d94f940180a8c3fdac9c93f37c04f3ee1a91e
  | 5, 4 => 0x6e7a439b6e1751616e0d97276d865c0c6d4cf3226d0e64c96c2b55fe6bb11aa46b14fbe86af99bf66af9107a6ab206ba6999159969436d2768835fbe68415e0a67db25ad67c58e3b655e0b56652cd59d652be8bf6527f66e651bbc7464f1cc73648189b06473a3e863e4c8d463b8dbbf62d4735162531cc861e0bba761becb41603b633d5fd9e9c25fcdf2975e56b7345e4f239e5e4831d25e1deb845dd1ed2e5d83efc45d13cf895ced70405cc528ee5c7e9d965c4ecf1a5bc96f4e5bc88a6e5b20133e5aea0b065a6a6e3759ba5ad9598aa61b58f58a1858a85c365891f574586aa45a58067aaf57bccbeb575b33035753c2b5570e26fd56b8c27b56b2955a
  | 5, 5 => 0x85b2fb558564337284cbea6783fc862e837e3e9283142674825ba8ae81e2eac7817342a781521bf280f816a980e8f4d58009232f7f9ffc127eeba7027ea289da7e6d05297e363e567e2b1ab87dd24f1e7dd1f09a7dcbbcee7d6c5d077d6c22747d44b6b47d30aa217d13c7f37ce3f7597c8b52f67c7df2277c222bd97c2195a57c1e0e4b7bd1ac707ab3afb37aaab19c7a6ca5f37a0c34917972ea6079352c3f7915cacf78c2105e78a791307814d202780cde377746145076e2573776cfb26476935c567659f05b762a9d0e75f85c1c7558f76d74e5471574897ef3721f679b71b6407e710b27fd705c84c470101ca8700d18096fa1dcb86f89d93f6eeffb20
  | 5, 6 => 0x9f56bd9e9f1946309efbb0f19ef3cb649ee908ed9e7dc63d9e504b659e14fbe79dd854229d3ab77c9d38d09f9d07d0019d06ae819c1bd16b9bea2cac9afa6d5b9a71ba109a5a3567994d4f1797a3035c974c77d8973bf48096f4eac096a0bd1695449e5e9534132094e787ab94d26de39451a52f934d37cc933bf4bd93257a4092cdcb7292aaab0092a057af923a5731912de1e090ae72f890a9058f904416dc903116d28fc3c2688f9c1e658f5a9b4b8f253b658f2182f68e6560698e4029858d5914ca8d4d30c88d2e71338c209ce38bcc6c4d8b9f73ec8b2d1a2d898e72bb88d06a0888b5571287e69f06875dd8788700b389864dfb8f861bfcbb85cbb1f4
  | 5, 7 => 0xb2506af9b1e743dcb1c44bf8b17c0a25b1627fcab0b68054b08e3b31afd57c99af500badaf47845faeae6a9daea9cfedae99bc42ae815781ae664e11ae5b6c12ae0dba83adddb74cadb626adadb10c8cada80679ac3547c0abde3033abcce891ab94a49dab732be0ab71cb59ab2bf5a6aad71aa5aaa93645aa87f783a9d60d54a9c8ef3ea92e2e09a905a175a8d6cd90a84ebb61a84ab352a81003a9a7ff3c3aa7f85594a7ce04eda77a501fa7071711a6ce370da646f730a5ddd013a558aed5a4de6135a4c17f07a40cb36ea3ddde1ca3bbe9caa38cbafea2808e3ca2786c58a23b4022a1d40dbaa14b09dfa10eab4da0adb485a067274ea0328c8e9f81189c
  | 5, 8 => 0xc7c6c407c786a25ac76524b5c70e5748c70ab1fbc6c6fd44c6327cf1c50eb80fc4da5c1ac4c7bc12c4984876c47a7c63c3a228f6c397bacbc385dbc0c3819160c3158424c2b4ead5c1cf0c80c1c6d95ec19a9089c17de911c16800f5c10e0635c0f560d1bfb04e2bbf72262fbf5d2126befa2eecbe72e73fbcc6d318bc786a40bc66ab47bc4f8156bc4eef5ebb8392bdbb7c1031bb635537bb37bc32bb0cfcacbad1048eba8d198bba7bf324ba7b8286ba2aaf79b9cd0867b9c744ffb9a0f814b99014ceb7d063b9b7caa2e2b788a426b6f60556b67db366b64f6da1b62a6f14b58dfb95b52f9e32b506cbdeb4cce851b37ca997b34ff0b9b3490140b2f45adb
  | 5, 9 => 0xdb5340d8dadcd26adab9d744da9df9f5da503b60da3218ebda1ca26ad9eb4a23d9b34793d972030cd965cc71d837e409d7d1066ad78f07aed769ce4bd75620f5d71a21bad6bdd776d6ae6b74d6619bd6d6140525d5d5760ed5ae661fd56a08b5d52e738dd50bf597d452e7afd410e8f3d3425bb1d3246a6ad2d7a65cd247f169d130f65fd07e3e65d0241acad0230d09cfe33589cf70550fcf4eb536cf2cc568cf2a7251ceea663fcebb7106ceb4ce25ce73c672cdfde975cdd18667cc330979cbfd5201cba8b526cba1c33fcb8b9530cb36af6aca8977ecca3d1a8bca0d7c29c9f8a85ac9157941c8b33b84c89c5136c89321a2c842c456c81ce121c8166731
  | 5, 10 => 0xf44b8f38f3b2454bf37eda2ef2f2f485f2f2dc26f2a412c0f29c61d0f2783b18f1ea8038f1cf2046f1878b0af13f4db2f0e1cb92f0daceabf0a981def08884d7f0709000f004e79cefbdd806ef948a99ef908292eec5f9a1ed1970afec56cb0bebf140c4ebce34f0ebb50a35ebaa07f0eb492838eb3d12f2ea875915e8d0e5b8e727e803e7142148e6a4be56e69e4cf7e675e037e657b36de635bdbae5a812dee5840566e5342d7fe524a7eee50c44c0e4cb0662e44698f0e412f099e37b298ae26670f5e231fdcde22fe0ffe1f77c01e1656c71e1528627e1312348e05e3c98dfdf47fedf303d6ade4aabd2ddfb9bfedc711ea0dc45c4c5dbbe66a6db8e88ff
  | 5, 11 => 0xffcf17a1ff78773ffec094d7fe0c5400fdcadb2ffda536b4fd5c1d33fd08f46cfd0543ecfcf1bc5dfcbe428afc778228fbdd8668fbbf5590fba00547fb27d5f8fa9dbe57fa74c8c1fa446047fa24df8cf9a4bd1cf8f2e134f81622b2f7e0ac4df7ddcf55f7d0c41df7b92a9bf7885f5bf760ba06f6fccacef6fc6c4af65f5d8ff63b8c60f5f63b52f5ec972cf5a8948ef53e6d23f4f01bbbf45f9bcbf4594b37
  | 6, 0 => 0x5d1bf9105848790055c00da0551896404fcf78404d91b3504cccd1b04c24e3a04acf97404828fb1045dd3cc043ae6800431f85c0425e619041fddb2041ed5b4041a3b040413870c040f9ee504062e7103f7a40b03dd169d038203d60337e1d2032c26c1031c72af0300d05102e750dd02a19a7b0291f596028e06ff0268e32c0267b9c80263885e02620266025e5084025da04a0243a4f0021bc785020885bc01fd356401d1a7a201cfc98501ccffa201cb6eda01bb348101b052b501915bcb015e878b01422a430121f84c0110f0d101050fb400e586bc00d2cec200cd251700a0b0a500847360008406df00454ffe0044de7a002b2f39001a779b00094a57
  | 6, 1 => 0xc80e6530c7471170c48f4010bed97cd0be3ffc30bc915af0bbfb28e0b9658c30b8e07950b8506bb0b845d9d0b3908650b3716a10b1d022d0b1253e10b0e6bfb0ad103d70a9ed4870a585d900a450ed20a1f10470a01bf0109ef464309d3a3100973ac2209643866094735c209371a2609308a8509229f6d08fec1b208df58de08d010fd08ad806d088fc13e0885999c08751e120864c5f208567b68084de90c0846951a0838a80e07e8fdfb07e2bed007adc87707a27fec07777566076544d3073d06f2072c6d1f0712e10a070a282406fc084b06e7df0d06c73e9906ac1f1606aa83e806aa428206a973f706a0f18c06859ddc066cedf8065d3d5905f63208
  | 6, 2 => 0x1440bb00143d2eea13ef796e13c0c3be13b5ed1a13a6406c137b04521318cc4c130ad00412ef76b612e4520812d70c3e12a2e18d1291c058128f11a5125c166f12529928123aa32011e323be11d6df9d11bb5fe511912a05117c6c9f11647fb0113b3a1310db8f9d10d8d95310ca00bc10c2d2d710b44504108d6dfb107ccc2b105df8b2105be58b10583fa81045747f103ea61810391c47103572de0fd3a0d30f78671a0f7157fb0f6bb7840f3e842d0f25e6780f1d4f220eecf1720e7799c10e715a300e62efad0e38b01a0e35ce700dff27980ddc65850dd920b80d8c2bd40d8980780d4d0ee80d3b0df90cfb57fe0ce0e7820cb26ec30ca154640c8aade1
  | 6, 3 => 0x19801457195ba19d1939724f1903006a18ff53d018f7901a18cdf4fa18b965df18a5700018725c1f184038d5183054c518206c8b17f3474717c72afb17b577ad17a4fc3a178dd166177c8440177036be1768039c1766b2a617616bc01756038a174fb68117442904173cd59b172c9edc16c82cb916c22c9d16b44192169a44a5169999f61696b941168abb4f16827204167e16f316764e001669472d1642b0ca1631d049160ce5691602441e15f978b815e7266115c7d8c515c5d28e15ad4233159fa24f1584d33a15745438153f610f15231f5a150fef9b150fb63a15056b7a1501900414fd8a4e14d9ca7014b67c2e147ca2171478c2a5146d490c1456a98c
  | 6, 4 => 0x21971085217c9061215bed4a20f75b5a20ccd70c209e212c208757682080b2b82038b582202873352012dee12001fb171ffca32d1ff5872e1fddb2491fc37ff61fc1d7dc1face0891fa9db7a1f87832b1f84781b1f5043851f1208151f01a0ae1ef4fbe41ee20ad31eac8e6b1ea91a451ea40c521e61c7a21e5f21ae1e19118e1de9dcf51d7f3d131d6f3fd21d5b138f1d5569e41d2f53de1d2a2b4e1d28f5721cc7c1721cabdc391c7200081c67ad571c37c9811c2f2ca31c1b380d1c196f311c1389a81b4b35f61b2ebe321b17d4d31ae79fb71ade1e521ac90d1a1ab036231a92d3ad1a7543dd1a6cedbe1a6b01df19ffae0b19f39cb519dd435619807552
  | 6, 5 => 0x286fd64528525c1a2806c1a427df745227d8e64d27b20afd27552c0a2748a479271c0af92710a2c327032040270041c426e2198d26c1dae026b7adad26afaf83269c4776266c06c0264d853d262c23dc262903e8259485e125826ef3254d7c21254a09ad2535c53a250324b124f23b8224f0f0ed24ca8ed424ac9576247d35e924441c45243361de2418bf8f241148c523c5ab5523c3623923b8b18123b7c92e23b3cb3f2391042423844d182375690e23714564236fe34123657fba235f77532349fb552335a38b233463e32332c8b522ff1e5d22ed074d22e474b722a1a2a3227d76022251ff682244764d2226ea7e22094a8b220256a921f09a2a21ad4121
  | 6, 6 => 0x3082e2d3306914e6305a5ddd3058c0652fd38c0e2f7c77152f53ef9a2f3f17542f3a0f482f085c782ef354fa2ed712c62ec403f42e82d8542e672da42e63948d2e61a2d32e5ce8c32e492a822e1f77a52e19b17d2df5eb342dd3b0c72db4485a2da3bb5d2d7c113b2d15b2c82ce1e39a2c9338ff2c6fcbe02c4ad57d2c49028d2c3046c52c224c902c1706cb2bce28e12bc607db2bb3e5852ba593ef2b8e800e2b8acdb12b75363f2b2d316e2b0586a02affde8e2ae09e972abb43152aa7d91c2a5e4fbe2a5da1ce2a278cf72a25a1182a10d2a929faa0ef29e98c4a29b13d062988b0dc2986c81e293ab3902938c7a728b2c6c828a600a228752437286fe8c1
  | 6, 7 => 0x36a75b37369cb8c63687f2d8367ff6ad3649c6393635d497363015513626a5f9361bb3a53600768435bdf35535bd609135adb6fc3575707e3571c985355c5a49355a3f8f355085cb354c7f0a353ea5f834ecdbd434e4838434c87da234bcb3e034a705f63460a2d1344a042034477e94344749bd34439272343038db3412b90233bb875633b14036339ae0f8338db16c3334e2be333277b3332e550833292e0733201ef3331d4d4f331a168c32cb4ea932b211fe32872e223282cf7e325dd8cc321213ce31e189b731c5e27131c29990316f0b9b3146f45731445117312ed1bd30f51e9230db463330cbe07c30ab91a430a56afb309c702a3093d18330843acc
  | 6, 8 => 0x3e3495853e2197f13e1787fc3ddade863dcb89a63d192f863d0964093d03bb063ce31c9c3cbc9bcf3c9b23ae3c998df33c8c569c3c56390a3c4bc4c33c144d0b3c0eb80e3c075b133beae5fe3bc31e663b63a42e3b55d38f3b4da7f03b1828e53b0d862d3ae911df3ae7d0a73ad0183e3aa243643a947d8d3a6cc1e13a3ec4f93a0e5f753a0d2d5f39f1ce6839efcfc439d94ba639d5d0ac39b2701b3976ffb93963151439506fb638d3a2fb38ca7f2e38b582173882791f387ed2f33878d7be381b167137f3088337afc7eb37a610c037866f11377ad4573768b0a437334e0e372ec033372947ae370d76eb3700066336f3933a36f346ac36ed345c36b918a3
  | 6, 9 => 0x47e8a62f47dc1fad47abf32c479c8220479bd6974768e3644759807a475281cd4737352d46e95f6c46c276fb46ade5e5469df156466710ac4661748a4656d1594572d42b455665ca450ccd3d45071e4344ea626c44a77b0d447fdc73446fe93d443bb0dd44011c5c43dce3b743d99d0543ce69ec43bb798643ae7f0243a44fc643a0fb974398e7904397fdec438696ef42b5e2d44239891a4209a8fe41f6af72419aab8e417e354b41686b134158260c4152d3a1411f391140e4399240bc2a0240bba6ab40af250440998d92406dade33ff1b3ea3fd37fca3fbde8583fa6ae2d3f8917d63f6dc2573f658c073f4d2ac13f349da03f2cff073e65f05e3e56970f
  | 6, 10 => 0x4f98c6144f845e224f73099e4f6cd6a04f4337e44f2ad7144f11bffa4f05ade74ef65b8d4ea95e284e9c48574e9551954e93893b4e4cae2b4e2f67324e11a42f4def34be4d9404604d6d785c4d5425494d4ed8184d0801414cf91bfc4cf454444ce105324cc381784c9ea8014c90df3d4c5b9c684c41a5474bc75c214bc1fa4c4b6a24814b61e6314b3d496e4b31b3d74b2aa5824b1d9a554b1234654affe19c4aef72714ae52d904aba525d4a7193ec4a5bf5944a3793cc4a079a6349e920b249d4a19249aa6efd499de2bf497971f749109226490a157348ee458948ee2f9648dc2ce348c1a7a948aa915d48a490d04866a60f4864be7f481f670d47faf9c9
  | 6, 11 => 0x561c13c355d8b48355bae04655b48776557ba2615545d1d3550abdec54d6aa0e54d31b0054ba75995485cacc546fa0ed546e32485448f6175439d29a541fe29d5415a57f53d9e84553bea83e539b2a71536a6b1b5369f34753624b255326827b5324fd93532091b552f41fe152f0d9d752e5fe1d52e012ef52d83cd952aeeac652a66e2a529fba64529f7bf55290449e5229070d5205b3f851fdb54b51fc5f2e51e7ed3f51d9883e51c6c7c3518c98525170c53451554ac751042cd050f3d63550f19bae50de9aaa50d2440450c3a06450a658f450924c3e5076c93b5055be175015f2ff4fd014534fcc27374fa8ae874fa863c04fa780704fa25b594f9c67dc
  | 6, 12 => 0x5f686caa5f634dc05f6056255f5e014b5f3efd5b5ea14a4e5e4e28745e1deb845df0df425de3bd895de3b7625dc0b3195d83efc45d513a285d06d9565ce914c55c923a985c6f92b05c6940c95c22b63d5c1c8a2d5bf149865b8cab0a5b6021595b2f8bbf5b2aafd55b1c856a5b0f21b05b04dd045ae49c8c5abdb0d15aab26ac5a9fccc95a82c9205a73293c599f16e6598f40cb5948d5da592e0344592ce1b1592bda1e59261f815918e547591381dd58fd43c258c3bd3f58732acb585a52f1581293d258067aaf5799dad357981f09578abe4257701574576df88e5766447b56d28a0656cf1f1956bf06615694a4925672e7af563d902e56301aa356243986
  | 6, 13 => 0x664c1a9c6632b3ca662d86e86628f90d65c3b99765af112f65ae72dd6581a161657d22846564cbee6552e9ed650d81cb64ec3b3a64e4416864dfbe9564cf164964ccc74a64c09e266498cad7649790ec648dba396486675a64678459645d5c89645c31c96458c1d9643bdc2a6403955063c441aa63a95cdc639c07b163767e4c6371a4396361f6766354f8426343286f632e153f62fb132762d7517862d0424562ab79106269df1162697a5461d93b0d61acde47619bf316618f6310618166fc615ffae861313ef8612fbfda60e511ce60cd62da60bdcb9f60815a0f604a91e86023d3335ff654bb5ff46bb55fce5da45fc9a70c5fbd69ea5fba2c345fb4ab96
  | 6, 14 => 0x6ddd8f946dc4ff846db550806db1567c6d69410b6d5d19346d327b946d07e3fc6cff0e086cba84516cb350c06c73f9c46c6352d66c138ede6c0d15956c08eb346bf6acb06bec80e66be9a1e56bdd55766ba3feaf6b8e682c6b564fc86b50fa1b6b3c3e996b31090a6b1391136b00f3086aed17256ae61b7a6aa59c146a9ec9ab6a96e4656a937e0a6a7784b66a77798b6a5b304c69e439ed69c853e669af61e969ad9a01699eb8cf699d92546960d00a695fe4d2692ce4c4691dcad66903275168ffa66568d60ea468d38480684a3f196814ae6b68134ca46810f1656806c50167bd829367ab0e37679aee0e674c24b86734239e671e27a766efc2f466d0fe6c
  | 6, 15 => 0x76bfe6e5767f7a39766634a87662980b765f32717636d3ad7617859875f1962675e3984675d6bc9675c9bd8f75c5bc73758349f8756cde63755bad64750ac3d8750a9f4874d32541749da263747d759a73ce6cb273c6f5a3737be103736e90817358a8ea72e4e7ad72b5b26072a458907287fa77727e8ec57261234f722597be7206a3bd71df159671b01bae715b5fcd715851d870be493a7098afc67094e4687094df4c707d2cc37071a95d701b844b701275936ffa79d46fde726c6fc4e85e6fbb97076f9c06236f8b87216f8047b06f7019226f4dbcb66f4b82346f1821116f0038e16eee904b6ea7c7856ea524106e75901b6e67fb316e2099916dee67e1
  | 6, 16 => 0x7d2293997cef36237ca64ce07c8c76107c6e8e9e7c6a5f7b7c696c817c3bf9877c1be95c7c0129ff7beb928d7bbda2687b77141a7b4643357b2961077b10ef017ae098ff7ad66d417ace48c97ab3afb37ab0d56d7a7d744a7a6ca5f37a52c6e97a3af9eb7a33a75f7a3223ef7a2ddffc7a0d9b9679fd4a7279f7a0c779da817f79cbbf4879baccb27995a4537981b3dc79715e36792eadd879283445791436eb79134aa078ef740f78eaae9c78c8c111788e6d497875334a783cdd63781c71267810c32377c6b1fc77c3aa1377c33c6177b8fdbf77a4ca37776215b8775fc39177461450773177ad7730f7cf771c1f24771adf507713dfa776ed538b76dd7de2
  | 6, 17 => 0x848e1e57847c4d18846abfbb8459391a8441b93e841c41da83f54e9183ea810e83dbee6383d798bb83cd53da839bcb6a83441bde833fd516833ea177831ffd5a82e5648582dd1c0582b5cbb582b1dc9882b13dda828324928252a6c481f8d22381f7e2f181e036f781b0b02f8199b4cf81831c85813201a18115ff0681029ce380dfe25880d625bd809fa5f5808bda1d8088678d804f83a1804b21bb803226f5802683fb800ed15f7fd69ac67fb6138e7f960c2f7f4ff6f17f33bddd7f26fb997eff31c87ed7a67c7e8958137e6daab77e4c1a387e1498327e09abc97de4a6ad7dd29fff7dd1f09a7dd0ce477dc4c1257dc0bc8a7d92c6597d36d36a7d24f7ed
  | 6, 18 => 0x8b0d9f6e8af03ffe8ae92c2b8acaaaa68a90f3578a25b51b8a0d662289e2b31789b7e9ab899b077d89867d52896921c88941adca8931e2d48921a23c88d06a0888a54dd588659a43885aacca884b63138847cad28842795f883f776688176d2287f77c9c87d5f9cb87bb583487b7621e87a21571878245b787613c028760bb5d875f9e6c875f26c0875c9fc48751f4ce871a62ca8700b38986f4177c86ee53f286b25e3c86a7e4e2864dfb8f863c4b93862f5c9585e4d3c685d58be585c92b7c85b2fb5585b2a79685add12885a6dfa285972e5d8589e3818587a68e855bc94d853821a185164c9d84f622e584eb2ff984d4a58184bd147584a4658f84941dc1
  | 6, 19 => 0x9193c3f3916aa19a915b51159142a9d2913376dd912de1e090f4a3c290ea187990dff35d90cb81ea90be98c490a217fc90583bbe90571a8c90539ba69008da1490057e1c8fd048e28fc3c2688f646af98f5b1dec8f5a9b4b8f561fcd8f3df72d8f0b83e88ef934e88ee7445a8ee125cb8ebfe1518e8b1bd58e5fd7478e57bab28e24b6c48e03bf888dfc2aed8de242328dd4abe98dcc13488db529bc8d97146f8d7d9de38d67aa9a8d50bbf48d4421008d38df1c8d1d29358cc53a928c7da8028c6e553a8c66b7398c522fb68c4b73028c23fb828c22ca0a8c0d23dd8bf354c18bf26c5a8be34d9f8bcca44d8b7d14a98b6eadde8b68fce28b4211188b0dc329
  | 6, 20 => 0x992b6b7b9868164898636bbf98594b849845e7359838bfd6982d01cf97eb23e597af4afb979dde0e979933ce9797246597707cc79758a7fa97393e35973574c89728d2d09716d45f970ee745970528f396f8976096ce501b96cdb80d969ade5896731662962ced2c9629fe6695f5585f95e9fbce958a8d7f9569885d956870619562b9fe9545b3bd954033c79533171e952f0602952d84f8949a56b8949861fc94649efa945f04c8945ed843944c28d993a3241d93957d8f938889679387f31393566aa3932fb4ad932a29bb931e785192f8097f92e3794a92c0c2d992c07c2892aa26149294944c9271bf46926bdd13923b4d439211fbaf91e3f23191d02bb9
  | 6, 21 => 0x9fa71d8b9f90bdbe9f8abb5c9f5d440c9f56bd9e9f550afc9f4a8e769f28829d9f1ada149f15bd259f1280a39ef3cb649eb5cfe19eaceaa39e7a808a9e687bc49e5296ee9e45bb0e9e37910e9e30e5659e21f99c9e1259eb9df50a849de4668c9ddbf9879dc023059dae2f3b9d8c520f9d7e2d6b9d7d37fe9d704a089d6fc8f59d5ddd8e9d4932ce9d2edf449d07d0019d03f6a79cee21cd9cd7c86e9ccb56669cc6615d9cb254ca9c97162c9c64f7779c63a1369c4fe18a9c3e1d799be5e6819b74acb79b3834b99b0878569a91fdfd9a77895a9a6f9d909a6137be9a5088a29a17e62499f1054a99ee509c99e7ba2f99e054549970388c9941429c993d5a91
  | 6, 22 => 0xa7071711a6fe2c77a6f02346a6d91a4fa6cf8c91a6b33699a69dbdd1a695aaefa68fadf3a688a08aa6855d90a659fc6ba640d54ca6402e78a61b61cba60e9a5ba5f45598a5f1f7dda5e78c65a5e73452a5cab584a54cc840a52d92a2a51cb025a490e4fca46cdf88a42185e1a3d3b762a3a2a797a38efe62a38bc507a35f9fd5a3501cc8a34e9104a2f7c798a2d337a6a2959dd3a2845312a2822732a25f8e54a258083ca233ec8fa22be5fda210f606a1d009bca1c2be33a19e916aa188d53da14033bda138dcc6a137a7d3a137312ea1326563a116c3ada0d051c2a0c89a53a0b35caaa0a730b5a055e729a05598a7a055767aa04686a9a03b1e73a01e3c45
  | 6, 23 => 0xadd15b64ada1eb12ad84b975ad80dc9fad5e3b4dad468816acf202e9accb79afac9ed1a0ac905595ac7be725ac4a9aa3ac44923cac27b00eac230071abde3033aba6a522aba085baab96558dab6263abab4b84bfab32ee62ab326613ab31f666ab19a095ab0c0567aad9f96aaad92bafaacf6b57aac1c22eaabbbd70aab09c49aaa89683aa594d6daa4d5ccaaa0b27dba9f65c2ca9f38682a9d900c1a9c5e82fa95b7d2da93f0c6fa927c778a90b9588a903b9cba8f5715da8e2e7aba8bb79a0a8b72938a88a08e4a8860ce2a85e13bca83fa4ada81003a9a7b51e29a7b44508a791a954a7876473a74832bda742aeaba7402b2ea72b1c00a720c412a719dc19
  | 6, 24 => 0xb6043ba0b5e7177fb5ac9716b587f407b579ca5cb53933beb51561aeb5058be7b4fdb552b4d3b8d7b4a9ac4fb4124c57b3f2af44b38e569bb3487eb5b33b6ccfb32c20e1b305c69ab3057632b2e55436b2d771ebb2ac420db272409bb2539140b24e74b2b1acf4cfb197cf92b19242abb18b9d34b184f7d2b17d5d6cb13bb3ffb11cdeb2b1143695b1072594b0a4597bb08cf081b0819fafb0651da6b063891cb04949e8b043c4f8b03a8612b02599dbb01037e0b0101bebaff446e2aff03073afdeaf70afc73476afa195d5af5121a9af455a95af379a10af35fc04af3504c1af00f010aeffabe2aee7049faebf4213aeae6a9dae95b96eae577b6aae208999
  | 6, 25 => 0xbdd1f6bdbd9f050dbd522f4bbd50df20bd336f56bd1e8435bc6cfce5bc4af4cebc42098bbc254964bc155405bc03baedbb9e01f2bb9df1ffbb1e73e5bb1d02e4bb13f43abb0ab1c1baed8d9bbae1668cbace3b01bacdffdbbab0362abaa96c26ba9a9eb8ba806fdfba6e333cba6335bcba07fc03b9f80dc2b9cd3d68b9cb3344b9740067b90c68b8b8f060e6b8d98466b8b723fbb8b6a6f7b8ad7f39b8a0601eb8991715b8749894b84ea269b8450184b8391510b81be427b7ed4b8fb7d870d8b7caa2e2b7c36885b7bdb280b7b0ca83b788a426b755253db74203acb7055a36b6f1d213b6efaea4b6ee64e1b6d8cd6fb6d032a5b6915068b6689921b6149ba4
  | 6, 26 => 0xc59c8622c5938cacc592b5b5c5769d1cc54edd83c54c2219c52444d2c4f8b4ddc4ec75fcc4e4b0cdc4c7e97ac4bce472c4914adcc48f42f4c4600bdec4573584c444b9b7c4300942c3eeda54c3d57869c39bbec2c396b020c38a6b81c386462ec34afc7cc33b7b66c2eedc89c2e24138c2d4eaadc290f99bc26fd132c25d03a1c223ba82c1d53774c183ea12c14dc08dc10baab8c107291bc0cf7cf1c0ca83e9c0c6fdd0c09ecd2bc05ef8b4c013db1cc009e08fc003e921bfe4b16abfd040cabfcef5f8bf818b26bf2582a5bf176e63bf0941aabf05f1c6bef7e71bbebda37ebe521a44be5058a7be4b8b82be4b7f02be43ef97be3199f3be251f1ebdd5d4e5
  | 6, 27 => 0xcd1ac15cccc8eefccc9b7c2ecc6d8373cc679555cc5fb16fcc330979cbd6fda2cbcd9f62cb6d6a53cb57fdbbcb54035dcb386321cb36af6acb31c3ebcb112c55caf4afa6cae4ca38cac03323cabd5f0acab9c15acaaf2155ca7fc677ca7cc2d8ca4e11cdca3d6618ca118b63ca0f04f8c9d7e03fc9a144ebc9723bc0c971dd21c9189a62c90bced1c8ff8727c8ff4eb1c8f9af64c8f46d55c8e55ee7c8d6c0e0c8ce6585c8c77534c861adecc83b68bac828ca87c7f3b449c7b194f6c7af3e81c7491233c74178a5c71c2625c719b06ec6f8458ac6c0ce4ac6afe9e5c6a9041ac6936ca8c69134bfc61cadcac60715a0c606effbc5f2776ac5de9c79c5a0bc33
  | 6, 28 => 0xd3988779d38df0dcd38a77c7d36b7282d3218eabd3011eefd2ce36d3d2b9bc7bd2a19f05d29e8be5d29ce071d295d5b1d28779c3d27b0670d25e0e47d2534c70d234dbe3d227e44cd201972cd1d895e8d1d2ec3dd1c2bfe3d18fd6add18fb7f8d18e0e53d179b597d170c263d1678902d133460bd123383dd0fec72ed0ef8261d0dd1eb3d08b30cbd0747275d069b8bfd046bf35d0169b68d0147dcfd00ca78ecfd61482cf7e45bacf79dc92cf468f73cf412155cf3c2a5fcf2cc568cf257720cefd3637cefad4becef4e31aceb4ce25cea0ddaece989f5cce7d85b8ce5ac5afce38a61dce2d2e4bce0cb97dce05a239cdfd96b0cd7c4423cd4d26edcd380d04
  | 6, 29 => 0xd9b34793d99b76ead960ce75d937cfa8d8f6c28dd8d3399bd8c36488d8af0c8ed88dc970d884918bd833f3e3d8323b7ed8220052d801cf71d7efd9ecd7ecf578d7d8b0b6d7d1066ad7b1e63cd7b0afd5d7a547b1d7884408d778a424d7766248d775e161d775d268d75cce08d750a20ed74eb1fbd70a1fe6d6f7dcf9d6eb7a89d6e942bbd6e4235ad6c76f17d6ad860dd694bbb3d6871de9d64774e7d62dfe99d62b9a69d61aff2cd60d5102d5c70b38d5bfeeb8d5becfc7d5b4b278d5b2fa9ed59a6537d581b7a4d5620d4dd539e455d5218509d4fd6b31d4d3708ad4cd5e99d48eede0d452e7afd447011ad43ff8a4d3dd6a0ad3ca4879d3c3ff33d3b30d2c
  | 6, 30 => 0xe07e4a0ce077b685e0580566e047c9dbe03dd0ede017178ce0015e6ee0001163dff2b898dfb2d70adf7dd139df7d60e7df63f66cdf580298df5374bddf31e557df0a453fdf076dcfdeaf577ddea24debde711e67de4c9931de2b48bdde279771de15b8ecde10776fde0dba0fde0a3a45ddf8d860ddecb329ddce8d1addb835e9dd7a362cdd6ef043dd67e7b3dd383f76dd2e1100dcde9eaedcc9f9a2dcc343c3dcaa4c93dc94a494dc8c2deedc711ea0dc6cf637dc68c8a8dc181b07dbd5f4c0db8c67d2db6c606cdaee34e6dad89d74daabe2acda86b7b4da85435ada7b5f73da5e0d86da52e58cda447ca2d9fc28ebd9f7de8ad9e9be6fd9e8e44cd9c9a431
  | 6, 31 => 0xe74fbb2ce718e391e6ae5d5de6a3e1f4e68f825fe689cb6ce6742d63e66d6b0ae66b4418e64a2fcde632c1afe5e9e77ee5dda909e5d8ff68e5d8f9e1e5c42ea4e5c296c6e5bf5f27e59f57d4e598f35be58a3785e55cd9d3e546899ce542f610e524a7eee513c088e50bb6ebe50916fee507d126e4c5bc9de45f1a38e44ecd9ae4273571e360b4e7e3489015e3451700e33301d0e33148e7e32e73f5e3120e08e2e447d9e29091b2e28233c5e27abc37e25fbd7fe257233ae235a5a9e22e762ae21c3aa4e1fe0030e1c8b963e1bf96cce1ab8acce19ee6d7e1933521e190c29ee16d968be150b729e14a12a0e148ad8ce1446d3ee12b4448e11ef245e1091038
  | 6, 32 => 0xeec1b166ee8adc09ee862914ee69d441ee484ac1ee181b7aee086729edd9e01fedb37799ed9a5f50ed7399e7ecf0a546ece57c22ece3ed54ec993de7ec48cb62ec2b8227ebe02e10ebc54422ebc46f2ceb91e2ffeb735b7feb70c905eb6d7619eb60b92eeb5a66e5eb492838eb0b780fead1dc8ceacc4eb5eaca97baeaa23a4dea94fe4aea87845bea74cc9cea715d8cea1b90f0ea18acbfea04092de9ffccc4e9eff5dce9e5e0c2e9dd9ea4e9cf6fdfe9bf6018e9843c26e95de10ae958e648e957ad7ee945fffbe942ff9ae924f584e90ef0dde908ee1ce907c449e8f85e2ae8e2d05ee8dd811de8ac5fd4e83b3bdfe83816a5e7ad1222e7934fefe754bd06
  | 6, 33 => 0xf500f331f496cb4af48d1ed8f486daccf486283cf43b6ab1f428106bf4170662f3fab505f3eaeba1f3e1d4aaf3dafe7ff3c398d9f3b62625f38566fef382c502f373afa4f32d815bf32330cff2ef1263f2ecd598f2e9132ef2e0340cf29c61d0f29a4b4bf296c63cf261284cf219efbff1ea8038f1e91563f1e236d8f1d70920f1c8d2f0f1ba14d8f1963a35f16f0b5cf16c68b5f1385405f118a607f11285def0f24b23f0d72f73f0cc9062f0bf849cf0b74cf0f04cd8f9f037184ef02f1c02f0026914f002493defeea7d8efeca372efcc3f19efbb2d48ef992220ef924ed6ef727ca4ef50bf6bef370ff6ef324156ef0e13f6eeef2fb9eedfb432eed05fdf
  | 6, 34 => 0xfb872f22fb7326b3fb57f77cfb3bb51ffb2b683efac4307ffac1ce00faba0736fab7042cfab00132faa3fad8fa5c7d51fa4e3850fa407ab6fa2bfcc5f9c84bc8f9c3f837f9ba6bfdf9910e5ef97d1e85f979ff51f95d7ec7f9276cabf923d1ecf8f2e134f8e35ce1f8e0fd1ff8ce71c0f8b8da71f88a61d5f83a78a0f821d21ff81669e9f80b67fef7e8d76ff7a79a63f7759eb3f7531661f71b9671f719df12f6f17fddf6eb383af6d32e34f6cbef38f6849336f6846db8f66d5357f65f5d8ff6561caff630161df61e1f9cf609a54af60545d0f5d240b5f5d055faf59df86ff582fd0ff573c287f55a79e4f5392904f52c5680f5170febf503743ff50128d5
  | 6, 35 => 0xffef6679ffe9bb3bffd6b05fffcd5bcdffbed04cff995fd2ff7b92f2ff78773fff6cf4caff63f199ff62afe9ff36f524ff325239fee8feb7fed977edfebdea76febcfa88fe9f2fb7fe95696cfe7a96ddfe5b3d21fe40c84dfe3526a8fe2cbfc3fe1b79eefe08e54afdff2131fdd0f259fdc28486fda536b4fd54fe89fd34b6c1fd2716bcfd0636a6fcf7cf8afc9d3e49fc606629fc5b533efc564cc2fc23a1b0fc1d72a4fc194883fc17f441fc0b271dfbee2455
  | 7, 0 => 0xf1d4f220f13f97e0eecf1720ee46b7e0ec8db060eaedc2b0e7799c10e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c623d2a0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a376628092efea2090f95ba08ad806d08a9cc26089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b9805c16e280580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274030a85b50298d1d7027df79d024753ff021bc78501f2afb10143c5010142391700fce9f100d2cec200cd251700bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f2268931e3fc1051e268b4a1dfb4ab11dc4750a1d96888e1d2c03951cbeb3591ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac2519ffae0b19421b8b18fbccf418723762184038d517a1d4e016be2ba416a993be1660a9ab162b8936157dfcbb14ba503714b33fef148099ea145da40e143d2eea13d3d5aa13d2224a13b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a11806bee1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627103ea618
  | 7, 2 => 0x2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a867271c0af92710a2c326e9630d26e78aef26c4925a269d98d625f1c52f25d677f7255e3d8d2527789824fc49b024de895924ca8ed42484a3232458c7552452cdc4243361de2427675d241d4e53241544ca241148c523c7684123625cbf233e2fb22335a38b23068a01228477082264100421e1a5bf21bdd8fa21bd913e21929846216e0155216351582151742e20c46e74209774912061d50f20426ff6203d2ca4
  | 7, 3 => 0x3ae7d0a73aca590b3ab4eac63a8189a339084ce83907abd038f8099238ed936338a530ae3882791f3800e7bd37f376e33747a33c3728610b3726a6e336e93c0f369cb8c63635668a3626a5f935ee7aef35a0434c35847f2a3542839335092c4e34ee3c5033efb1fa33cfe40333c0338b33ab47e9337bd49d332af0ac33201ef3331a168c32fa1c9832f0feb832dbd39832d852ca328c7aad3237c4543222731331fb38f831e189b731d4a15631b123d5317830773155c7bc30cbe07c30ad98653058c06530426352302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32e33539c2dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c224c902b832bec
  | 7, 4 => 0x4926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb47b89e9c479702754769b00847262b3a46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed045071e4344a77b0d443626984421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425fb333425f623e42401eb94203767241f7bc0441d1bbf641b38e97416bc30e40cf7f4240cad1fc40a16cae405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3beae5fe3bca0a203bb48dc83b77dcfe3b4b41b53b2f7a493b2b7858
  | 7, 5 => 0x584e7c465800af9357eef7d65795b1c456e5014556d2657456b6aa0b56a42bcf566162e9565c8c945637f07a561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0054ba75995404d90853d9c15753cb1d3b53c9293d53a382e35283cb5c51f3fa1b51940cc751554ac75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc5076c93b506dc042505828d05040efe9500fc61b5004196a4fed32064e2b8c134e0334ef4e0075444def34be4dbd02604cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4baae61a4b4314be4a5318cb4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c317
  | 7, 6 => 0x66077b5565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab791062a9da60626c9aee6222d9da61e3275261ae995461959945618166fc613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ecc520e5ea5d7675e6e6bde5e4e28745e0f9ee25e099f4d5df407db5d1606c25cf912485cb94f8c5c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b1c856a5acdc93c5ac0007d5a9fccc95a2630c359fe078c59cc82f1598f40cb598009fc58f343c758c48c98
  | 7, 7 => 0x7825282078247a4177c869c377bc7acf77a4d5ec7778a69a7733446677255e1c77161f997634d98b762b060775e3984675a50a60758f9198755bad64753e177d751d4ba073c9d6b4734110bf7333f1ae732067517306f3a572b5b2607220167d720dae277202970771dc8eb771c040997189da48717442d67147ddb07094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36dba8b396d508f746d2c97716d15c5bb6c3428a26c1b06786bdd55766bd916aa6b528ff76b51130e6a7a24be6a56156d6a154a566a108697698ccbd569312ed568d3848067e78b16673363ea672bcafc6645b3a5662d86e86628f90d
  | 7, 8 => 0x865812738654e00085a4aeb38583242f856bdd2585678de28533794e851cbea085164c9d850f19b084b43a9184a986b684941f588402cd1183cd53da83bb97e083b40fc9831d3b79831a15d582859975823479d081e036f781c9af7b81a360e58199b4cf819149778115ff0680a0c4e6804f83a1804e352d800c08e37fb4639d7f29db1a7ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778267694
  | 7, 9 => 0x96dc2e2596d76d9f96d169f596a2744c960124e295fd810195e9fbce95267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39306df019274261d926bdd13922d4f2d9224dfdb90d6153c904ea41b901a8c90900c538b8f8d75078f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8d13ca228ca504ad8c60d3658c2ce74c8c2983ba8c283f288c0f4c408bbdd7668b9539878b5ee6068b5e8acf8af4ea418ad89c058a0d662289b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a88a54dd5884a1a7e87f77c9c87d0b47b87a82f6b879233e5871cce66871a62ca8700b38986e89b8e868fea9e
  | 7, 10 => 0xa49b422ba45ad57fa33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e21acea1e0e7dda19e916aa1781f09a1537116a13c7f5ea137a000a05598a79fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e45bb0e9e1259eb9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9cec116c9cd7c86e9cd679fa9cc9eb919cb62c479c467e799c296cd39c172ec79b13b0519afd85b69acb4d9c9ac7edde9ab8b7ce9a8677eb9a6b20e89a5088a299eeea2499e0545499a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff498995e8e98758bd39847b04f983672d69831b2f1978f8c23977fb57d9716e5d6
  | 7, 11 => 0xb665dce9b65a9a98b645ef01b6245d62b6149ba4b5eea7e8b5e5cf7cb5caf07ab5ac9716b5183c56b511a1d5b43a8cbdb4368c92b3f83c3eb38e569bb32ec8b4b20d9da0b1ce9eb1b193d19cb17d5d6cb151fdb6b0d55eebb01eb719b01037e0afa94676af969bdaaf455a95af2e2725aec04cbbaeae6a9dae9f33ceae7dab5fadeb8e97adbee75dad8192d2acfc9db3acfa5fb3abd1ce00abadfb45aba085baab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa0b27dba98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6efb4ada6b33699a659fc6ba5e78c65a5bbe715a547fd17a52eefeda50cd2f3a4ce7f55
  | 7, 12 => 0xc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c1d46443c18aba8dc167c752c13b59b7c11f18b5c0913df2c09048bdc0804dacc05c9a54c0579f48c0162ac8c003e921bfbcc91cbf8b44f0bf569422bf1e0518be855e35be713df6be5058a7bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba6335bcba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7caa2e2b7760c77b7604e59b756617ab74b3e38b74203acb6c4d658
  | 7, 13 => 0xd5067746d4c31f21d4a036c4d4823c91d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d29ce071d295d5b1d2869fc0d1fce127d1f178f1d18fd6add14559c6d04b8feecffc5625cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccee2f620cec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccd974070cd5739facd44cd80cc576b08cc35c40ccbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca821623ca472c2aca3c7572c927175ac9202378c8f26b4cc85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6a9041ac6936ca8c5dfd410c5c1d921c5906acac5622e4dc55711b9c54ce7a6c54bd80d
  | 7, 14 => 0xe36a6108e3451700e334c597e27d7739e26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485dbe148ad8ce1470e65e1077c27e0cf511de0655558e0015e6edeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb4f75d6db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232
  | 7, 15 => 0xf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f24db3b8f226975ef2184e9af1e91563f1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec993de7ec8750edec2db48eebfb57f7eafad8feeae4bbcbeaddbe6fea4becf7ea3a2400ea18acbfe9c00856e9bd5441e98d26d8e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7934fefe766eb92e758e99fe6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3c2c3b4e3b8f07de3b4f0e8
  | 7, 16 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfd54fe89fd53b015fd2be6b5fcf7cf8afc4243fafc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa2d8d55fa2bfcc5fa0265aef9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6fa4ecdf6a2d07af672b767f65560c0f62e76c6f566c459f5013eedf50128d5f4f42780f4b826c9f48b452bf4662174f43dba5df42f49e8f2efe03b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa000000005555555500000000555500000000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xaa000000aa0000005500ff00ff000000550000ffff000000550000005500000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0xf0f00000f0f00000a0a00000a0a000005050f0f0f0f000005050000ffff0000050500000505000000ff00ff00ff000000ff0000ffff000000ff000000ff
  | 0, 3 => 0x33330000ffff000033330000333300002222000022220000111133333333000011110000ffff000011110000111100000f0f0f0f0f0f00000f0f0000ffff
  | 0, 4 => 0xaaaa0000aaaa0000aaaa0000000000005555ffffffff0000555555555555000055550000ffff000055550000555500005555000000000000333333333333
  | 0, 5 => 0xff000000ff000000fafa0000fafa0000f0f0f0f0f0f00000f0f00000f0f00000eeee0000eeee0000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 6 => 0x5000500ff00ff00050005000500050000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ffaa0000ffaa0000ff00ff00ff00
  | 0, 7 => 0x110011333333330011001100ff00ff0011001100110011000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f000a000a000a000a000500050f0f0f0f
  | 0, 8 => 0x55005500ff00ff00550055005500550055005500000000003f003f003f003f00330033333333330033003300ff00ff00330033003300330022002200220022
  | 0, 9 => 0xaaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000000055ffff0055ffff005555550055555500550055ffffffff0055005555555555
  | 0, 10 => 0xff0000ffff000000ff000000ff000000fa00fa00fa00fa00f000f0f0f0f0f000f000f000f000f000ee00ee00ee00ee00cc00cccccccccc00cc00cc00cc00cc
  | 0, 11 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00aa00ff00aa00ff005500ff0055
  | 0, 12 => 0x30303030f0f0f0f030303030303030302020202020202020101010133333333010101010f0f0f0f010101010101010100ffffff00ffffff00ffff0000ffff00
  | 0, 13 => 0x5050505ffffffff0505050555555555050505050f0f0f0f050505050505050505050505000000000333033303330333030f030f030f030f0303030333333333
  | 0, 14 => 0xc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0000000005550555055505550505555505055555
  | 0, 15 => 0xf0f0000ffff00000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f00ff00ff000f000f000f000f000e0e0e0e0e0e0e0e0ccc0ccc0ccc0ccc0c0c0c0ccccccccc
  | 1, 0 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f05050f0f0505
  | 1, 1 => 0x11111111555555551111111133333333111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 1, 2 => 0x22222222aaaaaaaa22222222222222222222222200000000151515151515151511551155115511551111ffff1111ffff111155551111555511111111ffffffff
  | 1, 3 => 0x3300330033003300323232323232323230f030f030f030f030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa
  | 1, 4 => 0x333333333333000033333333000000003333222233332222333311113333111133330000ffff00003333000033330000332233223322332233003300ff00ff00
  | 1, 5 => 0x33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc33333333ffffffff33333333cccccccc333333333333ffff3333333333333333
  | 1, 6 => 0x545454545454545450505050f0f0f0f0505050505050505044444444cccccccc44444444444444443f3f3f3f3f3f3f3f3f003f003f003f003c3c3c3c3c3c3c3c
  | 1, 7 => 0x5555505055555050555544445555444455550000ffff000055550000555500005550555055505550554455445544554455005500ff00ff005500550055005500
  | 1, 8 => 0x555555555555ffff5555555555555555555555555555000055555555550055005555555550505050555555554444444455555555000000005555550055555500
  | 1, 9 => 0x555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff
  | 1, 10 => 0x5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa
  | 1, 11 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 1, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88aa88aa88aa88aa8888aaaa8888aaaa
  | 1, 13 => 0xaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaa
  | 1, 14 => 0xaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaa
  | 1, 15 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aa
  | 2, 0 => 0xaaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaa
  | 2, 1 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888
  | 2, 2 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 2, 3 => 0xaaaaeeeeaaaaeeeeaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafaf
  | 2, 4 => 0xaaffaaff00ff00ffaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaafafaaaaafafa
  | 2, 5 => 0xbbaabbaabbaabbaababababababababaafafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeaaffaaffaaffaaff
  | 2, 6 => 0xc0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaa
  | 2, 7 => 0xcc88cc88cc00cc00cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c3c3c3c3c3c3c3c3
  | 2, 8 => 0xcccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 9 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000
  | 2, 10 => 0xccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00
  | 2, 11 => 0xccccfefeccccfefeccccfcfcccccfcfccccceeeecccceeeecccceeeeccccccccccccddddccccddddcccccececccccececccccceecccccceeccccccccffffffff
  | 2, 12 => 0xcceecceecceecceecceecceeccccccccccddccddccddccddccceccceccceccceccccffffccccffffccccffff0000ffffccccffeeccccffeeccccffccccccffcc
  | 2, 13 => 0xcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcf0fcf0fcf0fcf0fcececececececececececececccccccccdcdcdcdcdcdcdcdccffccffccffccffccffccff00ff00ff
  | 2, 14 => 0xddddddddddddddddddddddddccccccccdddddddd55555555dddddddd00000000dddd5555dddd5555dddd1111dddd1111dd55dd55dd55dd55d5d5d5d5d5d5d5d5
  | 2, 15 => 0xeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0ddddddddffffffff
  | 3, 0 => 0xeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00cc00cc00ececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaea
  | 3, 1 => 0xeeee0000eeee0000eeee0000cccc0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaa
  | 3, 2 => 0xeeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000
  | 3, 3 => 0xeeeeeeeeeccceccceeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeecccceeeeeeeeeeeecccccccceeeeeeeecccc0000eeeeeeeeaaaaaaaaeeeeeeee00000000
  | 3, 4 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeecececec
  | 3, 5 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeffffffff
  | 3, 6 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f05050f0f05050f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000
  | 3, 7 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0
  | 3, 8 => 0xf0f0f0faf0f0f0faf0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 3, 9 => 0xf0f0fffaf0f0fffaf0f0fff0f0f0fff0f0f0fefef0f0fefef0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f5f5f0f0f5f5f0f0f2f2f0f0f2f2
  | 3, 10 => 0xf0fff0fff0fff0fff0fff0ff00ff00fff0faf0faf0faf0faf0faf0faf0f0f0f0f0f5f0f5f0f5f0f5f0f2f0f2f0f2f0f2f0f0fffff0f0fffff0f0ffff0000ffff
  | 3, 11 => 0xf5f50505f5f50505f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f333f333f333f333f2f2f2f2f2f2f2f2f2f2f2f2f0f0f0f0f1f1f1f1f1f1f1f1
  | 3, 12 => 0xf8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0f5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f5f500000000f5f55555f5f55555
  | 3, 13 => 0xfaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00f000f000f8f8f8f8f8f8f8f8
  | 3, 14 => 0xfafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000fafa0000f0f00000faf0faf0faf0faf0faf0faf0f0f0f0f0faeafaeafaeafaea
  | 3, 15 => 0xfafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaa
  | 4, 0 => 0xfafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf8f0f8f0fafafafaf0f0fafafafafafaf0f0f0f0fafafafaf0f00000fafafafaeaeaeaea
  | 4, 1 => 0xfcccccccfcccccccfc00fc00fc00fc00fafafafafffffffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0
  | 4, 2 => 0xfcfc0000fcfc0000fcf8fcf8fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcecfcecfcccfcccfcccfcccfcccfcccfcccfccccccccccc
  | 4, 3 => 0xfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfccccccccccccc
  | 4, 4 => 0xfeeefeeefeeefeeefeeefeeefcccfcccfeeefeeeccccccccfeccfeccfcccfcccfeaafeaafeaafeaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcf0fcf0
  | 4, 5 => 0xfefefafaf0f0f0f0fefeeeeefefeeeeefefeeeeeccccccccfefeaaaafefeaaaafefafefafefafefafefafefafcf0fcf0fefafefaf0f0f0f0fef0fef0fcf0fcf0
  | 4, 6 => 0xfefefefefcfcfcfcfefefefefafafafafefefefef0f0f0f0fefefefeeeeeeeeefefefefeccccccccfefefefeaaaaaaaafefefefe00000000fefefafafefefafa
  | 4, 7 => 0xff00aa00ff000000ff005500ff005500ff003300ff003300ff000f00ff000f00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefe
  | 4, 8 => 0xff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00
  | 4, 9 => 0xff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00
  | 4, 10 => 0xff00fff0ff00fff0ff00ffeeff00ffeeff00ffccff00ffccff00ffaaff00ffaaff00ffaaff00ff00ff00ff55ff00ff55ff00ff22ff00ff22ff00ff0aff00ff0a
  | 4, 11 => 0xff0fff0f0f0f0f0fff0aff0aff0aff0aff0aff0aff00ff00ff05ff05ff05ff05ff02ff02ff02ff02ff00ffffff00ffffff00ffff0000ffffff00fffaff00fffa
  | 4, 12 => 0xff555555ff555555ff550055ff550055ff33ff33ff33ff33ff33ff3333333333ff22ff22ff22ff22ff22ff22ff00ff00ff11ff11ff11ff11ff0fff0fff0fff0f
  | 4, 13 => 0xff88ff88ff88ff88ff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00ff55ff5555555555ff55ff5500000000
  | 4, 14 => 0xffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffaa0000ff000000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00
  | 4, 15 => 0xffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaa
  | 5, 0 => 0xffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff80ff80ffaaffaaff00ffaaffaaffaaff00ff00ffaaffaaff000000ffaaffaafaaafaaaffaaffaaf0a0f0a0
  | 5, 1 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000
  | 5, 2 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc8ffc8ffc0ffc0
  | 5, 3 => 0xffeaffeaffc0ffc0ffeaffeaff00ff00ffe0ffe0ffc0ffc0ffddffddffddffddffccffccffccffccffccffccffc0ffc0ffccffccff00ff00ffccffccfcccfccc
  | 5, 4 => 0xffeeffeeaaaaaaaaffeeffee00000000ffeeffaaffeeffaaffeeffaaff00ff00ffeeeeeeffeeeeeeffeeeeeeccccccccffeeaaaaffeeaaaaffeaffeaffeaffea
  | 5, 5 => 0xfff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffccffccffeeffeeffaaffaaffeeffeeff00ff00ffeeffeeeeeeeeeeffeeffeecccccccc
  | 5, 6 => 0xfff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 5, 7 => 0xfffafffa00000000fffaffaafffaffaafffaffaaff00ff00fffafafafffafafafffafafaf0f0f0f0fffaaaaafffaaaaafff5fff5fff5fff5fff0fff0fff0fff0
  | 5, 8 => 0xfffcfffcccccccccfffafffafffafffafffafffafff0fff0fffafffaffaaffaafffafffaff00ff00fffafffafafafafafffafffaf0f0f0f0fffafffaaaaaaaaa
  | 5, 9 => 0xffff000000000000fffefffefffefffefffefffeff00ff00fffefffef0f0f0f0fffefffeccccccccfffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0
  | 5, 10 => 0xffff0000ffcc0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff000055550000ffff00000000ffff
  | 5, 11 => 0xffff00aaffff00aaffff00aaffff0000ffff0055ffff0055ffff0022ffff0022ffff000affff000affff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 5, 12 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff0a0affff0a0affff0a0affff0000ffff0505ffff0505ffff0202ffff0202ffff00ffffff00ffffff00ff00ff00ff
  | 5, 13 => 0xffff5555ffff0000ffff555555555555ffff555500000000ffff3333ffff3333ffff333333333333ffff2222ffff2222ffff2222ffff0000ffff1111ffff1111
  | 5, 14 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffffffffffff5555ffff5555
  | 5, 15 => 0xffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa55550000ffffaaaa00000000
  | 6, 0 => 0xffffc0c0ffff0000ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaa
  | 6, 1 => 0xffffddddffffddddffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0
  | 6, 2 => 0xffffeeeeeeeeeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000ffffeeaaffffeeaaffffeeaaffff0000ffffeaeaffffeaeaffffeaeaffff0000
  | 6, 3 => 0xfffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeffffaaaaffffeeeeffff0000
  | 6, 4 => 0xfffffafaf0f0f0f0fffffafaaaaaaaaafffffafa00000000fffffaaafffffaaafffffaaaffff0000fffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffff0000
  | 6, 5 => 0xfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafafffff0f0fffffafaffffaaaafffffafaffff0000fffffafafafafafa
  | 6, 6 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffefefffffefefffffefeffff0000fffffefef0f0f0f0fffffefeccccccccfffffcfcfffffcfc
  | 6, 7 => 0xffffffaaffffaaaaffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaaaaaaaaaaffffffaa00000000ffffff55ffffff55ffffff00ffffff00
  | 6, 8 => 0xffffffeeff00ff00ffffffeeccccccccffffffccffffffccffffffccffff0000ffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffffff00
  | 6, 9 => 0xfffffffaff00ff00fffffffaf0f0f0f0fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffeeffffffeeffffffeeffff0000
  | 6, 10 => 0xffffffff11111111ffffffff0f0f0f0fffffffff00ff00ffffffffff00550055ffffffff0000ffffffffffff00000000fffffffafffffffafffffffaffff0000
  | 6, 11 => 0xffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff5555ffffffffffff55555555ffffffff55550000ffffffff33333333
  | 6, 12 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffaaaaaaaa
  | 6, 13 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 6, 14 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xdaad9936334d4ad9a7e214daf29b0d564d4ad9a3e374d4ad9ab2154dcf27c5a4d4d96d9936354d4ad9a76374d9b18aa9c44daf29936334d4ad9a6e2a4d4ad9b16114d4ad9ab2164d9b18936354d4b01ae2114d4b01a3e214
  | 4, 0, 1 => 0xdcf3cc59c44d4ad9a42374dbad9b05564d4ad9b16244dbad9aa1c44d4ad9ab2284dbf3eb05564d4ad9ae2264daad9b0d564dbf3eaa1c44dcf3cc9d564d4b01a6e154d96d9aa9c44d4ad9b16124
  | 5, 0, 0 => 0x352b669b85515500352b66025585c500352b65cb5585c500352b664d558d7500352cfac1935565002d9911c455915500352a0dc42a033500352b666271156500352b6556210475daed9935fd558c6600352b665471156500352b6683859565d4ad9a0dc4558d1600352b669e71156500352936025583350036fd4ad9b05565
  | 5, 0, 1 => 0x352b664d55815500352c064d71156500352a3e2145433500352935c466cbd500352cf2d95588450036bb664d5586f500352b664d8799b500352b668371152500366b664d8c5c45002d9935c46600350036fb66a671156500352935cd55833500352c05c455847500352b664d558eb500352c7ed9a0d565d4ad9935c466cc66
  | 5, 0, 2 => 0xd4b16b664d710c6600352c9f16b664d500352b66b87b9565d4ad9a2e667115660036ab664d87515500366b66aa71198500352cf30171156500352b664d66cb6500352c32d9a0dc4500352b665071156500352935c457433500352c8e4d71156500352bda4d809565d9352b66ada6dc4600352b664d7119a500352ae211454335
  | 5, 0, 3 => 0x352c064d7108e500352c624d7119b500352a0dc4558bd500352b668387956500352c864d6c59b500352b664d72956500352c164970156500373be24d55884500352c068f71156500352c9ed9934a8500352b66ada6e15500352b664d23884500352b65c45745c500352b664d846025d4ad9a0dc4558c6600352b66a88e9c45
  | 5, 0, 4 => 0x352c164971152500352935561b43350024d7119b0cc0b50036fb66bf71156500352951cb5583350035294dc455833500352c364d80956500301935562100b500352b6697a0dc4500352b6683558b6500352c06b86ad56500352b664d8bd56500352bd24d809565d4ad993602558bc600352b66aa71143500352b66aa558845
  | 5, 0, 5 => 0x2d9936337100b500352b665455884500352b66c1a0d56500352b65561b45c500352c624d710a8500352b66838099b5002d97119b1700b500373935c455825500352b669b855a750036bb664d6e99b500366b664d66084500352cf9c45585c50036fb667c710a8500352b66cb935c4500352c86836c556500352ca64d809565
  | 5, 0, 6 => 0x352cdad980956500352b66997119b5d4ad993635558c6600352b668d88515500283711560cc0b500352935c4558fb5002d9aa24d7100b50036bb66c37f556500352935d15582e500352b664d710d9500352b66c1934a8500352b65ac559155d6b52b664d7119b600352b664d710e3500352b664d66d2c50036ab66b6559155
  | 5, 0, 7 => 0x352b667080956500352c4a4d71156500352b66c56ad56500352b65d45585c500352b661545441500352c05c455927500352c064d5588450036b935fd558335d4b01935c466cc6600352c06025585c5002d9935fd5580250036bb66836e956500361b664d88515500352b664d7116b500352951c45743350036fb66437119b5
  | 5, 0, 8 => 0x366d4b18935c4500352b66c18e956500352b664d8099450036bb65fd5585c5d6b52b668371156600352c064d79d56500352935c466c335d8b52b668b93621600352b65c4454ae500352b66835592c500352b664d8a956500352b664d7115f500352b6683808a850036eb667c711565003529355d21033500352c16d9a6e155
  | 5, 0, 9 => 0x352b66a8935c4500352b66bd71156500373d4b3c71156500352c06b493556500352b664d72d5d500352c624d8d556500352b66c3710a8500327b664d5580b500352b664d8cdc45d4b01a0dc4558c6600366c52d9935c4500352b668371131500366b664d8094c500352b65c466c5c500352b664d7115a500352b664d8559b5
  | 5, 0, 10 => 0x373be24d70156500352b664d8098b500352b664980956500352b664d899c4500352b664d8cdb1500352c064d710b4500352b666e80956500352c5ad97105c500352b668385556500366b66a6935c4500352c05c4558b9500352b66bb93556500352bda4d7119b500352b669080956500352a0dc455833500352c5a4d710335
  | 5, 0, 11 => 0x352b6683845c4500352935c4558d0500352b668f45466500352c064d7118250036bca64d7f556500352c9ed993556500352b664d7c59b5002d99360266c0b500352b66b883d15500318935c45580b500352bd24d7119b500352bda83711565d4ad9935c466cbc600352935cf55833500352b66b8844c6500352b668f884c65
  | 5, 0, 12 => 0x352961c455833500352c064d875c45003529359b21033500352bd28371156500352b79c45585c5d4ad9a0dc4558bc600352b66cd7115650036eb66b455915500373be24d71152500366b664d710905d4b3cb65c4558c6600352cf327b6556500352b664d71064500352b664d5ac84500352c364d7119b5002d9b064d5580b5
  | 5, 0, 13 => 0x352cdad97119b500352b66355585c500352b65564548a500352b664d7495650036fb667c71156500352c3683711565002d9936022a00b500352b659b2105c50036fcead9711565dcef8935c4558c6600373c9ef89355650036bc824d87515500352b66837c5565002d9a0e025580b500352ba64d710a850035293635558335
  | 5, 0, 14 => 0x352cfa4971156500352c064d885365002d9b0dc45580b500352a0d5621033500352b66a893484500352b664d8099b500363b669b7111550035271156170235d4ad9aa9c4558c6600352c05c466c5c500352ca64d710a8500352951c42a033500352c624d71156500352c064d7e9565d4ad9951c4558d1600352b664d8cc845
  | 5, 0, 15 => 0x352b668380956500352b664d71166500366c364d87915500352b669b88115500352c7f0193556500352935c4584335d9ad9935c4660c66d4b01935c4558d16003528edc455915500352935c4454ac500352c064d70156500352b66c19355650036fd4b3e71156500352b65c45580e500352b664d710a4500352b66707119b5
  | 5, 1, 0 => 0x352b66c57a556500352b66837119450036bc82b655915500352d023f711565d4ad9a6e15454c6600352c62aa711565d4b05b66b8a6e21600352b66ac71184500352c064d71152500352b664d808a85003527115645460500352c06b671156500352b664d72ca8500352b66b84546a500352c05c42a05c5d4ad9951c4558c66
  | 5, 1, 1 => 0x366c624d711985002d9935c4454aa500352b66497119b50024d71156454345003527115611c33500352b664d7119f5d4b01935c4558c6600352c9f0193556500352b66c371156500352b66b887d15500352d424d71156500366b66837114c500352b666e7119b500352b667a80956500352c3301935c4500352b669f711565
  | 5, 1, 2 => 0x352c624d71143500352c624d55884500352b664d66c6d50036fb667c55884500352b66c36c556500352c0697935c45003527115616033500352c064d558b6500352b664d71159500352cf1c455833500352b664d55838500365b664d87915500352c424d71156500352935b355915500373b3e4d80956500352c064d879565
  | 5, 1, 3 => 0x352b66835586d5002d9a0dc466c0b500352cfa4d710a85003529360255823500352b669b71189500352c064d8099b500352cfa8371156500352b668f88580500352935c423833500352959c455833500329935c45580b500254711560cc0b500352b66837118b500352b665d71156500352bca4d80956500352b6682711565
  | 5, 1, 4 => 0x2d9935cb5580b5002d9935c4558cb500352c068380956500301711561700b500352ce23a80956500352ba64d7115650036bc064d6e956500352b66b8844ff500352b668f884ff5003529360355833500352b664d2a06d500366c369971115500373c7f0c93515500373be1c45585c500352aa9c455833500352b65c42385c5
  | 5, 1, 5 => 0x352b669b8093d500352c069971156500352ca64d71156500366b65c46605c500352951c455833500352b66c355884500352cfa3a711565d6b52c064d711566002d9a0dc42a00b50036eb669771115500352c064d5592c500352b668471156500352c064d808a85002d9936025580b5d4ad9936355588d600366935c4660335
  | 5, 1, 6 => 0x352cc6d9935c4500352b664d7115c5d4ad9aa24d71046600352b664d7119c500352b66837119b500365b669971115500352b668f8e221500352c064d71131500352a6e154543350035280956170335d4ad9936025580560036bb664d7f4a8500352b66b88460c50035272d5617033500352b668f8860c50036fc0643711565
  | 5, 1, 7 => 0x352c05c45585c500352c064d85556500373c964d71156500352b667a7119b500352b6602558475d4ad993633710c6600352ca64d6c556500373d4b27935565002d9935c45740b500352b66b8a2e11500352cce4d71156500352b668fa2e215002d9ae2114540b5002d9a3e214540b500352b664d55880500352b724d711565
  | 5, 1, 8 => 0x352b668f8095650033e935c45580b500352b665171156500352b664d7355650036fcdeb4559155d4ad99360c77d56600352b66ac7113f500373b3e4d7119b500352b6683710a8500352935ca5583350036ab664d7f5565003527115d17033500352b664d80956500352b664d72d565d4ad9aa24d710c6600352b665d558845
  | 5, 1, 9 => 0x3529360255922500373b3e8371156500352b664d764a8500352b664d8d59b500352b664d7115d500373c524d7115650036fb66a89f1c4500352b664d8088e500352bca4d7119b500352b66b8845155002d9935561b40b500352b668f88515500352c064d845c4500352b664d8b5c450036bb664d8c5565d4ad9935c469d726
  | 5, 1, 10 => 0x352d027271156500352b668366c84500352bca8371156500352c064d7c556500301936025580b500352ca64d558845003529515621033500352b66c1aa24d500352b664d8a19b500352935c466c2350036bd4ad9936335d4b01935c4558bc600352b664d8dd36500352b924d711565d4b27b664d558c6600352b6683849c45
  | 5, 1, 11 => 0x352b664d5586d500352c824d80956500352b669d7119b5002d9935c466c0b500352b665472d56500352b665371156500352a0dc4558235dbed99f1c4558c6600352c06837119b500352b8a4d71156500352b664d8d4a8500352cfa4d71156500352ce23a7119b5d4ad9b064d55846600365b664d71198500352c624d711525
  | 5, 1, 12 => 0x3527119b170335d4ad9935c466c056d4ad9b064d558c6600352b660255927500373be24971156500352cdb0171156500352b66c38cdc45d4ad99360266cc6600352c05562105c5d4af9b664d71156600352b66a2935c45d4ad9aa9c45588d6d4b18935c4558c6600352935c457c33500352935c42a023500352ccad9935565
  | 5, 1, 13 => 0x352b66547115d500352b664d75156500352b65c44f915500352c0683710a8500352c067071156500352b664d4e1155002d9a0dc45580b500352935cb5743350036bc96d993556500316b664d7100b500352b664d8a556500352c064d809565003529363371033500352b66b8845a7500352b668f885a7500352b66832a0845
  | 5, 1, 14 => 0x352c164d701525d4ad9a0dc455805600352b664d57484500352b66a87105c500366c064d7114c500366d4ad99363550036bb664d7f556500352c064d711945d4ad9a0e02558c66002d0935c455915500352b66b889e11500352b65c466c47500352d224d71156500352b66337105c500352ce27671156500352aa24d710335
  | 5, 1, 15 => 0x352c16d9ae211500352c16d9a3e21500352b6602558b9500352c6a4d7118e500352b664d892025002d9711564545e500352b669a88515500352b924d558845002d9935c453515500352b664d8857f500352b664d7119b500352b669b854c650036fb66c19f156500352935c458c2b500352cde4d80956500352b664d8dd395
  | 5, 2, 0 => 0x352cfa4d55884500373cdb1f55915500352b668371156500352c5ad9935c4500352c9e4d55833500352c066e71156500352b65c455837500352b65c42a047500352b66114543a500352935c455814500352b668f7119b500352cae4d6c556500352c3a4d80943500352c6a4d71148500352b664d808b45d4ad9b0dc4558c66
  | 5, 2, 1 => 0x352b66aa7119b500352b664d80982500352cf2d9710a8500352c3a4d711925002d99359b2100b5002d99f1c455801500352d3ed971156500352b662145444500352c9ed95585c500352b668571156500352c064d7118b500352935c466d22500352cf316b65c4500352c0649711565d4ad9a2e6771156600352b66b86ad9b5
  | 5, 2, 2 => 0x2d9935c455904500352b664d8760250036f9f1c45583350036fcde9771115500352b664d76556500373c5af8935c4500352b664d73d56500352b66837108e500352ca64d70156500352ca64d8cdc450024d7115608c0b500352c064d5586d500301935c466c0b500373cdb0c71115500352c864d7dd565002d9936355580b5
  | 5, 2, 3 => 0x352b064d55833500352935c429033500352b66aa710a8500352b7a4d7115650036fb65c455849500352c824d7119b5003529360266c33500352b664d454b0500352b669b84d1550036bd4ad9b0d565002d9a0d562100b5d4ad9935c469d73600373be24d710a8500352a0dc455922500352b66cc935565002f8935c4558005
  | 5, 2, 4 => 0x352b664d8ce02500352b665871156500352b66c15585c500352b65c466d27500352b664d66c84500352b6e4d711565d4ad9935c455904600352b660266c5c500301935c42a00b500352b66b5a6d15500352b664d81156500368b66b855915500352969c455831500352c61c45585c500352b664d895c4500301a0dc45580b5
  | 5, 2, 5 => 0x352936022a033500352935cb2a0335d4b29935c4558c66d4ad993602558d1600352c8283711565d4ad9935cb558d1600352a0e0255833500352935c455823500352c6a4d71143500352b664d80556500352cae4d6d956500352c064d7119b500352b66ac7113d500352b664d79d9b50036bb66bf93556500352b664d8d5565
  | 5, 2, 6 => 0x352b668379d56500352b664d80952500352b0dc455833500366d4ad9aa9c4500352cde4d7119b500352935c45581b500352b66b6809565002d97115611c0b500352b66b49359b500352b66022a05c500352b668355884500352c5ad9934845d4ad9a0dc466cc6600352b65c45985c500352b6662710a8500352b6654710a85
  | 5, 2, 7 => 0x352b66b788515500352b664d71161500352b664d71164500373cea4d711565d4ad9935c4574d1600352b664d8dd79500352c32d993602500352b66aa8d556500352c064d710a8500352b65c466cb9500352b669b8558a5d4a4d71156444bc600352c068371156500352c5b01935c45003529355645488500352b664d7101c5
  | 5, 2, 8 => 0x352b669b4546950036fd4ad9aa1c45002d9935c42380b50036bd4b29935565d4ad99360c78156600352b65c4558f3500366b664d8d59850035293602558bd500352b664d55863500352cde8371156500352b66b4a0d56500352c067a711565d4ad993602558c66d4ad9935c4558d06d4ad9935cb558c660033cb65c45580b5
  | 5, 2, 9 => 0x352935c451915500352b66a4711565002d9aa9c45580b5d4ad9935c4574c6600352b669b854ff500352b664d72156500352b66b8a6115500352d023a71156500352b664d71d565d4ad9ae211454c6600352b65c455847500352cfaa8935c45d4ad9a3e21454c6600352c3a8371143500352b6683710b4500352b6697936025
  | 5, 2, 10 => 0x24d809560cc0b500352b664d7103f50024d72d560cc0b500352d3ad993556500352ca6c371156500352b665b71156500352b668371182500352b65c45583e500352b65c455858500352cae4d7cd565003529355621023500352935c45580d500352cf2d971156500352c064d66c845d4b3e935c455846600352b664d8d5435
  | 5, 2, 11 => 0x2d9809561700b500352b669b8ae15500352b6683875c45002d99355645486500352b65c4558d4500352d1ed971156500373be24d711565d4b3e935c4558c6600352b664d7108e500352b6656711565002d9951c45580b500352a11c455833500352b669b8560c50036bb664d8cdfd500352d1ad9935c4500352b664d7e99b5
  | 5, 2, 12 => 0x352b66a0a3e215d4ad9935c466cd1600352ca5c45585c5d6b52b664d80956600352935c457033500352935c467033500352a0dc466c33500352b66aa71156500352c064d2a084500352b66b8845ef5d4b18935c45588d600352b669ba2e15500373cf2f871156500352b664d7019b5002d9a6e154540b500352c0683558845
  | 5, 2, 13 => 0x36fcfa7c71156500352b6683885365002d9935bb559155d4b0193602558c6600352b66c380956500352b664d80931500373d4b16935c4500352c7ed99359b50024d7115d0cc0b50036fb664380956500352b66c56b556500352b669980956500352b66837e956500301935c45580b5003529355620033500352b664d80d565
  | 5, 2, 14 => 0x352b66a8a0dc4500352935cb558335d4b01935c455805600352b668370156500352c069b7113d500366b664d71198500352b66b67119b500352b66c6ae2115
  | 6, 0, 0 => 0x352c164d710f72a180000352b6654711565003529360c6c5560cdb52c824d71156454c6700352b668380956455800d4ad9935c46c59b6002d9711564545c02d800d4ad9b1a4d71156600352b664d711561e9800d4b21c064d711566002d9936155591502d800d4ad9755c45585c600352c164d710a80cd800003529360255833500352c064d7115602d800d4ad9935c45590a6
  | 6, 0, 1 => 0x373d4b1b935c4559800d4ad9a828f71156600352b66979f64d711800daf1eb664d55915600352bd24d711563fd800d4ad9a0dc4558cc600352b668b71156171b52b664d711563fcbc70036fd4ad9a0dc4559800d82d9935c43fca8600352a6dc44f5150cd800d4ad9a2e4d85556600352b664d785c4559800d4b4c935c455915600352b664d7d5c4559800d4ad993545454846
  | 6, 0, 2 => 0xd4ad9a6e15455400d9b52c364d711156d6b52b664d71156455c0000352b66025585c500352b664d711564b9800d4ad99360255943600352b664d5592c455800d9b52935c469c33600352c32d993515211800d4ad99361e69d56600367b664d71198559800d4ad993602454a8600352b6661935c4559800d5b52b664d83156600352c7f05b664d559800d4ad9935c4559076
  | 6, 0, 3 => 0x352c16d9935c4549800d4ad9935e371156600352b669b8553d455b6fdaf52b66b855915700352b660c6c556171800d4ad9935f1558ff600366d4ad9935c4661800d4b05b66b671156600352b66b87bdab559800b664d809563fc0b600366b664d71199531800d4ad9b067c935566d4ad9935c4559152e9c00d4ad9935c4330a8600352c16d9710a8171800d4ad9935c466cc66
  | 6, 0, 4 => 0x352b664d71196559800d4ad9935c42a046600366d4ad9711a7171800d4ad99724d7115660036fb664371156455800d4ad9711564dd15600352b664d8460c711800d4ad9a65c455915600352b664d711564a5800d82d9935fd71156600352b664d711151e1800d4ad99355644484600352b6697935c469d800d4b0d935c4558ff600352b664d831af559800d4ad9a2649711566
  | 6, 0, 5 => 0x352b664d7115649980000352c064d71156500352b664d841c4455800935c45583309c0b600352b66c6935b1559800d4ad9b0dc455915600352b664d8d598559800d4b42b664d71115600352b664d71131455800b664d711a702c07600352b664d5592a211b52d06d9935c455846700352b66b8935c466d800dbf52b668b710a8600352b6683711564d9800d4ad9935c4559246
  | 6, 0, 6 => 0x352c9ef8b664d559800d4ad99360571156600000d4a4d7115d0cd400b664d845c44540b600352c064d71156445800d4ad9a0dc46c556600352c064d711564f5800d4af0b664d711476d4ad9a2e4d7115612dc00d4ad99360c55873600373cdacf71156455800d4ad99361e50d15600352c3305b664d711800d4ae3b664d711566d4b01935c455915319c00d4ad9935c4559016
  | 6, 0, 7 => 0x352935c45588d0cdb52b664d831c4558bc7003529360c745560cd800d4afab664d710a8600352b664d71192559800d4ad9ae64d71156600352b66c6ae1ab559800d4a4d558ff21033600352b668b93611711b52c16d9935c4558c6700352c864d6c5a7559800d4b27c16d993556600352b664d71156085b52be2d9935c4558c6700352b663d71156455800d4ad9a0dc466cff6
  | 6, 0, 8 => 0x352cb2d993556211800d4ad9abe4d55915600352ce1c455915185b52b664d7117355915700352b664d71156251800d4ad9935c466d8e600352b65c455928135800d4ad9935e45586c6003529360c558e70cd800d4ad9935c466ce7600352b668371156319800d4ad9935c469d4b600352b664d71191559800d4a4d7115645433600352c624d711a7559800d4ad9a5e4d454846
  | 6, 0, 9 => 0xd4b37935c455915319c00d4ad9711562345c6002d9a2dc4558ef02d800d4b02b664d71156600352b664d85556455800d4ad9936027cd566dbb52b669b71156455f52d06d9935c4558c67d4ad9ad24d55915319c00d4ad9558ff2105c600352b664d769c42a1800d4b38b59c455915600352c16d99361e559800d4ad9935c4318a8600352b664d7119b559800d4ad99ae4d711566
  | 6, 0, 10 => 0x352bc24d711562f1800d4ad9a2e6b71156600352b664d71156485b6fd9b52b669b711157d4ad9935c4558c61cdc00d4ad99d24d71156600352b664d711563a9800d4ad98315639c5c6d4ad9a2e4d711562f1c00d9ad9a5a4d71115600352c364d831c4559800d4ad9ae28371156600352cdad9711563fd800d4ad9935c45f156600352b65c455915171800d4ad9ae247559156
  | 6, 0, 11 => 0xd4ad9935c455915315c00d4ad993602558ff6d4ad9935c4559152f9f52c6ed9935c4558c6700352b664d809563b9b52b664d711a75589270024d711a75583302d800d4a54935c455833600352a3dc4559150cd800d4b01711563fc5c60036bd4b2093556455800d4ad9b164d80956600352b664d711a75dd800d4ad98e9c455846600352c16d9a5e4d711800d4b299360c711566
  | 6, 0, 12 => 0x352c368b935c4559800d4ad99c1c4558ff6d4b0e935c450d15319f52b664d831e4558c6700352b664a71156455800b664d711985580b600352b668b711563b5800d4ad9935c45581d600352b6664935c4455800dbb52b668b71156600352b664d7c1c4559800d4ae7935564547e600352b664d711561d5800bc2d9935c45580b600352c064d711ba559800c364d711564540b6
  | 6, 0, 13 => 0x352c6ad9935c466d800d4ae8b664d71156600352b664d8d9c4559800d4ad9ad29793515600352b6683935c466db52b664d71156454d6700352b66837115639d800d4ad9935ef558846d4ad9935c4559151b9c00d4ad9a0dc43fca86003529360c558840cd800d4b44935c45591560036bb664d6e9a7559800dcefab3e4d71156600352b664d7119b211800d4ad9925c4454a86
  | 6, 0, 14 => 0x352ae1ab559150cd800d4b21c164d6c55660036bc824d6e956455800d4a7c935c455833600352cde97935c4455800d4ad9711563a45c6002d9935fe7115602d800b65c469d561700b6d4b1bb66b8935c4559f52bbad9935c455915700352ab64d711560cd800d4ad9935c4558e0600352bda4d71156455800d4ad99363571156600373d4b0593556211800d4a4d7e1c4558336
  | 6, 0, 15 => 0x24d559152103302d800dbed99f6437115660035db664d711563fd800d4ad9935c4650ff600352b66b883956455800dcecf935c4558c6600352b668371156439800d4b29b664d7115660035ab664d71156305800d4ad9951c455833600352935c45583309d800d4ad9935c466c8e600352b664d5b556455800d4ad9935c469c07600352c5ad9935c4559800d4ad9935c4558e86
  | 6, 1, 0 => 0x2d9935c45591c02d800d4ad99f1c45585c600352cdad9831c4559800d4ad9ab5c45585c600352b66a9935c4559800d9ad9935c4530ff600352a2e4d558840cd800d4ad9935c4438a86d6b52b664d711a7559c00d4ad97e1c45585c6002d9a2dc45580b025800b664d711564780b600352b664d845c4455800d4ad96c9564545c600352b660c55884171800d4b05935c4559116
  | 6, 1, 1 => 0x352b66b6875c4455800dbed990dc469d56600352cff37935c4559800b6556454841700b600352b66c693556211800d4ad9a65c469d56600352b665e935c4559800d4ad9935562107a600352b664d7f5c42a1800d4ad9935c455849600352b664d55884089800b664d710a82580b600352d2ed971156455800d4ad9936026ad56600352b65c45585c09db52b664d711a750cc67
  | 6, 1, 2 => 0x306b664d7115602db52b664d71156454bc700352b664d71156309800dcecf925c455915600305935c45583302d800d4a59935c4559156003529f64d711560cd800d4b07935c455915600352b664d7110b2a1800d4ad9a0dc455884600336b65c45591502d800d4ad99360c80956600352b668b55884171800d4b24b664d71156600352c064d71156171800b664d711564200b6
  | 6, 1, 3 => 0x352cb24d7d1c4559800d4ad9a0e4d710a8600352b664d70956455800d4b01935c4558f7600352b6683711ad559800c164d711563dc0b600352b65c4559151f1800d4ad9935e5711566d4ad9935c45591e015c00d4ad9a1e4d71156600352b668b711563bd800d4af4935c455915600352b664c71156455800d4b36b668b71156600352c064d711560cd800d4ad9935c45587d6
  | 6, 1, 4 => 0x352b669971143455800d4a4d711a755833600352b669955915211800d4ad9935564a484600352b664d71156415800d4ad99f5c45585c600352c064d7115637d800d4ad9935c455852600352b664d7c556455800d4ad99355645454600352b664d83156395800b664d809564540b600352b668b7a9c4559800d4ad9a2e457115660036bc16d9935ba559800d9752c3a4d711156
  | 6, 1, 5 => 0x352935c4558330b9800d4af0b664d71156600373d4b1f93556455800d4b0d935c455915600352b664d8e9c466d800d4ad9935c445443600352c06d971156171800d4ad9935c451cc6600352b666e711563fd800d4ad9935c45592f60036fb664355915211800d4ad9b1a4d6b956600358d4ad9935c469d800d4ad9a2e4d809566002d9935c4558cc02d800c16d9711561700b6
  | 6, 1, 6 => 0xd6b52c16d9935c4559c00b664d711561180b6002d9935c45591e019800d4ad9935c455910600352b664d8d21d711800d4b29935c455915600352b664d71156401800d4a547115645433600366b664d831c453180000352c064d55884500352b664d71156461800d4ad9ae2116ad15600352b66cf93602559800d4ad9935c4661566d4ad99361d71115319c00d4ad9935c4559306
  | 6, 1, 7 => 0x352935c4558c10cd800d9752b664d711a7600352b668f93621455800d4ad97115617059600000d4a4d7119b0cd400d4ad9935c462cff600352b664d83156225800d4ad99362180956600352b664d7f9c4559800d4ad9711a75585c600352b6649711563fdb52b664d809c4558c670036fb668b7115602d800d4ad99361569d56600352b664d7115630d800d4b05a464d711566
  | 6, 1, 8 => 0x352bf2d9935c4559800d4ad9935c445468600352b668b71156025800d4ad9935c45591e600366b668b935c4531800da752b66b8559156002d9935c655915021800d4ad9935c4558fa60036fc16d990dc4559800d4ad9935c05491560035293556454840cd800d4b05b669971156600352b66837119b455800d4b20711564545c600352b664d71132259800d4ad9ae24d845156
  | 6, 1, 9 => 0x2d9935c466cff02d800d4ad9935c42a096600352b664d7115623d800d4ad9935c45591c600352b668d7115645580000352b65c466c5c500352b664d318a8211800d4ad9935c468d56600352b664d7119b50d800d4ad99359b558846002fab664d7115602d800d4ad99362c71156600352b666b93556211800d4ad9935c45592b600373d4b0c935c4455800d4a4d71177558336
  | 6, 1, 10 => 0x36fcde4371156455800b664d711563180b600352b664d8c5c4559b52b664d88536454c6700352b7ed971156171800d86d9935c455915600352b664d71156421800d4ad9ae1a955915600000d4ad993633711400dbed9ad24355915600352b655645484171800d4ad9a0e3a71156600352b664d558ff1b5800d4b388e9c4558c6600352b65c4558c1171b52b664d8e1c45588d7
  | 6, 1, 11 => 0x352b664d845c469d800d4ad9935c4664a8600352b664d70156445800d4b05935c4558f76dab52b66b893556455c00d4b06b664d71156600352b65c42a05c135800d4b05935c4558336d4ad9935c055915319c00dbed9acdc455915600352c064d7119b559800d4af8935c455833600352b664d7f9b1559800d4ad9711775585c600352cdad971156455800d4ad9711564545d6
  | 6, 1, 12 => 0x352b66657111527d800d4ad993602559156dbf6bd4ad99360c559c00d4ad9a2dc455856600352b6649831c4559800d4ad99da4d71156600352b664d8854f455800d4ad9935cb55915600000d4a83711560cd400d4a54711560cc27600360b664d711563fd80000352b66a8935c450036ad4b2193556455800d4ad9935c4558f8600352c05c455915171800d4ad993607711566
  | 6, 1, 13 => 0x352b66c0935c4559800d4ad9a0dc4454a8600352c864d70156455800d4b41935c455833600352b669b7113d319800d4ab49355645433600352b664d711152a5800d4ad99c1c455915600352b664d71156331800d4b1fc32d993515600352c16d971156171800d4b05b664d85556600352be2d971156171800d4ad9a2e3a710a8600352b66aa71198559b62d4ad9a2e4d711567
  | 6, 1, 14 => 0x2d9935c4558ff305800daf52b664d5586c6002d9a0dc4558ff02d800d4ae6b664d559156002d9925c45591502d800d4b0eb664d80956600352935562103309db66d4ad9935c469c8d700352b66837115650d800d4ad9935c463556600352bfed9935c4559800d49c4558c617033600352b664d711561ad800d4b0193602558ff600352c1673935c4559b52b664d6d556454c67
  | 6, 1, 15 => 0x352b664d71194455800dbf52b668b71156600352b664d84515211800daf52b664d87515600362d4ad993621455800d4ad9a2e49711566d4ad9935c469d562f1c00d4ad9935c455846600352b66b8a6e21455800dcf52cb24d71156600352b668a935c4559800dbed9711564545f600352b664d89e11711800d4a4d711561cc336d4b1fb664d55915319c00dbb52ce1c4559156
  | 6, 2, 0 => 0x352b65d75591514d800d4b37711564545c600352c16d9929c4559b52b66b671156454c6700352c86d493556455800d4b1b935c455833600352d06d971156171800d4ad99de4d710a86002d9935c43fca802d800b6a4d711564540a600352b66b455915171b52b66d1935c455915700352ce2d993602559800b664d5591e2100b600352b664d71167559b52b664d711563184d7
  | 6, 2, 1 => 0x352b664d7119b611800d4ad99362371156600352c064d711562a1800b664d711564380b600352b664d7118a2a1800d4ad9935c454911600352b665e93556211800d4b3ea2e4d71156600352cbad993556455800d4ad9711561cc5c60036bd4ad993602559b52bead9935c4558247d4ad9935c454915319c00d9ad9935c453115600352d0673935c4559800d4addb664d711566
  | 6, 2, 2 => 0x352b664d7115d455800b664d7f5c45580b600352b664d7119b3fd800d4ad97115617055600352b664d7119b3b9800d4b1bb65c45585c600352c66d9935c4559800daed99361d6e915600352cfad9935c4559800d4ad99d64d71156600352bead9935c4559800dd2f8b664d71156600352b664d82dc4559800d4b0d935c469d566dcf66d4b05935c4559c00d4ad9935c4558986
  | 6, 2, 3 => 0x2d9935c45590b02d800d4ad9935c445420600352b664d71156319800d4ad9935c458115600000d4b27b664d559400d4ad971156454a0600352c39c450d15171b6bd4ad99360c558c6700352b664d711932a1800d4ad9935cb55827600352b668b558ef211800d4ad9935c469cda600352c16d993611711800d4b01935c4558ef600352b664d558841f5b52c32d9935c4454c67
  | 6, 2, 4 => 0x352bc2d993556211800d4b0d935c450d15600352c364d55915211800dcf52c164d70156600352b664d71156195800d4a4d711a750c33600352935a7558840cd800d4ad9935e2711566d4ad9935c455911319c00dcecf935c4454a8600366d4ad9935c4665800b3e4d7115645400600352c824d7f9c4559b52b664d781c455915700352b664d769c4559800d4ad9935c4595566
  | 6, 2, 5 => 0x352b66c5a0dc4559800d4ad969d562105c600352b66a3935c4559800daed99360c7f556600352b664d710a8285b52c16d9935c4558bc7d4ad99361e55915319c00d4a4d71156454116002d99360c710a802d800d4a4d711564547f600352b664d7119850d800d4ad99b9c455915600352b664d66156211800b664d7114c45403600352b664d711802a1800b6683935c45580b6
  | 6, 2, 6 => 0xd4ad9a5e4d71115319c00d4ad9935c462d15600352c06d993602559800d4ad9a0dc4558ff600352cdad9711a7559800d4ad9925c455915600352b6683711563b9800d4ad9a3dc4558c6600352b664d7119b5e5800dcf52935c455822600352b664d711ab66d800d4a4d7315645433600352b664d5b956455800d4ad9935e4710a8600352b65c469d43171800d4ad9935fe558846
  | 6, 2, 7 => 0x352cfa4d71156455800d4b25b664d71156600352b66a7935c4559800d4ad9935c457427600352c4ed9935c4559800d4ad9935564ac846d4b2cb664d71156319c00d4ad993602558e6600352935c45586c0cd800d4ad9935c43fca8600352b624d71156455800d4ad99355647884600352c3705935c4559800daed99361c559156002d9a2e4d710a802d800d4ad99360c7119b6
  | 6, 2, 8 => 0x2d9935c466d1502d800d4ad9935c45590e600352b664d7115604d800daf52b66b655915600360d4ad993602559800d4ad9ae1ab558c6600366d4b01935c4559800d4b17c32d9935c4600352935c458d150a5b52b66ad935c45588d700352b664d2a0962118000036fb667c711565003529361d711150cd800d4ad99360269d56600352c3ed9935c4559800d4ad9a964d711566
  | 6, 2, 9 => 0x352935c45591528d800b664d711562580b600000d4b18935c4559400d4ad99e9c4558ff600352caed9935c4559800d4ad9a2e4d7119b600352b65c45586c171800dc2d99f24d71156600352cdad955915211800b664d558c62100b60035293602711560cdb52c864d6c556454c6700352b664d55908211800d4ad9935564546d600352935cb711560cd800dcf52c164d711526
  | 6, 2, 10 => 0x352b664d7115642d800d4ad9935c455876600352b668b71156439800d82d9935563fc84600352b664d710df23580000352b664d8099b500352b6683711ab559800d4ad9a0dc455847600352c164d558f7211800d4ad98f9c455915600352b66cf935c466d800d4ad9935c455d15600352b664d711560d9800d4ad9875c44545c600352c164d558840cd800d4ad9935fd711566
  | 6, 2, 11 => 0x36fd4ad9ab5c4559800c164d7115602c0a600352b6683831c4559800d4ad9935c45590f600352b6678935c4559b52b664d7bdc4558c6700352b6652935c4559800d9ad9935c469d4c600352b664d885c466d800d4ad9a6e1571115600000d4ad9b064d559400d4ad9809c45585c6002d9711561704d02db52b66c6935c4558467d4ad9935c45c156455c00daed9ad9ba559156
  | 6, 2, 12 => 0x352b669b71150455800d4ad9936027a556600360c064d711563fd800dcecf935c4558ff600352b664d779c4559800d4b1ab664d71156600352b6683935c4559800d4ad998e4d710a8600352b664d90e02559800d4b51b664d7115660036fd4ad99f1c4559800b664d711995580b600352b664d558cc211800d4a4d711564541f600352c16d955884171b73d4b05935c4558c67
  | 6, 2, 13 => 0x352cfa7c935c4559800d4ad9935c465d56600352b664d8e1c42a1800d4ad9935c460515600352b664d71156239800d4ad9935c45590660035293556210730cd800d4ad9b3a4d71156600352c064d80956455800d4a4d88536454336002d9a2e3a7115602d800d4ad9935c45589a600352b66aba65c4559800d4ad99360c710a8600352b5e4d71156455800d4b36c16d9711566
  | 6, 2, 14 => 0x366b664d711152ad800d4a4d711434541e600352c52d9935c4559800d4b05bc24d71156600352b664d71156069800d4ad9935fd6c556600352cb321935b1559800d4b01935c4558cc60036fd4ad9a2d56211800d4ad9936025594c600352935c0559150cd800b6683711564540b600352ce23a711152a1800dbf52c064d71156600368b664d71156455800d4ad993556210466
  | 6, 2, 15 => 0x352b668b935c42a1800d4ad9558841cc5c600352b66cfa0dc4559800d4ad9885364545c600352b664d7115613d800d4ad9935f971156600366b664d53115211800d4ad9a264d711566002d9935c4454a802db52b664d711a75588d700352ce2778e9c4559800d7ed9935c4558ff600352c16d993602559800b664d711a737c0b600352b668ba0dc4559b52b664d71156454c77
  | 6, 3, 0 => 0x352b6683885c455980000352b664d808a85d4ad9935c455915301c00d4ad9935c469d41600352b65c4558e1171800d4afab664d5588460036fd4ad99f5c4559800d4af2935c4558ff600352b664d711a5559800d4ad9701564545c60036bb664d7f556455800d4b38925c4559156002d99de4d7115602db52b66c6935c4558c6700352c824d7115631980000352b6683809565
  | 6, 3, 1 => 0x352b664d558c6211800d4ad9935c455925600352935c45584d0cd800d4ad9936216bd15600352b664d7119b455800d4b3db664d71156600360b667c935c4559800daf52cb2d993556600352c7e4d559150cd800d4ad9935c4511156002d9935c46295602d800d8ed9935c455915600352b664d831b12a1800d4ad9921c455915600352b664d66cff211800d4b01935c4559366
  | 6, 3, 2 => 0x352c3ad9935c466d800d4a4d7115245433600352935c4558ff08d800b664d711935580b6d4ad9a65c455915319c00d4b01935c466cff600352b664d711a7539800d4ab67115645433600373b3e4d831c4559800d4ad9925c469d56600352b664d71156259800d9b05b664d7114c600352b66a6935c4559800d4b01935c46c556600352711152a05c0cdb52d06d993621711567
  | 6, 3, 3 => 0x352b664d710cc2d1800d4ad9935c466556600352b664d83156009800d4b2f935c455915600352c164d71156029800d4b38b664d7119b600352b65c45585c135800d4b01935c4558c6600352b669b7118a4f5800d9ad9935c466156600352b65c4558cc2e5800d4ad9935eb71156600000d4ad9b0dc4559400d4aeab664d710a8600352c7ed955915171800d4ad9935c42a0a56
  | 6, 3, 4 => 0x36bb664d5591521d800d4b05935c4558d1600352b664955915211b52b6667935c455915700352b664d73956455800daf529360c5583360036bd4ad9935c466d800d4ad9711524545c6002d9935c46015602d800dcecfa2e4d71156600352b664d885152c9800d4b0c935c445433600352b664d711561c1800d4ad9a661e559156d4ad9a2e6b71156119c00d4ad9a6dc4454af6
  | 6, 3, 5 => 0x352b664d3fca8211800d4b3bb664d71156600352b664d71173559800d4a4d71156444336d4b05b66b8a6dc4559c00b664d791c45580b600352b664d5bd151dd800d4ad99361d7f9c4600352b668371156455800d4b05935c463d56600352c5ad9935c4455800d4ad99362055915600352c06b8935c4559800d9b52b664d8e1c4600352b6683558ff211800d4ad9a2e3a711566
  | 6, 3, 6 => 0xd4b05b66b893621559c00d4ad993602558de60036bd4ad983156171800d4ad9ad24d558c6600352b664d711152a1800d4b2cb664d6dd56600352c02d9935c4559b52b664d7119b558c6700352b664d710a8235800d4ad9a6e1555915600352ce23a711563fd800d4ad9935c469cdf6dcf52935c4559152f1c00d4b0cb65c44545c6d9752b668b935c4559c00dbed9a5e43711156
  | 6, 3, 7 => 0x352b664d71156329800d4ad99355643884600352b6677935c4559800b664d711563fc0b6003529361e559150cdb52b664d85556454c6700352c3ad9a0dc4559800d4a4d6c55645417600352cde4d71156319800d4ad99360c39ca86d4ad9935c4559152ddc00d4b01a0dc4558ff600352b664d889c4559800dcf35935c455915600352b664d71156099800b664d711563fc056
  | 6, 3, 8 => 0xd4b1bb664d71156235c00d4ad99e9c455915600352b664d7118a559800d4ad9935fd55884600352b664d711032a1b52b664d711a75dcc670036bd4ad9b1a4d559800d4ad9935fc71156600352ce2d9a0dc4559b52b668b9adc4558c6700352b664d71154455800d4b01935c4558e7600352c16d9925c4559800d4ad9711564445c600352c064d710ff2a1800d4ad9935c4641566
  | 6, 3, 9 => 0x352935c4575560cd800d4b0e935c450cc66002d9935c45591b02d800d4ad99355642c84600352b664d6fd56455800d4ad97115645442600352b664d71176559800d4b01935c4559486d4ad993602558ff319c00d4ad9879564545c60036bd4ad9a0dc4559800d4ad9a2e4171156600352b664d71156315800d4a97935c445433600373d4ad993602559800d4ad9935c4558906
  | 6, 3, 10 => 0xd4ad9935c4558ff015f52b664d711564544870036fd4b41b65c4559800d4ad9935c464d56600352b669b7113b455800dbf52b66b4559156002d9935c469ca802d800d4ad9935c45586e600352b6686935c4559800d4b2bc064d71156600352cb24d711560cd800d4ad9a6dc44f4ff600352b664d5591519d800d4ad9a3dc4454a8600352c6e4d7118f559800d7b52b668b711566
  | 6, 3, 11 => 0x352b664d830a8211800d4ad9711561704c600352b66bf935c4559800d4a4d7115648033600352b66839f1c4559b52b664d831b15586c700352b664d7115608d800d4ad9a5dc44545c600352b668393556211800d4b01b664d7119b600352b664d71156115800dbf52cddc455915600352bbad9935c4559800d49c4558ff17033600352cde4971156455800d4ad9711564545b6
  | 6, 3, 12 => 0x352b664d710f22a1800d4ad99363687956600352b664d809563d9800d4ad9ae1ab454a86d4ad99361171115319c00d4af0b664d6d556600352b667c935c42a1800d4ad9ab64d710a8600352b664d7119b399800d4b2cb65c45585c600352ce23a831c4559800d4ad9a864d71156600352b664d7e1c42a1800dcecf935c455915600352b664d7116a559800d4ad9935c4558316
  | 6, 3, 13 => 0x352c85b155915171800b664d8e1c45580b600352b664d71156285800b664d454a82100b6d4ad9935c469d43235c00d8352b664d7119b600352c6b01935c4559800b664d831c45580b600360be2d9935c4559800d4b01a0e4d71156600352b6698935c4455800d4ad9935c42a027600352b664d711a766d800d4ad995dc455915600352b664d71180559800d4b01935c4558846
  | 6, 3, 14 => 0x352bca4d71156455800d4b01935c46d956600352935c4558f00cd800d4ad9b164d71156600352c364d71152455800d4ad9a6e4d80956600352c56d9935c4559800d4b38a2e3a71156600366d4ad9935c4235800d4a4d7bdc455833600352b664d791c4559800d4ad9a2e4d2a084600352935c469d630cd800dcf52cd9c455915600352b65c4558ff11d800ce23a711564540b6
  | 6, 3, 15 => 0x352b65ef71156171800d4a0c7115617033600352d02d9a0dc4559b52b664d831c455805700352935c4558330ad800d4ad9a3dc460156600352b664d66d15211800d4ad992dc455915600352b664d711563fd800d4b01b668371156600352b66b67f9c4559800d4ad9a0dc45593f6d4ad9a2dc4558ef319c00d4ad9a6e0c7113d6002d9a2e4d7115602d800d4b2db664d711156
  | 6, 4, 0 => 0x352b664d819c4559b54d4ad9a2e4d71156700352b664d90dc466d800d4ad9935c45590d600352c06d9935c42a1800d4ad99355625884600352b66a9a5e4d711800c16d9935c42a00b600000b664d8095602d400dcf52c15c45585c6002d9935ba55915009b6ad4ad99362155915700352b664d711563e5800d4ad99363555915600352b667d935c42a1b6fd9b52b668b711567
  | 6, 4, 1 => 0x352b664d875c4319800b66437115645401600352c064d7119b455b52c364d71156454c6700352b664d71189559800d4ad9a0dc469d56600352b664d71147455800d4a4d711560cc22600352b664d76dc4455800d4ad9935c4579156002d9a6dc44f51502d800d4ad9aea4d7115660036b935ba559150cd800d4ad9935564549c6002d99360c6c55602d800d4ad9a0dc4558e66
  | 6, 4, 2 => 0x352cdb1fb6556455800d4ad9558841704d600352b664d7119b53180000352ca64d71156500352b667c8e9c4559800d4ad9ab63a71156600000d4a54711560cd400d9ad9935c469c0b6d4ad9935c466156319c00d4ad9a6e8b7113d600352b664d7115646d800d4a4d711563dc22600352935c45591508d800711564545c0cc0b600352b1a4d711560cd800d8352b6683711566
  | 6, 4, 3 => 0x352c364d87956455800d4ad97115617022600352c824d711152a1b52b664d7f9c4558c67dbb52b66b871156455f59d4ad9935c45591570036bb65ba55915171800d4ad9a3dc4558ff600352c16d9935c466d800d4ad9935c466543600352b664d66556211800d4ad9935c455881600352b664d7b1c4559800d4a8b71156170336d4ad9a2e4d71156015c00d4ad9935c469ca86
  | 6, 4, 4 => 0x373d4afa935c4559800d4b21b664d80956600352c16ae935c4559800d4ad9936025580b6d4ad99f64d71156121c00d9b52b66ad935c4600352b668b8e956211800d4ad9935c45584a600352b66c67115617180000352b66837119b500352b664d7115611d800d4b019363a71156600352b668b969c4559800d7352b664d711a7600352c3a4d711152b5b52b664d71156454cd7
  | 6, 4, 5 => 0x352b668390dc4559800d4ad9ae1ab558ff6d4ad99a64d71156455c00d4ad9935a737c84600352b667e935c4559800d4ad99360c71156600352b664d710c12a1800d4ad9936117bdc460036f90dc4559150cd800d4ae5b664d71156600352a65c4559150cd800d4ad99e64d711566d4ad9935c45591e319c00d4ad998e4d71156600352b668355915211800d4ad9935c43fc8e6
  | 6, 4, 6 => 0x356b664d55915209b66d4b05b669b935c4700352b667793556211800d4b01a0dc4559156002d9935563fc8402d800d4ad9935c45dca8600352b667d8e9c4559800d4ad9935c461956600352b664d71156325800d4b388e9c455915600352935c4559223fd800d4ad99363871156600352cdb0cb65c4455800d4ad9955c455915600352b664d454a8211800d4a4d7115648c276
  | 6, 4, 7 => 0x352c5af8b664d711b52b664d7117155915700352b65c455924171800d4ad9935c0558c6600352b66c2935c4559b6fd4ad9a2dc455846700352cf2d9935c4559800d4ad9a0dc45594c600352b664d711a72b5b52cdad971156454c67002d9935c45591502d800b664d711562340b6d4ad9935c455908319c00d4ad9935d571156600352b664d88536319800d4ad99362b711566
  | 6, 4, 8 => 0xd4b0171156171400db2d9935fd711566002d9935c45591d02d800d4ad9935f671156600352b664d71188559800d4b01935c455943600352b664d861c4455800d4ad99358a55884600352c16d9a0dc4559800d4ad9a2e4d71156600352c5b05b664d711800dcecf935c469d56600352b664d7115647d800dce4d71156454356002d99360c558e702d800d4b01935c4454a86
  | 6, 4, 9 => 0x352b66c4935c4559800d4ad99355645483600352b664d4d915199b52b664d80956454c6700352c16d9935c42a180000352b664d80956500352b664d831b9559800d56d9711564545a600352be2d9935c42a1800d4ad9a3e0c71156600000d4ad9935cb559760b664d711563fcc6700301935c4558ff02d800d4ad9711564045c600352b65c455926171b52c164d711563dcc67
  | 6, 4, 10 => 0x352b669b7113d455800d4ad99359355884600352c9ed9935c4559800d4ad9935c468556600352935c4318a80cd800d4ad9936025593d600352b664d809561b5800d4a4d7119b55833600352b664d831b1559800d4ad9935b4454a8600352b664d71156265800d4ad9759c4559156003529ae4d711560cd800d4ad9935c4558c4600352c7efab664d559800d4b18935c4661566
  | 6, 4, 11 => 0x352935c4559210cd800dcecf9355645484600352b664970156455ad9935c4558ff318c1700352c7ed993556319800b668f711564540b600366d4ad9935c469d800d4ad9a39c455915600352711564545c0cdb52b664d7115645405700352b664d711a2559800d4a4d8555645433600352b664d8e1b1559800d4ad9935b5558c6600352b664d7115645d80000352b6683710a85
  | 6, 4, 12 => 0x352b664d7119b379800d4ad99358055884600352b664d71178559800d4aeab664d71156600352b66ac935c466d800d4ad9710c62a05c6dbf52b668b71156319c00d4b37935c4454a8600352b65c466d56171800d4ad9935c4558a5600352c3ad3935c4455800d4ad99adc45585c600352b668fa2dc4559800d4b41b664d710a8600352b66b8831ab559800d4ad9ad24d454a86
  | 6, 4, 13 => 0x352b668b71185559800d4b0cbead9935c4600352c824d711563fd800d4ad99363371156600352b664d71152319800d4ad993637809566002d9935f87115602d800d4ad99363569d56600352b669b919c4455800d4a4d809563fc33600352b664d710a81cd800d4ad9855564545c600352c064d7115608d800b664d831562100b600352b66b671156319800d4a4d71156330bd6
  | 6, 4, 14 => 0x352b65c45591511d800d4ad99360871156600000d4ad9ae211455400d4ad993556330b66002d9935c45582702d80000352b668f88515500352c6ed9935c42a1800d4ad9935e455884600352b66aa935c4559800d4ad9935c469d08600352c724d71156455800d4b34b664d711566002d9ae1ab5591502d800b667c935c45580b60036bd4ad9935fe559800b66ad935c45580b6
  | 6, 4, 15 => 0x366b664d8794c455b52b664d71156454247d4ad9935c466cff319c00d4ad9809563fc5c600352c32d9935c431980000352b664d7115d500373c16cf935c4559800d4ad9aa24d71156600352935c4558e80cd800dcf52b664d7119b600352b664d8cdfd711800dcef8b664d711566d4afab664d71156319c00d4a4d71156380336d4ad9935c45591534dc00d4ad9ae28b6ad566
  | 6, 5, 0 => 0x352b664d71156235800d4ad9ab69b7113d60035293611711150cd800d4ad99360c7455660036bb664d7f9ba559800d4ad9981564547b600352b65c4559273fd800d4ad9936026e956600352b664d711a700d800d4a4d7115645418600352b66d3935c469d800d4ad9935563fc84600352b664d83156361800d4aedb664d711566002d9a2e4d5588402d800d4ad971156454306
  | 6, 5, 1 => 0x352c064d711563b9800d49c45585c0cc27600352b66aca0dc4559800d4ad9935e7558ff600352b669b71141455800d4ad9935ed711566d9752c16d9935c4559c00d4ad9a4a4d71115600352b664971152455800d4ad99360c558e7600352c864d55915225800d4ad9935e071156600352b664d558f9211800935c45591e0cc0b600352b66b85591522d800d4ad9935c4559156
  | 6, 5, 2 => 0x352b664d87956319800d4ad9a6e0e71115600352b664d7115640d800d4ad9845c44545c600301b664d7115602d800d4b41b663a71156600352b664d88541455800d9b0bb664d71115600352b66b48e956455800b667d935c45580b600352cf2d971156455800d4ad9935ee71156600352c064d711563fd800d4ad9a0dc4558de600352b668b71156355800d4ad9935c45591d6
  | 6, 5, 3 => 0x352b66c1935c4559800d4b209360c71156600352ce23a711a7559800d4b0e935c464d43600352b664d55884205800d4ad99355645419600352d26d9935c4559800d4ad9a2e4071156600352b65c4559152c5800d4ad99fe4d71156600352b664d69ca8211800d4ad9936027119b6002d9711564785c02d800d4b378e9c455915600352b664d7119b3d9800d4b0da65c4559156
  | 6, 5, 4 => 0x352b669b935c466d800d4ad9925c455911600352b664d8315642d800d4ad9a5e4d710c66d4ad9a0dc4558ff319c00d4ad9935c467956600352b664d711563a5800b664d711a75580b6d4ad9925c455915319f52935c4559153dcbc700352b6654935c4559800dcf52b668371156600352b668f71156455800d4ad9935c45584e600352c16d2935c4559800d4a8b711563bc336
  | 6, 5, 5 => 0x352bc24d711560cd800d4b37935c4558ff600352c828b935c455980000352cfa4d71156500352b668b909c4559800d4ad9935b255915600352b664d83156211800d4ad9935c44548e600352b669b93615455800d4ad9936025585c600352b96d993556211800d4ad9935c455912600352b66b4935563fdb52b664d7117555915700352bb24d71115289800c824d711564540b6
  | 6, 5, 6 => 0x366d4b1bb664d711800d4ad99f24d71156600352b664d8e1c450d800d4ad99360255833600352b664d8e156211800d4ad9ab64d71156600352935c4661560cd800d4b11b664d71156600352c064d711ab559800d4ad9b19ea71156600352cead9935c4559800d4ad9935564549d600352b664d72d560cd800dcef8935c455915600352bc24d71156089800d4ad9935f8711566
  | 6, 5, 7 => 0x352b65c45585c149800d4b21935b1558c66002d9935c4558c102d800d4ad9a51c455915600000d4ad9935561b5400d4a4d7115648915600352b664d809563dd800d4ad9a6dc469d3d6d4ad9935c45590e319c00d4ad9935c455827600352b664d710a81b1800002d9935c466c0b500352b664d711563c9800d4a4d7115640033600352b66b86ad56455800d4b388e956454846
  | 6, 5, 8 => 0x352b66aa71156455800d4af0b65c45585c600352b664d8095637d800d4ad9935c4558c86d4ad9935fd71156319c00d4b0d711564545c600352b664d71156189800d4ad9935c455902600352b6683809c4559800d4ad9711563fcb9600352c064d831c4559800b664d559152100b600352b6683711563d9800d4a4d7f9c455833600352711a75585c0cdb52b664d711a7558057
  | 6, 5, 9 => 0x352935c45591e0cd800d4ad9935c45c156600352b664d831ae559b52b664d711995588f700352b664d809c42a1800d4ad9935c44545160035cb664d711563fd800d4b0e935c450cff600352b664d70556455b52b663e71156454c6700352b664d710ff2d1800d4ad9939c455915600352b65c466156171800b664d711775580b600352b668b93556211800dbf52b6697711156
  | 6, 5, 10 => 0x352b6668935c4559800be2d9935c45580b600352b667d935c4559b52b6683935c4558c6700352b664d711a7529800d4a4d710a825833600352b669b4f515211800d4b01a2e4d71156600352b669ba0dc4559800d4b38c163a71156600352b65fe71156171800c064d711564540b600352c16d9934a8211800d4ad99b5c4559156d4ad9935c455915011f52b664d7115642cc67
  | 6, 5, 11 => 0xd4b0193602559400d4a4d7115642033600352b665f93556455800d4ad9935c45f956600352b66b49360c559800d4b01b664d71156600352c06cf935c4559800d9b52b664d69c84600352b664d711a5549800d4ad99360071156600352c86d9935c466d800c16d9935c45580b600352b664d7fdc4559800d49564548417033600352b664d7119b02d800d4ad9935c4558916
  | 6, 5, 12 => 0x352b664d55915215800d4b28b664d71156600366b664d71198455800d4ad9935c457433600352b664d711561c9800002d9a0dc45580b500352cde4d831c4559800d4ad9935c45586f600352cd9c4559150cd800935c4558c60cc0b600352b564d71156455800d4b40b664d71156600352b664d86956455800d4ad9711564785c600352b66ad71185559800d4ad9ae1be559156
  | 6, 5, 13 => 0x341b664d7115602d800d4a4d72d56454336002d9ad24d5591502d800d4ad9935c469d56600360935c4558ff0cd800daed9935ba558c6600352b664d2a0841cdb52b664d7f9c45586e700352b668b71156005800d4ad9935c4558c7600352b65c42a096171b52c16f0935c4558c6700352b664d711a7289800d4b0193621711566dbb52b664d831c4559c00d4b41ce23a711566
  | 6, 5, 14 => 0x366b66997114c455800d4b20935c455915600352b66b4a2e4d559800b65c4558c61700b600373d4b05925c4559800cde4d711564540b600352b664d711823fd800d4b05b669b7113d600352b664d711560b9800d4a4d8095645433600352b664d71156165800d4ad9711564205c600352b664d701152a1800d4ad9b0ab493556600352b65c44f515105b52b664d71156444c77
  | 6, 5, 15 => 0x360b65c4558ff171800d4ad9711563e05c600352b664d7ddc4559800d4b059361771156600352c15c4558f7171800d4ad99360266d56600352b666b711562e1800d4b0e9360c71143600352b664d7115624d800b664d711561cc0b600352cde8b935c4559800d4a4d7115633033600352c15c45585c0cdb52c16d9935c455805700352b6654711564558000036bb664d7f5565
  | 6, 6, 0 => 0x352b664d5588d211800dbf52a2dc455833600352c86d9a0dc4559800d4a4d7115611833600352b664d71156305800d4ad9a0dc45580b600352b664d89dc4559800d4ad99360c6e1566d4ad9a2e3a71156119f52b664d7119b454c6700352b660255915171800d4ad99360a71156600000d4ad9935c466d400c6ed9935c45580b600352b664d831561f9800d4f52c164d711566
  | 6, 6, 1 => 0x352b664d710a8255800d4adfb664d71156600352c7ed9935152a1800b664d8315602c086d4ad9935c4558c6259f52b664d71156454cf700352b65c455927455800d4ad9a3dc469d5660030e935c450d1502d800d4ad9935c4545156002d9935c45591e3fd800d4ad9711563305c600352b664d55915211800d4ad9935c455839600352b664d71143235800d4ad9935c466d3d6
  | 6, 6, 2 => 0x352b65c45585c119800daf52b664d7f556600352b666a935c4559800d4e4d7115645432600352b664d79d56455800d4ad99360c6f156600352c064d558ff211800dbf52b66c671156600352b664d710a8135800d9a4d7114c45433600352b664d875c43fd800d4b0ea2e4d7114360036fb664371156319800d4afeb664d71156600352b664d71177559800d4ad9a65c4558c66
  | 6, 6, 3 => 0x352b6667935c4559800d4a4d72d560cc27600352be2d9935c4559800d9ad97114c4545c600352b664d8ddc466d800d4a4d7115d45433600352935c466cff0cd800d4ad99362160136600352b66b86ada7559b52b664d71199558c6700373b3e4d70156455800d4afa935c455833600352b65c459d56171800d4b01935c455915600352c824d6c556455800d4ad9ad9c4454a86
  | 6, 6, 4 => 0xd4ad9a0dc4559400d4ad9aa9c469d56600352b664d7e9563fd800d4ad9951c455827600000d4b16b664d711400d4ad9935c4558e2600352935c4558c60cd800d4a4d71160454336d4ad9a2e3a71156319c00d4ad9935c42a09e6002d9935c469d4302d800b664d69d562100b600352b664d6d156455800d4b0ec064d71156600352b668f55915211800d4b05b664d711566
  | 6, 6, 5 => 0xd4ad9935c469cdf319c00d4ad9a0dc45593d600352b65c466cff171800d4ad9935c44542a600352935c45591515d800d4b3cc16d971156600352b664d8e1c44e9800d4b38c064d7115660036bd4ad99360c2a1800d4ad99361e66556600352cf2f8b65c4559800d4ad993602558a86002d9935c45591a02db52b668371156454c6700352bead971156171800d4ae0b65c4559156
  | 6, 6, 6 => 0x352b669a71156455800d4ad9936214d8ff600352cde4d71156455800dcf1fb3e4d55915600352b664d85556319800d4ad99f24d55884600352b66ad935c450d800d4ad993602558ef600352b66ad93556211800daf52c064d71156600352b664d711ba66d800d4b41b664d71156600352b66b493556455800d4ad9935f855884600352b664d7117f559800daed9935ba5590b6
  | 6, 6, 7 => 0x352925c4559150cd800d4ad99361e454a86d4ad9935c469d77235c00d4ad993556408846d4af0935c4559152f1c00dbed990dc45590e600352c16d9a3dc4559800d4ad9935c455873600352b664d711a7259800d4ad9935c0558ff600352c8ad9935c4559800d4ad99361d831c4600352b664d5588409db52b6677935c4558c6700352b664d711112a1800d4ad9711563185c6
  | 6, 6, 8 => 0x352b664d831e4559800b664d875c44540b600366b664d871c4455800d4ad9935c467556600366b664d711a7661b52b664d711563fcd17d835ab664d71156455c00d4ad9935c4558556002d9935c45586c02d800d4b1bb664d71156600352b65c4559152e5800b664f71156454096d4ad9935c462956319c00d4a83711563fc33600373b3e4d71152455b5bd4ad9935c4559157
  | 6, 6, 9 => 0x352c824d711a7559800b664d809c45580b600373c32cf935c4455b52b664d71193558c6700352b664d71156121800d4b05b66b86ad56600352ce6d9935c4559800d4ad9a2e4d875c4600352935c45743309d800d4ad9b0dfd71156600352b664d83156021800d4a4d710ff2a033600373c16f8935c4559800d4b0e935c450d15600352b663c71156455800d4ad9935c4454b46
  | 6, 6, 10 => 0x352b65ab559150e9800d4ad9b1e4d71115600352b65c43fca8171800d4b04b664d7115660036ad4ad99360c559800d4ad97116855915600352b6683711ba559b5ab664d71156454c1700352b666b71156119800d4b01b664d55884600352cb2d9935c42a1800c16d9935562100b600352935c45590e0cd800d4b43b65c455915600352b667d93556211800d4b1fb664d558ff6
  | 6, 6, 11 => 0x352b664d71156425800d4ad9935c455828600352b65c455915111800d4ad993621831366d4ad9935c460156319c00d4ad993633831c4600352bc6d9935c4559800dcecf935c455911600352935fd711560cd800d4b05b664d70556600352b664d558841c9800d4ad99360c5e956600352b66b6711563fd800d4ad993611710c6600352b664d7119b171800d4ad9935c4559146
  | 6, 6, 12 => 0x352d0301935c4559800d9b52b664d80956600352b664d83dc4455800d4a4d7115642c33600352b664d7119b3dd800d4ad99363888536600352b65c45590e171800d4ad9935c469d43600352b664d69d56211800d4ad99360c70156600352b66ac935c4559800d4ad9936385e956600352c864d6c5152a1800d4ad9935c45b156600352b664d7119b0cd800d4ad9935c4548ff6
  | 6, 6, 13 => 0x2d9935562107302d800d9b0d935c453115600352c32d9935c43fd800d4b01935c4558e6600352b664d711a6559800b664d885364540b600352b664d7119b37d800d4ad9935c460915600352b664d79956455800d4ad97f5c45585c600352b65c45a515141800d4ad9935c45f556600352c824d55915211800d4ad9935c45591a600352935d071156455800d4ad9935c4559136
  | 6, 6, 14 => 0x352b65c45590b171800d5752b668b71156600352b664d7bdc42a1800d8352c064d711566da752b664d711a7559c00d4ad9935cc559156003529360c710a80cd800d4ad9b524d83156600352b664d711560f5800d4ad9a2e4d88536600352c064d711a7559800b664d701564540b600352935c458956455800d4a83935c455833600352b664d8b9c4559b52b664d831c4558d17
  | 6, 6, 15 => 0x352b66a8a2e4d711800d4b1fb664d83156600366d4ad99361e455800d4ad9a5e3a71115600352b66b49f64d559800d4ad9935564b473600000d4ad993635559400d4b19c364d71156600352b664d558c1211800d4a4d745564542c600352b668b935c0559b52b664d711563fcc6700352beed9935c455980000352b664d66c84500373d4b05935c42a1800d4b05935c4558006
  | 6, 7, 0 => 0x352b66b6831c4559800d4ad9a0dc455833600352b664d879563fd80000352c064d7119b500352c364d71156319b52b664d71147454c6700352c164d7115609d800d4ad9831c42a05c6d4ad9a2e4d71156345c00d4b20c164d71156600352b664d711561b1800d4ad9935775588460024d711152a03302d800d4ad9a0dc45585c600352cde7d935c4559800d4b41b6640711566
  | 6, 7, 1 => 0x352b664d72dc4559800d4ad9ad24d69d566d4ad9935c4559152fdc00daed9935ba454a860031fb664d5591502d800d4b019355645484600352b6683711563dd800d4ad99360c71152600352b664d8c1c4559800d4ad9935c4454796d4ad9935c466156235c00d4a8b935c42a033600352935c4558ff2f5800d4ad99361d71115600000d4a4d7115608d400d82d993602558ff6
  | 6, 7, 2 => 0x352be2d993556211800d4ad9935563fcb6600352b66837115637d800b65c4454a81700b600352b66c6935c42a1800d4b019364371156600352b664d809c4559800d4b1fb668b935566002d9935c45584d02d800d4ad993602558cc600352cde4d711a7559b52b664d71156454bb70036fd4ad993602559800d4ad9711563bc46600352b664d84d56455800d4ad9935c42a0226
  | 6, 7, 3 => 0x352b664d85156455800b664d835c45580b6002d9935c45491502d800d4b0cb664d831c4600352b668b710a8171800d4ad9935c355915600366b664d7114c421800d4a4d7119b45433600352b664d71156431b6ed4ad9935c469d56700352c16d993556211b52b668b935c455846700352b669971199559800b66b6711564540b600352b6697935c43fd800dbf35b65c4559156
  | 6, 7, 4 => 0x352b6680935c4559800d4ad9afa4d71156600352b664d7e956455800d4ad9ad64d55915600352b664d711561d1800d4ad9935c44b8a8600352b668b935c4549800d4b01935c45594c600352b664d7115345580000352b668355884500352935c4558960cdb6fd9b52b664d711a7700352b664d558e2211800d4a4d558c621033600352b66b6a2dc4559800d4b26b664d711566
  | 6, 7, 5 => 0x30cb664d7111502d800d4ad99361d6c515600365b664d7114c455800d4ad99360255936600352b65c466d15171800d4b0e935c469d43600352b664d71156059800d4ad9935c455897600352b65c451115171800d4b05c064d71156600352b66c4ad9c4559800d4b36bead9711566d4ad99360c71156319c00d4ad99a64d71156600352b664d6c5561b1800d4b01be24d711566
  | 6, 7, 6 => 0x36bb664d8315602d80000352c068371156500352b6699711152a1800d4ad9935c455919600352b655631884171800d4ad9711564945c600352711561704d0cd800d4ad99360971156600352b664d791562d5800d4b379355645484600352c864d6c5563fdb52ce23a71156454c67d4b2cb664d711561b1f52b664d8e1c4558c67d4ad9935c45591523dc00d4b41b664d558846
  | 6, 7, 7 => 0xd4b01935c42a1400d4ad9935c45c556600352b664d87a0c559800d4ad9936026c556600352cdad971156319800d4ad99355621073600352b664d71156031800d4ad9936214d915600352935c4665560cd800d4ad99363371115600352d2ad993556455800d4b0cb668b935c4600352b65c455896171800dbed990dc4454a8600352b664d71156101800d4a5a711564542f6
  | 6, 7, 8 => 0x352b66a8935c4455800daad9935ba55915600352c6ed9935c450d800d4b1bb664d55884600352a2e3a711560cdb52b668b935c4558c6700352b664d71156385800d4ad9ab64d711406002d9935c45591102d800d4ad9ae21171115600352b664d8099b3fd800d4ad9935c4558f1600352935ce559150cd800d4ad9a3e2171115600352b66b86bd56455800d4ad9935c0559156
  | 6, 7, 9 => 0x352cdf05935c4559800d4af0b663e711566d4ad99360c6c556319c00d4ad9b1a3a71156600352935c469cdf0cd800b664d879564540b600352b66979360c711800d4ad9935c45d1566d4ad9935c455915345c00d4b05b66b493556600352c3a4d50d15211800d4ad993602558c6600352b663c55915211800d4ad9711995585c600352b663d711152a1800d4a8371156454336
  | 6, 7, 10 => 0x352b664d7751526d800d4ad9a3e214d9156d4b2cb669b935c4559c00d4ad9935b555915600352b664d711a0559800d4ad9aae4d71156600352b664d71156095800d4ad9a2e4d879566d4ad9a6dc44f515319c00d4ad9a0dc466d56600352b664d88534455800d4a4d711560cc266002d9a324d7115602d800d4b2ab664d71156600352ca64d7f5c4559800d4a4d711152a0336
  | 6, 7, 11 => 0x352b664d7111529d800d4ad9b224d55915600352b664d885bd455800b6697935c44540b60035dd4ad99360c559800d4ad9935c455895600352c7ed993556455800d4ad9ae24d80956600352b664d7119b2a1800d82d9935c4661566d9b52b664d711a7319c00d4ad99ae4d710a8600352b669c935c4559800d4a77935c45583360024d711563fc3302d800dcf1e935c4559156
  | 6, 7, 12 => 0x352b664d558e71b1800d4a4d7118a55833600352c864d831b1559800daed9935ba558ff600352b66839c9c4559800d4ad9935c469cdd600352b65c4454a8171800d4ad9a5e8b935c4600352cdeb493556455800dbed99f24d71156600352b664d711151a9800d4ad9935c45584d600352b664d855152a1800d4afdb664d71156600352b664d711a74e9800d4ad9711a737c5c6
  | 6, 7, 13 => 0x2d9935c46a15602d800d4ad9a0e02558ff600352b664d835c4559800d4ad9935c454915600352b667771156171800d4ad9935a750c846002d9711563fc5c02d800d9ad9935c4530c66d4b05b669b93621711c00d4b0ec164d71143600352b664d710ea2a1800d4ad99356c5588460036fb669671156455800d4ad9935c466cef600352b66b671156455800cb2d9935c45580b6
  | 6, 7, 14 => 0x352c164d7d1c4559800d4ad99361d711a7600352b664d8095639d800b664d7115845407600352b664d8558a559800dbad990dc455915600321935b15591502d800d4ad9936023fca8600000d4ad97115611d400dbed9a2e7c71156600352b668b71156135800d4ad9935c451515600352935c464d560cd800daed9ace4d55915600352b664d71156231800d4ad9935d3711566
  | 6, 7, 15 => 0x352b664d87dc4455800d4a4d711560cc31600366d4ad9a65c4455800d4b0cb664d71115600352c868b935b1559800d4ad9935c455824600352b664d711a7501800d4b01935c4558de6d6b52b664d711563fdc00d4ad9aa27c935c46d4ad9b1a4d711561b1c00d4ad9935c45589e600352b664d5592c3fd800d4ad97118a5585c600352b66b771156455800d4ad9a224d711566
  | 6, 8, 0 => 0x36fb6643711563fd800d4a4d710a80cc27600352c62d9935c4559800d4a577115645433600352b6683711562a1800d4a4d7118055833600352b6699711563fdb52b664d71156454c6700352b65c464d56171800daf52b664d8e156600352c9ed993556455800d4ad9935c461d566d4ad9935c4558d109dc00dbf52b65c45584660036bd4ad99360c559800d4b209361d711156
  | 6, 8, 1 => 0x352b664d558841b1b52b664d789c455915700352b664d8d1c4559800dcf05935c45580b600352b664d809fd559800d4ad9935c455911600352b6681935c4559800b664d7bdc45580b600352b664d711a7525800d4ad9935c45586d600352b66b66c556455b52b664d8315639cc670024d831c45583302d800d4b2bb664d809566d5f52b664d711a7559c00d4ad99b24d711566
  | 6, 8, 2 => 0x36bb664d831ba559800d4a4d791c4558336d4ad99f24d71156119c00d4ad99361d454846d4ad9ab64d71156119c00d4ad9a0dc4558ef6002d9935c4478a802d800dcecf711564545c600352b664d711564a9b52c064d711563fcc6700000d4b3cb65c4559400d4ad9b068b93556600352b664d7119b661800d4b1bc3a4d71143600373d4b01935c4559800d4ad9935c44c4ff6
  | 6, 8, 3 => 0x352b664d771c4455800d4ad9935564546960028b935c45583302d800d4ad9935c971156600352c0ed9935c4559800d4ad99360255884600360b664d71156331800d4ad9a2dc455861600352b668c935c4559800b660c711561700b600352bbed9935c4559800d7ad9935c4558ff600352935c4559152f5800d4ad9711805585c600352b664d87956455800d4ad9936025590b6
  | 6, 8, 4 => 0x352b6697935c4455800d4ad9ae21155915600352b664d711772cd800d4b0d935c466556600352b664d559152d9800d4ad9791c45585c600352b668f88556455800d4ad9935c45ed56600352b664d8ddc4559b52b668f71156454c6700352b664971156319800d4ad99362169d36600352935c4558ff0cd800d9b52b664d7119b600352b66d6a2dc4559800d4ad9a0e4d809566
  | 6, 8, 5 => 0x352c16d99361d711b52b664d71156454ce700352c064d809c4559800d4ad9935c45d556600352b664d7115d559800d4b01935c4558f6600352b668b710ef2a1800b66c6935c45580b60036bb668b935ba559b5ad4ad99360c71156700352b66bc935c4559800d4ad9935c45584c600352b664d809564e5800d4ad9935c069d56600352b66c971156455800b664d711560880b6
  | 6, 8, 6 => 0x352b6699831c4559b52b664d711a7558d1700352c3a4d71152455800d4ad9ac5c455915600352b664d831b7559800d4ad9711563fc5c6d4ad9935f871156319c0000373be24d71156500352b664d855563fd800b664d71156330c16002d9a2dc45585c02d800d4a4d7115e45433600000d4ad9935c4239400d4b2cb664d71156600352c824d70156455800d4b019363f711566
  | 6, 8, 7 => 0x352b664d829c0559800d4ad9935c44bca8600352b85c455915159800d4ad9935c4559206d4ad9935c4558c609dc00d4a4d711a72a033600352cf736b65c4559b52b664d71156454d2700352b664d761c4559b52b66b86ad56454c6700352b664d711a8559800d4ad9935c466d0860036fb6643831c4559b52b667c935c4558c670036fb667c71156455b52b66ad935c4558c67
  | 6, 8, 8 => 0x352b664d559150b5800d4ad9b0e4d71156600352c624d71156455800d4b3fb664d71156600352cab20935c4559800d4b17b664d71156600352b664d711982a1b5ad4ad9a2e4d71156700352b664d711302a1800d4b01a6e4d71156600352c264d71156455800d4af0b664d710a8600352b66c3831c4559800d4b0d935c4454a8600352ca31fb664d559800d4b21935b1559156
  | 6, 8, 9 => 0x352b65c469ca8171800d9b52b668371156600352b664d8099b455800d4ad9935c45580f600352b65c4559150ed800d4ad98f9c4558c6600352c16d9935c454d800d4aebb664d711156002d9a65c45591502d800d4a8b969c455833600360b664d7119b3fd800d4ad9935c555915600352c7ed9935a7559800d4ad9935563c48460036bb664d7f5c455980000352b66aa711565
  | 6, 8, 10 => 0x373d4af8935c4559800d4ad9935ef71156600352cb2d9935b1559800d4ad9b064d559156003529360c711560cd800d4ad9935c469d63600352b664d7119b331800d4af6935c4558ff600000c064d7115602d400d4ad9935564543c60036fd4ad9935c466d800d62d9935c4454a6600352b66b6711a7559800dbed9a2e4371156600352b6699a2dc4559800d4ad9935fe710a86
  | 6, 8, 11 => 0xd4ad9935de71156455c00d4ad9935c4558f06d4ad99f64d71156319c00d4b05b664d88536600352b664d7111e2a1800d4a4d8e1c455833600352b664d71156459800d4ad9935c456d56600352b664d710fa2a1800dcf0b935c4559156d9b52d06d9935c4559c00d4a557115645433600352c82b671156455800d4a4d454a821033600373d4b05935c4559800d4ad9935c469d526
  | 6, 8, 12 => 0xd9ad9935c4661400d4ad9831c45585c600352b664d711560ad800d4b0cb664d711a7600352b664d8560c559800935c4559150cc0b600352b664d8c9c4559800d4ad9935c455871600352b664d845c43fd800d4b05b664d701566d4b01b664d71156319c00d4ad9a2e0e711566003528e9c455915041800d4ad99363a80956600352b66a0935c4559800d4ad9935c45dc8d6
  | 6, 8, 13 => 0x352c864d7e1b1559800d4ad9935c4420a8600352b66b655915211800b666b935c45580b600352b663871156171b65d4ad9a6e4d71115700373d4b41935c4559800d4ad9935c466d36600352a2e4d711560cd800d4b1bb664d71149600352b664d711a4559800d4ad9454a82105c600352b664d71155455800d4a4d7115647c33600352b664d55884135800d7f52c164d711566
  | 6, 8, 14 => 0xd82d9a0dc4558ff600352b664d71156089800d4ad99362b85556600352b664d54915211800d4ad97115645412600364d4ad9a6dc4455b52b664d711a7558c6700000d4a4d72d560cd400d4b36b65c4454a860036bb664d6e956455800b664d710c62a00b6d4b05b664d71156345c00b664d7119b5580b6
  | 7, 0, 0 => 0x352b66b8935c469d56700352b664d711563fcee700352b66cf935c4454a8700352b664d6c55645484700000d4ad9a2dc45585c600352b668b935c455943700352b664d71156454877d4ad9935c4559153dcc6800352b668b935c4454a8700000b65c4559151700b600000d4ad9b1a4d71156600352b664d711ae559157002d9935c4559434540b70036fd4b05b664d711567d4ad9935c45591531833800360d4ad9935c4558c67
  | 7, 0, 1 => 0x352b664d90dc4558c6700000dbed990dc455915600352b664d71177558c6700000d4ad9a65c45591560036bd4ad9935ba55915700352b664d7115645496700352c16d9935c455936700352b664d55915318847d9b52b664d71156454a8800352b664d885c4454a8700352b664d71156318c1700352b66b4935c455915700352c864d7115645433700352935c4559150cc0b70035ad4ad9935c4559157d4ad9935c45591537cc68
  | 7, 0, 2 => 0x352b664d711564547e700364d4ad9935c455915700352c16d9935c4558c6700352b664d711ab558ff700352b664d5592d45484700352b664d7119955915700352b664d71156530c6700352b65c4559151704d700352b66b8935564548470000000352c064d71156500352b664d711a7558e7700352b664d8e9c455915700352c86d9711564545c700352c16d9935c46c556700352b65c4559151700b700352b664d71156454827
  | 7, 0, 3 => 0xd4ad9935c4318a8600352c16d9ae24d71156700000d4ad9935c466d56600352b664d711a7454df7d4ad99ae4d71156454c6800352b664d5591539c84700000d4ad99ae4d711566002d9935c45591502c0870036fd4ad990dc455915700352935c45593d45433700352b664d831c4558ff700352b664d711b855915700000d4a4d7115645433600373b66cf935c455915700352b668b8e9c455915700352bb2d9935c4454a87
  | 7, 0, 4 => 0x352b664d711564543a700352b664d71156454ec700352b65c45593d4545c70035ed4ad9935c455915700352b664d855564f515700352bced9935c455915700352b664d711a755884700352b6677935c4559157002d9935c4559153fc0b700352935c4559150cc297002d993e4d711564540b700000d4ad9711564545c600352b664d905c455915700352b664d711bc55915700352b664d7115650d15700000d4ad993615559156
  | 7, 0, 5 => 0x352b664d711565091570036bd4ad9935c4454a8700352b664d885c4558ff700352b664d831c46ad56700352b66d2935c455915700352c16d9935c4558e7700352ce2d9935c4454a8700352b664d5591521077700000d4ad993602558ff600352b66cf935c4558ff700366d4ad99362171115700352b664d7118a55915700352b664d7115648d15700352b664d71156454e4700352c3ad9935c4454a8700352b668b935c4558ff7
  | 7, 0, 6 => 0x352b65c46e9564545c700352b664d71156454fe7002d99360c711564540b700352b664d7118055915700352b664d8e5c455915700352ce24d8e9c455915700000b664d711564780b600352b668b935c46ad567d4ad9935c455915318a8800000d4ad99361171115600352b664d8e20c711567002d9935c46ad564540b700352935c46e95645433700000d4a4d711560cc27600352b664d831c45593a700352b664d71193559157
  | 7, 0, 7 => 0x2d9a2e4d711564540b700373d4ad9935c4558c67d4ad9935c455915318b8800000d4ad9a2dc4558ef600352ce2d98e9c455915700374d4ad9935c455915700352b664d71156454bc700352b664d8e9c469d56700352b66cf9360c71156700352b664d71156454087dbf66d4ad9935c455915800352b664d711564548b700352b664d791c455915700352c16d9935c455884700352b668b9360c711567d4ad9935c4559153bcc68
  | 7, 0, 8 => 0xd4a4d711a755833600352b66cfa2e4d71156700352b664d7117a55915700352935c45591517033700352b664d8e22171156700352b668b935c4559407002d9b3e4d711564540b700352b664d711564780b700366d4b0eb664d7111570036ad4ad9935c455915700352b669b935c44f515700352b664d71156454ff700352b664d8860c71156700352b664f935c455915700352c3a4d7115650d15700352b664d71156454ee7
  | 7, 0, 9 => 0x352b668b9362171156700352b664d8e95645484700352935c4559153dc33700352b665a935c455915700000d4ad9935c4661566d4af0b664d71156454c6800352b664d711c055915700352b664d5591521082700000d4af0b664d71156600352b66b0935c455915700352b667b935c4559157002d993621711564540b700000d4b0d935c455915600352c3ad9935c4558ff700352b664d7115621073700352b664d885c44d9157
  | 7, 0, 10 => 0x352b65c4559153dc5c700352b664d711ab55915700352b664d559152107e700352b66d4935c455915700352cd6d9935c455915700352b65c4559151703370036bd4ad9935c4558ff700352d36d9935c455915700000d4ad9935fe71156600000d4ad9711a75585c600352935c45591537c33700352b664d711a755943700373d4ad9925c455915700360d4ad9935c4454a8700352b664d711a7454a8700352ce2d9935c4558ff7
  | 7, 0, 11 => 0x352b664d7118355915700352b664d71156454dd700352b664d831c455915700352c16d99363a71156700352b669b935c4558c6700352b664d711564e915700352b65c45591537c5c700352b6665935c455915700352c7ed9935c455915700352b664d775c455915700000d4ad9935c45591e600352b6671935c455915700353d4ad9935c455915700000d4a4d55915210336d9b52b664d71156454c6800352b664d85dc4559157
  | 7, 0, 12 => 0xd4b05935c4558f7600352ce2d99360c71156700352b664d7115650115700352b668b935c455915700352b664d875c455915700000d4b05935c455833600000d4b36b65c455915600000b664d711563180b600352c3ad99360c71156700000d4ad9935c455908600352b664d90dc4454a8700000d4ad9559152105c600352b664d5594345484700352b664d8e1c455915700000d4ad9935c42a096600352b664d711995594c7
  | 7, 0, 13 => 0xd4b05b65c45585c600352c3ad9a2e4d71156700352c16d9935c455943700352b664d7f9c46e956700352b664d831b155915700352b668f935c455915700352b664d71156454b370036bd4ad99360c71156700352c16d9935c4454a8700000d4ad9936025591560036fd4ad9a6dc45591570030eb664d711564540b700352b66cf935c455915700352b664d711be55915700000d82d9935c4558ff600352b664d7114c454a87
  | 7, 0, 14 => 0xdbf52b668b71156600352b664d711563fce6700000d4ad9935c455846600352c86d9935c4558c670036bb664d711564540b700352b664d711563180b700352b664d7118555915700352ce2d9a2e4d71156700366d4ad9935c469d15700352c06d9935c4558ff700352b664d885c455915700338b664d711564540b700352b664d7115652515700352b6660935c4559157dbf52b664d71156454c6800000d4ad9935c4558cc6
  | 7, 0, 15 => 0xd4afab664d71156600352b664d711564f115700352b668b9f24d71156700352b66ada2e4d71156700352b66438e9c455915700352b664d711a75e956700370d4ad9a2e4d71156700352b664d885564d9157d4ad9935c455936454c6800000d9ad9935c453115600352b6696935c455915700360d4ad9935c4558ff700352b664d711a7558ff700352b664d879c455915700352b66b8935ab5591570036bd4ad9a2e4d711567
  | 7, 1, 0 => 0x352b664d90dc4558ff700352b664d711564548d700358d4ad9935c4454a8700000d4ad9935c4558c660035dd4ad9935c455915700352935c4559152a033700352b65c45591517053700352b664d559153fc84700352b664d71156454d5700000d4ad9935c466cff600352b664d7115653d15700376d4ad9935c455915700352b664d885b155915700352bb2d9935c4559157d4ad9935c46c556454c6800352935c4559150cc327
  | 7, 1, 1 => 0x352b66b89362155915700352b664d71156530ff7d4ad9ae24d71156454c6800352b65c4559152a05c700352b664d831c469d56700352c3ad9935c455915700362d4ad9935c455915700352c064d71156454ff700352b66b8a6dc455915700352935c4559153bc33700366d4ad9935c453115700352c864d711b155915700352b664d711564f4c6700352b664d83156454e7700352b664d711ab69d56700352b664d901c4559157
  | 7, 1, 2 => 0x360b664d711564540b70036bd4ad9935c455915700352b664d6ad56454847002d9935c469d564540b700000d4ad9a0dc4558ff600000d4ad9925c455915600352b65c4559153bc5c700352b664d909c455915700352b664d7115654915700352ce2d9935c455915700352c16d9935c4558ff700352b664d7116355915700352b664d8e1c469d56700352b664d71156454b5700374d4b05b664d71156700360d4ad99360c711567
  | 7, 1, 3 => 0x352b667c935c455915700352b664d7a1c455915700352b66ad935c455915700352b664d7e1c455915700352b664d711564545a700352b66cf935c469d56700352b664d7115645435700352b664d83156454847d4ad9935c45591539cc6800370d4ad9935c455915700360d4ad9a2e4d71156700000d4ad9935c43fca8600352c32d9935c455915700373d4ad9935c4454a8700352b664d7115645400700352b668b935c469d567
  | 7, 1, 4 => 0x352b668b9355645484700352b664d831c45594c700352b6693935c45591570036dd4ad9935c455915700352b664d711a761556700000d4ad9935fd711566d8352b664d7115645405800352c16d9935c46ad56700352b664d885c469d56700352b664d71156454db700352b664d711564542770036bb664d711ba55915700352b664d711ba558c6700000d4ad9935c45590e600352c82d9935c455915700352b664d90e0c711567
  | 7, 1, 5 => 0x352b664d711b755915700352b664d7115645401700000d4ad9a0e4d71156600352b664d885c450d15700352b664d8855645484700352b6697935c4559157d4ad9935c45591531884800352b666093556454847002d9935c45594c4540b700352b668b9364371156700352b664d831f471156700352b66cf9355645484700000d4ad9935c45590b600352c16d99360c71156700366d4a4d71156454337002d993643711564540b7
  | 7, 1, 6 => 0xb664d711152a00b600352b664d711a75588d700352c16d9b3e4d71156700352b664d71156454e670036bd4ad9ae24d55915700352b664d711563185c700352b664d711563fcde700352c16d9a2e4d711567002d9935c45591502c07700352c06d9935c455915700000d4ad99360c710a8600352b669b935c4454a8700305b664d711564540b700352b668b935c45594c700366d4ad9711564545c700352b667d935c4559157
  | 7, 1, 7 => 0x352b664d7115637cc6700373d4ad9935c4558ff700352c3ad9935c469d56700352b664d711152a0a670036fd4a4d7115645433700352d06d9a2e4d71156700352b664d7115652d15700352b664d711564542c700352b664d711563dcc6700352c16d99362171156700352c16d9935c455949700000d4ad9a2e4d710a8600352b65c45591517056700360d4ad9935c455915700352b664d7115631833700352b664d711a7559157
  | 7, 1, 8 => 0x352935c45593645433700352b664d7117755915700352c22d9935c455915700352b664d711152a00b70036bd4ad9935c469d56700000d4ad9935c455896600352b664d855c45591570036fd4ad9711564545c700000d4ad99355631884600352b664d71156454c1700352ce2d9935c469d56700352b66c6ae24d71156700000d4ad9935c466d156d6b52b664d71156454c6800352cded9935c455915700352b664d711564a1157
  | 7, 1, 9 => 0x352b664d7115653115700352b66ad935c469d56700000d4ad9935c466556600352935c46c55645433700352b664d809c4558ff700352b664d7115645450700352b664d711563fcf6700000d4ad9711561704d6d4ad99363a71156454c6800352c3ad9935c450d15700352c3ad99355645484700352b664d7115654115700377d4ad9935c455915700352b669b8e9c455915700352b664d90dc455915700352c86d9935c4454a87
  | 7, 1, 10 => 0xd4ad9a0dc455915600352b669b935c4558ff700373d4ad99360c71156700352935c4559153183370036bd4ad99355645484700352b664d7115645407700352c16d99364071156700000d4ad9a2e3a71156600352b664d7d1c455915700352c16d9935c455915700352be2d9935c455915700356d4ad9935c455915700352bded9935c455915700366d4ad9a6e4d71115700352b65c4559364545c700352ce2d993556454847
  | 7, 1, 11 => 0x352ce305b664d71156700352b65c4559153185c700373b664d711564540b7d4ad9935c455943454c6800352b664d7113d454a8700352b664d831c45586c700352ae24d7115645433700352d06d9935c455915700352b664d711152a09f700000d4ad9935c4454a8600352b664d711af55915700000d4ad9935c469cdf600352c3b05b664d71156700352b666b935c4558c6700352b86d9711564545c700352b65c46c5564545c7
  | 7, 1, 12 => 0x352b664d71156454af700352b65d7711564545c700352935c45591539c33700352b664d71156454b2700352d0738b664d71156700352b664d7118a5593d700352935d17115645433700352b66b8711564545c700352c6ed9935c455915700000d4ad9935c46295660036bd4b05b664d71156700373d4ad9a2e4d71156700352b664d7115645473700352bd6d9935c455915700000d4ad99de4d71156600000b664d711563fc0b6
  | 7, 1, 13 => 0x2d9a6e4d711564540b700352b664d711ba454a8700000d4ad9935c460156600352b664d71156318a8700352b65c45591539c5c7002d9935c4561564540b700352b667d9364371156700000dcecf935c455915600366d4ad9935c455908700352c86d9935c4558ff700352b664d711563fc0b700358d4ad9935c455915700352b669b9360c71156700352c6f0eb664d71156700360d4ad9935c469d56700000d4ad9935c464d566
  | 7, 1, 14 => 0xd4ad9935c455915318bc800352935c45591521033700352c16d9935c46dd56700352b65c45a5564545c700352b664d90dc469d567d4ad9935e471156454c6800000d4ad9935e471156600360d4ad99355645484700365d4ad9935c455915700355d4ad9935c455915700352b669ba2e4d71156700352b664d711563bcc6700352b664d711a750d15700352b664d69d5645484700352b664d71156454de700000b664d831c45580b6
  | 7, 1, 15 => 0xd4b21b669b935c455915800360d4b05b664d71156700352b664d711564ed15700352b664d831c45580b700352b65c4559152105c700352c16d9935c469d56700352b664d7118c55915700352b664d711564f4ff700352b664d711564cd157d4ad9935c4559153fcc6800352b664d711a75594c700000d4ad9935c4558ff600373d4ad9935c455915700373d4acf935c455915700000b668b935c45580b600352b664d71156318b87
  | 7, 2, 0 => 0x352b664d5594c45484700352b664d71156454f6700352b664d711152a033700321b664d711564540b700352b664d71156454ab700352b664d71156454f4700000d4ad9935c469ca8600352b66b6935c455915700352b664d711152a05c700352b664d845c455915700352bc2d9935c4558c670035fd4ad9935c455915700352b664d90d5645484700352b664d711564546c700367d4ad9935c455915700352c86d99360c711567
  | 7, 2, 1 => 0x352c16d99364371156700352b664d7115855915700352b664d7111537ca8700366d4ad9935c4558c67d4ad9935c46ad56454c6800352c7ed9b3e4d55915700352c16d993556454847d4ad9a2e4d7115645446800352b664d711564542f700352c86d9a2e4d71156700356d4ad99355645484700352b664d711153dca8700352b668b935c45580b700352b664d809c455915700352b664d71156454dc700352b664d7114c50d157
  | 7, 2, 2 => 0x352b664d5591521073700352b66b49364355915700352c16f8b664d71156700352b664d7119555915700352c16d9935c45594c700000d4b388e9c4559156003529363a7115645433700352b664d711ba558ff700000d4ad99363871156600352b664d831c45593d700000d4ad9935152a0846d4ad99360c71156454c6800000d4ad99360c71156600352b669b935c455915700352b664d71156454e5700352c6ed9935c469d567
  | 7, 2, 3 => 0x352b668b935c45593d700352b664d71156454da700352b663a711564545c700373d4b0e935c4559157002dab664d711564540b7d4ad9a2e4d71156454c6800352cc2d9935c455915700352b664d7115645489700000d4ad9a2e4d711566002d9935c45593d4540b700352b9ed9935c455915700352b66b3935c455915700352c32d9b3e4d71115700352cde4d90dc455915700000b664d711564540b6d9b52ce2d9935c4559158
  | 7, 2, 4 => 0x352b664d7115645405700352cb2d99360c71156700352935c45594345433700352b6695935c4559157d4ad99362171156454c6800000d4ad9a6dc44f51560036fd4ad9935c4558c6700000d4ad99360c6c556600352d0705b664d711567d4ad9935c455915318b3800373d4b38935c4559157002d9935c45591502c06700000d4b05b664d710a860000000352b664d809565d4ad9b3e4d71156454c6800352b664d71156454a67
  | 7, 2, 5 => 0x352b65c4559434545c700352b664d711563fc33700352935c45592345433700352b664d711562a096700352b664d711aa55915700352b664d711564544d700373d4ad9935c469d56700352b664d831c46e956700352c6f05b664d71156700352b664d711563fc5c700352c86d9935c455915700352b664d711564545f700352b664d711564540b700352b66ada6e4d71156700000d9b52b664d711a7600000d49c455915170336
  | 7, 2, 6 => 0xd4ad9935c45588d600352c86d9935b15591570036bd4ad99360c55915700000d4ad9935563fc84600373d4ad99355645484700352b664d71132454a8700352b668b935c46e956700352b664d711b1558c6700352b664d711563fcdf700352b664d711b0559157dbf6bd4ad9935c4559158002d9935c46e9564540b700367d4ad9935c469d56700352b664d7bdc46ad56700352b664d711563fcf7700352b664d711564d8c67
  | 7, 2, 7 => 0xd4b0eb664d71156454c6800352b664d7115645406700352b669b935c469d56700352b66ca935c455915700352b664d831c45585c700352b66d6935c455915700000d4b01935c4558ff600352b6ad9935c455915700352b664d7115645511700352b664d7115645461700352c2ad9935c455915700352b664d711564f515700000d4ad99360c558e760036fd4ad9935c45590e700352b664d711564549f700000d4ad9935c4559156
  | 7, 2, 8 => 0x352935c4559153fc33700000d4ad9a3dc455915600352b664d919c4559157002d9935c4559151700b700352b66b2935c455915700352b664d711564d5157d4b38b664d71156454c6800366b664d7115653115700352b664d831c4558f7700352b66c69360c711567d4ad9935c455915318b5800352b664d711153bca8700373d4b05b664d71156700352b664d7115645429700352b664d831c455833700352b66b8935c4558c67
  | 7, 2, 9 => 0x352b669b935c450d15700000d4ad99360c55884600352b669b9355645484700352cb2d9935c455915700352b664d7115639cc6700352b668b935c455833700352b664d7119b558ff7002d9935c4559153dc0b70036bd4ad993621559157002d9935c4559150cc0b7daf52b664d71156454c6800352b668b935c45585c700352b664d91dc455915700352b664d831c4558df7d4b0eb66b8935c455915800000b664d711a75580b6
  | 7, 2, 10 => 0x36fb664d90dc455915700352b6699935c455915700352b668b935c4558df700352b664d711ba55915700000d4ad9935c455827600000d4ad9ae1ab55915600000d4ad99f24d71156600000d4ad9ab64d7115660036fd4ad9ae1c45591570035296a4d71156454337002d9935c45591537c0b700352d16d9935c455915700352b65c4559153fc5c700000d4ad9935f871156600352b668b935c4558f7700352b66c6a2e4d711567
  | 7, 2, 11 => 0x352b664d7bdc4559157003529360c7115645433700352b664d839c455915700352c16d9a6e4d71156700353d4a4d7115645433700352b664d7115645441700352c7ad9935c455915700352b6691935c455915700352c86d9935c469d56700352935c46ad5645433700000d4ad9a2e4d55884600352b664d711a75580b700352b664d7115650515700352b9ed99355645484700352b668b9ce4d71156700000b664d559152100b6
  | 7, 2, 12 => 0x352b664d7116f55915700352b664d711564545c700352a2e4d7115645433700352b660c711564545c700352c86d99355645484700352b664d559152100b700352b664d711563fca8700352b664d6e9b155915700000d4b01b664d71156600000c16d9935c45580b600000d4ad99f64d71156600352b65c46ad564545c700352b664d7115653915700352b664d7115631884700373d4b05935c455915700366d4ad9935c4454a87
  | 7, 2, 13 => 0x352c8705b664d71156700352b664d71156454df700352c16d9935c45580b700352b668b711564545c700352936217115645433700352b664d71156454f7700352b66c6935c455915700000d4b20935c455915600352b664d711a75593d7d8352b664d71156454c6800352b664d7115645422700352b664d7115645433700352b3e4d71156454337d4ad9935c469d56454c6800000d4ad9935c469d56600352b664d711563fcef7
  | 7, 2, 14 => 0xd4ad99364371156454c68d4ad9935c45dd56454c6800352b664d831c4558a8700000d4ad9935c45dd56600352b664d5593d45484700352b6621711564545c700352b664d71156454f5700000d4ad99355645484600352b6673935c4559157d4ad9935c455915318c1800000d4ad9935c4558c1600352b664d845c46ad1570036fd4ad9935c4454a870000000352b664d7119b50035ad4ad9935c4558c6700352b66cf711564545c7
  | 7, 2, 15 => 0xd4b05b664d71156454c6800352b668b935c4558a8700352b664d711560cc27700366d4ad9935c4558ff700000d4b05b664d71156600352b664d831ea711567dcf66d4ad9935c455915800352b664d711ba69d56700000d4af8b664d711566d4ad9935c45594c454c68002d9935c4559152a00b700352b664d71136454a8700369d4ad9935c455915700352b664d831c4558ef700000d4b01935c455915600352b664d8e9c4558c67
  | 7, 3, 0 => 0xd4b41b664d71156600000d4ad9ad24d55915600352b664d71115318a8700352b664d7119b55915700352b666b935c455915700352b66979364371115700352b668b935c4558ef700352b664d8795653115700352b664d711a95591570000000352b6683711565002d9935c4559153bc0b700352c824d711ba55915700352c16d9935c45593d700352b664d7edc455915700000d4a4d7115631833600352b664d711b1454a87
  | 7, 3, 1 => 0x352b664d7115645410700352b66b8935c4454a8700352b664d7115645402700352b664d71156454fc700352ce24d7115645433700000d4ad9935c455873600352935c458d5645433700352b664d71156454ed70036ed4ad9935c455915700373d4ad9935c055915700352b664d6e95645484700352b664d865c455915700000d4ad9711563185c600352b664d7115650cc6700000d4b37935c455915600352c3a4d71156454337
  | 7, 3, 2 => 0x352b664d711564c915700352b664d7115645453700366d4ad99360c71156700352ce2d9711564545c700352b664d711563fccc700352b669b936217111570036fd4ad9935c4558ff700000d4b0e935c450d15600352b664d711a75585c700352b664d7118055936700352cb305b664d71156700352b664d80956454ff70036bd4a4d7115645433700352c3ad9711564545c700000d4b1bb664d71156600352c2ed9935c4559157
  | 7, 3, 3 => 0x371d4ad9935c455915700352b664d71156454a8700352b664d711a7558df700366b664d711564540b700352b664d711152a09b700352b664d711152a0a2700352b664d7111539ca8700352935c4559150cc2770036bd4ad9711564545c700352b664d711a7558f7700352c36d9935c455915700352b664d7115645432700352c16d9935c46e9567002d9935c45591502c0970036cd4ad99360c71156700352b664d711a7558337
  | 7, 3, 4 => 0x352b664d559153dc84700352b664d791c4558c6700352b664d711b1558ff70035cd4ad9935c455915700352b664d5591521033700352b664d71156454ef700352cdad9935c455915700000d4ad9935c469d43600000d4ad9935a755884600352b664d5bd5645484700352b664d559152105c700352b664d711564d8ff700373d4ad9935c454915700366d4ad9a2e4d71156700352b65c4559151705a7002d9935c45591e4540b7
  | 7, 3, 5 => 0x352c16d9935c455833700352cdad9b3dc455915700373d4ad9935c455911700352c16d9935c45585c700352b664d711152a084700352b664d711563fcc67dcf52b664d71156454c68002d9935c45591502c0a700352b668b71156454ef700352b664d71156454b870036fd4ad99360c71156700352b664d5591537c84700352b664d71156318bc700352b664d7a9c455915700352b664d915c455915700352b66b88e9c4559157
  | 7, 3, 6 => 0x352c16d9935c4558df700352b664d831c455936700352935c4559150cc2c700352b664d7119855915700373d4b21935c45591570036fd4ad9a2e4d71156700000d4ad99361d71115600352bc2d9935c455915700352b66b8935c4558ff700360d4a4d7115645433700352c16d9935c4558f7700352935c469d5645433700000d4ad9935c45586c60036fb664d711564540b700352b664d71156454ad700352c16d9935c4558227
  | 7, 3, 7 => 0x352b664d7115647915700352b668b935c45593670036cd4ad9935c455915700352b664d711563fce7700366d4ad9935c4559157002d9935c4559364540b700352b664d711ab558c6700352b66997115653115700360d4ad9711564545c700000d4b05b664d55884600352b668b935c455846700352b664d831c46c556700352b664d7f9c455915700352b65c469d564545c700000d4ad99360271156600352b664d71156454097
  | 7, 3, 8 => 0x2d9935c4559153180b700352b664d7115645456700352bead9b3e4d71156700000d4ad99355621073600352935c45594c45433700352b664d7115645508700000d4ad9936214d915600352b668b935c46c556700352b664d711152a096700352b664d711564547b7002d9935c46c5564540b700352b65c4559284545c700352936437115645433700352b664d831c4558c67d4ad9a6e4d71156454c6800352b664d711564541e7
  | 7, 3, 9 => 0x352b664d7115645403700352b66d3935c455915700352b66cf935c4558c6700360b664d71156454ff700352b65c45591517050700352b664d711a7558a8700352b66779363a71156700352c164d71156454f7700352b664d875c46e915700352b664d711564540a700352b668b935c4558c6700352c164d7115645433700000d4ad9935c055915600352b664d8e9c4454a8700352b6643711564545c700352b66b89360c711567
  | 7, 3, 10 => 0x352b664d831c4558e7700352b664d885c4558c6700352b66b8a2e4d71156700352b664d71156454cc700352c16d9711564545c700352b664d7118f5591570036fd4ad9935c455915700000d4a4d711152a033600352b664d711a7558ef700352b6683935c4558ff700352b664d925c455915700352b664d711563fc847002d9ae24d711564540b700352b664d71156318b3700352b65c45594c4545c700352b664d71156454d17
  | 7, 3, 11 => 0x352b664d831fd71156700000d4ad9935c454915600352b664d711564d915700352b664d71156454667002d9935c45591539c0b700000d4ad9ad9c455915600000d4ad9711152a05c60036fd4ad9a2dc455915700352b664d71143454a8700352b664d559152a084700000d4ad9935c45584d6002d9935c6711564540b700352b664d71156454467d4b21b664d71156454c68d4ad9935c4559153180b800000d4b1fb664d559156
  | 7, 3, 12 => 0x352b664d711564d115700000daf52b664d83156600352b664d831c455884700352c16d9935c4558a8700352b664d7119b454ff700000d4b0cb664d71115600352b664d871c455915700352b664d711a766156700352b86d9935c455915700352bead9935c455915700352b664d711b155915700352b664d711b955915700352b664d86dc4559157d4b38b664d885c455915800352b664d559153bc84700352b668b935c4558e77
  | 7, 3, 13 => 0x352b66b8935c455915700352b668b935c455884700352c3ad9935c4558c6700352b664d8e9c4558ff7002d9935c4559152100b700352b664d711bd55915700366d4ad9935c469d567d4ad9935c45593d454c6800000d4ad9935c455911600352cb321b664d71156700352c16d9935c4558ef700352b668f711564d915700352b66b8711ab55915700352b664d71156454c6700352b669b711564f515700352b664d71193559437
  | 7, 3, 14 => 0x352b664d71156454d8700000d4ad9a5e4d7111560036bd4ad9935c4558c6700352b668371156454ff700352b664d7e1c46c556700352b664d7115652915700000d4a4d711563fc33600355d4ad9711564545c700373d4a4d7115645433700352b664d75dc455915700352b664d711564b515700352ce2d9935c4558c6700352b66b6711ba55915700352c76d9935c455915700352b664d71156318b5700000d4ad99361e559156
  | 7, 3, 15 => 0xd4ad9711563fc5c600352b664d7115650cff700352b664d71156454a2700352b664d559152107b700373d4ad9711564545c70036bd4b21b664d55915700352b668b935c46b956700352b664d71156454e7700372d4ad9935c455915700000d4b2cb664d71156600352b664d711153fca8700352b664d719c455915700352b664d745c455915700352b664d71156454fd700366d4ad99355645484700352c364d71156531157
  | 7, 4, 0 => 0x352b666f935c455915700352b664d711561704d700352b664d7f5c455915700352935c4559150cc2f700366d4b05b664d71156700352b664d7116955915700352b664d8ea0c7115670036fd4b38b65c455915700000d4b21935b1559156d4ad9935c4559153dcd18d4ad9935c46e956454c6800352b664d711564550e700352b664d711a763d5670036fd4ad9935c469d56700352b66b8935b155915700352b664d711564549b7
  | 7, 4, 1 => 0x352b6683935c455915700352b664d711564548470036fd4ad99355645484700352b668b9363a71156700000dcf52c164d71156600352b66ae935c455915700352b664d711ab454a8700000d4ad9935ef71156600352b664d711a755936700000d4a4d831c455833600352a6e4d7115645433700352b664d7c9c4559157002d99363a711564540b700352b664d711564550b700352b664d7115645477700375d4ad9935c4559157
  | 7, 4, 2 => 0x36bd4ad9935c45590b700352b664d55936454847d4ad9935c469d564548d800352b664d711a7558c6700000daed9935ba559156d4ad9935c4559153185c800000d4a8b935c455833600000d4ad9831c45585c600352b669b711564545c700352b664d831c455943700000935c4559150cc0b600352b664d711b169d56700352b664d831c4454a8700352b664d7115645417700352b6665935c4454a8700352b664d775c4454a87
  | 7, 4, 3 => 0xd4ad9935c4558226
  | 8, 0, 0 => 0xd8352b664d71156455f52b664d711a7559157daf52b664d71156455f52ce2d9935c4559157d4b0eb664d71156455c00d4ad9935c4558c66d4ad99362171156455f52b66cf935c4559157d4ad9a2e4d71156455f52b664d831c4559157d4ad9935c46ad56455f52b664d71156454ff700352b65c455915171b52b664d7115650d15700352935c4559150cdb52b664d8e9c4559157
  | 8, 0, 1 => 0xd4ad9935c455915171f52b664d711ba559157d4ad9935c45593d455c00d4ad9935c4559156d4b21b664d71156455f52b664d711564540b700352b668b935c4559800b664d711564540b600352b664d831c4559b52b669b935c455915700352b664d711563fdb73d4ad9935c455915700352b664d711152a1b52c16d9935c4559157d4ad9935c45594c455f52b664d90dc4559157
  | 8, 0, 2 => 0xd4ad9935c455915211f52b664d71156454e77d4ad9ae24d71156455f52b664d71156454c67d4ad9935c46c556455f52b664d711564d9157dbf52b664d71156455f66d4ad9935c4559157d4ad9935c4559153bdf52b664d71156454a8700352c16d9935c4559800d4ad993556454846d4ad9935c45591537df52b664d71156454f77d4ad9935c4559150cdc00d4ad9935c469d566
  | 9, 0, 0 => 0xd4ad9935c4559156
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
  | 0, 0 => 0x7e7879e6071c7166659500e38e999a6a00e38e80000007ff8187861907e07f807e07001fff8001ff0000007fffff
  | 0, 1 => 0x195f81fff8001fff800007ffffff8000000006a07ffffffffff07ffff80000007e0007ffe00001f807f81f8
  | 0, 2 => 0xf80000007e07000000006405ffe07f807e07f800007ffffff80000001a02f81fff8001fff800007ffffff800000001ff
  | 0, 3 => 0xf800007ffffff80000078619000000060411ffff81878619f800007ffffff80000018208ffe07f807e07f800007fffff
  | 0, 4 => 0x666595000000000000fffffffffffff8e38e999a6af800007ffffff80000199a6af80000000000ffff81878619
  | 0, 5 => 0x7ffe000000007fe5fd001f807f81f80000007f81f80000007e7df700007e7879e60000007879e6071c71666595
  | 0, 6 => 0xf81fff8001fff8000e800002ffffffffffffffffff800000f800007ffffff800000000000000007fff9507e0007ffe00
  | 0, 7 => 0xffff81878619f81fff8001fff80380800008ffe07f807e07f81fff8001fff8007f800007000071000005ffe07f807e07
  | 0, 8 => 0xf81fff8001fff8038e80006af80000000000f81fff80001fffff81878619f81fff8001fff81f81800019001c01000011
  | 0, 9 => 0x1c71666595071c71666595001c71000195000000000000f8038efffffff8038e999a6afffffffffffff8e38e999a6a
  | 0, 10 => 0x7ffff800000001fff800000001ff10001fd001f807f81f8001f800001f8001c7f0001f700007e7879e600007e0001e6
  | 0, 11 => 0xffffffffffffffe0007ffe00f81ffffffffff81fff8001fff81fff800000f80000000000001fff800195f81fff80006a
  | 0, 12 => 0xffe07f807e07ffe001800601070001000401ffff81878619ffe07f807e07f8e000800200f81fffffffff001ffffffe00
  | 0, 13 => 0xfffffffffffff8e38e999a6affe07f807e07f8e00e801a02f80000000000ffff81800619ffe07f800607ffff81878619
  | 0, 14 => 0x7e007806071c71006595070071666595071c71666595070071006405000000000000f8e38e801a6af8e00e999a6a
  | 0, 15 => 0x7ffff80000007e07f80000007e071007e0507e0007ffe0007e000007e0007007f007c0700007e0079e600007e7879e6
  | 1, 0 => 0xfffffffffffff81f807f81f8ffe07fffffffffe07f807e07ffe07f800000f8000000000007e07f806405ffe07f801a02
  | 1, 1 => 0xf8e38e999a6affff81878619f8e380818208f80000000000ffffff807fff07ff80007ff8ffe07fffffff07e07fff81f8
  | 1, 2 => 0x71c71666595071c01060411000000000000f8e38e819a0af8e38e81826af8e380fffffff8e380999a6affffffffffff
  | 1, 3 => 0x7e000078600071f81078419001f800781f8001f807f81f8001f80078018071c71066415071c71060595071c01666595
  | 1, 4 => 0xffff81800000f8000000000007ff81860411ffff8181820807ffff80000007ff8180000007fc0107861107e0007ffe00
  | 1, 5 => 0xffffff8787ff07e07e0787e6ffff81ffffff07ff81f879e6fffffffffffff8007e7879e6ffff81ffffffffff81878619
  | 1, 6 => 0x38e19986a001f807f81f800038019806800007e7879e600000e181862ffffff87fe1f07e00007fe00001ffe07f81e
  | 1, 7 => 0xe38e99806800e38e98186207ffff80000000e38e80000000e380199a6800e00e199a6207e0007ffe0000e000199a00
  | 1, 8 => 0xf8e38efffffff8e38e999a6af8e38e800000f8e000199a00f80380198068f8000e181862f8000000000000e38e999a00
  | 1, 9 => 0xf8e38e9f9e7bf8e38e99fe6ff8e38e999bffffffffffffffff1c71666595ffff8f9f9e7bffe3ff99fe6ff8ffff999bff
  | 1, 10 => 0x703f119e46dffe38f999e6bf8ffff999bff00fc71199b95f8ff8f999a7bf8e3ff999a6ff8e38effffff00e38ee66595
  | 1, 11 => 0x70606184000000000000000070000000000000606000000000600180ffff8f9f9e7b071c0f1e1c73ffe3ff99fe6f
  | 1, 12 => 0x1c00660190000000000000001c00000000000000660000f8e3f0e1e38c070071606585001c71606195000070666595
  | 1, 13 => 0x70000666400000000000000070000000000001c70666194f8fc0ee61b92071c01660591001c71660195001c00666595
  | 1, 14 => 0x71c71000000000000000000071c00666590070070666584ff038ee6646a071c01666411070071666405070000666595
  | 1, 15 => 0x71c71666400071c71660190071c71606184ff1c71199a6a071c71060411071c71006405071c71000195
  | 2, 0 => 0x7000000000000060600000000060018000e38e999a6a071c01060411070071006405001c71000195000000666595
  | 2, 1 => 0x70070666584070000666400070000000000001c70666194001c00660190001c00000000000000660000000070606184
  | 2, 2 => 0x71fffe665ff071c717fffff071c71666595071c71666400071c71660190071c71606184071c71000000071c00666590
  | 2, 3 => 0x71c717e7df707ffffffffff07ffffe6659507fc717fff95071ff17fe5fd071c7f7e7df707fff1e7e79d07fc7fe67f97
  | 2, 4 => 0xf81fff8001ff071fffe66595071ff16665fd071c7f6665f7ff1c717ffffff800007fffff071c717fff95071c717fe5fd
  | 2, 5 => 0x7fc7167e795071ff167e59dfffc7fe67f97ffe07f807e0707fc7fe6659507fc71667f95071c7f667d97ff1fffe665ff
  | 2, 6 => 0xf81ffff801ff0000007801e0000000000000000000000000000000780000fffff1e7e79dffff8187861907fff1e66595
  | 2, 7 => 0x787800f81f81f878190000007878000000000000000000000000000000707861e40000007801e0ffe001f807e1
  | 2, 8 => 0x7e181862f8007e07861900007e00780600007e0001e600007e0000000000000000000000007879e0000070787984
  | 2, 9 => 0x7801e000007060618407ff8187861900000000000000007e78780000007e7801e000007e60618400007e000000
  | 2, 10 => 0x7e7fffff00007e7879e600007e78780000007e7801e000007e60618400007e0000000000007879e0000000787800
  | 2, 11 => 0x7e7ffdff00007e7ff9fe00007e7e7df700007e7879e6f8007e79fbee00007e787de700007e7879f707ffffffffff
  | 2, 12 => 0x1c7f7879f700007e7879e6f803fef879ee00007f7879e7f8007e7ffffff800007fffff00007e7ffff700007e7fffe6
  | 2, 13 => 0xffe07ff87fe7ffe07f807e07ffe07ff87e0707007f787de700007e7879e6f8e07ef87be6f81ffff879fff81fff8001ff
  | 2, 14 => 0xf8e3fef9fbeef8007e7879e6f8e38e999a6af80000000000f8e3fe999a6af8e3fe818208f8e38ef9fa6af8e38ef99bea
  | 2, 15 => 0x7801e0071c71666595000000000000071c71666595071c717e6595001c007e01f00000007801e0ffffffffffff
  | 3, 0 => 0x71c716665950700007e7c00000000787800001c7e7e79f600007e7879e600007e7e79e6071c717e65f5
  | 3, 1 => 0x71c7f00000000007e000000071c717e7df507007e7e7de600007e7879e6071c717e7d95000000787800071c71666595
  | 3, 2 => 0x71c7f7e7d95071c7f7e65f5071c7f7879e600007e7879e6071c7f66659500007e000000071c71666595000000000000
  | 3, 3 => 0x7e7e79e6071c717e65f5001c007e01f000007e7e7df700007e7879e600007e000000071c71666595000000000000
  | 3, 4 => 0x71c7f7e7df7071c7f7879e6071c7f666595071c7f00000007007e7e7de6071c717e7d950700007e7c00001c7e7e79f6
  | 3, 5 => 0x7f81e0001c007f81900000007f8000f8007fff80070000007f800000000000000000000000000007ffffffffff
  | 3, 6 => 0x1f80660190001f80000000001f80198068001f80078018f81f80007e07001f800001f8001f80000000000000000000
  | 3, 7 => 0x7f81e00000007f80000000007801e0001c0066019007e07f807e07000000000000001f807f8000001f807801e0
  | 3, 8 => 0x1f807f81fd07ffffffffff001f807fffff001f807f81f8001f807f8000001f807801e0001f80660190001f80000000
  | 3, 9 => 0x1f807ffffd001f807ffff8001f807ffdff001f807ff9fe001f807fe5fd001f807f81f8f81f807f9bfa001f807f85f9
  | 3, 10 => 0xf81fffff81fff81fff8001ff001ff17f81fd001f807f81f8f81f8eff81fa001f817f81f9f81f807ffffff800007fffff
  | 3, 11 => 0xf8ff8e801a02f8e38eff9a6affff81ff87f9ffff81878619ffff81ff8619071f817f85f9001f807f81f8f8ff80ff83f8
  | 3, 12 => 0x1f807f81f8001f807fe1f8fffffffffffff8ff8eff9bfaf81f807f81f8f8e38e999a6af80000000000f8ff8e999a6a
  | 3, 13 => 0x71c717fe5950000007f8000071c71666595000000000000071c716665950700007fe4000000007f8000001ff07fe1fc
  | 3, 14 => 0x1f80000000071c71666595000000000000071ff1000000001f80000000071f807fe5f8001f807f81f8071c717fe5f5
  | 3, 15 => 0x707861e4071c71666595000000000000071ff17fe595071ff17f81f8001f807f81f8071ff17e65f5071ff1666595
  | 4, 0 => 0x71c717fe5950700007fe400001ff07fe1fc001f807fe1f8001f807fe5fd001f807f81f8001f80000000071c717e65f5
  | 4, 1 => 0x7e7879e60000007ff80007ffffffffff071ff17fe5fd071ff17f81f8071ff1666595071ff1000000071f807fe5f8
  | 4, 2 => 0x1ffe000000001f807ff9f8001f807ff9f8001f807f81f8001f807f81f800007e7ff9e600007e7ff9e600007e7879e6
  | 4, 3 => 0x7e7ff9e6001f807f81f800007e7879e6000000000000001ffe7f81f8001f807f81f8001ffe7879e600007e7879e6
  | 4, 4 => 0x71c7f7ffdf700007e7ff9e600007e7879e600007e7ff9e6071c717ffd95f8fffefffbfe001ffe7ff9fe001f807ff9f8
  | 4, 5 => 0x1f807f81f8071fff7e7df700007e7879e6071fff666595071ff17ffdfd001f807ff9f8001f807f81f8001f807ff9f8
  | 4, 6 => 0x1ffe7ff9fe071ff17fe5fd001f807f81f8071c7f7e7df700007e7879e6071c71666595000000000000071fff7fe5fd
  | 4, 7 => 0x7e00000000007e000199a0007e00007860007e000007e00ffe0000001ff07e000000000000000000000071fff7ffdff
  | 4, 8 => 0x7f8000000000787800070000666400001fff8001ff00000000000007e0007f800007e00078780007e000666400
  | 4, 9 => 0x7ffffffffff07e0007fffff07e0007ffe0007e0007f800007e00078780007e00066640007e0000000000000007ff800
  | 4, 10 => 0x7e0007ffff807e0007ffff707e0007fffe607e0007fff9507e0007ffe00ffe0007ffe6a07e0007ffe1107e0007ffe05
  | 4, 11 => 0xffe07f807e0707e0717ffe0507e0007ffe00ffe00efffe0207e0017ffe01ffe0007ffffff800007fffff07e0007ffffd
  | 4, 12 => 0xffe38e999a6affe38e80006affff81fffe19ffff8187861907fc017ffe1107e0007ffe00ffe380fffe08ffe07ffffe07
  | 4, 13 => 0x7e0707fff8407e0007ffe0007e0007fff80ffffffffffffffe38efffe6affe0007ffe00f8e38e999a6af80000000000
  | 4, 14 => 0x7fc7166659507e000000000071c7166659500000000000007fc7100000007e00000000007fc007fff9007e0007ffe00
  | 4, 15 => 0x71c717e7d95000070787984071c7166659500000000000007fc717ffe0007e0007ffe0007fc717fe59507fc717e7d95
  | 5, 0 => 0x7fc007fff9007e0707fff8407e0007fff8007e0007fff9507e0007ffe0007e000000000071c717fe595001c007f8190
  | 5, 1 => 0x7e0007fffe007e0007ffe0007e0007ffe0007ffffffffff07fc717fff9507fc717ffe0007fc7166659507fc71000000
  | 5, 2 => 0x7e7879e600000000000007e07e7ffe0007e0007ffe0007e07e7879e600007e7879e607e07e00000007e0007fffe0
  | 5, 3 => 0x7e0007fffe007e0007ffe0007e0007fffe0ffe3feffffee07e07e7fffe607e0007fffe007e0007ffe0000007e7ff9e6
  | 5, 4 => 0x71c7166659500000000000007fc7f7fff9507e0007ffe0007fc7f7e7df700007e7879e607fc7f66659507fc717ffff5
  | 5, 5 => 0x1f807f81f807ff8000000007fc7f7ffff707e07e7fffe607fc717fff9507e0007ffe00071c7f7e7df700007e7879e6
  | 5, 6 => 0x7e0007fffe007e0007ffe00001f807ff9f8001f807f81f800000000000007ff807ffe0007e0007ffe0007ff807f81f8
  | 5, 7 => 0x7fff17fff9507e0007ffe0007fff17fe5fd001f807f81f807fff1666595ffff8efffffa07ff807ffff8
  | 5, 8 => 0x7e7879e607fff17ffffd07ff807ffff807fc717fff9507e0007ffe00071ff17fe5fd001f807f81f8071c71666595
  | 5, 9 => 0x7ffff7fffff07e0007ffe00001f807f81f800007e7879e607fffe7ffffe07e0007ffe00001f807f81f8
  | 5, 10 => 0x7e07e00000007e000000000001ffe000000001f8000000000007e000000071c7100000000e38e8000000000007fffff
  | 5, 11 => 0x7ffff80019507ffff800000ffffff80006a07ffff80001107ffff80000507ffffffffff07ffff80000007ff80000000
  | 5, 12 => 0xffffff807e07ffe07f807e0707ffff80640507ffff800000ffffff801a0207ffff800401ffffff8001fff81fff8001ff
  | 5, 13 => 0xffffff800000f8e38e999a6af80000000000ffffff878619ffff8187861907ffff86041107ffff800000ffffff818208
  | 5, 14 => 0x7ffffe6640007ffff80000007ffffe6019007ffff80000007ffffe0618407ffff800000ffffffffffffffffff999a6a
  | 5, 15 => 0x7e000666400071ff1666595001f80660190071c7f66659500007e606184071c7166659500e38e800000000000000000
  | 6, 0 => 0x7ffff80000007ffffffffff07ffffe6659507ffffe6640007ffffe6019007ffffe0618407ffff80000007fc71666595
  | 6, 1 => 0xfffffff9fbee07fffff879e607ffff80000000007e7879e600000000000007fffff8780007ffff80000007fffff801e0
  | 6, 2 => 0x71c7f7e7df700007e7879e6071c7166659500000000000007fffffe7d9507ffff80000007fffffe65f507ffff800000
  | 6, 3 => 0x1f807f81f800000000000007ffffff800007ffff80000007fffffe7df707fffff879e607ffffe6659507ffff800000
  | 6, 4 => 0x1f807f81f8071c7166659500000000000007ffffffe59507ffff800000ffffffff9bfa07ffffff81f807ffff800000
  | 6, 5 => 0x7ffff800000001f807f81f800007e7879e607ffffffe5fd07ffffff81f807ffffe6659507ffff800000071ff17fe5fd
  | 6, 6 => 0x7ffff80000007e0007ffe0000000000000007fffffffdff07ffff800000001f807f81f800007e7879e607fffffff9fe
  | 6, 7 => 0x7ffffe6659507ffff80000007fc717fff9507e0007ffe00071c71666595000000000000fffffffffe6a07fffffffe00
  | 6, 8 => 0x7e0007ffe0000007e7879e607ffffffffe607ffff80000007e0007ffe0000007e7879e607ffffffff9507fffffffe00
  | 6, 9 => 0x7e0007ffe00001f807f81f807fffffffff807ffff80000007e0007ffe00001f807f81f807fffffffff707ffff800000
  | 6, 10 => 0xf8e380818208ffe07f807e07f81fff8001fff8038e80006af800007ffffff8000000000007fffffffffd07ffff800000
  | 6, 11 => 0xff1c71000000ff0000666400f81c00660190f80070606184f8e38efffffff8e38e999a6af8e38e800000ffff81878619
  | 6, 12 => 0xff1c7f7e7df7f8007e7879e6f8007e000000f80000787800f80000000000f800007801e0f80000000000ff1c71666595
  | 6, 13 => 0xffe0007ffe00ffe000000000f81ffe7ff9feff1ff17fe5fdf81f807f81f8f81f80000000f800007f8000f80000000000
  | 6, 14 => 0xfffffffffe00ffffffff81f8fffffff879e6ffffffe66595ffffff800000ffff807ffff8ffe07e7fffe6fffc717fff95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x124b62828a0030c302220800061860888200061860888200249000280000120240028000004920000a0000000000000
  | 0, 1 => 0x800000001153004920000ea30000000004a30000000004a036db62aa8a0036db62aa8a00369242aa800024d922a80a0
  | 0, 2 => 0x580000005607080000004405512024003a025000000012025000000012023804920001ff38000000015f38000000015f
  | 0, 3 => 0x680000050619680000050619080000040411624900038208600000010208600000010208592024007e07580000005607
  | 0, 4 => 0x80000444515080000444515736db63bbaea706186199a6a70000011124a70000011124a70000011124a6a4900078619
  | 0, 5 => 0x40000055560028000055455d224d927f81f82000005501581800005455571124b67879e61000005051460b0c30666595
  | 0, 6 => 0x90049a8000a29000088000027b6db67fffff7b6db67fffff78000055575f78000055575f4800005557154369247ffe00
  | 0, 7 => 0xa24b00828008a006928000a8a0020080000899206d8028079804db8000a798004980000708004100000591202c802802
  | 0, 8 => 0xb0069a8000eab0028a80006ab0020880004ab8124980001faa5b01828019a816938000b9a81201800019081001000011
  | 0, 9 => 0x814514445950b1c71222195081451000195081041000115f8028ad5577ff0028a91126ab36fbeaaa8eab0638e88886a
  | 0, 10 => 0x837fffaaa8a08016db8000a02816d30001fd225f922a81f82016920001f81814db0001f71124fe2829e61004da0001e6
  | 0, 11 => 0xbb7fffaaa9ffbb7b6daaa95fb816db8001ffb816db8001ffb816db8001ffb8124980015f8816db8001b5b016db8000ea
  | 0, 12 => 0xcda025802e01cc80018006010c0001000401c2c900828200c1a024802a00c08000800200f816dbd557ffc016dbd556a0
  | 0, 13 => 0xd3edbeaabaa2d0e18e889a22d1a02c803a02d0a00c801a02d08008801202ec9201800619dc8049800607cec901828601
  | 0, 14 => 0x11206c0078060d14710065950d00614465150f0c712264850d00610064050c0041004405f0a28e801a6af0a00c911a4a
  | 0, 15 => 0x87edffaaa8a085a06d8028004da065007e0547e9242afe0045a024007e001d206d007c071124fe0079e61124fe2878a6
  | 1, 0 => 0xdfedffaafea7decddbaad6a7dda06d807e07dda06d807e07dda06d807e07dc80498056078da06d806c05d5a06d803a02
  | 1, 1 => 0xe0e386898a28e2cb00838208e0c300818208e08200810208fdb6ff807fff65b6b6007ff8fda06dd57f5fa5a06dd52958
  | 1, 2 => 0xf1c312624910e18010604110c1001040411f0e30c819a0af0c38a81826af8c300d5d75ff0c30091924ae3efb6abaaa8
  | 1, 3 => 0x46c9000786002e5b01078419225f920781f8225f922f80b8225b000780180f18610664150e1c510605950e1801464515
  | 1, 4 => 0xeedb01878619ec92018506198edb01868411e6db0183820887ffb7aaa8a086db018280004ed90107861147e9242fae00
  | 1, 5 => 0xfedfdb8787ff56cdda0787e6fedb01d7d75f96db01d2d146efffb7afaeb9edb6b7ad2eb9eedb01878619eedb01878619
  | 1, 6 => 0x30638e19986a224f923b80e82043821980681124be3838e210208e181862fffb6d87fe1f47e92407fe00337b6c07f81e
  | 1, 7 => 0xa0e38e99886890e38e98986283efbeaaa8a080e38e88882060e386199a6850e18e199a6243e9243bba0040e104199a00
  | 1, 8 => 0xf0e38e999a6af0e38e999a6af0e38e999a6af0e30c999a4af0c38a99926af0a28e991a6af0820891124ac0e38e999a20
  | 1, 9 => 0xf8e38e9d9e7bf8e38e99de6ff8e38e999b7ff3efbebbbaeaf38e38b332caf2eb8e9b9a6af1e3ae99ba6af0e79e999aea
  | 1, 10 => 0x2d43e319e46dfce38f999e6bf8f7df999bff48f555199b95f8f38f999a7bf8e3cf999a6ff8e38edddf7f88e38ecccd35
  | 1, 11 => 0x10470606184000040404104010470202080010020606000000410600180fefb8f9f9e7b1e388f1e1c73fde3ef99fe6f
  | 1, 12 => 0x21c10660190001000440110021c10220080020800660000e1c770e1e38c0d0471606585091471606195090470646595
  | 1, 13 => 0x70820666400040000444400070820222000031c70666194d2bc1ce61b920e1c116605910a1c516601950a1c10664595
  | 1, 14 => 0x71c71222080041041000000071c30666590070c70666584b70aaae6646a0f18216664110f08616664050f0820666515
  | 1, 15 => 0xc1041444515071c71666480071c71662190071c71626184771c713332ca0f1c712624910f1c712264850f1c71222195
  | 2, 0 => 0xd14716465950d10616465150c14516445950c71c74ccd350e18414645150d10614465150c14514445950c1041444515
  | 2, 1 => 0xf1c716665950f18616665150f18616665150f1c716665950e1c516645950e1c516645950e18416645150d1471646595
  | 2, 2 => 0xf1cf36665b50f1c716665950f1c716665950f1c716665950f1c716665950f1c716665950f1c716665950f1c71666595
  | 2, 3 => 0x1f1c717675d70f7df76eedb50f7df76eedb50f7d756eed950f5df36ee5b50f3cf76e6db50f5d7166e5950f3c75666d95
  | 2, 4 => 0xbc16dbc445ff8f1efbe665b52f1ef36665fd1f1cfb6665f77f1c717777df7c104155575f4f1c717777952f1c717765dd
  | 2, 5 => 0x4fdd7167e7952f5f7167e59ddfbc7de67f97ddb06dc47f178fbc7de66d954fbc75667f951f3c7d667d97bf1efbe665ff
  | 2, 6 => 0xb816dbf801ff0004927801e00000005001400004922800a0000000780000efdf71e7e79deedb41c7c71d8fdf71e6e595
  | 2, 7 => 0x12064787904a93225f878190120247878000000005050000120242828000104f27861e40004d27841e4cc8493f807e1
  | 2, 8 => 0x1124fe3838e26924fe2d2eb91124fe2878a61124fe2829e60124fe2828a00000480000000124b67879e0012474787984
  | 2, 9 => 0x1004da7851e61104787071c612494852d1461000485051460124fe7878a00124fe7829e00124fe6869a40124fe6869a4
  | 2, 10 => 0x1124fe7879e61124fe7879e61124fe7879e61124fe7879e61124fe7879e61124fe7879e61124fe7879e611206c787946
  | 2, 11 => 0x3924fe7d7dff3124fe7d79fe1924fe7c7df71924fe7c7df77124fe797bee1924fe787de71924fe7879f7136dfe7af9e6
  | 2, 12 => 0x1934ff7879f71934ff7879f7b126fef879ee1924ff7879e77924fe7d7fff78004855575f5924fe7d7ff75124fe7d7fe6
  | 2, 13 => 0xdda4fff87fe7dda06dd07f47dda06df87e071d24ff787de71d24ff787de7d1a4fef87be6b936fff879ffb816dbd051ff
  | 2, 14 => 0xf1e7fef9fbeef1a6fef97beef0e3ced9db6ef08248d1534ef1e7feb9baeae1e7fea9aaa8f1e3aef9fa6af0e79ef99bea
  | 2, 15 => 0xc14d37c45f50f1c717665d50c10415445550f1cf36e65b50f1c717e6595021c927e01f00014927c01f0f3effefbfbee
  | 3, 0 => 0xc10415455150f3c756e6d950728247e7c000520247c7c00133cfe7e79f61134fe7c79f6132cfe7e79e60f1cf37e65f5
  | 3, 1 => 0x73cff2a28a00534ff2828a00f3cf77e7df5172cfe7e7de61524fe7c7de60f3c757e7d950d30657c7d150f1c71767595
  | 3, 2 => 0xf3cff7e7db50f3cff7e6df5173cff7a79e61534ff7879e60f3cff6e6db50d34ff6c6db50f1c796665950c1049444515
  | 3, 3 => 0x1f3cff7e7df71f1cfb7e75f71e1cdb7e55f71d34ff7c7df71d34ff7c7df71d34ff7c7df71f1c797675d71c1049545557
  | 3, 4 => 0x1f3cff7e7df71f3cff7e7df71f3cff7e7df71f3cff7e7df71f3cff7e7df71f3c7d7e7dd71f386d7e7d571f3cff7e7df7
  | 3, 5 => 0x24d927f81e0025d107f81900259007f81109a4949ff80070249007f80000000005500000249002a80001f7dff7efdf7
  | 3, 6 => 0x25f926e81b0025f926e81b0225f923b80e8225f922f80b85a5f922ad6a7225f922a81f8025f922a80a0001200000000
  | 3, 7 => 0x225f927f81f8225b007f81582016927d01f8221e107701d8213224552958201200550158025f927f80a0025f927a81e0
  | 3, 8 => 0x2a5f927f81fd237fb67fa9f8225f927f81f8225f927f81f8225f927f81f8225f927f81f8225f927f81f8225f927f81f8
  | 3, 9 => 0x6a5f927fd7fd625f927fd7f83a5f927fd5ff325f927fd1fe2a5f927fc5fd2a5f927fc5fd725f927f93fa2a5f927f85f9
  | 3, 10 => 0xba5fdbff81ffb816dbd501ff2a5fd37f81fd2a5fd37f81fdb25f9aff81fa2a5f937f81f97a5f927fd7ff78120055575f
  | 3, 11 => 0xd2ff9eaa9aa2f2eb8eff9a6aeedf93ff87f9eedb01d78759eedb01ff86192e5f937f85f92e5f937f85f9e2df92ff83f8
  | 3, 12 => 0x225fd27fc1fc235fb27fe1f8f3ffbeffbbfaf2ff9eff9bfaf2df9aff93faf0f38edd9b7af09208d5135af2ff9ebb9aea
  | 3, 13 => 0xf5d717fe5950e59417fc5150f1c717765950c10415545150f5d716ee5950749207fe4000649007fc400235ff27fe1fc
  | 3, 14 => 0xe5fd36ec5b50f1e716665950c1241444515075ff32aa0a0065fd32a80a0275fb27fe5f8265f927fc5f80f5df37fe5f5
  | 3, 15 => 0x2d16f37d65fd2f1e717765dd2c124155455d0f5ff37fe5b5275ff37fa1f8265fd37f81f80f5ff37ee5f50f5ff36ee5b5
  | 4, 0 => 0x2f5f717fe5dd2f5b617fe55d2f5ff37fe5fd2f5ff37fe5fd2e5fd37fc5fd2e5fd37fc5fd2e5fd37fc5fd2f1ef37f65fd
  | 4, 1 => 0x136dfe7af9e60369247ff8002f7ff77fedfd2f5ff37fe5fd2f5ff37fe5fd2f5ff37fe5fd2f5ff37fe5fd2f5ff37fe5fd
  | 4, 2 => 0x37ffe2aa8a0237ff67ff9fc237fb67ff9f8225f927fd1f8237fb67fa9f8137dfe7ff9f6136dfe7ff9e61124fe7d79e6
  | 4, 3 => 0x337ffe7ff9fe325fda7fd1fe3136fe7d79fe30124855515e237ffe7fa9f8225fda7f81f8137ffe7af9e61136fe7879e6
  | 4, 4 => 0x1f7dff7ffdf71f7dff7ffdf71d34ff7d7df7176dfe7ffde60f7d757ffd95f3fffefffbfe337ffe7ff9fe337ffe7ff9fe
  | 4, 5 => 0x2e5fdb7fc5fd1f7fff7efdf71d36ff7c7df70f7fff6eedb52f7ff77ffdfd2f7ff77ffdfd2e5fd37fd5fd277fb67ffdf8
  | 4, 6 => 0x3f7fff7ffdff3f5ffb7ff5ff3e5fdb7fd5ff3f3eff7f7dff3d36ff7d7dff3f1e797775df3c124955555f2f7fff7fedfd
  | 4, 7 => 0x7e9246eec0047e9243bba0047e9242fae0047e9242afe003fe9242aa95f07e9242aa8000480000000003f7fff7ffdff
  | 4, 8 => 0x46c9007fd60045a0247d7e004788207776004484925556a044800055560007e9247fa80007e9247af80007e9246eec00
  | 4, 9 => 0x47edb67ffea047e9247ffe0047e9247ffe0047e9247ffe0047e9247ffe0047e9247ffe0047e9247ffe0047e9247ffe00
  | 4, 10 => 0x67e9247fff585fe9247fff5757e9247fff464fe9247fff154fe9247fff1577e9247ffe4a4fe9247ffe114fe9247ffe05
  | 4, 11 => 0xdda06dd57e074fe9657ffe054fe9657ffe05d7e92cfffe024fe9257ffe017fe9247fff5f7c800055575f6fe9247fff5d
  | 4, 12 => 0xf7ebaebbba6ab7ebaeaaa86aeffb25fffe19eedb01d7d6194ff9257ffe114ff9257ffe11e7eb24fffe08dfe96dfffe07
  | 4, 13 => 0x47ed747fff8447e9647fff0447ed347fff80f7efbefffeeaf7ebaefffe6af7eb2cfffe4af4e38eddde6af48208d5564a
  | 4, 14 => 0xffd756eed950ff9656eed150f9c716665950c904144451507fd752aa88007f9652aa80047fd347fff9047f9247fff10
  | 4, 15 => 0x4fbc757f7f954db4757d7f954f9c717777954c904155571547fd757ffe8047f9657ffe000ffd757fed950ffd757efd95
  | 5, 0 => 0x4ffd757fff954ffd757fff954ffd757fff954ff9657fff154ff9657fff154ff9657fff154fdd717ff7954edd517fd795
  | 5, 1 => 0x47edb67fffe047e9247fff4047edb67ffea04ffdf77fffb54ffd757fff954ffd757fff954ffd757fff954ffd757fff95
  | 5, 2 => 0x55a4fe7d7fe654804855574647edfe7ffea047e96c7ffe0017edfe7af9e615a4fe7879e607edfe2aa8a047edf67fffe4
  | 5, 3 => 0x4ffdf77ffff54ff9657fff5547fdb67ffff0f7effeffffee57edfe7fffe657edfe7fffe657e96c7fff4657edfe7fffe6
  | 5, 4 => 0x5f9c797777d75c90495557574ffdff7fffb54ff96d7fff151ffdff7efdf71db4ff7c7df70ffdff6eedb54ffdf77ffff5
  | 5, 5 => 0x26df927f81f807ffb62aa8a05ffdff7ffff75ffdff7ffff75ffd7d7fffd75ff96d7fff575fbcff7f7ff75db4ff7d7ff7
  | 5, 6 => 0x67ffb67ffff867fb247fff5867ffb67ffff866df927fd7f864920055575847ffb67ffea047fb247ffe0027ffb67fa9f8
  | 5, 7 => 0x6c924155575d4ffff77fffb54ffb657fff152ffff77fedfd2edfd37fc5fd0ffff76eedb5f7ffbefffffa67ffb67ffff8
  | 5, 8 => 0x75b6fe7d7ffe6ffff77ffffd6ffff77ffffd6fff757fffdd6ffb657fff5d6fdff37ff7fd6edfd37fd7fd6f9e717777dd
  | 5, 9 => 0x8492498000007fffff7fffff7ffb6d7fff5f7edfdb7fd7ff7db6ff7d7fff77fffe7ffffe77fb6c7fff5e76dfda7fd7fe
  | 5, 10 => 0x87ffffaaa8a087fb6daaa80087ffffaaa8a086dfdbaa80a085b6ffa828a0879e79a2208084f3cf888820849249800000
  | 5, 11 => 0x8fffffaaa9b58fffffaaa9b5b7ffffaaa8ea8fffffaaa8b18fffffaaa8a587ffffaaa8a087ffffaaa8a087ffffaaa8a0
  | 5, 12 => 0xdfffffaafea7ddb26d807e078fffffaaeca58fffffaaeca5d7ffffaabaa28fffffaaaca1bfffffaaa9ffbc96db8001ff
  | 5, 13 => 0xf7ffffbbbaeaf4f3cf999a6af4924991124aefffffafaeb9eedb498786198fffffaeacb18fffffaeacb1e7ffffabaaa8
  | 5, 14 => 0x87ffffeeeca087ffffeeeca087ffffeea9b087ffffeea9b087ffffeae9a487ffffeae9a4f7ffffbbbaeaf7ffffbbbaea
  | 5, 15 => 0x8ffb6deeed158fdffbeee5b58edfdbeec5b58fbeffee6db58db6ffec6db58f9e79e665958cf3cfcccd358c9249c44515
  | 6, 0 => 0x87fffffaa9e08fffffeeedb58fffffeeedb58fffffeeedb58fffffeeedb58fffffeeedb58fffffeeedb58fff7deeed95
  | 6, 1 => 0xf7fffffbfbee97fffffaf9e697fffffaf9e695b6fff879e6949249d0514687fffffaf8a087fffffaf8a087fffffaa9e0
  | 6, 2 => 0x9fbefffe7df79db6fffc7df79f9e79f675d79c9249d455578ffffffefdb58ffffffefdb58ffffffeedf58ffffffeedf5
  | 6, 3 => 0xa6dfdbff81f8a49249d5015887ffffffa8a087ffffffa8a09ffffffefdf79ffffffefdf79ffffffefdf79ffffffefdf7
  | 6, 4 => 0xaedfdbffc5fdaf9e79f765ddac9249d5455d8fffffffedb58fffffffedb5f7ffffffbbfaa7ffffffa9f8a7ffffffa9f8
  | 6, 5 => 0xb7fffffff9feb6dfdbffd1feb5b6fffd79feafffffffedfdafffffffedfdafffffffedfdafffffffedfdafdffbffe5fd
  | 6, 6 => 0xc7fffffffea0c7fb6dfffe00c49249d55600bffffffffdffbffffffffdffbedfdbffd5ffbdb6fffd7dffb7fffffff9fe
  | 6, 7 => 0xcfffffffffb5cfffffffffb5cfff7dffff95cffb6dffff15cf9e79f77795cc9249d55715f7fffffffeeac7fffffffea0
  | 6, 8 => 0xdffb6dffff57ddb6fffd7ff7d7ffffffffe6d7ffffffffe6d7fb6dffff46d5b6fffd7fe6cfffffffffb5cfffffffffb5
  | 6, 9 => 0xeffb6dffff5deedfdbffd7fde7fffffffff8e7fffffffff8e7fb6dffff58e6dfdbffd7f8dffffffffff7dffffffffff7
  | 6, 10 => 0xfcd349d5d75ffdb26dd57f5ffc96dbd557fffc92cbd5577ffc9249d5575ffc9249d5575feffffffffffdeffffffffffd
  | 6, 11 => 0xff9e79f777dfff9a69f7775ffe9e59f757dffd9679f577dffcf3cfdddf7ffcf3cfdddf7ffcf3cfdddf7ffedb49d7d75f
  | 6, 12 => 0xffbeffff7ffffdb6fffd7ffffdb6fffd7ffffdb26dfd7f5ffdb26dfd7f5ffc96dbfd57fffc96dbfd57ffff9e79f777df
  | 6, 13 => 0xfffb6dffff5ffffb6dffff5fffffffffffffffdffbfff7fffedfdbffd7fffedfdbffd7fffedb49ffd75ffedb49ffd75f
  | 6, 14 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dffffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 888 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_888 : ∀ i, 768 ≤ i → i < 888 → wireDOK i = true := range_split wjoin_768_864 wcheck_864
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_888 : ∀ i, 0 ≤ i → i < 888 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_888
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 888 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_888 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 888 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 30 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := z4_b0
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
private theorem z5_c23 : span (Z 5) 8 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 744 → Z 5 i = true := span_ok z5_c23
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
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 744 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 744 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 744 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 744 → Z 5 i = true := range_split z5_m3_0 z5_m2_2
private theorem z5 : ∀ i, 0 ≤ i → i < 744 → Z 5 i = true := z5_m4_0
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
private theorem z6_c71 : span (Z 6) 13 2272 = true := by decide +kernel
private theorem z6_b71 : ∀ i, 2272 ≤ i → i < 2285 → Z 6 i = true := span_ok z6_c71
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
private theorem z6_m0_35 : ∀ i, 2240 ≤ i → i < 2285 → Z 6 i = true := range_split z6_b70 z6_b71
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
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2285 → Z 6 i = true := range_split z6_m0_34 z6_m0_35
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2285 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2285 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2285 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 17 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1073 → Z 7 i = true := span_ok z7_c33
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1073 → Z 7 i = true := range_split z7_b32 z7_b33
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
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1073 → Z 7 i = true := range_split z7_m4_0 z7_m0_16
private theorem z7 : ∀ i, 0 ≤ i → i < 1073 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069360058368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069360058368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069360058368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110380__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110380__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744069360058368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744069360058368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110380__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110380__k11

theorem PEqualNP.Outside.V_meta_110380__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427418718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110380__k11.Seven.upper, PEqualNP.Outside.V_meta_110380__k11.Seven.lower⟩
