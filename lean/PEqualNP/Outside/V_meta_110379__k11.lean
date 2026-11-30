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

namespace PEqualNP.Outside.V_meta_110379__k11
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
def goal_63 : Nat := 0xfffffffefac00000fffffffefac00000fffffffefac00000fffffffefac00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 26, 26, 26, 32, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 35, 36, 37, 22, 38, 23, 39, 40, 25, 41, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 25, 49, 22, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 25, 28, 56, 27, 30, 58, 33, 34, 36, 40, 48]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [28724994582576, 21028514567714, 28669446201625, 35249234260004, 23227436638768, 35249234456609, 28678035743766, 35249150567464, 16630467145762, 16583408756764, 35266414323745, 35275004060196, 16583408234521, 16604596868633, 35296395011106, 23227503354148, 21002929578262, 20981454479894, 28725062211880, 16630433784360, 23171887800857, 35274887403044, 23154708197398]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 29
  | 5 => 201
  | 6 => 1312
  | 7 => 857
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd0ddacff483e7abed533b96e836ab60e65596abe16767e7dcd67951bf5b5444b9d36f36b781d212b247365aaffd2246956b62779349127d7638567f73962259721572976c63909b683cec375b332a454acb10ab391cbaaa3885cff43412cc8729cc097529621b712708a1f4178dc01d0c2b2522
  | 5, 0 => 0x527c3262524b7a41515079bc50237a074f29cdb14e7960ca4d2483164cf7c7ac4b1ace2c48ea7d8247c1ad9c479cfdf34770f2ed4632b96f45c76bcc454125be441d294142c7a34d3e400e993d8603e93c4a67903c18c1be3a9e0be7391cbaaa37a54cb23767736c35868685332d0d083031cdf62f5dce4f2ea733af2ea44c8a2e3552b42dcb64b02c5e228527ea021227d7402124ab197323b22b312370322b234ae88e210111c11fcacef91f44884e1f139f521e5a4a631d22e6da1b92ae731a07b8c8179b01cc17259a121646ece41464abbb13ff286312b6d5f21022923e0d1e88e40b60cf19057d282c0565024e0524cb04030086590208b0e300dab939
  | 5, 1 => 0x9d3e45df9a200cc2995b417f9852d82f982687609656ab89964d628a95ba01289512c61a94a5a25393f68c4d92b94ea092b3185392ad938a929164cd901668048f2fc3518bcc6c4d8adb9b8689d5f79a89be0ae4882c50f08811674b84c3d7f683abddce834f4d2c829b53437fba8d6d7dc3f0b57c8b52f67c6182667c222bd977abfcaf775db2327659f05b756e00a474ccd2d37461574b72e0b40a729594b1700d18096f8fa7f16e09517c6bec580f6bb22e536bb11aa46b9ed14d6b9092e869f2b7b86879374f67cb231f66e4f64b63b8dbbf62531cc861bd17e25fd9e9c25f9c73845e56b7345d4c61a45ad56d655a6a6e375a0e48b657bccbeb55fd3b79
  | 5, 2 => 0xf2f2dc26f0e1cb92ef4ebb9feeacbe2aedd4d780ed8bd2fbe8fae465e727e803e3fd90d8e1528627e0cc3a32d875a32ad769ce4bd555d9afd3ffe915d2cf4da6d1c8e103d058891fd02e589ecdfe7545cb812691ca2b2331c9b31561c8a07d03c89c5136c6b16bebc50eb80fc4f4db54c47ea25ec3158424c246a0a6bfbb0626be6ba16ebca9fa71bc218d5abb69e3daba3b69b3b8eb678bb8b53af6b7d063b9b6b07f99b5b801deb574e340b5433d6eb4a7d468b3e6b839b22b215bb0b68054af500badaee0ca41ae850112acf2999babc92b1eab732be0a905a175a8658c70a84ab352a7fa1915a7eeb0fda54ff1dca4b1c2dea26832c3a18fcd8b9fbb9897
  | 5, 3 => 0xfd0ddacffcbe428afc063b9ffbc5cef3fac96b9df8cbb9e9f6ee6c65f5f63b52f2f2f485
  | 6, 0 => 0xc5b24f60c48f4010bed97cd0bc5393f0b1253e10a450ed20a1f104709f35a890990bdb409643866094735c209371a2608d010fd088fc13e087600ac0864c5f2084de90c0846951a082aa6b30808e29207ea3a07076544d3073a1e5806fc084b06e7df0d06c73e9906ac1f1606aa428206a973f706a0f18c065d3d59062d1f0605c1abab05982b660551896404fcf78404acf974046db57b045dd3cc045a31c5041ed5b40413870c03f7a40b03bc4e1f038203d6033d4fa7032c26c10317847202e750dd02a6b9980291f596027955740272ade902620266025e5084025a327d01d1a7a201cfc98501bb348101915bcb015e878b0121f84c01050fb400d2cec2
  | 6, 1 => 0x177c84401768039c17616bc016f4bd9116c82cb9169a44a5168abb4f1682720416764e001642b0ca163fa4f01602441e15f978b815c7d8c515ad4233156585c315231f5a150fb63a1501900414d9ca7014b67c2e147f37e1147ca2171456a98c137f9474133c75d6130ad00412e4520812e25bb9125c166f1252992811f4ee4611e323be11647fb01162bd6b10db8f9d10d8d95310befd2310b445041094c6c3108d6dfb107ccc2b107cabb310583fa810550f1f103572de0f3e842d0f1d4f220e67f23c0e62efad0e403b730e38b01a0dff27980dd920b80dbc86a40d8c2bd40d8980780d3b0df90ce0e7820cd73ee60cb292280cb26ec30ca85cd70c8aade1
  | 6, 2 => 0x259485e1257bfd9a254d7c21254a09ad24f23b822418bf8f241148c523c3623923b7c92e23844d182349fb55233463e322ed074d228e2dfd227d76022251ff682244764d2226ea7e22094a8b220256a921ad412121971085215bed4a20f75b5a20f4f61620ee334f20e6c00d209e212c208757682012dee1200fae582001fb171ffca32d1f87832b1f5043851f1208151f01a0ae1eac8e6b1ea91a451e9138521e87e4731de9dcf51ddd8be21d8298bc1d5b138f1c37c9811b47799c1b2ebe321aef955f1ab036231a7543dd19ffae0b19f39cb519dd43561980755219801457195ba19d19030d8418f7901a18cdf4fa18ba1e4518a570001802fc4917a4fc3a
  | 6, 3 => 0x31f9685531edca9031e189b731c5e2713174cb8a316f0b9b31445117312ed1bd30cf848730cbe07c30a56afb309c702a3093d18330843acc306914e63062ea18305a5ddd3058c0652fd38c0e2f96e0272f085c782eedae812ec403f42e672da42e63948d2e61a2d32e5ce8c32df5eb342db4485a2d7c29712d7c113b2d1d0b902d15b2c82cdd53ec2c6fcbe02c534b512c1706cb2bc607db2bb2bc452ba593ef2b9218bf2b2d316e2b023bcf2abb43152a5da1ce29faa0ef29f7843a29e98c4a29b13d062986c81e295f83b3293ab390291e187f28b2c6c828a600a228a4c6e32875243727b7198727552c0a271c0af926680f99264d853d262c23dc25fc6063
  | 6, 4 => 0x3eeb2bb73e2197f13e19c86e3e1787fc3ddade863d8603e93d192f863d0964093c9b23ae3c998df33c97f3253c56390a3c18c1be3c0eb80e3b8239633b1828e53b1789a53b14591c3ae911df3ae7d0a73aa2436439efcfc439d5d0ac396315143957c87e39506fb6390eec2f3882791f382840ff381b167137fd586237f3088337866f11372947ae370d76eb36fb740936a75b373687f2d8367ff6ad3649c63935bd60913575707e355c5a4935561907355085cb353ea5f8352d5a7834ecdbd4349cce1f34477e943436bc4c33bb875633b14036339ae0f8337d025e3334e2be333277b3332e550833292e07331d4d4f32e485a0326f47aa326b7eba321213ce
  | 6, 5 => 0x4ce105324cc381784c90df3d4c41a5474b6a24814b1234654aef72714ae52d904ac21dcb4ac096314a3793cc49d4a19249aa6efd497971f749109226490a157348dc2ce348d2b0134866a60f47e8a62f47abf32c47a6b22747a4be29477548e04773439a476781d14737352d46c276fb469a7725468fb748466710ac4656d15945aa01d4455665ca454125be44a77b0d446fe93d4454dee843d99d0543ce69ec43c9bef143c9b7c643bb798643a44fc643984462438bde80438696ef42261df341f6af72419aab8e417e354b4158260c411f391140e4399240af2504409e540e40998d9240462a80401611e03fa6ae2d3f6dc2573f658c073f4d2ac13f349da0
  | 6, 6 => 0x598f40cb598d61895948ee2a592e0344592bda1e59261f81591c32c058fd43c25890fe3357c399c457701574576df88e56cf1f1956bf06615694a49256934c7f5672fa2756301aa355e00d4b55d8b48355d024dc55b487765545d1d3550abdec54dbb4e454d31b0054b5fefb549a0f15546fa0ed5448f6175415a57f53d9e84552f41fe152f0d9d752e5fe1d52d83cd95295d8ff5290449e52816c535257248351fdb54b51e7ed3f51d9883e51c85018518c985251554ac751042cd050f19bae50d2440450a658f4502fe9644fa8ae874fa780704f73099e4f6cd6a04f5a5bb44ed1996f4ea95e284e11a42f4dd467a74d9404604d6d785c4d5425494d4ed818
  | 6, 7 => 0x679aee0e671e27a766709f9166515f766632b3ca65de2bf365c3b997659bd5856581a161657d22846564cbee655af4e06518378f64e4416864cf16496498cad7649790ec648dba3964506ced6403955063a95cdc63767e4c6361f6766343286f62fb132762d7517862d0424562c9ab5c62ab791062697a546205dfe961cb900d615ffae861313ef8612fbfda60cd62da60bdcb9f604a91e86023d3335ff46bb55fce5da45fc9a70c5fc5857d5fbd69ea5fb4ab965f98a71c5f634dc05f6056255f5e014b5eae62c05e1deb845dc0b3195d06d9565c6f92b05b8cab0a5b6021595b2f8bbf5ad56d655abdb0d15a9fccc95a9474c25a82c92059f427ff599f16e6
  | 6, 8 => 0x756cde63750ac3d8750a9f4874fd5d9b749da263741b0b3473ce6cb2737be10372e4e7ad72b5b260727e8ec57244a252722597be7206a3bd715b5fcd713f41d670be493a7094e4687094df4c7071a95d702a03d16ffa79d46fde726c6fbd6a8e6fbb97076f9c06236f8047b06eeef0fd6ee778c46ebd60ee6ea7c7856e75901b6e67fb316ddd8f946db1567c6d07e3fc6cff71ca6c8919b36c73f9c46c6352d66c0d15956c08eb346be2a0816bb22c416ba3feaf6b999e6d6b8e682c6b50fa1b6b2ad8b66aed17256ae61b7a6a9ec9ab6a937e0a6a7784b66a5b304c69e439ed699eb8cf695fe4d2692ce4c468f336c768d60ea468345c08681424566806c501
  | 6, 9 => 0x81831c85813201a18115ff0681029ce3808bda1d8082700e804f83a1803226f5802683fb800518a67fd69ac67f9264fd7f33bddd7f137b2e7f051f1e7eff31c87dc3f0b57d92c6597d36d36a7d2293997ca64ce07c6e8e9e7c696c817c25af6a7c0129ff7beb928d7b6ccb7a7ae098ff7a3223ef7a2ddffc7a0d9b9679fd4a7279da817f79cbbf4879baccb2799a99557995a453792834457920f92c79134aa078ef740f78eaae9c788e6d497875334a783cdd637810c32377c33c6177b4fdfc7791cc427730f7cf771adf507713dfa776ed538b76bfe6e576a06804767f7a397636d3ad7630cf677617859875f1962675c9bd8f75b293c875a54467758349f8
  | 6, 10 => 0x8cc53a928c6bdf208c66b7398c22ca0a8bf354c18bebacde8bcca44d8bc594428b4211188b0dc3298b0d9f6e8af27ac28af03ffe8ae92c2b8acbe0828a90f3578a25b51b89e2b31789dcb9ce89d915ed89b7e9ab897f8acf8931e2d48921a23c88d341da88a54dd58847cad287f77c9c87d5f9cb87b8966b87b7621e878245b787613c02875f26c0875c9fc486f4177c86ee53f286a7e4e286422742861b18348601ba9685d58be585b2a79685a6dfa285972e5d8587a68e856d330184d4a58184bd147584a4658f84941dc1846abfbb8459391a8441b93e8431f08b83db0d0e83cd53da833ea17782e5648582b1dc98829b53438252a6c481e036f78188e41a
  | 6, 11 => 0x993a2a08986816489838bfd697f5104797af4afb9758a7fa973574c89728d2d09716d45f970528f3969ade58967d50c896731662962ced2c9629fe669569885d952f0602952d84f8949861fc94649efa945f04c8945ed8439450bc04944c28d993fa387993a3241d938889679387f3139383c3909333da5b932a29bb931e785192f8097f92e4f89e92e3794a92b72fbd9294944c924d9c75923b4d4391e499f591d02bb99193c3f3913376dd90e8430a90975a2a901f394190057e1c8fd048e28f73b8408f3df72d8ef934e88ee7445a8ebfe1518ebfbe578e5fd7478e03bf888dd4abe98db529bc8d7d9de38d5a8a078d50bbf48d2560e58d1d29358d162bd9
  | 6, 12 => 0xa64477d6a6402e78a5e78c65a5894032a5860be7a52d92a2a42185e1a3fa4c05a3d3b762a38efe62a37fa95fa34e9104a2f7c798a2845312a28133fda26832c3a258083ca210f606a188d53da16185b5a14033bda137312ea116c3ada0c89a53a055e729a05598a7a04686a9a03288e2a01af7619f90bdbe9f5d440c9f550afc9f4a8e769f1280a39ed1fe9e9eb7a3689eb5cfe19e7a808a9e687bc49dc48abe9dc023059dae36a09d7d37fe9d6fc8f59d67e5cf9d1529409cee21cd9cd7c86e9ccb56669c64f7779c3e1d799c3ad3189be5e6819b542e659b3834b99b0878569a91fdfd9a6f9d909a11fa269a0dccab99e054549970388c9941429c993d5a91
  | 6, 13 => 0xb298777bb1acf4cfb18b9d34b184f7d2b13bb3ffb1072594b0a4597bb099040ab0651da6b04949e8b043c4f8b01037e0b00917f5aff6ec09af3504c1aee7049faebf4213ae8c9dd7ae577b6aae2a8a69adeb0c9dadd15b64ada1eb12ad5e3b4dad3404dbacf202e9accb79afac9a9a26ac905595ac40f360ac230071abe003ababa6a522aba085baab6263abab51a163ab32ee62ab0c0567aacf6b57aac1c22eaabbbd70aa594d6daa4d5ccaa9f65c2ca9f38682a9d900c1a9ca3cd4a93f0c6fa8f6e57ba8e2e7aba8b72938a88a08e4a8860ce2a7d3d12aa7b51e29a791a954a7876473a7402b2ea719dc19a70a5da0a6f02346a6d91a4fa6cf8c91a688a08a
  | 6, 14 => 0xbe6944fcbe5dab0fbe521a44be4b8b82be4b7f02be251f1ebe214416bdd1f6bdbd9f050dbd539bc1bd50df20bd1e8435bd02ac46bcfbb864bce07baabccebb4cbc71a72fbc4af4cebc03baedbb5099a3bb1e73e5bb1d02e4bb13f43abb0c409cbaeee8e9baed8d9bbae4a408bae1668cbab32979baa96c26ba07fc03b9f80dc2b99d6e0db8d98466b8b723fbb8ad7f39b8991715b8749894b8509e1fb7ed4b8fb7d870d8b755253db74203acb7355940b7055a36b6d032a5b6b180fcb6689921b5c26ed5b587f407b5664f79b53933beb5058be7b4a9ac4fb489f784b45cd7a1b4124c57b3a3c63eb38e569bb3487eb5b33b6ccfb2e55436b2d771ebb2ac420d
  | 6, 15 => 0xcc9b7c2ecc6d8373cc679555cc5fb16fcbdf713acbd0e412cb6d6a53cac03323cabd5f0acaaf2155ca9f4341ca7fc677ca7cc2d8ca6dc8b2ca0f04f8ca067629c9d7e03fc9189a62c90bced1c8f46d55c8d6c0e0c8ce6585c861adecc85313d9c828ca87c7b194f6c7af3e81c76f8becc71c2625c6f8458ac6afe9e5c69134bfc65fd4c7c606effbc596a774c5938cacc592b5b5c5769d1cc54c2219c520eeb2c50fd29fc4f8b4ddc4bce472c48f42f4c4573584c444b9b7c4300942c39bbec2c396b020c2d4eaadc290f99bc26fd132c1db7b48c184527ac183ea12c10baab8c05ef8b4c003e921bfe4b16abfd040cabfcef5f8bf818b26bf2b98dbbf2582a5
  | 6, 16 => 0xd7766248d775e161d775d268d6e942bbd6e4235ad6c76f17d694bbb3d6322a42d62dfe99d62b9a69d610eb60d5c70b38d5becfc7d5b4b278d5b44207d59ba580d5620d4dd5218509d4fd6b31d4c4e817d48eede0d433ae71d3dd6a0ad3ca4879d3b30d2cd3988779d38a77c7d36b7282d32a68ddd3127c27d3011eefd2b9bc7bd28e64c0d28779c3d27b0670d2534c70d1d895e8d1961a81d18f7564d159b388d1348cf6d12f3652d123383dd1194668d0a846a0d069b8bfd046bf35d0169b68d0147dcfd00ca78ecf7e45bacf3c2a5fcf257720cefd3637cea0ddaece5ac5afce0cb97dcdfd96b0cd573a87cd4d26edcd2a7667ccc8eefcccbbfb4bcca86f7a
  | 6, 17 => 0xe14a12a0e11ef245e1091038e07e4a0ce077b685e062e5d9e0580566e047c9dbe03dd0ede0015e6edfe28320dfcf2644dfb2d70adf460299df31e557df0a453fdf076dcfdea24debde0dba0fde02778addb835e9dd98e92ddd8be815dd2e1100dd22b037dcde9eaedcc9f9a2dc8c2deedc7cf433dc711ea0dc6cf637dc68c8a8dc331ca6dc181b07dc078996dbf491e5dbd5f4c0db8c67d2db8b834bdb6c606cda5e0d86da52e58cda45ffc3d9fc28ebd9f7de8ad9e9be6fd9e8e44cd9c9a431d960ce75d8f6c28dd8d3399bd8b54c6dd8af0c8ed88dc970d884918bd833f3e3d801cf71d7ecf578d7d8b0b6d7b1e63cd7a547b1d794942dd7948569d7884408
  | 6, 18 => 0xecf755e7ecf0a546ece57c22ece3ed54ecc0297eecb5b2dcec993de7ec73285eec2b8227ebedbbdfebeb0905ebe02e10ebc46f2ceb735b7feb6d7619eb2ee120ea94fe4aea18acbfea04092de9ffccc4e9dd9ea4e9bf6018e952b5fae9425945e924f584e908ee1ce8ac5fd4e866da17e80aded4e7934fefe7859d7ae754bd06e74fbb2ce727880ee6f997ece6f60d7fe6ae5d5de6a3e1f4e692b722e68ebaf6e689cb6ce5f3e386e5d8f9e1e5c296c6e598f35be55cd9d3e546899ce50916fee5006501e4c5bc9de3451700e3120e08e307ecace2d9da18e2732dc8e25fbd7fe257233ae235a5a9e228a9fbe21c3aa4e1c8b963e19ee6d7e1933521e16d968b
  | 6, 19 => 0xfab00132fa5c7d51fa4e3850fa407ab6f9ba6bfdf97d1e85f979ff51f8e35ce1f8ce71c0f821d21ff813c818f7e8d76ff7759eb3f7531661f719df12f6f17fddf6e2eb91f6d32e34f6cbef38f6846db8f6561caff61e1f9cf61a6ac5f5ee19f6f55a79e4f52c5680f5170febf503743ff50128d5f500f331f497472af48d1ed8f486daccf3c398d9f3ac8a1cf38566fef38193bef373afa4f32330cff2ef1263f2ecd598f26d34e9f219efbff1e236d8f16f0b5cf14e8a58f118a607f037184ef021fbecf0026914efeea7d8efeca372efcc3f19efbb2d48ef924ed6ef4a1d3aef370ff6ef333455eec1b166eeacb159ee1e5f4eee086729edddfa9aed9a5f50
  | 6, 20 => 0xffef6679ffcd5bcdffbed04cffa9ec47ff995fd2ff6cf4caff63f199ff62afe9ff3d6da5fee8feb7febdea76fe97aeb1fe675092fe1b79eefe08e54afdff2131fdc28486fd54fe89fd1c9fadfd0636a6fcf7cf8afceb2aa6fc9d3e49fc7ac8b7fc662db1fc606629fc194883fb7326b3fb05d875faefb676fac1ce00fab7042c
  | 7, 0 => 0x12718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a31064562710550f1f0f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cd73ee60cb26ec30c6db15d0c623d2a0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee07fa652907ca88f707b7d8dc072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff022cc5a50143c50100fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x24fc49b024de89592458c7552452cdc42427675d241d4e53241544ca241148c523625cbf233e2fb2232a2f91228477082264100421bd913e216e0155216351582151742e20c46e74209774912061d50f20426ff6203d2ca4203c839220349f492012dee1200fae581fe5ed231fd30aa21face0891e3fc1051e268b4a1dc4750a1d96888e1cbeb3591ca116c71c4d369a1babc2941b75ba961b4ac7711abf489a1ab8ea191a8c5d501a3cac2519ffae0b19421b8b18fbccf41872376217e6a14b17a1d4e0177ca58616f4bd9116be2ba416a993be1660a9ab157dfcbb14ba5037148099ea14791392145da40e1418f1d313d2224a13b45aae137a88fd1318f672
  | 7, 2 => 0x3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d32dbd39832d852ca328c7aad3237c4543222731331fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065304e092f30426352302f7f702ff722cb2f7ab1342eec600d2eb078632e672da42e5ce8c32e33539c2da2f9af2d15b2c82cec9af42c7a8afd2bcf76f72b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a55b8a429a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867271c0af926e9630d26c4925a269d98d625f1c52f25277898
  | 7, 3 => 0x47cd49bb47b89e9c4769b00847262b3a46e268c946aad186468a39f045dd3277455ae285453eb0fa45315ed044a77b0d445a49b8443626984421c37643839dd5437ad2c44318d0d442d74538425f623e42261df341d1bbf641b38e97416bc30e40cf7f4240cad1fc40a16cae405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c97f3253c87552c3bca0a203bb48dc83b77dcfe3b4b41b53b2b78583ae7d0a73aca590b3a46a2a239a0948539084ce838ed93633882791f385989453800e7bd37f376e3373fe0343728610b3726a6e335ee7aef35c14f9935a0434c35847f2a
  | 7, 4 => 0x5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3598f40cb58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d53b866f551f3fa1b51cf165451940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe95004196a4fed32064f161cee4e0334ef4e0075444dbd02604cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254a9d762e4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe
  | 7, 5 => 0x717442d67147ddb07094e468709395f4704d82d86fde726c6fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716d15c5bb6c1b06786bd916aa6b528ff76b51130e6a7a24be6a4240da6a108697698ccbd569312ed5672bcafc6645b3a565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62ab7910626c9aee6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f634dc05ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485cb94f8c5c9d32895c64ad2c
  | 7, 6 => 0x84b43a9184a986b684941f588402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b819149778115ff06804f83a1804e352d800c08e37ed86a567ec4ae837eae52a37e584d187df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b6ccb7a7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b922179257756790f0c3278ed8fab78e5caf77826769478247a4177c869c377bc7acf77a4d5ec7733446677161f9975a50a60758f91987580196f753e177d73c9d6b47333f1ae72b5b2607246ca777220167d720dae277202970771c040997189da48
  | 7, 7 => 0x98c0fff498995e8e98758bd3983672d6978f8c23977fb57d9716e5d696d76d9f96a2744c960124e295fd81019526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df019274261d922d4f2d9224dfdb90ec1f3a904ea41b900c538b8f8d75078f8d1c798ee8e5178ebfbe578e2d73338dc45a808d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8c0f4c408b5ee6068b5e8acf8af4ea4189b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd5884a1a7e87f77c9c879233e587271649871cce66868fea9e8654e00085a4aeb38583242f856d3301856bdd2585678de28533794e851cbea0850f19b0
  | 7, 8 => 0xadbee75dad4c29b9acfc9db3acfa5fb3abd1ce00abadfb45aba085baaaca9169aab824efaaa2ac27a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada5e78c65a5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fa82ea49f58456f9f47bbb29e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d1529409cec116c9cd7c86e9cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69ab8b7ce9a8677eb99eeea2499e0545499a208f7997ef51b9949cbf9993a2a0899330d2b
  | 7, 9 => 0xc167c752c11f18b5c0913df2c09048bdc0804dacc0579f48c003e921bf8b44f0bf1e0518be855e35be713df6bdffebbcbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc7ede10bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4bb0c409cbaf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7b81514b7760c77b7604e59b74b3e38b74203acb6c4d658b5eea7e8b53e2772b511a1d5b43a8cbdb4368c92b3f83c3eb38e569bb32ec8b4b193d19cb151fdb6b0d55eebb01eb719b01037e0afa94676af2e2725aec04cbbae9f33ceae8c9dd7ae7dab5f
  | 7, 10 => 0xd37a265ed3460116d2cbfd42d29d4c98d2869fc0d1fce127d1f178f1d1e29dcad1961a81d14559c6d0028e09cffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cc576b08cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9f4341ca821623ca6dc8b2ca472c2aca3c7572c927175ac9202378c8f26b4cc85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec488a302c4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c18aba8d
  | 7, 11 => 0xe3b8f07de36a6108e3451700e334c597e27d7739e26bf825e235a5a9e2355674e21f8cf5e1933521e17d8ef4e173b94ee16a1d4de15485dbe1470e65e1077c27e062e5d9e0015e6edeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d57aeb5ed541c232d5067746d4a036c4d3c8b82f
  | 7, 12 => 0xf78bea83f76d0a1af6a2d07af672b767f62e76c6f566c459f5013eedf50128d5f48b452bf42f49e8f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf0ac8b34f050fcfcf03126f1f002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed7d2d17ed66da21ec993de7ec8750edec2f8c84ebfb57f7ebedbbdfeae4bbcbeaddbe6fea18acbfe9bd5441e98d26d8e924edcee909a3aee8f85e2ae8e3d4aae8937318e7934fefe766eb92e6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0f
  | 7, 13 => 0xffbd0a64ff7b92f2ff63f199fe675092fd54fe89fd53b015fd2be6b5fcf7cf8afc7ac8b7fc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xaaaa0000aaaa0000555555555555000055550000ffff00005555000055550000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f
  | 0, 3 => 0xffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa
  | 0, 4 => 0x330033003f003f0033003300330033000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 5 => 0xaa00aa00aa00aa00550055555555550055005500ff00ff0055005500550055003f003f003f003f003333330033333300330033333333330033003300ff00ff
  | 0, 6 => 0xff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa
  | 0, 7 => 0xffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00000000
  | 0, 8 => 0x505050555555555050505050f0f0f0f05050505050f050f050505050505050503330333033303330303030333333333030303030f0f0f0f0303030303030303
  | 0, 9 => 0xc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555050f050f050f050f0505555505055555
  | 0, 10 => 0xf0f0f0f0f0f00000f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0ccccccccc
  | 0, 11 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0f0f0f
  | 0, 12 => 0x2a2a2a2a2a2a2a2a22222222aaaaaaaa222222222222222215151515151515151133113311331133111111115555555511111111333333331111111111111111
  | 0, 13 => 0x3333333330303030333333330000000033330000ffff0000333300003333000033003300ff00ff00330033003300330030303030f0f0f0f03030303030303030
  | 0, 14 => 0x3333ffff3333ffff3333cccc3333cccc33333333ffffffff33333333cccccccc333333333f3f3f3f333333333333ffff33333333333333333333333333330000
  | 0, 15 => 0x44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3f003f003f003f003c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377
  | 1, 0 => 0x55550000ffff0000555500005555000055005500ff00ff00550055005500550050f050f050f050f050505050f0f0f0f0505050505050505044cc44cc44cc44cc
  | 1, 1 => 0x55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555500000000
  | 1, 2 => 0x66666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa
  | 1, 3 => 0x8a8a8a8a8a8a8a8a88cc88cc88cc88cc888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 4 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0009999999999999999
  | 1, 5 => 0xaaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000
  | 1, 6 => 0xaaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa000000000000
  | 1, 7 => 0xaaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaa00aaaaaa00
  | 1, 8 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 9 => 0xaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaaaffaaff
  | 1, 10 => 0xafafafafafafafafafafafaf0f0f0f0faf0faf0faf0faf0faaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaee
  | 1, 11 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bb33bb33bb33bb33bb00bb00bb00bb00babababababababa
  | 1, 12 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0
  | 1, 13 => 0xcccc00cccccc00cccccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000
  | 1, 14 => 0xcccccccc00cc00cccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0c
  | 1, 15 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000cccccccc88888888cccccccc33333333
  | 2, 0 => 0xccccccccffffffffccccccccffccffcccccccccccfcfcfcfccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 1 => 0xcececececececececcffccffccffccffccffccff00ff00ffccccffffccccffffccccffff0000ffffccccffccccccffccccccfcfcccccfcfccccceeeecccceeee
  | 2, 2 => 0xdddddddd55555555ddccddccddccddccd5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccccfcccfcccfcccfcc
  | 2, 3 => 0xececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 4 => 0xeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ecececececececec
  | 2, 5 => 0xeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaa
  | 2, 6 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeecceecc
  | 2, 7 => 0xf0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f05050f0f05050f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000
  | 2, 8 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000
  | 2, 9 => 0xf0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 2, 10 => 0xf3f3f3f333333333f333f333f333f333f2f2f2f2f2f2f2f2f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fff0
  | 2, 11 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3
  | 2, 12 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00
  | 2, 13 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf2faf2faf2faf2faf0fafafaf0fafa
  | 2, 14 => 0xfafafafafaf0f0f0fafafafafaaafaaafafafafafa00fa00fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaaafafafaaa
  | 2, 15 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0
  | 3, 0 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfccc
  | 3, 1 => 0xfefefefeccccccccfefefefeaaaaaaaafeccfeccfeccfeccfcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 2 => 0xff003300ff003300ff000f00ff000f00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefefafafafafefefefef0f0f0f0
  | 3, 3 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff005500ff005500
  | 3, 4 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000
  | 3, 5 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ffccff00ffccff00ffaaff00ffaaff00ff00ffffffff
  | 3, 6 => 0xff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555ff44ff44ff44ff44ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 3, 7 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88
  | 3, 8 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 9 => 0xffccff00ff00ff00ffccfcccffccfcccffcceeccffcceeccffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc4ffc4ffc4ffc4ffc0ffccffc0ffcc
  | 3, 10 => 0xffccffccffc0ff00ffccffccff00ff00ffccffccfcccfcccffccffccf0c0f0c0ffccffcceecceeccffccffccccccccccffccffcc00000000ffccff00ffccff00
  | 3, 11 => 0xffeeffeeff00ff00ffeeffeeccccccccffeeffeeaaaaaaaaffccffccffccffccffccffccffccff00ffccffccffccccccffccffccffcc0000ffccffccffc0ffc0
  | 3, 12 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffccffcc
  | 3, 13 => 0xfffafffafafafafafffafffaf0f0f0f0fffafffaaaaaaaaafff0fff0fff0fff0fff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0f0f0f0f0
  | 3, 14 => 0xffff000000000000fffcfffcfffcfffcfffcfffcffccffccfffcfffcff00ff00fffcfffcf0f0f0f0fffcfffcccccccccfffafffafffafffafffafffaff00ff00
  | 3, 15 => 0xffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffff
  | 4, 0 => 0xffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000
  | 4, 1 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff8888ffff0000ffff5555ffff5555ffff555555555555
  | 4, 2 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaaaaaaaaaffffaaaa00000000
  | 4, 3 => 0xffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccffccccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00
  | 4, 4 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffff0000
  | 4, 5 => 0xfffffcfcffff0000fffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafaffff0000fffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaa
  | 4, 6 => 0xffffffaaffff0000ffffffaaff00ff00ffffffaaaaaaaaaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 4, 7 => 0xfffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccffff0000ffffffccffccffccffffffccff00ff00ffffffccccccccccffffffaaffffffaa
  | 4, 8 => 0xffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00
  | 4, 9 => 0xffffffffc0c00000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555
  | 4, 10 => 0xfffffffff0c0f0c0fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 4, 11 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffa00fa00fffffffff0f0f0f0fffffffff0f00000
  | 4, 12 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x90e0076191490dd85f0204932137714b490e0071d91490e1c71d7c490e0077168490e005e026490e0076044490e0077178490dc85f020490e0072444490e00781784801dc5e00a490e0077045490e137716749421c6997c4
  | 4, 0, 1 => 0x90e007617c490e0075d7c4801d85f00a490e0078167490e007257c490ddc5a020490dff7717c490e007217c490e005f027490e005a426490ddc5e020490e0077177490e00771694
  | 5, 0, 0 => 0x243801dc52cc15002438014b31827500243801ec77164500243801a65e071500243801c35e103500243801a6644fb5002628ca1152d03593243801e17714b600243801c75f071500258801a6624c6500243801c752d2d500243801d852c8b500243801a640ca5500243801a640c955002006754b40cc6500243801e052ca95
  | 5, 0, 1 => 0x243801e052cbf5002007714b2fc0a50020071d7c40c0a500243801a65e1305002438014b31879500243801dc594c650024384da659d0350024f801a6630c6500243801c95714b5002436994b40cb5500243801a652c975002438013540cc6500243801a652ca0500258801ea40cc6500243801c852cc650024377167318205
  | 5, 0, 2 => 0x243801c952cc650025d801e840cc65002436994b40c90500243801dc52cbf500243801a65f0e1500243801c75f1035002437fddc52cc650000090e0077178400243801e9770c6500243801dc5f0ec5002006997840c0a500243801a640c4550024384ddc52ca9500243801e67717c50025d801c152d03500243801a65f0e55
  | 5, 0, 3 => 0x243801a65f0fe500243801d752cc65002436554b40cc6596243801dc6997c6002436994b31876500243801ec7317c50024b801dc52cc6500243801dc59c8b5002007614b3180a500243801033185e500250801a65f0f6500243801d85f14b500259899a6624c6500243801dc5f0af500243801b65f103500243801a65e1035
  | 5, 0, 4 => 0x250871a652cc65002437714b2a8205002438017c40c2b596a43801f152d03600252801a6628c65002436993b40cc6500243801d852d2f5002006994b318745002438014b2fc265001a652d0331821500243801d85f103500243801d852cc6500259899ea40cc6500243801dc2fc5850024352d033183e500253871a6628c65
  | 5, 0, 5 => 0x25e8cdc152d03500243801d8318585002006994b40c8e500243801ec6357c500243801c76497c500243801a65a1035002007b1dc5f00a500243801a65a4715002628961a698c6594243801dc6997c6002006997c3ec0a500243801dc5d54b500243801ec750c6500243801c76311d500243801dc52cbe500243801dc318495
  | 5, 0, 6 => 0x243801dc5f16750025e8cde840cc6500243801c459d26500243801c740c445002438760071d7c50026190e007717c500243801eb5f103500243801dc59cb9500243801dc5e14b50025e90e0077178500243801ec7717c50024c84da652d03500243801a65f0fb500243801ec6017c500243801a639444500243801c76317c5
  | 5, 0, 7 => 0x243801c75f131500243801dc5e0bf500243801dc5e103500243801d65f0e0500243801d46997c50024d801c352d035002437214b31820500243801d86997c500243801dc52c8d500243801a65f0fa500243801dc7116750024e84dc352d03500243801c7628c6500200771673180a500243801dc52cac500243801e27717c5
  | 5, 0, 8 => 0x2006994b3e0c650025990e007617c500243801dc5d0a9500243801e177167595e43801dc6997c6001f86994b40cc65002438014b3a8c6500243801dc5f023500243801a6390c6500243801c75f0f6500243801d85f0c6500243801d85f0fb500243801ec5f026500243801dc59cc6500243801a65a503500243801ec7716c5
  | 5, 0, 9 => 0x2436997840c20500243801dc574c6500243801a65dd03500243801a6644e0500243801e47717c500243801dc59d3150025e8019c5e1035002628ca2540cc65002437714b2fc20500243871a65f0e05002436997c3842050024371d7c40c205002438014b2b026500243801d8628c650024b801c452d0350020052d033183c5
  | 5, 0, 10 => 0x243801dc69978500243801ec7704450024f801a65f103500243801c55f103500243801a63ec44500243871c752cc6500243801a659d2e500243801dc71d7c500255801ec40cc6500259801d8504c6500243801a63187b500243852007716750024380167318265002006994b40cbb5002438017840c3a500243801dc6e97c5
  | 5, 0, 11 => 0x2438014b40c92500243801dc6097c500243801dc52caa500243801c952c8b500243801ec5d5035002436996840c205002437fda65f1035002436994b3c4c6500243801dc5e0c65002438014b40cad50024c801dc52cb9500243801b269969500243699033185c595e43801f6698c66002437614b31820500243801c359d035
  | 5, 0, 12 => 0x90e007617c4002006994240cc6500243801ec771635002437b1dc5f0205002438017c3ec3a500243801a65f0735002436997c3ec20500243801ec60163500200699033185a5
  | 6, 0, 0 => 0x243801a65d0c61c580090e007716740cc660024690e006997c40d80090e007b14b318266002438017c40ce00e980090e00749c16994b600259892006990331980098200745a652cc660024e801a652cb91c580090ddc52ce931820600243905a652d0331980090e00698f031858600243851a652cb11c580090da65f13940c20600243801c35d1033198008014b40cc60e80a6
  | 6, 0, 1 => 0x243801c752cf631980093243801dc52cc6697a5990e007b103319c0090e005f13940c3a600243801ec58d3440d80090e0069903354c6600253801a652d2d3d980090e007719a52cc6600243801a652d2e22d80094e43871a652cc6600243801a652d0336180090e006997c52d26600243801a640cd631980090e00769a652cc660024386a00698c616180090e007614b3ecc66
  | 6, 0, 2 => 0x2438e6006994b31980090e006994b36cc6600243801ec6996340d80090e006991440cc66002437b1a65f10308180090e006994b40cd06002006994b498c602980097a006714b40cc66002438014b40ce331980090e00699805f14b600243801d652d0331980093a006997152d03600243801a652cc614180090e006990330858600243801a65f13740d80090e007714b318236
  | 6, 0, 3 => 0x243801a652d1622d80090da65f15240c20600243846006994b1c580090e007b17c40c3a6002438019752d03319800801a66014b3180a60024384da652d03309a43801a6630e031871795e43801dc6994b319c0090e006997c40c4b6002628c9f752d0331980090e006998a3b8c6600243801a652d0334980090e006997f52cc6600243801cc698c616180090e007c14b40cc66
  | 6, 0, 4 => 0x2438d1dc6514b31980090e0078da640cc66002438014b40cd931980090e3452d033183f600243801a652d0319180090e0052d033502f6002437f1a65f14b40d80090e006995c40c446002436997c40ca408180090e0070d4b40c8b600243801a652d2840d80090e00771a65f14b600243801a65f1031f580090da652d033182060025990e007614b31980090e00749a6318586
  | 6, 0, 5 => 0x243801a652d0333580090e005f1032903a600243801a640cc620d80094e00745a652cc6600243871a65f14b40d80090e00781a652cc6600243801a652d1b40d80090e006994b43cc66002438014b40cc60e980090e007b1a040cc6690e007714b318a922dc00801c452d032a40a600200771a652cc6029a5d90e007714b40cc67002438d1fd52d0331980090e006994b22c716
  | 6, 0, 6 => 0x243801a352d0331980090e007114b40ca7600243801b16994b31980090e006996452d03600243815a640cc615180090e00771a65f139600243801a652d03135800871a652d033180a600243871a652ce031980090da652ce13182060024371d4b40cc608180096643899a640cc6600243801a66354b31980090e2b6997c52d03600243825a652d0321980090e00771a65f0e06
  | 6, 0, 7 => 0x259899a65050331980090e33749a652cc66002006997252d0302980090e006994b498c6600243839a652d0331980090da65b14b40c20600243801a66454b40d80090e007a1d2698c6690e006994b40cc6251c0090e006996340c586002437714b3183a08180090da65f103160206002438f1a652d0331980098a117dda652d03600243801a252cc61c580090e006994b444c66
  | 6, 0, 8 => 0x243801a6318580c580090e006994b2fc716002438016c52d030e980090e006998052cc66002438013a40cc60e980090e005f1031603a600243851a652d0330980069903318580800a60025e801c16714b40d80090e0077194318586002627dda652d0322d80090e0070d4b40cbf600243801dc6b54b319800922006994b40c88600243801e47714b31980090dec4d103318206
  | 6, 0, 9 => 0x243801a552d03319800989f76894b40cc66002436b1a652d0331980090dc16994b40c20600243855a652d033198008ca0052d033180a600243801a65f17440d80090e006514b31826600243801dc6c94b31980090e007a98952cc6690e006998a40cc61c5c0090e00771ba52cc660020040cc61603a02980090e408014b40cc6600243801ec771a65f180090e328017c52d036
  | 6, 0, 10 => 0x243801a65f103289800801a65d1033180a600243801c45814b40d80090e007119e52d0360025290e1d6994b31980090e2c6996a52d03600243801a65250331980090e136994b40cb16002437f1a652d0331980090e006994b490c6600243801dc6997c291800851a652d032c40a6002438014b40cc614d80090e007114b40ca9600243801dc6994b31980090e0c6994b40cc66
  | 6, 0, 11 => 0x2438ada652d0331980090e00785a652cae6002436a54b40cc608180094e006997c52cf6600243801ec6013431980098a43895a640cc6600243871a652d0331980090e006994b31829600243801a652cf222d80097a006710331858600243801d652cee31980090e007590331858600243801c152d030e980090e0076da652cc6600243801a65990331980090e0069903318356
  | 6, 0, 12 => 0x243801a652d032d180090e00699473fcc6600243801dc6997c16180090da640cc616020600243801dc52d2131980090e0070d4b4b8c66002438994b40cc60e980090e006997c3ecc6600243801a652cdc19580090da659d0331820600243801a65f10317580090e006997252d03600243801dc71d4b319800801a652d0332805600243801a652d0330580090e0052c8b0e8316
  | 6, 0, 13 => 0x24380103318580e9800801dc698c61600a6002438d19452d0322d80090e006994b4c0bf600243801a652d0318980090e007154b40cc6600243801ec5f16040d80090e006988b1c4586002438016740cc60e9800846006994b40c0a600243801ec7713431980098a43869a652cc6600243801a652cc610980095a43801ec40cc6600243801dc6996c52d800801a653503318076
  | 6, 0, 14 => 0x243801a651d0330980090e146994b40cb1696243801ec69903319c0096643801a65f0fb60025e801e752d0331980090e006997c52c26600243801a65c93940d80090e328014b40cc66002438014b40cc60ed80097a336714b40cc66002006994b40c8b02980093e006994b40cc6600243801ec4c90331980090e007b1dc5f0c660025e801e86710331980090e006990f318586
  | 6, 0, 15 => 0x243801a659d2631980090e006991131858600243801a65d103319a5e96643801a65f103700243801a652d312b980090e006897c52d03600243801a6630fb31980090e006994e40cc6600243801a65950331980093a006994b40cb960025890e276990331980090e006994b40cb260024384d4b40cc60e980090e006997652d03600243801a652d2d1c580090e007714b318936
  | 6, 1, 0 => 0x243801a6628fb31980090d4b40c8b0e8206002437714b318a908180090e007b5a652d03600243801c352cc61c580090e276994740cc6600243801a6498c616180090e007714b3a48b6002437a1a640cc608180090e006994b31872600243801b952d0331980090e2586a00698c6600243801dc6654b31980090e00771c16994b6002006994b3182602980090e006c94b3186a6
  | 6, 1, 1 => 0x24389dfb69903319800805a652d0331809600243801e840cc60e980090e006994b3948b600243801a652d2a31980090e00699803185860025990e006998931980094243801a6630c660025e8014b40cc60f580090da652d0312c2060025d90e3452d0331980090e0052cf73183a60025990e006990311180090e04801a640cc6600243801f56994b319800801a252d033180a6
  | 6, 1, 2 => 0x243801c459d032a580090e00771a659cc6600243801bc6994b40d80090e11801a652d03600243801a65ed4b40d800801a652d032fc0a600243801a652cff30980090e2e801a640cc6600243801a652d0f12d80090e0052d0312c3a600243801e152d032a580094e006994b3d8c6600243899dc6994b31980090e005510331834600243801dc66d4b31980090e3352d033183a6
  | 6, 1, 3 => 0x243801ec5810331980090e006994b318136002006994b418c602980090e006994b40c8b600243801a652d0a31980000243801dc52cbf5002438014b40cc61ad80090e1d52cee3183a600243801c440ca916180090e006994b4c498600243801dc698c616180090e136994b40ca960000090e0071d7c40d40090e006994b420c6600243801e66997c40d8009660069989504c66
  | 6, 1, 4 => 0x2436994b40cc6031800801a65f14b1c40a6002436994b40cc615580090e006dd4b40cc66002006994b3d8c600d80090e006994b47471600243871a652cee31980090e006c94b31826600243871a640cc616180097a43801ec5f10360024384ddc6994b31980090e006995b52d036002627dda652cc61c580094e43801a652d2d6001f76994b40cc600180090e266997252d036
  | 6, 1, 5 => 0x243801a652cc620180090e006994b494c660000090e006997840d40090e006894b40cc6600243801c752d0322d80090e007714b318016002436994f40cc608180090e006991240cc6600243771a652c8b08180090e007a5a640cc6600243801a65714b1c580090e006997240c586002436c9a652cc608180090e006997c40cec600259801a65f17140d80090e006994b318266
  | 6, 1, 6 => 0x2436994b430c606580090e00771a652c4b6002436998952cc608180090e376994b40cc6600243801dd6994b40d80096643801ec770c6600243801dc52c8b0e980090e33771a652cc6600243801b252cc60e980096600699413ecc66002436994b40c4408180090dff6994b40cc6600243801a652cc61bd80090e007a1dc698c6600259801a66210331980090e006997c52d2e6
  | 6, 1, 7 => 0x243851a640cb116180090e006614b40cc6600243801a652d0431980090e006254b3183a6002436994b40cc61b580090e0052d031103a6002438ca0040cc6161800801a640c8b1600a600243801b352d0322d80097a437714b31820600243801a640cc6119800801a652d2e3180a600243801a652d032fd80096643801ea40cc660024e90e006997440d80090e007b13440c8b6
  | 6, 1, 8 => 0x24e84da652d032e580090e006995952d03600243801a652d05319800801a652d2d40c0a6002436994b40cc604980090e0070d7c52d03600243801a652d0330180090e006994b440c6600243801a652d2d38180090e007718252cc6600259801ea5050331980090e006994b418c6600243801a652d0313980090e007114b40cbf60024e801a640cb916180090e006994b274606
  | 6, 1, 9 => 0x2436994740cc6081800801c352d033180a6002438d19452cc61c5800956006994b40cc6600243801a652cc60cd80090e006994b478c6600243801dc52cc60c580090e006997c40caf600243699031604b08180090e136997440cc66002436998c380c608180090e1d729a652cc6600243801a652d0319d80090e006997c52c716002437f9a652d0331980090e007714b3f4c66
  | 6, 1, 10 => 0x243801a65f0e01c580090e266994b40c8b600243801a643c5812d80090e0040c5812c3a600243801a652cc60a980090e00630e03183a600243801a65b54b40d80094e00698f631858600243801a65f14b3f1800801a652cc61c40a6002436994b3ecc608180090e0052ce23183a60024d801a652d032e5800801a652d312740a600253801a652cc61d580090da652cee318116
  | 6, 1, 11 => 0x243801a652d2e31980090dec7714b3182060024b801a652d0331980093a00701a652d03600243895a640cc608180090e006994b3bcc6600243801a659d0322d80090e006997c4e4716002438014b3ecc60e980090e00771b552c8b600243846006990316180097a43801c152d036002438014740cc60e9800966006997140cc66002438d1a252d0331980090e006994b318736
  | 6, 1, 12 => 0x2438bda652d0331980090e00698c61602660024384da652d0322d80090e006996152d036002438960040cc60e980090da652cff31820600243801a652d313e580090dea52d03318206002627dda65f14b40d80000243801d852cc650024352cc61c43a08180090e006990322c58600243801dc6994b11180090e006994b40cd1691e43801a65f14b40dc0090e006998c4dcc66
  | 6, 1, 13 => 0x259801a640cc616d80090e146994b40c91600243801a240cc616180090e006995040cc660025990da65f10308180090e0052cff3183a6002006994b4750302980090e006998c3187d600243869a652cc608180090e006994b40c48600243801ec6997c1c580090e007598a40cc6600243801dc52cc61e980090e00739a652cc6600243801a652d2d40d80090e006997c40c026
  | 6, 1, 14 => 0x243801e86990322d80090e006994b31871690e006994b40cc61e1c0090e006994b4c49d60024386a0052cc60e980097a007499c52cc66002438d6006994b40d80090da652d03308206002006995c52d0302980090e00699133184f600243801a66257252d80090e006997c40c34600243801c352d0331980090e1f801a652cc66002438014b3189e0e980090e006994b458c66
  | 6, 1, 15 => 0x243801a652d0131980090e0052d033083a600243801ec7713731980090e00771a651cc6600243801a640cbf16180091643801dc52cc66002436998a40cc608180090e007714b2a48b6002436993940cc603980090e336994b40c8b600243801a65f0a41c580090e00771a61604b600243731a652cc608180098a316994b40cc66002006994b40cb9011800966438017c40c3a6
  | 6, 2, 0 => 0x243801ec6517c40d80090e006990331841600243801c752cc61c580093243801c452d03600243875a652cee22d800801a652d033240a600243801a65190331980090e0052d03318286002438018a40cc60e980090e006994b40c8a600243749a652cc608180090e007314b3183a600243801be52d0331980090e005f14b0e831600243801a652cfc31980090e006997052d036
  | 6, 2, 1 => 0x2627dda652d0331980090e006997c1c4586002436994b40ccc08180090e007494b3183a600243801f3771a631980090e25801dc698c660025e90e3352d0331980090e08801a652d036002438cda252d0331980090e0052d0331839600243801a6440c61618008014b3183a0c40a600243801dc52ce731980090e006995c52ce560025e90e007a10331980090e006994b40c476
  | 6, 2, 2 => 0x24e90e006994b4b9800801a65f14b40c0a60024e842006994b40d80090e00755a652cc6600243801dc52cc626980090e006ad4b40cc6600243801a652d1d40d80090e006995531871600243801a652cac1c580090e006999162903600243801ec4d0c61c580090e006994b368c660025e801dc7454b31980090e007a9dc52cc66002438d1945f14b40d80090e006996c52c716
  | 6, 2, 3 => 0x243801dc5f14b3a580090e2d801a652cc6600243829a652d0331980090e006c9a652c8b6002436994b40caa08180096643801dc6997c600243871a652cff31980090e1e801a652d036002436996352d0308180090e006995c52d0360026290e3252d0331980090e006994b340316002346514b40cc602980090e274e5033183a600200698c61c45802980090e006994b318636
  | 6, 2, 4 => 0x2436994b31831081800801a65050331802600243801a652d032cd80090e006999040cc6600243801c16994b1c580090e0058d4b40c3a600243801dc6994b30980090d7c52d030e820600243801c752d1d40d80090e006994b4c0c6600243801a64b8c616180090e006914b40cc6600243801ea5c94b40d800801a65f1033800a6002437719452cc6081a43801c452d032a48b7
  | 6, 2, 5 => 0x24e90e0070d4b40d80090e006998952c8b6002006714b40cc600580090e00765a652cc660024384da652d2e31980090e006994b3c8c6600243801dc6998a31980090e006995652cc6600243801a652d09319800801dc52ce93180a6002596994140cc608180090e0069903318696002006997c4e50302980090e006997552d03600243801a652d032f980090e0069903318496
  | 6, 2, 6 => 0x90e006997c3ed40092643801a652d31600243875a652cc61dd80090e1c6998a40cc6600243899a652cc61c5a5d90e007b14b40cc67002598014140cc60e980097a43801dc52c8b600243801a652d2d3b980090e006992d40c586002438014b3183a0c580090e328960040cc6600243801a652d0332580090da652d032c4146002436994b40cc605580052d033183a0800a6
  | 6, 2, 7 => 0x2438ca1a8014b31980090e006a94b40cc6600243801a63187116180090da652d0333c17600243801a64c49d16180090e006c1a652cc6600243801a65f14b40d80090e006998058d4b60025e6714b40cc608180090e007714b3182f6002437594b40cc608180090e006996731871600243801c340cc6161a5a90e006997c52d037002007b1a65f10302980098a43845a652d036
  | 6, 2, 8 => 0x2626994b40cc6089800801a65f1032900a60024384da652cc61c580090e0052d033403a600243801a651d0322d80090e007bda652d036002438ee328014b31980090e007d5ea52cc66002006994b40cc602980090e006998c3808b600246801a640cc615980090e1370d4b40cc660000090e007b1dc5f140090e007059452d036002438d19452d0331980090e27771a64e4c66
  | 6, 2, 9 => 0x24389611801a640d80090e006990331857600243801a6380c610180090e006997c501036002458014b40cc60e180090e0071d7c52d03600243801dc6996352d80090e006994b3ec8b600243771a65f14b08180090e0052d033483a60025b801a65c54b40d80090e006996b52d03600243801a652d2240d80090e006998452cc6600243801a65f10338180090e006994b40ccb6
  | 6, 2, 10 => 0x20071d4b40cc602980090e007194b40cc6600243801dc5f14b0e980090e007f5dc52cc660024352d033183a081800771a652cc60800a600243801a64f50322d80090e006994b40cc8600243801dc52cc60fd80090e007714b3a4c66002436994b22c7108180090e006997c4e503600243801a64f0c61c580097a43801dc52cbf6002438015352d0331980090e006994b40c896
  | 6, 2, 11 => 0x243801ea52d0322d80090e006994b394c6600243801a64750316180090e0052c8b1c43a6002438cda652cc61c580096600771a6504c6600243875fa6994b31980090e0071d7c40ce0600243801ec5f13440d80090e007a1a6318716002436994b40ccd08180090e007b1dc52c8b6002627dda640cc616180090e006894740cc6600243801a65f10337980090e25801a640c8b6
  | 6, 2, 12 => 0x25e90e006997840d80090e006995c40c58600243801a652d312f180090e226994b40cc66002007b13440cc602980090e007b1a65f10360025990e006997240d80090e1a846006994b600243801a652cff22d800801a65b14b40c0a600243801dc67d4b319800801dc52cc60e80a600243801a652c7112d80090e00799dc52cc66002006997c40c5802980090e006997c511036
  | 6, 2, 13 => 0x259801a65c94140d80090e00771a65f137600243801af40cc614980090e0074da652cc66002436994b40cc603d80090e006857c52d03600243801a65f10325980090ddc6b54b318206002438014b40cc607980094e006998a3d8c660024386a006994b22d80090e006996740cb9692243801dc6994b319c0090da652d26318206002438014b40cc60b580090e006997852d036
  | 6, 2, 14 => 0x243801dc52cec31980090e006996252d03600243801cb6994b31980090e006894b3fcc6600243801a65f10329180090e27699033185d60026190e006997c40d80090e006995a52d036002438014b498c60e980090e00699032cc58600243801ec40cc617d80090e006994b40cc660025e801dc6714b31980090e00771d652cc66002436998052cc608180090e006997c549036
  | 6, 2, 15 => 0x243771a652cc608180090e266997c52d03600243801a640cc604180090e00318580e8316002438014b40cc61f180090e336514b40cc6600243871d652d0331980090e006998a40c8b600243801dc5f54b31980090e006014b3183a600253866006994b31980090e00731a652c8b600243801e865103319800801c16994b40c0a6002438da0052d0331980090e007114b40c936
  | 6, 3, 0 => 0x243801a652cc618580090e006994b40cc360024381da652cc61b180090e00789a65f1036002266994b40cc602980090e006997c59d03600243801a252d0330980090e006997c40cbd600243801d26994b22d80090e006994b4bd03600243801a652ce131980090e006997c40c4f600243801c752d0331980090e006994b40c30600243851f96994b40d80090dc452d032a4206
  | 6, 3, 1 => 0x243801a65d1032c580090e006994b1c4446002006996740cc602980090e006995540cc6600243801a652d032b180090e007b13440cc66002438d19440cc616180090e007714b40cbf600243801f15814b40d80090e006997c56071600262841a652d0331980090e006996c52d03600243801dc52cb92a580090e007714b3183a600243801a64e90331980090e006997c40c586
  | 6, 3, 2 => 0x243801a65210331980090e0069d4b40cc660025e90e007494b31980090e00771a65914b600243801df52d0331980090e006994b40c8d6002438714b40cc60e980090e006994b40cba60024384da65f14b40d800801a640cc61600a6002436997252d0308180090e006cd4b40cc6600243801c46996740d80090e276993940c8b600243801cf52d0331980090da652d03338c66
  | 6, 3, 3 => 0x243801a65e1032fd80090d03318580e820600243801c16994b40d800942006994b3d8c6600243801a152d0331980090e00770e9318586002438017252d030e980090e007714b318af6002136994b40cc602980090e006d94b40cc6600243801c452d262a580090e006994b45503600243801a65f13640d80090e006994b318326002438f1dc6994b31980000243801dc59cc65
  | 6, 3, 4 => 0x243801a652c8b0c5a5d90e006997c52d03700243801a640cc616580090e2a801a652d03600253801a652d2c31980090e007717c52ca96002438cda65f14b40d80090e3252d03318206001a652d0322c2002980090e006998640cc6600243801ec5150331980090e007719452c8b600243801ae6990331980090e006994b47103600243801e86997c40d80090e006997352d036
  | 6, 3, 5 => 0x253801d652cf631980090e266994b40cc660020052d0322c3a029800801dc52cc62a40a6002336994b40cc602980090da65d10331820600243801a651cc61c580090e007bde8699036002438014b3a4c609980090da653903318206002007a1a640cc6029800939a652d032e420600259801a65050322d80090e00698711604b600243801dc5f16052d80090e006994b40c8c6
  | 6, 3, 6 => 0x243801a65e94b40d80090e006996740cc6600243801a65f10315180090e3d729a652cc6696243801dc6994b319c0093a0052d032e43a6002438014b40cb20e980090e1452d032c43a600243801dc6d54b31980090e006d54b40c84600243875a65f14b3b980090e00771c452ca96002006994b40c4b02980090e007b1cc52cc6600243801a952d0331980090e007b1a65b1036
  | 6, 3, 7 => 0x243801a64510322d80094da652cf63182060025e8019c52d0322d80090e12801a652d03600243801d652d0322d80090e25801a6318716002006997c40c0a01d80090e1c771a652cc66002438014b40cd3319800875a652cee3180a600243801a652cfe31980090e006990331858600243801dc52cc629d80097643801dc52cc6600243801a65f13f40d80090e005d1033183a6
  | 6, 3, 8 => 0x243771a63185808180094e0052cf63183a6002007714b3180a02180090da652d0831820600243801a66311d381800989f76994740cc6600243801a65f10308d80090e00769a252cc6600243845a652d0308180090e00771a65c94b60024384da652d0331980090e266993940cc6600243801ea52cc61c5800911a652d033181f600243801a65790331980090e006997c50d036
  | 6, 3, 9 => 0x243801dc318580e980090e006994b3181a6002436994b40cc60dd80090e006999252ce660025990e006997c1c580090e006998a4b503600243801a652cf731980090e118014b40c3a60024380a0052d0331980090e006994b40c9f6002436994b40c8b08180090e006c9a65f14b6002436994b428c608180090e006993c40cc6690e006997c40ce01c5c0090e0071d03318586
  | 6, 3, 10 => 0x243801f66993731980090e006994b40c4b600243801a66257c52d80090da652cc609820600243801a652cc21c580090e0052d0322c3a600243801d852d0331980090e007714b318a96002438ca007714b31980090e336994b40cc6600200771a652c8b02980098a257dda640cc66002006c9a652cc602980090e006997440ca9600243801e86990331980090e006996c40c586
  | 6, 3, 11 => 0x243801dc6997431980097a43801dc5f14b6002006994b40c4402980090e0052d03318856002006a14b40cc6021800989f76994b3fcc6600243801a66497c38180090da252d0331820600243801a6628c61c580093a00771a652cb9600243801a640cba16180097a006714b40cbf600243801dc5814b31980090e007719e52cc6600243851dc6994b2c5a438fa006994b40cc67
  | 6, 3, 12 => 0x2438014b4350331980090da652d032fc206002438ea0052d0331980090e00705a640c5860025e801dc52cc602980090e006994b4988b600262869f76994b31980090e006994b40c2e600243801a65f10301d80090e1d6994b3b8c66002438019652d0331980090e006994b3187f600243801a65f15c40d800801a66254b3180a6002438014b3183a09980094e006998852cc66
  | 6, 3, 13 => 0x243801e46997c40d80090e276993931871600243801e17714b2a580090e006994b40c186002438014b40cc60ad80090e006998c5f0e0600243801a663d7c52d80090e007714b31808600243801a659d3140d800989f76994b40cc2600243801a65f11940d80090e006998052c8b600243801a652d0331580090e004d10331823600243801f26994b31980096243801a65f1036
  | 6, 3, 14 => 0x2436994b42d03319800801a640c5812c0a600253871a652cf6319800801a6630e03180a600243801a652d1f31980090e006995d40cc66002438014b438c60c580090e006997c52cfb600243899a640cc616180090da65454b40cc6600243801a652d0331180090e11801dc6994b600243801a65f94b31980090e006994b4b8b16002438014b40cbf0e980090e006997c51d036
  | 6, 3, 15 => 0x25390e006998a31980090e007499452cc6600243801e8705a640d80090e006990335c4b600243801ba6997c40d800801a652cfb3180a6002436995240cc606d80090e006996352c7160024e90e136994b40d80090e006994f40cc6600243801dc6994b22d80090da65f14b1c420600243801fb6997c40d80090e006c9a652cc66002006994740cc602980090e007714b318526
  | 6, 4, 0 => 0x243801c352d032c580090e006997c52cff600243801a652cc614580090e006998952cc660024e801a65d1032e580090e007a97c52d03600243871a652d0322d80090e005f14b1c43a600243801a652d031118006994b318710800a694243801dc6994b319c0090e33705a652d03600243801ec7717c52d80090e25801a65f103600243801dc52cc60d980090e006997c561036
  | 6, 4, 1 => 0x243801cd6994b31980090e007594b4b5036002007a94b40cc602980097a318014b40cc660020052cc61c43a02980097a43801dc52cc6600243801dc52d312a580090e0069992380c660024386e006994b31980090e00771a252cc66002438014b40ca90b180090e14801a659d036002007b1dc52cc6029800966006994131871600225801a640cc602980090e1369903318586
  | 6, 4, 2 => 0x243801a65b90331980090e006994b40c4c600243801a652cd81c580090e0071da65f103600243801a652d0031980090e00775dc6994b600243801a640c9f16180090da640c8b160206002438a2006994b40d80090e006998140cc66002006994b3fcc602980090e1a801a65f14b600243801a640ce011180090e1d801a65f0e0600243801a65290331980090da652d2e318206
  | 6, 4, 3 => 0x243801a65e54b40d80090e006995c40c816002438cda640cc616180086a006994b3180a600243801a66253931980094a006994b3d8c66002438014b4b8c60e980090e00771a652cbf600243801a652d0319980090e0052cef3183a600243801dc59cc62a580090e328460052d03600243801b46994b40d80090e006993940c44600243801af6997c40d80090e006c9a652cac6
  | 6, 4, 4 => 0x243801a66297c40d80090e328014b40c8b600243801a640c5812d80090e00731a65f14b600243801a6630e031980090da652d2d40c20600243801a663d4b31980090e3f801a640cc660025e8019c52cc61c580090dad52d033181d600259801a65f10302980090e007594b318716002438010322c580e980090e006994b388c6600243801dc318a916180090e0052d033443a6
  | 6, 4, 5 => 0x200731a652cc602980090e0065d4b31871600243801a6628e031980090e00771a652cc060024370d4b40cc608180090e00779a652cc6600243801a652cfb319800962006994140cc66002006994b40cc202980090e007b18052cc66002438d1cc6514b31980090e006994b40cab6002436995040cc608180090e0071d8c52cc6600243801ec4dd0331980090e006994740cc66
  | 6, 4, 6 => 0x243801c7630e031980090e006993d40cc6600243801a6630de31980090e006997c40cfb6002436994b3187108180090e14801dc52ca96002437f9dc6994b31980090da652d31274206002438014b318a9099800801a6629033180a600243801d26997c52d80090e1d698ee31858600243801ec6990311180090e006997440c8b6002438019640cc616180090e0052d2d40c3a6
  | 6, 4, 7 => 0x243801a652cc610d80090e006994b4c4e66002438014b4c49d0e980090e006994b31870600243801f36990331980090e007b1dc52cc6600243801a663144319800801d26994b3180a60024a90e006997c40d80090e25801a640cc6600243801e070d4b31980090e005f1030e83460024e801a652d2c40d80090e0052cd931871600262891a652d0331980090e0069958318686
  | 6, 4, 8 => 0x243801a652cc62798009660079da640cc6600243801a652cff31980094e006994b3d88b60025090e006997c40d80090e007b1dc5f103600243801a652d2f3ed80097a007454b40cc6600243801a652d2e2a580090e007a94b40cc6600243801dc5514b31980090e00699032904460024389da65f13940d80090e006994b4c49b6002438014b318710e980090e337a1a640cc66
  | 6, 4, 9 => 0x243801a662d4b31980090e00771a622c58600243801c75f10331980090e006c9a63185860025390e007594b31980090e1a801a652cc6600243801a65f13138180090e00770c616052600243801a652d0305980098643801dc52cc6600243801eb52d0331980090e146996a52d036002006994b41cc6019800976006714b40cc66002276993940cc602980090e006994b3c0c66
  | 6, 4, 10 => 0x243801a640c5811180090e006994b40cc2600243801c26994b40d800801a658d4b40c0a600243801ea4e5033198006997c52d030800a6002438ee006994b31980090e00771945f14b6002436ad4b40cc608180090da652d1d40c206002438a6006990331980090e007714b318bf600243801ec7713931980096643801a65f1036002438760071d4b31980090e266998952cc66
  | 6, 4, 11 => 0x243801dc59d4b319800932006994b40cb96002436994b40cc621d80090e0052d1d40c3a6002007719452cc602980090e006994b22c26600243801a66290331980090e006997c40c99600259801a65f14140d80090e00731a652cc6600243801dc6994b4b580090da65714b40c20600243801a6624c616180090e0070d4b40ca96002627dd4b40cc60e980090e006997c52c316
  | 6, 4, 12 => 0x243801a65e10331980090e00749a652cc6600243801a652d181f980090e1c6994b4b503600243801a640cc620980090e005714b40c3a600243801a652d1a40d80090e0052cd00e831600243801a252d0322d80090e00771c352cc6600243801a655d4b319800801a652cc60c40a60025e90e00770c616180093a006994b40c8f600243801e27714b3198008017c52d030e80a6
  | 6, 4, 13 => 0x243801a652d0333180097a006717c52d0360025e90e0052cc609980097a007014b40cc6600243801d86994b31980090e007597c52d03600243875a652cff31980090e007954b40cc6600243801a65f13e40d80090e006994b3e8c66002436994b424c608180090e266994740cc6600243801a652d1740d80090e006997c3d8e0600243801c452ca91c580090e007d14b40cc66
  | 6, 4, 14 => 0x243801dc6994631980093a006994b4b8b9600243801a65310331980090e00699032ac58600243801a640cc607180090e206994b40cc6600243801d652ce031980090e00751a652cc660024385da652d0331980090e007c17c52d03600243871a652cc61c580090e2a896006990360024389da64e50331980090e006997a51d0360024352cc60e83108180090e0352d03318366
  | 6, 4, 15 => 0x262865a652d0331980090daa52d0331820600243899ea52d0331980090da63187116020600243801a658d4b40d80090e007b9a640cc66002436997c52d0308180090e006990331825600247801a652cc61b980090e006997252c71600243801a63ecc616180090e00699744b8c66002438014b40cc609180090e006614b40c8b60024381a006994b319800801d652d033180a6
  | 6, 5, 0 => 0x24d90e146994b40d80090e005f14b40c3a600200771a65f14b02980090e00699825f1036001a652d033182002980090e007b1dc31858600243801a66394b40d80090e007719452cc6600243801dc6994b47580090e006994b40c4a6002436514b40cc602d80090e006994b40caa600243801c752d31319800989f7771a652cc6600243801a652d0331d80090e006994b2d0716
  | 6, 5, 1 => 0x24e801c352d032e580090e00698ff318586002438014b40cc603580090e006998d5f14b60025190e007714b31980090e328014b31871600259801a650503319800801a652c8b1c40a600243801dc6995c52d80090e276996c4e503600243801ea40cc616180090da65f10338020600243801a652cc60c580090e00318711603a600243801a652d0231980090da652d0332c206
  | 7, 0, 0 => 0x94e43801a652d0331871800243801a66314b31871700243801a652d0322c88700243801e86994b40cc670024389da652d03318207002436994b40cc60800a70024890e006994b40cc6700243801f76994b31871700243801a64e5033185870026290e00771a652cc6700243801a652d033185b700243801c46994b318717000008014b40cc60e80a600243801a652d3640cc67002006994b40cee3180a70024e90e006994b40c8b7
  | 7, 0, 1 => 0x243801a652d2d40cc6700243801a652d033d88b7002438014b40cc60e82f700243801ec6990331858700243801a66514b40cc670024389e0052d033183a7002438014b40cc60e80a700243801a652d0331856700243801dc6994b318ae700243801a66714b40c8b70000097a006714b40cc6600243801a652d1840c8b70000090e007594b40cc660025990e006994140cc6700243801a652d0331865700243801a640cc622c587
  | 7, 0, 2 => 0x243801a652d313189d700243801a640cc6290587002006994b40cc60280770025e90e006714b40cc67002436994b40ce931820700243801a65f14b40cb9700243801a652d3f40cc670000090e00771a65f14b60000090da652d0331820600262801f76994b40cc6700243801c46514b40cc670024381e006994b31871700243801a652d033185470025190e006994b40cc6700243852006994b40c8b700243801a640cd7318587
  | 7, 0, 3 => 0x243876006994b31871700243801a652d0331823700243801a652d03318a67002438014b40ce93183a70024c90e006994b40cc670024382e006994b40cc6700243801bd6994b40cc67002006994b40cc62e40a7002436994b40cc6080197002006a1a652d033180a70000090e0052d033183a600243801a66694b40cc6700243801a652d4340cc6700243801a652d033b8c6700000801dc6994b3180a60000090e006994b22c716
  | 7, 0, 4 => 0x243801a65f14b40ce6700243801dc6994b3180a70000090e006994b498c6600243801a652d2940cc6700243801a652d033b4c670025990e006994b31871700243801a65f14b4d103700243801f96994b40cc67002438d2006994b31871790e006994b40ce031871800243801a640cc61604f700243801a652cc60e83170025390e006998c52cc6700243801a652d2340cc6700243801a652d0333cc6700243801a652d03318a17
  | 7, 0, 5 => 0x243801a65714b40cc6700243801c46997c52d03790e006994b40cc62a48b8002438014b505033183a700243801a652d03318b87002006997c52d033180a700243801dc52d03318a9700243801a652d1d40cc6700243801a664d4b40cc67002438d1a66514b40cc6790e006994b40cc622c7180000090e006998052cc6600243801a66497c52d037002006994b4d1033180a7002436994b505033182070024389e00771a652cc67
  | 7, 0, 6 => 0x243801dc6994b3a4c6700243801a652d03318b9700243801a66317c52d03700243801a86994b40cc6700243875a652d033b8c6700243801a652d03318a8700200711a652d033180a70026290e006994b40c8b70000090e007114b40ca960000090e00771a652cc66002438d2006514b40cc670026390e006994b40cc6700243801a652d0331886700243801f76997c52d03700243801a652d0331807700243801a652d033185f7
  | 7, 0, 7 => 0x2436994b40cc62c420700243801ad6994b40cc6700243801a652d4740cc6700243801a640cc616056700243801e46994b40cc6700243801bf6994b40cc67002006998c52d033180a70000090e1c6994b40cc6600243801a652d031604b700243801a66314b380c6700243801f6771a652cc6700243801a652d1940cc67002436994b40cc60e8207002007dda652d033180a70025390e1d801a652cc670025890e006994b40cc67
  | 7, 0, 8 => 0x24490e006994b40cc670000090da640cc616020600243801a660d4b40cc67002438014b40cc62c43a700243801a652d3440cc6700243801a640cc616054700243801fb6994b40cc67002438c6006994b40cc67002438014b40cc60e82070024390a006994b40cc670000090e006997252d036002436994b40cc62742070026290e006894b40cc670024e90e006994b31871700243801a652d3131871700243801a665103318587
  | 7, 0, 9 => 0x90e0040cc61603a600243801a640cee31858700243801a66494b40cc6700243801dc6994b504c6700243801a652d2d40cf6700243801a652d2040cc6700243801a652d033189b700243801a65f14b40cc6700243801dc6994b40c8b700243801a652d03398c67002438014b40cc62743a700243801b26994b40cc6700243896006994b40cc6700243801a65614b40cc67002438f600771a652cc6700243801ba6994b40cc67
  | 7, 0, 10 => 0x243801a652d4540cc6700243876006994b380c670000093a006994b40cb9600243801a652cf63187170000090e146994b40cb1600243801a65f103380c67002438d2006997c52d03700243801a652d033acc6700243801c46994b40cc6700243801a66254b40cc6700243801dc6994b31826700243801dc729a652cc670000090e328014b40cc6600000801a652d0322c0a600243876006997c52d03700243801a66714b318717
  | 7, 0, 11 => 0x243801a652d2140cc670025390e006994b4c4c6700243801a66314b40cc6700234801a652d033180a700243801a652d033ccc6700243801af6994b40cc6700243801a65c94b50503700243801a65f13940cc6700243801c76994b40cc6700243801a652d033187e70025990e006997c52d03700243852006994b3187170000090e006997440cc660025e90e007714b40cc670021d801a652d033180a700243801f76994b40cc67
  | 7, 0, 12 => 0x243801a652d033a0c6700243801dc6994b3189d700243801ec6997c40cc67002438019c6514b40cc6700243801a663103380c670000094e006994b3d8c6600243801dc6994b318b1700243801d16994b40cc670024e90e006994b40cb9700243801dc6994b31820700243801a66294b40cc6700243801ec6993440cc670024389e006994b40c8b700243801dc6994b3183a700259801a652d033180a700243801a652d0322c0a7
  | 7, 0, 13 => 0x243801a66654b40cc6700243801a652d033186070024790e006994b3187170000090e006994b40c8b60024a90e006994b40cc67002436994b40cc61c4207002438014b40cc60e834700243801a640cc62e45870000090e00771a631858600243801a652d0331893700243801a652d033ecc670026590e006994b40cc6700243801a66313940cc670024381e006994b40cc67002436994b40cc60801f70000090e11801a652d036
  | 7, 0, 14 => 0x2438d2006994b40cc6700243801a652d0c40cc6700243801a652d033188170024e90e006997c52d0370000090e006994b318266002438014b40cc61c43a700243801a65f14b4c503700243876006994b40cc670025090e006994b40cc670024384da652d03318b9700243801ec7714b40cc67002436994b40cc62a42070025390e006994b3d8c670024389da652d3940cc6700243801a652d033a48b700243801a65f103318a47
  | 7, 0, 15 => 0x243801a652d0331822700243801a65f1033185870025f90e006994b40cc670024e90e00711a652d0370024386a006994b40cc670026290e006994b31871700243801a652d033180070024e801a652d033180a70025990e006994b40cc6700243801a64d103318587002006994b4c5033180a70000090e006894b40cc6600243801a652d31380c67002438014b40cc62a43a700243801a666d4b40cc6700243801a652d033fcc67
  | 7, 1, 0 => 0x243801a65f14b40cf6700243801cc6994b40cc670025c90e006994b40cc6700243801a652d26318a9700243801a652d0331899700243801a652d0331817700259801a652d4140cc6700243801a652d4140c8b70000090e006994b40cbf60024389a006994b40cc6700243801a66717c52d03700243801c06994b40cc6700243801a657d4b40cc6700243801e16994b40cc6700243801a65b14b40cc6700243801a652d03318387
  | 7, 1, 1 => 0x25390e0052d033183a700243801c16994b40cc6700243801a652d3e40cc6700243801a652d0331801700243801a66314b3b8c6700243801a66310331858700243801d26994b40cc6700243801af69903318587002006994b40cf63180a700243801a652cf6380c6700243801a65f16a52d03700243801f76990331858700243852006997c52d0370025390da652d03318207002006999c52d033180a700243801c469903318587
  | 7, 1, 2 => 0x243801a652d032c48b7002438014b40cc60e83670024e90e006994b40cc6700243801a652d0322c20700243801a652d3140cc6700000801a652cc61c40a600243801a652d03318a370025990e007b1a640cc6700243801a652d0322c3a700243801dc6994b318a97002006994b40cc60280670026090e00771a652cc670024384e006994b40cc670000090e006997c52c71600243801dc6994b31871700214801a652d033180a7
  | 7, 1, 3 => 0x2436994b40ce031820700243801a652d1840cc670024385a006994b40cc6700243801a652cc61c40a700243801a66094b40cc670025e90e0052d033183a70000090e006990322c58600243801a652d033188870000090e006994b4b8c66002438ce006994b40cc6700243801a652d03350c6700243801a652d032748b700243801a652cc61c46e70025e90da652d0331820700243801a652d033d4c6700243801a652d033181b7
  | 7, 1, 4 => 0x24690e006994b40cc670024383e006994b40cc670025390e00771a652cc67002438014b40ce03183a7002438d2006990331858700243801a652d033d8c670000090e006994b4b5036002436994b4e50331820700243801a652d0331831700243876006994b3b8c6700243876006990331858700243801a652d033f4c670026690e006994b40cc6700243801dc6514b40cc6700243801a66714b40cc670024389e006994b318717
  | 7, 1, 5 => 0x243801a652cc61c46a70000090e006994b31871600243801a652d3740cc670000090e006994b4c49d600243801b56994b40c8b70024380e0052d033183a7002438014b4e5033183a70000090e0070d4b40cc660026290e006997c52d037002436994b40cc622c2070025990e006990331858700243801a652d0331806700243801a65a94b40cc6700243801cc6999452cc6700243852006994b40cc6700243842006994b40cc67
  | 7, 1, 6 => 0x2438015452d033183a7002436994b40cc629020700243801a652d033187d70025e90e00771a652cc67002436995252d0331820700243801ec52d033183a700243886006994b40cc6700243801a652d033184b700243836006994b40cc67002438014b40cc622c3a700262801a652d033180a700243801a652ce931871700243801a65f14b40c447002437b1a652d03318207002438e2006994b40cc6790e006998c52d03318718
  | 7, 1, 7 => 0x243801a64c50331858700243801a652d033189c700000801a65f14b40c0a600200771a652d033180a700243801a652d413187170000090e006994b47503600243801dc6994b380c6700243801a652d0322c717002438014b40cc62903a7002006994b41d033180a700243801c16999c52d03700000989f76994b40cc660024790e006994b40cc6700243801dc6997c52d0370024e90e006994b4c503700243801a652d033187a7
  | 7, 1, 8 => 0x2438014b40cc61603a700243801a652d2640cc6700243801a652d03374c670026290e006994b40cc670026290df76994b40cc6700243801dc6994b3188b700243801a652d0322c847002436994b40cc6160207002438014b439033183a70000090e006995c52d03600243801dc6994b4e4c670024e90e00699033185870025290e006994b40cc670024590e006994b40cc6700243801a652d032a48b700243801a652d313b8c67
  | 7, 1, 9 => 0x90e0052cc60e831600243801a652d0331875700243801a652d03318ae700243801ea6994b40cc6700243801a652cc61c43a700243801a66014b40cc6700243826006994b40c8b70024d90e006994b40cc6700243801a66710331858700243801ec771a652cc6700243801a652d033184470025490e006994b40cc670024389e006997c52d0370024e90e14801a652d03700243801a652d0339cc6700243801a65f14b40c0a7
  | 7, 1, 10 => 0x243801a652cc627471700243801dc6994b318a470025390e006994b40c8b700243896007dda640cc6700243852006990331858790e00711a652d033182c800243801a652d033181d70024690e006990331858700243801a652cc62c471700243801a65d14b40cc6700243801a652d033189a700243801a652cf63b8c6700243801a640cf631858700243801a652d03318b0700243801a652cc61c420700227801a652d033180a7
  | 7, 1, 11 => 0x243816006994b40cc6700243801e76994b40cc670024386a007dda652cc67002438cda66714b40cc6700000801a652d033180a600243801a640cc61604b700243801e86999c40cc6700243801a652d2b40cc670000090e346514b40cc66002436999452d0331820700243801a65f14b40ce970000090e00698c61c45860000090e006997c52d03600243801dc6994b40cc6700243801a652d03318a2700243801a652d0740cc67
  | 7, 1, 12 => 0x90e007714b3a4c660025e90e006994b40c8b70000090e006997c4e50360026290e346994b40cc6700243801dc6994b318587002006994b40cc602805700243801a652d033186e700243801a652d03318987002438019452d033183a70026290e1d6994b40cc670000090e006997c40ce0600201801a652d033180a790e00711a652d033188b8002438c2006994b40cc6700243801a652d033185d7002006994b40ce93180a7
  | 7, 1, 13 => 0x243801a652d032e4b1700243801a652d033808b7002438014b40cee3183a70025990e006994b3ecc67002436994b40ccf31820700243801a652d3340cc6700243801a652d033182f700243801a65f14b5050370024389e006994b40cc6700243801a652d033183d700243801a652d033180a70000090d4b40cc60e820600243801a652d03318047002438b2006997c52d037002436994b40cee31820700243801d06994b40cc67
  | 7, 1, 14 => 0x243801a652d033a4c670000090e006997c40ca460025e90e006994b40cbf700243801a652d033186a70000090e006994b40cc660024389e006993940cc670025990e006997c40cc670026290e006990331858700243801a652cdc31871790e006994b40cf631871800243801a652d3940c8b700243801a652d3840cc6797a5990e006994b40cc68002006994b505033180a700243801a658d4b4d10370000090e007b1a65f1036
  | 7, 1, 15 => 0x253801a652d033d8c6700243801a65f14b40cb1700243801f16997c52d03700243801a652cc62a471700243801a652d0331819700243801a65f14b40c20700243801ec6994b40c8b700243801a652d0331805700243801f66994b40cc6700243801a65f14b40c3a700243801fd6994b40cc6700243801dc6999452cc6700243806006994b40cc6700243801a652d03318c2700243801a652d033183f700243862006994b40cc67
  | 7, 2, 0 => 0x90e006997c40c58600243801dc69903318587002438b2006994b40cc6700243801a652d032908b7002006994b40cc62c40a70025990e006998c40cc67002006994b40cc60800a700243801a66814b40cc6700243801a65f14b40c9d7002436994b40cc62e42070000090e0071d4b40cc6600243801a667d4b40cc67002006994b40cc60e80a700243801e66994b40cc670000090ddc6994b31820600243801a652d0337cc67
  | 7, 2, 1 => 0x243801a652d033b0c6700243816006990331858700000801a640cc61600a60025e801a66714b40cc6700243801d66994b40cc6700243801a652d4140cc670000090e007b13440cc660025e90e007b14b40cc67002436b5a652d03318207002006994b40cc62740a7002438f6006994b40cc67002438014b40cc62e43a70000090e006996c52d03600243801c46994b40cb170000090e007714b3183a600243801dc6994b3b8c67
  | 7, 2, 2 => 0x243801a640cc61600a700243801a65053940cc670000090e00705a652d036002438014b4d1033183a700243801a652d033e4c6700243801a652d0322c5870026290e146994b40cc670025390e006994b31871700243801a658d4b40cc67002436997c52d0331820700243801a65f54b40cc670024490da652d0331820700243801a652d0331826700243892006994b40cc6700243801ca6994b40cc67002436994b4d103318207
  | 7, 2, 3 => 0x243801a652d033189d700243801dc6994b318b9700243801c452d033183a7002436998c52d0331820700243801a652d03318b1700243801f16994b40cc670000090e266994b40cc6600243801a652d0331814700243801a652d03318207002437dda652d0331820700243801a652d032e4a9700243801a652d1340cc6700243801a652d033183a700243711a652d03318207002438017c52d033183a70024389e0069903318587
  | 7, 2, 4 => 0x243801a652ce03187170025690e006994b40cc6700243801a65f14b40ca970000090e136994b40cc6600243801a66514b40c8b700243801a65f14b40c71700243801a640ce9318587002438018c52d033183a700243801a652d03318af70000090e006990331858600243801bb6994b40cc6700243801a66014b4d0c670025e90e006994b3187170024890e006994b40c8b70000090e006996740cc6600243801f752d033183a7
  | 7, 2, 5 => 0x243801a652cc622c71700243801a652d2e40cc6700243801b56994b40cc6700243801d26999c52cc6700243801c46994b40ca9700243801a6629033d8c6700243801a652d3240cc6700243801dc6997c52cc67002006994b40cc62a40a700243899a652d4140cc6700243801a65bd4b40cc670000090da652d0322c20600243801a652d3931871700243801a65f16052d03700243801dc6994b4d0c67002006994b40cc61c40a7
  | 7, 2, 6 => 0x243801a652d03318b67002438d1a652d0331820700243801dc711a652cc670000090e006994b40c4b6002436994b4310331820700243801a652d03318a770025d90e006994b40cc670026290e006994740cc6700243801a65050331858700243801a66154b40cc670000090e0052d0322c3a60000090e007714b318a9600243801a652d033b88b70000090e336994b40cc6600243875a652d033182070000090e007a1a640cc66
  | 7, 2, 7 => 0x25b90e006997c52d03700243801a652d03370c6700243801a652d033183470025390e006997c52d037002438d20052d033183a700243801dc6998c52cc670000090e1d6994b3b8c6600243801a652d1d40ce0700243801a65d103318b970025990da652d03318207002438760052d033183a700243801f7771a652cc6700243866006994b40cc6700243801a652d033180b700243801ec6994b31871700243801a652d03318027
  | 7, 2, 8 => 0x2438014b40cc60e8387002006994b40cca3180a70026090e006994b40cc6700243801a652d0331871700243801dc745a652cc6700243801a652d3140c9d700253801a652d033180a700243801a652cc61c468700243801a652cc61c46c700243801a652cc6290717002436994b40cc60801770025990e0052d033183a700243801a652d3140cb1700243872006994b40cc6700243801a652d033181f7002006994b40cc6028087
  | 7, 2, 9 => 0x25e90e006997c52d0370000090e006c9a652cc6600243801a640cc627458700243801a652d0322c86700243801a65814b40cc6700243801a66794b40cc6700243801ec6514b40cc6700243801a640cc62c458700243801a65714b40c8b70024990e006994b40cc6700243801a640cc616020700243801a652d03318a97002438ca006994b40cc6700243801a644d0331858700243801a640cc61603a70026290e006994b3fcc67
  | 7, 2, 10 => 0x243826006994b40cc670024e90da652d0331820700243852006994b40cb17002436994b4c5033182070000090e006994b40c4460025e801a652d033180a70024387600771a652cc6700243801a652d03318777002438ca007dd4b40cc670026290e006994b40cc2700243801a652cc61c458700243801a652d032e48b7002006994b40cc602809700243801c452d03318a9700243801a652d033188470000090e00771a652c8b6
  | 7, 2, 11 => 0x2006994b40ce03180a700243801a652d3440c8b700243801d652d033d8c670024e90e0052d033183a700243801a65f14b4e503700243801a65c94b40cc67002438014b4c5033183a70025990e00771a652cc670000097a43801dc52cc6600243801a652d03318087002438d200771a652cc6700243801a65f14b40ce07002436994b40cc60801b700243801a652d2c40cc670026290e276994b40cc670000090e006998952cc66
  | 7, 2, 12 => 0x243846007dda652d0370000090e00699031604b6002436994b40cf631820700243801a652d03318bc70000090e006998c380c6600243801a652cc61c465700243801a652d03318527002006994b4e5033180a7002438014b40cd43183a7002436999c52d0331820700243801a65f14b40c8b700243801e1771a652cc6700243801a652d0331811700243801a652d03328c670025b90e006994b40cc670025390e006994b40cc67
  | 7, 2, 13 => 0x243801fa6994b40cc6700243801f76994b40c8b70024e801a652d03318b97002438014b40cc60e83170000090e006994b3ecc6600243851a652d03318b1700243801a66254b504c6700243801a652d0331809700243801c46994b40c8b700243851a652d033182070000090e006994740cc6600243801a66514b318717002438019c52d033183a700243801ec6997c52d037002006994b40cc622c0a700243801a652d03318367
  | 7, 2, 14 => 0x90e007b1dc52cc660000090e25801a640cc6600243801a65f14b40ca4700243801a66314b40c8b700243801a652d033188f7002438520052d033183a700243801a652d2740cc670025e90e006994b40cc670000090da652cc61c420600243801a652d3140ca9700243801a66894b40cc67002007b1a652d033180a700243801a652d0322c7e7002438014b40cf63183a700243801a652d0331891700243801a652d03318037
  | 7, 2, 15 => 0x243801a640cc62a458700243801a65f17152d0370000090e006994b3fcc6600243801a652d03380c6700243801a652d03318407002006994b40cc62900a70000090e007a94b40cc6600243801a659d03318a970024e90e00771a652cc670000090e0052cc61c43a60025e90e007114b40cc6700243801dc6994b4c4c6700243801a652cee31871700243801a640cc61c4587002006994d52d033180a700243801a652d033182c7
  | 7, 3, 0 => 0x243801c752d03380c6700243801dc6999c52cc6700243801ec52d3440cc6700243801a652d033188b700243801dc52d033a4c6700243801a652d03378c670000096643801a65f103600243801a65f14b40c58700243801a652d2e318b970000090e1a801a652cc6600243801a66214b40cc670024380e006994b40cc6700243846006994b40cc6700243801a652d3940cc6700243801a652d4040cc6700243801a661d4b40cc67
  | 7, 3, 1 => 0x243801a65514b40cc6700243801a652d0335cc67002438d2006994b40c8b700243801ea52d4140cc670024388e006994b40cc670024385200771a652cc6700243801a652d0322c8170000090e006998a40cc6600243801ec6994b40cc6700243801dc6994b3d8c6700243876006994b40c8b70000090e00731a652cc66002006994b40cc61600a700243801a652d4440cc670000090e006994b40cc2600243852006994b40ca97
  | 7, 3, 2 => 0x26190e006994b40cc6700243801a652cc62e471700243801a65354b40cc6700243801a65494b40cc6700243801a652d03318b7700243801dc6994b4dcc670025390e006990331858700243871a652d033d8c6700243801a652d033189670000090e00749a652cc660025990e006994b40c8b700243801c352d03318b9700243801a65b14b4e503700243801a652d033d0c670024590e0052d033183a70026290da652d03318207
  | 7, 3, 3 => 0x26490e006994b40cc6700243801b86994b40cc6700243801a65c54b40cc67002436994b40cc60801d700243801a652d0e40cc6700243801a66517c52d0370025e90e348014b40cc670000090e276993940cc6600243801a652d03318bf700243801ec6993940cc6700243801a652d0331868700243801a652d033186c700243801a640cc61605270026290e0052d033183a70025990e27801a640cc6700243801a652d03318a47
  | 7, 3, 4 => 0x243801a65f14b31871700243801a652d033180e700243801b26994b31871700243801a65614b31871700243801c36994b40cc6700243801a652d033185870025e90e006990331858700243801e26994b40cc6700243801a652d343187170000090e006996352d0360000090da65f14b40c20600243771a652d0331820700243801a659d4b40cc67002006999452d033180a700243801a652d03318bd700243801a652d033184f7
  | 7, 3, 5 => 0x243801a640ce031858700243801a652d3140c8b700000966006994140cc660000090e006994b3183160000090e005f14b40c3a600243801dc52d033183a700243801a65f14b40cee7000006994b40cc60800a60000090e007719452cc66
  | 8, 0, 0 => 0x90e006994b4c503319e5990e006994b40cc6790e34801a652d03319e43876006994b40cc6700243801a652d0322da43801a66314b40cc6790e007dda652d03319e43801c46994b40cc6790e006997c52d03319e43801a652d3440cc6790e006994b40cc62e5c0090e00771a652cc66002438014b40cc60e9a43801a652d033b8c67002436994b40cc6081a43801a66514b40cc67
  | 8, 0, 1 => 0x90e006994b40cc6081e43801a652d033183a790e006994b50503319e43801a652d033a4c6700243801a652d03319a4389e006994b40cc6790e006994b40cc6029c00801a652d033180a600243801a65f14b40da43801dc6994b40cc6798a43801a652d03319c0090e006994b31871690e14801a652d03319e43801a652d033d8c6790e006999c52d03319e4e90e006994b40cc67
  | 8, 0, 2 => 0x243801a652d0331858790e006994b40cc6291e43801ec6994b40cc6790e006994b40cc622de43801a652d3940cc6790e006994b40ce0319e5e90e006994b40cc6794e43801a652d03319e43801a652d03318a9790e006994b40cc61c5c0090e006990331858690e006994b40cc6275e43801a652d03318b17
  | 9, 0, 0 => 0x90e006994b40cc66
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
  | 0, 0 => 0x1f807f81f807007c7871e6001c73666d9507e38c99926a00ff83878e1907e07f807e07001fff8001ff0000007fffff
  | 0, 1 => 0xf800007ffffff80000007e07f81fff8001fff800007ffffff800000001ff07ffffffffff07ffff80000007e0007ffe00
  | 0, 2 => 0x666d95ffe38c99926af800007ffffff8000019926af8ff83878e19f800007ffffff80000078e19ffe07f807e07
  | 0, 3 => 0xf8000000000007e0007ffe000000007ffe00001f807f81f80000007f81f807007c7871e60000007871e6001c73666d95
  | 0, 4 => 0xf81fff80001ff81f83800019ffe07f807e07f81fff8001fff8007f800007ffffffffffffffffff800000f800007fffff
  | 0, 5 => 0x1c73000195ffe38c99926af81fff8001fff8038c80006af81fff80001ff81f83878e19f8ff83878e19f81fff8001ff
  | 0, 6 => 0x7ffff800000001fff800000001f807f81f8001f800001f800007c7871e607007c7871e600007c0001e6001c73666d95
  | 0, 7 => 0xf81fffffffff001ffffffe00ffffffffffffffe0007ffe00f81ffffffffff81fff8001fff81fff800000f80000000000
  | 0, 8 => 0xffe38c99926affe07f807e07ffe07f801207ffe00c801202f8ff83800e19f8ff83878e19ffe07f807e07f8e003800e01
  | 0, 9 => 0x7007c007006001c73006d95000073666d95001c73666d95000073006c05ffe38c80126affe07f801207ffe00c99926a
  | 0, 10 => 0xffe07f800000f8000000000007ffff80000007e07f80000007e0007ffe0007e000007e0007007c0071e607007c7871e6
  | 0, 11 => 0xffffff807fff07ff80007ff8ffe07fffffff07e07fff81f8fffffffffffff81f807f81f8ffe07fffffffffe07f807e07
  | 0, 12 => 0x1c73066c15001c73666d95001c03060c11ffe38c81920af8ff83818219ffe38c99926af8ff83878e19f8e380818208
  | 0, 13 => 0xf81f80078018f8000000000007ffff80000000ff8380000007e0007ffe0000e000078e00001f807f81f8001f80078018
  | 0, 14 => 0xf8ff83ffffff00ff83f871e6ffffffffffffff007c7871e6ffffff87fe1ff8ff83fffffff8ff83878e19f8ff83800000
  | 0, 15 => 0x7007c7871e607000c181062ffffff87fe1f07e00007fe00071ffc07f01ef8ffff878fff00e07c078fe6f8ff8f878e7b
  | 1, 0 => 0x7ffff80000007e38c80000007e0007ffe0007e000199200001f801981f8001f807f81f800038019806807007c1811e6
  | 1, 1 => 0xfffffffffffff81c73666d95ffffff9993ffffe38cffffffffe38c99926affe38c800000ffe000199200f80000000000
  | 1, 2 => 0x71c0f1e1c73ffe3ff99fe6f0003f319ec6dffe38f999e6bffffff9993ff07fc73199395ffe38cffffff07e38ce66d95
  | 1, 3 => 0x73606d8500007c6061e6000070606184000000000000000070000000000000606000000000600180ffff8f9f9e7b
  | 1, 4 => 0x1c70666194fffc0ce61392001c00660190000000000000001c00000000000000660000f8e3f0e1e38c
  | 1, 5 => 0x1c00666d90000070666d84f8038ce66c6a001c03666c11000073666c05000000666d95000000666c00000000000000
  | 1, 6 => 0x1c73660190001c73606184f81c7319926a001c73060c11001c73006c05001c73000195001c73000000000000000000
  | 1, 7 => 0x666c00000000000000001c0066019000007060618407e38c99926a000073006c05000000000000001c73666c00
  | 1, 8 => 0x1c737fffff001c73666d95001c73666c00001c73660190001c73606184001c73000000001c00666d90000070666d84
  | 1, 9 => 0xf81c737ffffff800007fffff001c737fff95001c737fedfd001c737e7df707ffffffffff001ff37fedfd001fffe66dff
  | 1, 10 => 0xfffc7fe67f97ffe07f807e07ffe07fe67e07f81fffe66dfff81fff8001ff001fffe66d95001ff3666dfd001c7f666df7
  | 1, 11 => 0x780000f8fff3e7ef9df8ff83878e19f8ff83e7ee1900e00067ee00001ff367ed9d
  | 1, 12 => 0x700000000000000707861e407000c7811e2f8e003f80fe1f81ffff801ff00007c7801e60000007871e60000007801e0
  | 1, 13 => 0x7007c0001e607007c0000000000000000000700007871e0070070787184ff1f83f87019070000787000000000000000
  | 1, 14 => 0x7c0001e600000000000007007c78700007007c7801e007007c60618407007c181062ff007c078e1907007c007006
  | 1, 15 => 0x7007c0000000700007871e00700007870000000707861e40000007801e000000000000000007060618400ff83878e19
  | 2, 0 => 0x7ffffffffff07e07c7fffe607e07ff87fe707007c7fffff07007c7871e607007c78700007007c7801e007007c606184
  | 2, 1 => 0x7007f787de7ff1ffff871fff81fff8001ffff007c7ffffff800007fffff07007c7fffe607007c7ff1fe07007c7e7df7
  | 2, 2 => 0xffe38c99926a07e07c79f3e6ffe38cf993ea0003807981e8ffe07ff87fe7ffe07f807e0707e07ff871e607e07c787fe6
  | 2, 3 => 0x7007c7871e607007c7e71e6001c737e6df5001c73666d95001c73666d95001c737e6d95001c007e01f0ffe3fcf9f3ee
  | 2, 4 => 0x71c7f00000007007c7e7de607007c7871e607007c7871e6071c737e7d95001c73666d950700007e7c00071c7c7e71f6
  | 2, 5 => 0x1c737e6df507007c7871e6001c73666d95000000000000071c7f7871e607007c7871e6071c7f666d95001c73666d95
  | 2, 6 => 0x7f81e0001c007f8190f8007fff80070000007f8000000000000000000000000000071c7f7e7df707007c7e7de6
  | 2, 7 => 0x1f807801e0001f80660190001f80198068001f80078018f81f80007e07001f800001f8001f80000000000000000000
  | 2, 8 => 0x1f800000000000007f81e00000007f80000000007801e0001c0066019007e07f807e07000000000000001f807f8000
  | 2, 9 => 0x1f807ff1fe001f807fedfd07ffffffffff001f807fffff001f807f81f8001f807f8000001f807801e0001f80660190
  | 2, 10 => 0xf8ff83878e19f8ff83ff8e19001f837f8df9f81fffff81fff81fff8001fff81f807ffffff800007fffff001f807ffff8
  | 2, 11 => 0x1ff07fe1fc001f807f81f8001f807fe1f8ffff8cff93faffe38c99926affff8c99926affe38cff926af8ff83ff8ff9
  | 2, 12 => 0x1f807fedf8001f807f81f8001f807f81f8001c737fedf5001c737fed95001c73666d95001c73666d950000007fec00
  | 2, 13 => 0x1ff37f81f8001f807f81f8001ff37e6df5001ff3666d95001c73666d95001ff3000000001f837fedf9001f807fedfd
  | 2, 14 => 0x1f807f81f8001c737fed950000007fec00001f807f81f8001c737e6df5001c73666d95000000000000001ff37fed95
  | 2, 15 => 0x7007c7871e607007c7871e60700007ff000001ff37fedfd001ff37f81f8001ff3666d95001ff3000000001f807fedf8
  | 3, 0 => 0x71ffc7f81f8001f807f81f8071ffc7871e607007c7871e6071ffc000000071f807ff1f8001f807f81f807007c7ff1e6
  | 3, 1 => 0x7007c7871e6001c73666d9507007c7ffde6071ffc7ff1fe07007c7ff1e6001f807f81f807007c7871e6000000000000
  | 3, 2 => 0x7e000078e0007e000007e00ffe0000001ff07e000000000000000000000071fff7ffdff001ff37fedfd001f807f81f8
  | 3, 3 => 0x70000787000000000666c00001fff8001ff00000000000007e0007f800007e00078700007e000666c0007e000199200
  | 3, 4 => 0x7e0007fffff07e0007ffe0007e0007f800007e00078700007e000666c0007e0000000000000007fec000000007f8000
  | 3, 5 => 0xffe07ffffe07ffe07f807e07ffe0007ffffff800007fffff07e0007ffff807e0007fffe607e0007fff9507ffffffffff
  | 3, 6 => 0x7e0007ffe0007e0007fff80ffe38cfffe6affe38c99926a07e00c7ffe62ffff83fffe19f8ff83878e19ffff83878e19
  | 3, 7 => 0x7fc737ffe0007e0007ffe0007fc73666d95001c73666d9507fc7300000007fc007fff9007e0007ffe0007e0707fff84
  | 3, 8 => 0x7e0007fffe007e0007ffe0007e0007ffe0007fc737fff9507e0007ffe00001c737fed95001c73666d95000000000000
  | 3, 9 => 0x7e0007ffe0007e07c7ff1e607e07c7e7de607e07c7871e607007c7871e607e07c00000007e00c7fffe207e0007fffe6
  | 3, 10 => 0x7e0007ffe0007e0007ffe0007007c7ff1e60000007f81e007007c7e7de607007c7871e600000000000007e07c7ffe00
  | 3, 11 => 0x7e0007ffe0007007c7871e6001c73666d9507e07c7fffe607e07c7ffe0007e07c7871e607e07c00000007e0007fffe0
  | 3, 12 => 0x7ff807ffe0007e0007ffe0007ff807f81f8001f807f81f807ff8000000007fc7f7ffff707e07c7fffe6
  | 3, 13 => 0x1ff37fedfd001f807f81f8001c73666d9507ff807ffff807e0007fffe007e0007ffe00001f807fedf8001f807f81f8
  | 3, 14 => 0x7fffc7ffffe07e07c7fffe607e0007ffe00001f807f81f807007c7871e607fff37ffffd07e0007ffe00
  | 3, 15 => 0x7ff8000000007e07c00000007e000000000001ff3000000001f8000000007007c000000001c730000000000007fffff
  | 4, 0 => 0xffffff878e19f8ff83878e19ffffff807e07ffe07f807e07ffffff8001fff81fff8001ff07ffffffffff07ffff800000
  | 4, 1 => 0x7ffffe66c0007ffff80000007ffffe6019007ffff80000007ffffe0618407ffff800000ffffff99926affe38c99926a
  | 4, 2 => 0x7ffff80000007fffff801e007ffff80000007ffffe66d9507ffff800000001ff3666d95001c73666d95000000000000
  | 4, 3 => 0x7007c7871e6001c73666d9507fffff871e607ffff80000007e07c7871e607007c7871e600000000000007fffff87000
  | 4, 4 => 0x7ffffff81f807ffff800000001f807f81f800000000000007ffffff800007ffff80000007fffffe7df707ffff800000
  | 4, 5 => 0x7ffff800000001f807f81f807007c7871e607ffffffedfd07ffff800000001ff37fedfd001f807f81f8001c73666d95
  | 4, 6 => 0x7ffff80000007e0007ffe00001c73666d9507fffffffe0007ffff80000007e0007ffe0000000000000007fffffff1fe
  | 4, 7 => 0x1f807f81f800000000000007ffffffffe607ffff80000007e07c7fffe607e0007ffe0007007c7871e607ffffffff95
  | 4, 8 => 0xf8ff83878e19ffe07f807e07f81fff8001fff800007ffffff8000000000007fffffffff807ffff80000007e0007ffe00
  | 4, 9 => 0xf80000000000f81c73666d95f81c73000000f80000666c00f80000000000f81c00660190f80070606184ffe38c99926a
  | 4, 10 => 0xf800007f81e0f800007f8000f80000000000ff1c7f7e7df7ff007c7871e6ff007c000000ff0000787000f800007801e0
  | 4, 11 => 0xfffc737fff95ffe0007ffe00ffe000000000ff1ffc7ff1fef81ff37fedfdf800007fec00f81f807f81f8f81f80000000
  | 4, 12 => 0xfffffffffe00ffffffff81f8fffffff871e6ffffffe66d95ffffff800000ffff807ffff8ffe07c7fffe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24d942a80a00304b42820a0012c312224800241840880200069010284000120210024000004940000a0000000000000
  | 0, 1 => 0x580000005a07580000005a073804940001ff38000000015f38000000015f036db52aa4a0036db52aa4a00369212aa400
  | 0, 2 => 0x8000044491572418419926a70000011124a70000011124a686901078e19680000050a19680000050a19592021007e07
  | 0, 3 => 0x780000555b5f4369217ffe00400000555a00224d947f81f82000005501581304b47871e6100000505146092c31666d95
  | 0, 4 => 0xa81202800019a8120280001999206b8024079804de8000a798004a8000077b6db57fffff7b6db57fffff780000555b5f
  | 0, 5 => 0x81452000195b2438c88806ab0069c8000eab0028c80006ab8124a80001fe81202850a19a87b03828419a816968000b9
  | 0, 6 => 0x837fffaaa4a08016de8000a0225f942a81f82016940001f81004dc5051e61304fc2821e61004dc0001e6093c73222595
  | 0, 7 => 0xf816ded55bffc016ded55aa0bb7fffaaa5ffbb7b6baaa55fb816de8001ffb816de8001ffb816de8001ffb8124a80015f
  | 0, 8 => 0xd6c18c889222d5a029803602d48008801202d48008801202e8b203800e19c8e903828e01c9a023802e01c8a003800e01
  | 0, 9 => 0x150068007006093473006d95092063446d15092c73226c85092063006c05f4828c80126adc804a801207f4800891124a
  | 0, 10 => 0xdda06b807e07dc804a805a0787edffaaa4a085a06b80240047e9212afe0045a021007e001504fc0071e61704fc2870a6
  | 0, 11 => 0xfdb6ff807fff65b6b5007ff8fda06bd57f5fa5a06bd52558dfedffaafea7decddeaadaa7dda06b807e07dda06b807e07
  | 0, 12 => 0x93863066c15093c33262c91083803060c11f4c30881920ae8d302818219e2c384898228e0eb01838608e0c300818208
  | 0, 13 => 0xe8db02878a19e89202850a1983ffb7aaa4a080fb0382840043e9212fae0040e901078e00225f942f80b8205b00078018
  | 0, 14 => 0xf8fb03d7df5f90fb03d2d546ebffb7afaeb9eb96b6ad2ab9e9fb2387ae19e8fb03878e19e8fb03878e19e8fb03878e19
  | 0, 15 => 0x1704bc3830e216008c181062fdfb6b87fe1f45e92107fe00355b6807f01ef8ffdf878fff50eddd078fe6f8fb8f878e7b
  | 1, 0 => 0x87efbdaaa4a086c38c88802047e9213bb60046c1001992002257941981f8224f943b80e82243841980681604dc1811e6
  | 1, 1 => 0xf7efbdbbb6eaf5ae39b336caf6c79c9992eaf6c38c99926af6c38c99926af6c38c99926af6c30899924af4820891124a
  | 1, 2 => 0x1e388f1e1c73ffe3ef99fe6f2b63e719ec6dfee38f999e6bfed7de9993ff4ed552199395fec38cdddb7f8ec38cccc935
  | 1, 3 => 0x92473606d851104fc6061e6010470606184000040404104010470202080010020606000000410600180fefb8f9f9e7b
  | 1, 4 => 0x12821222400011c70666194d49c18e61392001c10660190001000440110001c10220080000800660000e1c770e1e38c
  | 1, 5 => 0x13c31666d90012c71666d84b12aade66c6a093823666c11092863666c05092821666d15012821666c00000000444800
  | 1, 6 => 0x13c73662590013c73626584713c733336ca093c73262c91093c73226c85093c73222595013c73222480001042000000
  | 1, 7 => 0x93863666d15093863666d15081c526649950914726469950a51c64cc935093063446d15081042444915013c73666c80
  | 1, 8 => 0x93c73666d95093c73666d95093c73666d95093c73666d95093c73666d95093c73666d95093c73666d95093c73666d95
  | 1, 9 => 0x793c73777fdf781042555b5f493c73777f95293c73776ddd193c73767dd70b7df76eedb50b7df76eedb5093cf7666db5
  | 1, 10 => 0xddbc7be67f97ddb06bc47f17dda86be67e07b93effe66dffb816dec449ff893effe66db5293ef7666dfd193cff666df7
  | 1, 11 => 0x5001400204942800a0020000780000e9ff73e7ef9de8fb43c7cf1de9fb23e7ee1941e92167ee00297f7367ed9d
  | 1, 12 => 0x700202820000304f47861e416049c7811e2caa497f80fe1ba16def801ff1204dc7801e61204947851e60204947801e0
  | 1, 13 => 0x1704fc2821e60704fc2820a00400480000000704b47871e0070470787184af1222f87019070020787000040000505000
  | 1, 14 => 0x1404dc5051e61400485051460704fc7870a00704fc7821e00704fc6861a41704fc3830e26f04fc2d2ab91704fc2870a6
  | 1, 15 => 0x1704fc7871e61704fc7871e61700687871461704fc7871e61604dc7851e61604dc7851e61504787071c614694952d546
  | 2, 0 => 0x176dfd7af5e6176dfd7af5e61724fd7875e61704fc7871e61704fc7871e61704fc7871e61704fc7871e61704fc7871e6
  | 2, 1 => 0x1f24ff787de7bf16fef871ffbc16ded051ff7f04fc7d7bff7c0048555b5f5704fc7d7be63704fc7d71fe1f04fc7c79f7
  | 2, 2 => 0xf6c3ccd9d36e57c5fc79f3e6f6c79cf993ea2247947981e8dfa4fff87fe7dda06bd07f4797a4fff875e657a4fd787fe6
  | 2, 3 => 0x1714fc7c71f6170cfc7e71e60b3cf77e6df5093c73766dd50b3cf76e6db50b3c737e6d95021c947e01f0f7c7fcf9f3ee
  | 2, 4 => 0x73cff2a24a0172cfd7e7de61704fc7c79e6172cfd7a75e60f3c737e7d950d3c73767d950728217e7c00171cfc7e71f6
  | 2, 5 => 0x1f3cff7e7df71f14fe7c79f71d3c7b767dd71c104a545957173cff7a75e61714fe7871e60f3cff6e6db50d3c7b666d95
  | 2, 6 => 0x24d947f81e0025d107f81909a494aff80070249007f80000000005500000249002a80001f3cff7e7df71f3cff7e7df7
  | 2, 7 => 0x25f947a81e0025f946e81b0225f943b80e8225f942f80b85a5f942adaa7225f942a81f8025f942a80a0001200000000
  | 2, 8 => 0x225f947f81f8225f947f81f8225b007f81582216947d01f8201e107701d8213221552558201200550158025f947f80a0
  | 2, 9 => 0x325f947fd1fe2a5f947fc9fd237fb57fa5f8225f947f81f8225f947f81f8225f947f81f8225f947f81f8225f947f81f8
  | 2, 10 => 0xe8fb03d78f59eafb03ff8e192a7f977f8df9ba5fdeff81ffb816ded501ff7a5f947fdbff781200555b5f625f947fdbf8
  | 2, 11 => 0x235ff47fe1fc225fd47fc1fc235fb47fe1f8f6df9cff93faf6d38cdd937af6df9cbb92eaf6cb8cff926aeaff97ff8ff9
  | 2, 12 => 0x237fb57fedf8225f947fc9f8237fb57fa5f80b7df77fedf50b7d737fed95093c73776d950b7d736eed950369217fec00
  | 2, 13 => 0x237ff77fa5f8225fd67f81f80b7ff77eedf50b7ff76eedb5093e73666d95037ff72aa4a02b7fb77fedf92b7fb57fedfd
  | 2, 14 => 0x2b7ff77fedfd2b7f737feddd2b7b637fed5d2a5fd67fc9fd2b3ef77f6dfd293e73776ddd28124255495d0b7ff77fedb5
  | 2, 15 => 0x1704fc7d71e6174dfc7af1e60749207ff0002b7ff77fedfd2b7ff77fedfd2b7ff77fedfd2b7ff77fedfd2b7ff77fedfd
  | 3, 0 => 0x275ffc7fa1f8265fdc7f81f8175ffc7af1e61716fc7871e6075ffc2aa0a0275fb47ff1f8265f947fd1f8174dfc7ff1e6
  | 3, 1 => 0x3f16fe7d79ff3d3e7b777ddf176dfd7ffde6375ffc7ff1fe375ffc7ff1fe365fdc7fd1fe3716fc7d71fe34124855515e
  | 3, 2 => 0x47e9212fae0047e9212afe003fe9212aa55f07e9212aa4000480000000003f7fff7ffdff3f7fff7ffdff3e5fde7fd9ff
  | 3, 3 => 0x4780207d7a0045a821777e00448494555aa0448000555a0007e9217fa40007e9217af40007e9216eec0047e9213bb600
  | 3, 4 => 0x47e9217ffe0047e9217ffe0047e9217ffe0047e9217ffe0047e9217ffe0047e9217ffe0047e9217ffe0046c9007fda00
  | 3, 5 => 0xdfe96bfffe07dda06bd57e077fe9217fff5f7c8000555b5f67e9217fff5857e9217fff464fe9217fff1547edb57ffea0
  | 3, 6 => 0x47e9617fff0447ed317fff80f7ebadfffe6af6c38cddda6a57e9ad7ffe62effb23fffe19ecfb03d7de19effb23afae19
  | 3, 7 => 0x47fd737ffe8047f9637ffe000ffd736eed950dbc73666d9507fd732aa48047fd317fff9047f9217fff1047ed717fff84
  | 3, 8 => 0x47edb57fffe047e9217fff4047edb57ffea04ffd737fff954ff9637fff154ffd737fff954dbc73777f954c9042555b15
  | 3, 9 => 0x47e9697ffe0017edfd7ff5e617edfd7efde617edfd7af5e61784fc7871e607edfd2aa4a057edbd7fffe257edb57fffe6
  | 3, 10 => 0x57edfd7fffe657e9697fff4657cdfc7ffbe656cddc7fdbe657acfd7f7fe65784fc7d7be6548048555b4647edfd7ffea0
  | 3, 11 => 0x5ff96b7fff575f94fe7d7bf75dbc7b777fd757edfd7fffe657edfd7fffe657edfd7fffe657edfd7fffe657edfd7fffe6
  | 3, 12 => 0x649200555b5847ffb57ffea047fb217ffe0027ffb57fa5f826df947f81f807ffb52aa4a05ffdff7ffff75ffdff7ffff7
  | 3, 13 => 0x6ffff77ffffd6edfd67fdbfd6dbe73777fdd67ffb57ffff867ffb57ffff867fb217fff5867ffb57ffff866df947fdbf8
  | 3, 14 => 0x84924a80000077fffd7ffffe77fffd7ffffe77fb697fff5e76dfdc7fdbfe7796fc7d7bfe6ffff77ffffd6ffb637fff5d
  | 3, 15 => 0x87ffffaaa4a087ffffaaa4a087fb6baaa40087ffffaaa4a086dfdeaa80a08796fea820a085be7ba2248084924a800000
  | 4, 0 => 0xefffffafaeb9ecfb4b878e19dfffffaafea7ddb26b807e07bfffffaaa5ffbc96de8001ff87ffffaaa4a087ffffaaa4a0
  | 4, 1 => 0x87ffffeeeca087ffffeeeca087ffffeea5b087ffffeea5b087ffffeae5a487ffffeae5a4f7ffffbbb6eaf6d3ce99926a
  | 4, 2 => 0x87fffffaf4a087fffffaa5e087fffffaa5e08fffffeeedb58fffffeeedb58fffffeeedb58dbe7be66d958c924ac44915
  | 4, 3 => 0x9f96fefc79f79dbe7bf67dd797fffffaf5e697fffffaf5e697fffffaf5e69796fef871e694924ad0514687fffffaf4a0
  | 4, 4 => 0xa7ffffffa5f8a7ffffffa5f8a6dfdeff81f8a4924ad5015887ffffffa4a087ffffffa4a09ffffffefdf79ffffffefdf7
  | 4, 5 => 0xb7fffffff5feb6dfdeffd1feb796fefd71feafffffffedfdafffffffedfdafffffffedfdaedfdeffc9fdadbe7bf76ddd
  | 4, 6 => 0xcfffffffffb5cffb6bffff15cdbe7bf77f95c7fffffffea0c7fffffffea0c7fb6bfffe00c4924ad55a00b7fffffff5fe
  | 4, 7 => 0xe6dfdeffdbf8e4924ad55b58d7ffffffffe6d7ffffffffe6d7ffffffffe6d7fb6bffff46d796fefd7be6cfffffffffb5
  | 4, 8 => 0xfcfb4bd7df5ffdb26bd57f5ffc96ded55bfffc924ad55b5ffc924ad55b5fe7fffffffff8e7fffffffff8e7fb6bffff58
  | 4, 9 => 0xfe96defd5bfffdbe7bf77fdffdbe7bf77fdffdba6bf77f5ffdba6bf77f5ffc9e5af75bdffd967af57bdffed3cedddb7f
  | 4, 10 => 0xfedfdeffdbfffedb4affdb5ffedb4affdb5fffbeffff7fffff96fefd7bffff96fefd7bffff926afd7b5ffe96defd5bff
  | 4, 11 => 0xffff7bffffdffffb6bffff5ffffb6bffff5fffdffefffbfffffffffffffffffb6bffff5ffedfdeffdbfffedfdeffdbff
  | 4, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 615 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 615 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 15 600 = true)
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
private theorem wjoin_576_615 : ∀ i, 576 ≤ i → i < 615 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_615 : ∀ i, 384 ≤ i → i < 615 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_615
private theorem wjoin_0_615 : ∀ i, 0 ≤ i → i < 615 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_615
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 615 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_615 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 615 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 29 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := z4_b0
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
private theorem z5_c6 : span (Z 5) 9 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 201 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 201 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 201 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 201 → Z 5 i = true := z5_m2_0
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1312 → Z 6 i = true := range_split z6_m2_4 z6_b40
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1312 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1312 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 25 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 857 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 857 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 857 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 857 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 857 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069326503936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069326503936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069326503936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110379__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110379__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744069326503936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744069326503936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110379__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110379__k11

theorem PEqualNP.Outside.V_meta_110379__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427385163776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110379__k11.Seven.upper, PEqualNP.Outside.V_meta_110379__k11.Seven.lower⟩
