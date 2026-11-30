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

namespace PEqualNP.Outside.V_meta_112451__k11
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
def goal_63 : Nat := 0xfff8cc00a0000000fff8cc00a0000000fff8cc00a0000000fff8cc00a0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (13, 29), (14, 46), (15, 31), (15, 47), (19, 51), (20, 52), (21, 29), (21, 53), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 58), (27, 31), (27, 59), (28, 29), (28, 60), (30, 31), (30, 62), (34, 42), (35, 43), (35, 51), (36, 52), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 56), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [10, 11, 13, 14, 15, 15, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 50, 50, 50]
def r2sG : List Nat := [42, 43, 29, 46, 31, 47, 51, 52, 29, 53, 54, 31, 55, 56, 29, 57, 58, 31, 59, 29, 60, 31, 62, 42, 43, 51, 52, 53, 46, 54, 47, 55, 42, 56, 43, 57, 46, 60, 47, 61, 52, 56, 51, 53, 57, 51, 54, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [53992423169336, 43092165536307, 33102155232029, 25504021880115, 49689133724728, 55074820536372, 49646352741162, 16660565931050, 29786440741917, 55191155258410, 25482698631709, 29902067542579, 29898025088051, 54044030151219, 49645914764074, 55074872368435, 29786423964701, 33200552096564, 33200484987704, 55186289204531, 43092164621363]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 167
  | 6 => 1316
  | 7 => 907
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53b4730452c9242e515079bc5140bf8a4ffaa5d14f29cdb14eddbe0e4ebcf4e74dc65a374c889a2049710c9048ea7d8247b9567b476176c4451264d9449543073f01617d3e6dec593e400e993e04ca573dc192583d6a6bde3d2cf15e3cd8bf1f3c8580643c753dcd3b821b443a8412d935470b983398e6dd3298c17d30380ba029e2d9e929a9795a28e1468627f6f7e027d740212726855e25501db32249b8ef21394d8b210111c11fcacef91f44884e1f139f521b676096197b4991170a0ac616294d7a14221895139ebe3c104a20d60f0030a60e7033040dfde1480bf6c54109c1d963083cc9650524cb04041930c1036a2c0603008659022e35b10208b0e3
  | 5, 1 => 0xbc506f0eb7980d46b690ba99b6638c64b3e64975b2cc4cb8b0b68054b02905adaf500badab732be0aad3709daa891512aa63c91fa94bc335a90e48b5a905a175a84ab352a299cae39f31e3a49e950eb49b567743966dbe8d94aa7cc793fb258a93216d928ea2524a8da3e79f8d278fcb8d1aa4e28c4b3e8e8a88da6583ac1cfc821d84c781286c5a7cd9af1e7bea593e7be97ea57bba89477aed95b07a9d3b407a4acb9f7957b428767ce2347659f05b75ad4dac754382d27477ff10709e1e5c6d3d38f566da3d7565d6d85565953ffa6416474462531cc8603e23f55fd9e9c25f32447a5e56b73459f2b0ab58e8b88557bccbeb576ce0d9545b440153bf8522
  | 5, 2 => 0xffd43436ff6e2c71fe12958efcbe428afac704aff988c63ef2f2f485f2f2dc26f2d81eb5f23f14b1eed4b2e3ed5a0ed6eb8abd9deb1cb058e7fa00c7e727e803e3b000cce316526be29abae2e1a06b00e1866df1e1528627da8e52cfd769ce4bd75bc975d4362b4dcc9b4939cbc8e274cb139bd1c97ae313c6f52d1bc62aa338c50eb80fc3158424c2f9036dc222749dc1fc2c79c183df69bdca002e
  | 6, 0 => 0xd8980780d792bc50cb26ec30c36effe0c1b642b0be45d6c0be385490bcaffed0b9362a20b41d7910a5bd7e109b48a700935e1c208ddd1ec08cea7750898f0cd08837805087ac7bd087600ac0813f2c10809d43707f238ae07e8fdfb07b1435207958bad077dd3d4077d926007441a2a0711436506fc084b06fbdb8d06fbca9d06dcd7ee06d8340c06aa428206a0f18c0625450a060dde4505d132ca05a0c9810591e87b0578b830049fc885047f78e8045a31c50411e618039af62602cf3d8b0282d72b0276de4e0247464a020c917501d1a7a201cfc985019395640179c445015e878b014169470135d8f100f0f7d200db7f0a00d2cec200405c1f00094a57
  | 6, 1 => 0x183566f6181fee2e17a4fc3a1766b2a617616bc0173201d61730984e172fbdb516f2b71316c5481d1696c49016873d4315bfdec715ad4233153af07715231f5a151f003d14dca63e14b67c2e14800fa2145a67be14390a6913f8877413bfec8213a0a4171388ab8e1357029e13376c4f1333d4701300680312cfa25212ba71a6125b452f1257206612529928123d766412383f1a11e323be11c8e3bc116e904711647fb010e3b43c10b0d6d4108d6dfb107ccc2b1076162810583fa80fc6c43a0f5c6d170f4cb4460f3882430f25242b0f1fda390f1d4f220edf44480ec97f570ea401460e62efad0e38b01a0de3c6b80ddbb0630dd920b80dbe9d660d92f77c
  | 6, 2 => 0x23844d18235c62ab23235b0322ed074d22cbf1f522a46fc5227d76022279f76822620b692253b8b02251ff682244764d220ed72c220256a921e610cf21ce3b24215bed4a21442ef421394d8b20f75b5a20f4f61620ee334f20cce04720b95de6209e212c2079e93120232cb22012dee11ffca32d1fe8adaf1f87832b1f8163731f1208151ef4fbe41eb8c9421e99e3811e94d6421df4908f1d9d3f6a1d9b67cf1d793c9f1d63c3d71d5b138f1d3b8dad1bf18f371b722db31afc76ca1adbcd6b1ab036231a26422919f39cb519e56f5f19dd2bb219801457195fc4ba195d11de195bbb35195ba19d194b89451939724f190f85b218f7901a18a5700018770a9c
  | 6, 3 => 0x31c9766531c608d631b3fd9d312ed1bd30cbe07c309c702a3098a7a13073fd1f305a5ddd3058c0652ff0bbd72fd678f22fc31bc12fbb95322ef8ef9b2ec5bb312ec403f42e63948d2e5ce8c32e4ecb8a2df95cc42d7c113b2d7142332d6cede02d15b2c82cd4fb9f2c6fcbe02c07d9562bdc6d1a2ba593ef2ba33f772b6789152add4adb2ad2fc432a24ac5929e98c4a29c9c7df29b13d062986c81e294708c5293ab390288c9a65287524372874d9422860e3f228361d3a27bc713127bad7dc27717422277100c2271c0af926fe5a3b26bb471926b7adad26a38d71265163c9264d853d2641dc7c262c23dc25e9535a25a9f5f825939c47250324b12401a4d0
  | 6, 4 => 0x3e1787fc3e13f52c3d6a6bde3d59fd5a3d5525143d0964093d03a79b3c9b23ae3c998df33c88317d3c309ec03ba996df3b97efe33b2b8c203b22284e3afe19303ae911df3aba668c3a8d9b7c3a7849183a7822b439f7657e39efcfc439d5d0ac399f79f5397c2e23397bcf7039716f6039424d523882791f3873d977381bf61a381b167138167ae63812bc173800b9603784bb97372947ae370d76eb36b3d5e1369cb653363250b43604e1be35bd609135a9023835561907354ed709354e2362353acf9b34ecdbd434ce342b34cd8b4b34477e9433c3db0a33bb8756339e1af9334db63e3334e2be333277b3332e550832905c96321213ce31cb3db931cae3f5
  | 6, 5 => 0x491b744b490a157348f4880a48dc2ce348d83da6486b64bf47ba6131476781d14732a8f046f4629b46d93eaa46c276fb469a77254684d0d5466e751a4618114d460082e445ecefed45d1d18145cf542245bf80f745aafb8845aa082f452dd6fb4509764244bc1bd744a77b0d44a5e0ed44920245446a008d445a1ada4423555643f18ef843d99d0543a44fc643205b5642ea2c6742d9a89642d39671427fa2ca41d0b38c41676f024124271e4122f784411f391140e6d24340e41ea940c1865040af2504402a721a3fa6ae2d3f79ded03f72ef1b3f71cbe63f6dc2573f64bba13f4d2ac13f0f2d2f3eb96c723e9565c43e5889e93e34a48a3e3495853e19c86e
  | 6, 6 => 0x54cf2bb854b5fefb548d40e654835b5c546fa0ed5448f617542fa9575415a57f53d9e84553c5a94f53b3228f5346aa80532ef7a352f41fe152e5fe1d52a7fbef5295d8ff52112e4251d9883e51c8501851b63498515e6cf9515267f851042cd050ef708950e67cac50ae1bbf502fe964501631724fbf89bc4f6cd6a04efc39e04ebb874b4e51bb324e24dc4f4def34be4dd467a74daffe394da585d64d94e8e84d54c2514d5425494d4ed8184d4e38404d0522bd4cfc41ec4cf673834ce105324cc978274cb16f3d4c90df3d4c4f74084bd252364ba3d5f54b86fea84b6f44bd4b3cfb964b367c5a4b213aa84ae52d904a63575a4a1021ad49aa6efd4979c319
  | 6, 7 => 0x614757af613bd13b61313ef8612fbfda612834fa61104d2d60e2802c60cd62da605f4d41605629eb604a91e86025c7b46012bb0b5ff46bb55ff120485fd17b735fb4ab965f32447a5f23304a5ec9a9675e60a6bd5dc32cc05d17aff05d081c555c8091a95c7be4695c7b13fb5c6f92b05c5f6f745b4e64d85b4466685b419de15af182335abdb0d15a9fccc95a884db65a82c9205a4a35135a3ab9d059dadce459d783b55978c9655956c09e5951222e592e034459103f3e58df139658c3bd3f58b8db0a5890fe33587dceb957e86c0c57936a2d575614875722f9d856cf1f1956b8adc256934c7f55fa041655d024dc55b4877655972db9550abdec54d31b00
  | 6, 8 => 0x6c1f7fc56c08eb346bc4638e6bab8e4b6b9577d26b748c796b6be00d6b50fa1b6b4548f06b324e146af046ca6a937e0a6a7a24be6a77798b6a60d4496a5b304c6a4084ac695fe4d26923f966690ea34068f336c768d926e16899b2cf6846f5ca6842f3956817d74768142456679aee0e671e27a76710b3c066f9fad26659dae16632b3ca65e3bd0565bdfac265acf12965953ffa6581a1616564cbee6560cf94653e4dc66518378f65116b2264cf1649649790ec648dba396489caf16453d40e644cb1436403955063e127f563d9222c63cc1f80637c2a996343286f63289ee862e996dc62d7517862d41e1462d0bb8b627534ba626a2d946191bb0f615ffae8
  | 6, 9 => 0x77c9e2ae77c33c61776f8041776634ae775caee97730f7cf771adf5076ed538b76e3448f76b49a0b76921639760ff42c760d33a87601fb9d75f1962675ea0aa775db4fb375c150cf75812e52757b05b375538bfe74fd45bd74cc0a5b747a482474650d0a738e49c9737d9e1e72dd5fa2729c434e722597be72221db97206a3bd72069c6171fe82f271dac97b715b5fcd7152866a70e8ab1970caec6670910d8670778bd670744668705b80cb704b95257041abca6fa29ee66f8047b06f7596346eb8acbb6e67fb316e3f9ba66e3bd3816e0726606dede8cc6de88ffb6db1567c6d437bf36cfd091c6cd24f296cccf6586cbcd6616cb426196c35b3346c203a6c
  | 6, 10 => 0x8587a68e8521f79c84f91ec584d4a58184bd147584a4658f8478f1b38459391a8416be4d83cd53da83bd106a83aec6b88398f88d8365d59b833ea177832abff282e564858211a6ce81f7e2f181e036f781c36c7d818c4e238115ff0681029ce3808bda1d8082700e803bbf15802683fb7f7a6f7b7f4fc0ba7e5c93067e5c28fa7e2239197e1ecdbb7df672ba7de0f9f27db52ca37d36d36a7d08a3037cea5cdb7c8092017c7403567c6ec5527c696c817c4849077b68a77f7b370d257a8400097a808d847a2ddffc7a1b73827a13881a7a0dbdfd79fd4a7279dcfad579baccb2792a832878eaae9c7893c61a788e6d497872e5617801950377fe283177d27680
  | 6, 11 => 0x9205d12a91e6983d91c45f66919d30bc919859b691644b3b915fe2a69156398191544f28906b762e904d46d08f6cb87f8f42f14c8f124cd18ebfe1518e57380e8e5358248e35e5068dd4abe98d5331338d4ed89d8d2f9f898cea68328cae379e8c22ca0a8c1825a18c02e8408bf436388be4bf308b754cd58b67f2148b62baca8b5fd40d8b0dc3298b0d9f6e8af03ffe8ae92c2b8a71e7b58a3e9f428a271f0189b7e9ab89882ff2895a93f68931e2d48921a23c890589f888f8e66888e5226188a54dd58884cad288657b898847cad28809bff887d5f9cb879e6737878245b7875f26c0875c9fc486ee53f2864adbad861b183485a6dfa2859e6bb585972e5d
  | 6, 12 => 0x9cee21cd9ce920829cad37d39c86de5b9c79a0d59c64f7779c5554769c3e1d799c3a17bc9b9f5e699b3834b99b2fec0e9b1a73469ae3237e9aafbc649a9475c89a7eb7879a6137be9a3e401a9a2c86ee99f75bf79970388c996f2f4d993d5a9198f70a1f98aed9f8985501bb98465a7d9801f1b297c45f319758a7fa972b49bc96ea78a596a3b84f969c488a967d50c89631f167962ced2c961a90139601fc7395f2c4f69569885d952d84f8951c0ae7949861fc947052bf94649efa945f04c8945ed843945abb4d9432c4619426f27a93ba688893a3241d938889679387f31393733b59933cded8930eec5892fd625092f8097f92e3794a9295b202923b4d43
  | 6, 13 => 0xaabbbd70aa7fd5c6aa594d6daa4d5ccaa9f8df53a9f65c2ca9f38682a99e78cfa93f0c6fa916c47ba9115877a8b72938a84056b2a7f6a03ba7af5e17a7876473a76714d6a76625afa74832bda71550b8a710032aa6f02346a6d91a4fa6cf7934a6c6e40fa6b7f7a0a6927e36a66ef2d3a656e7c3a6402e78a5eb7ddea5e78c65a5894032a5860be7a52d92a2a44e6c8ea42185e1a356deb1a343322fa2f6125ca2875fbea258083ca236900aa210f606a1550e8fa137312ea1172848a107b81fa07a0ca7a074ef02a05598a7a04686a99fca1b3b9f90bdbe9f7bdf799f5933989efa81329eccec0a9e7a808a9e687bc49ddd01de9dd9ea629dd25b2f9daacdbc
  | 6, 14 => 0xb74203acb709cdf7b6d032a5b698a011b68a4ec4b62a1246b5a724e5b58bc654b587f407b52bf568b51e74c3b4de47eeb4b5fce6b4a9ac4fb47a33c7b3b8172cb3487eb5b2f9fbd7b2e55436b2d771ebb2c9f5a5b2ba3634b2b2d4fab2ac420db2727b01b23e9c82b2107fccb1d54ba3b1ce4744b1c51dc7b1acf4cfb1a0d84eb18b9d34b17f4a1cb16f8c8ab0b4d9f3b088d264b075012cb04b57e4b04949e8b043c4f8b01037e0aff18c23afbdf924aecef14dae5f5ab6ae2d2d01ae1a46bfadd15b64ada1eb12ad8f8560ad5e3b4dacf202e9acb904a5ac9c265eac870aabac73ba51ac37cd3bab9c29b9ab905fe6ab6263abaaf4a897aaf3f215aacf6b57
  | 6, 15 => 0xc606effbc5ebaa19c5e4b17fc5de68a4c5d3c6cfc5d1ad03c5cbebe2c59c8622c58c0bb3c56ca22bc5472e34c4f8b4ddc4ce51a5c4573584c444b9b7c33d36f0c2f26ad5c2d4eaadc2c92819c2c4fbdfc26fd132c26d7433c23c1fbfc20ef12ac18feadcc10baab8c108c83ec0fb0f87c094a830c0365962c003e921bf3f03b7bf176b9dbee9fca7be4b7f02be40990cbe33f1f2be251f1ebde87088bdd1f6bdbd3fc450bd1e8435bcbad3a3bca2df68bc73d320bc526b07bc51f8d3bb77577ebb1e73e5bb1d02e4bad9efc2ba7213bfba07fc03b9e99bd0b9e573e4b9e46027b9d08c15b9cb3344b96ed931b8509e1fb7dbe09bb7cc6bbeb7931664b7730b09
  | 6, 16 => 0xd5becfc7d5218509d48eede0d47b0a26d46c1991d3ca4879d3bb1c89d3988779d38a77c7d355e9aed3367c50d320e4ded312589bd3011eefd2f20b17d2e33d95d2a19f05d24421bfd2422f7ad2098f46d1f6bef8d1e14630d1d895e8d15bca1bd123383dd0e0f8b2d069b8bfd0529b9bd04f4769d0383f4ccff0f89bcfe7f674cec41f20cdfd96b0cdc5c0efcdb7ea88ccefe047cc679555cc5fb16fcc5a1f5acc30f845cbd0e412cb6d6a53cb5c7530caf4afa6caaf2155ca6a4f5aca10f85cca0f04f8c965b441c929786ac8fd91fbc8f46d55c8c0ee98c8aaa2a0c861adecc7af3e81c7abe21cc74b3492c71c2625c719b06ec6e5a80bc6afe9e5c6812420
  | 6, 17 => 0xe314961fe3120e08e2ddd790e295f162e24d63abe21c3aa4e1f5804ee1cb61fee1c42e7fe1933521e1091038e0c609b9e0ad61b2e07e4a0ce03b2f70dfef11c4dfaa7b59df6787b1df0a453fdea24debddb835e9dd780f48dd2e1100dce4b188dcac43bddc8c2deedc331ca6dc14128cdc0f5572dc078996dbd0fff0db8b834bdb70220adb6c606cdb039208da76c366da5e0d86da499a3bda495288da45ffc3d9fc28ebd9f7de8ad9c9a431d9b42b69d99eb7f3d8da3da0d8af0c8ed8997d34d84718c9d801cf71d7f74064d7ecf578d7e3297dd7a547b1d798f196d7884408d775e161d72b0c30d70c055fd6c76f17d6ae20bad68801e5d65b7c15d6169237
  | 6, 18 => 0xef102f1cef102adcef0e1ff4eef552e2eee96a41ee7f03c5ee1892baee086729edf6860bedd0674eedc88810edc18e4eed1ce0b4ecf0a546ecd78c36eca0f46bec793d68ebedbbdfeb735b7feb6d7619eb60b92eeb49ab8eeb44d4bdeaed0ffbea53619aea18acbfea0333f7e9f56816e9d7ca11e96c277ae96347a6e93b2e1ce8ee5800e83d2b9ce7dcee0ce788c630e731a210e720010ae6c6a498e6bd83fde65ca490e60ab827e5fccad9e59f57d4e59f2db7e598f35be57e2131e572c578e5602ee4e55e3252e55cd9d3e546899ce53b7b3fe51d3065e4d0671ae4c5bc9de486fa67e41d9ecae4162ea8e3b3cdd7e3922b46e3451700e3433d8ae3337c46
  | 6, 19 => 0xf8de5194f8ce71c0f8c33da4f87bb36af821d21ff813c818f80e7297f7f7cad5f7de6ad3f7a7a401f786a4aaf777e805f756a42cf720ee6af6cbef38f6a20a2cf69be126f687f9d1f6846db8f6782336f66aa5d1f61ff699f61a9dc8f60e5294f5994102f55a79e4f50128d5f493232ff48d1ed8f486daccf45bbec9f4289207f427506cf3ba14f3f395b4daf3521ca4f2ef1263f26d34e9f251f23cf2128b75f1d2a76df1d18543f1c0a5baf19d343af17885b4f1560733f148371cf14485cff1365899f120dfd1f118a607f0fcf230f0872a99f054d6b3f026f925efeea7d8efd04255efbc91e9efaeab31ef990b2bef493bb6ef492c0bef370ff6ef314f41
  | 6, 20 => 0xffe1985effd43436ffcd5bcdffc422c2ff9fc3d0ff7150baff694a6aff63f199ff62afe9fec8bf2dfe92c84afe4c734cfe201c31fe1b79eefe1216f5fe0fd99afe08e54afdff2131fdd331f3fd37faa6fd1cb711fd09dd3bfcf7cf8afcd77fedfc7258b5fc6e0405fc194883faff73f6fac1ce00fab7042cfa970b5efa407ab6fa152de4f9ecece6f971c79ef8e35ce1
  | 7, 0 => 0x107e9cd91073d4a31064562710472cc60f1d4f220ee46b7e0edf44480eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b399cc60b2913090ab417a50a4423ee0a376628092efea2090f95ba089f33cb0898f0cd0889bb03086460ee07fa652907ca88f70758a4b0072cc772071954df0711436506fc084b06edc883068b8800065f23a30625450a05fd5b980580a2f70514648204d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0232bda8020c91750143c50100fce9f100f0f7d200db7f0a00d2cec200bf5a2e00ab104000a9b6ee0096d21400276699
  | 7, 1 => 0x216351582151742e20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891f8163731e99e3811e268b4a1dc4750a1d96888e1d793c9f1c4d369a1bf18f371babc2941b75ba961b27ec1c1afc76ca1abf489a1ab8ea191a8c5d501a3cac2519a03eb418fbccf418723762183566f6182129ae180c4f2217b3255716be2ba416a993be16a2991316997c461660a9ab1606daaf151aebab14ba5037148099ea145da40e145a67be13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb
  | 7, 2 => 0x31fb38f831c9766531b123d5317830773155c7bc30f9371a30cbe07c30ad98653073fd1f305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32df856482da2f9af2d15b2c82cec9af42c7a8afd2be3a8ff2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c8293ab390290b4a5328f9ea3a28d748e828b66c2d28a752cd286c676f2844556e27f476ae27bd9fd72783a867271c0af926e9630d26c4925a269d98d6265163c925f1c52f25b6467b2527789824fc49b024de895924b442f72458c7552452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e
  | 7, 3 => 0x4509764244a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538425f623e422a5d5741d1bbf641a8a422416bc30e4131bcee40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53b2b78583aca590b3a8d9b7c3920297239084ce838ed936338c478a83882791f3800e7bd37f376e3379f1bc63728610b3726a6e33686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e9337bd49d3312030732dbd39832d852ca328c7aad3237c454323545cd
  | 7, 4 => 0x54d9b58154d31b0053d9c15753cb1d3b53c9293d539eb8de532813f151f3fa1b51a0668951940cc75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc505828d05040efe95004196a4ff8981e4fed32064f161cee4ec2265e4ea184244e0075444def34be4d02db804cf333df4ce293504c7f67984c2c42b44c06b8254b238a544b22cbbf4a3abaf44a1f669f4a13515249f6935349f314bd49d7509b49aa6efd49a63be6499bdcec4926913c4913bc09490ff18948f3301948509f2348476cbe47cd49bb47b89e9c4769b00847262b3a470a126f46e268c946aad186468a39f045ecefed45dd327745bf80f7455ae285453eb0fa45315ed0
  | 7, 5 => 0x65ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba39647c700c64452b846424cfef6403955063e804d862ec02f962e996dc62c48a1a6222d9da61e3275261ae9954617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f8f9c1d5ee98ae25ea5d7675e099f4d5e07eeb55df407db5d3fcaab5d1606c25cf912485c9d32895c93f7045c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c359f055ac591f854a58f343c758c48c985868a844584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe09
  | 7, 6 => 0x7a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf77893c61a77d2768077c869c377a4d5ec7733446677161f9976b49a0b76257b457608388a75a50a60758f9198753e177d74cc0a5b74bf20bf74808b2273c9d6b47333f1ae72b011097220167d720dae277202970771c04099717442d67147ddb07134d34870caec66709395f47051442e704d82d870300dc96f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d2c97716d1adc806cd24f296c6028536c35b3346bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed5689d6acd6899b2cf68085fc3674fca3a672bcafc6710b3c06680b25b6645b3a565fdd912
  | 7, 7 => 0x8d5e72bd8cc4b79b8ca5c5cb8ca504ad8c2ce74c8c2983ba8b754cd58b5ee6068b5e8acf8af4ea418a778e518a3e9f4289b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f62e2887f4901c87b401de871cce66868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b683cd53da83b40fc9831d3b79828aeb158285997581e036f781c9af7b81752d298115ff06804e352d800c08e37fc9e4ab7ed86a567ec4ae837e584d187df672ba7dcd5ae67d7db69f7d4d035b7d483bb77ce1ccf97cd795267c70acdb7c6ec5527c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc02
  | 7, 8 => 0x9fb13b5a9fa82ea49f58456f9f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9d5987ce9cd679fa9cc9eb919cb62c479c71b1e49c172ec79bd87a229b2fec0e9b1a73469afd85b69ab8b7ce9a2c86ee99eeea2499a208f7997ef51b9949cbf999330d2b98c33da398c0fff498995e8e983672d697b44c86978f8c239716e5d69711b12696d76d9f96a2744c9631f167961f70ec95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e99497c384945f04c893dd017f93d864889387f3139306df01929ce33c922d4f2d9224dfdb9186531290ec1f3a904ea41b900c538b8fcdd41e8f8d1c798e2d73338dc45a808d69d10f
  | 7, 9 => 0xb3573cd9b32ec8b4b2f2ee24b2c3e744b2601deab1928328b1679528b151fdb6b13c39dcb0e3d783b0e18d4fb0d55eebb01eb719b01037e0afa94676af5c2a1baed4c7cdaec04cbbae9f33ceae7dab5fadbee75dad78ba00ad4d1a65acfc9db3acfa5fb3ac724a76abd1ce00abbc5538abadfb45aaca9169aab824efaaa2ac27a9f8df53a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada6abb062a66b02e7a656e7c3a5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a309b862a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea138e8c2a0f1c4f4a08bd44aa05598a7
  | 7, 10 => 0xc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3281db1c3210f03c300d66fc26d7433c2605d6dc25502c8c216fef1c200fca8c18feadcc18aba8dc1792907c11f18b5c0cd5560c0913df2c0804dacc021465fc003e921bf982cf8be855e35be713df6bdc03678bdb3e450bd8d1813bd87199fbd27e8bbbd1e4c92bd158983bca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba26f742ba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b698a011b566e058b511a1d5b43a8cbdb4368c92b3f83c3eb3df80e7b379c6fb
  | 7, 11 => 0xd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed3460116d29d4c98d1fce127d1f6bef8d1f178f1d14559c6d0bfbff8d04f4769cff0f89bcfcea77fcfab6502cf14380cced8a4abcec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd10d5feccd6c929cc743a09cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca063748c927175ac9202378c87e89e0c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc60e06e4c5e4b17fc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80d
  | 7, 12 => 0xeaddbe6feadcbe92ea18acbfe9e711a8e97bcb6ae909a3aee8f85e2ae8e3d4aae8937318e71c54f6e6c6a498e6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae5627e90e4bbaa12e4716d0fe3b8f07de3b4f0e8e3451700e334c597e30e0f1fe27d7739e26bf825e1c42e7fe1933521e18661b7e16a1d4de15485dbe1470e65e1077c27df033558deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dd293507dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb70b12adb399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665f
  | 7, 13 => 0xfb75c936fb643083fb579f69fa9f5b04fa42ca62fa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f799c4cdf78bea83f76d0a1af7403d5df6d64198f6a2d07af6782336f672b767f670783cf62e76c6f50128d5f48b452bf42f49e8f365d986f2efe03bf2bf0bd8f2b3260af2aa8548f283dbbcf226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf0a05725f050fcfcf03b6c13f002dfd9efee9e34efea776eefaeab31ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ec8750edec2f8c84ebfb57f7ebedbbdfeae4bbcb
  | 7, 14 => 0xffc22430ffbd0a64ff7b92f2ff694a6aff63f199fd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216ad
  | 8, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb29b2fec0e94c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffffcccc00000000ffff000000000000ff00ff00
  | 0, 2 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa000055550000555500003333ffffffff0000333300003333
  | 0, 3 => 0xffffffff00000000ffff5555ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000aaaa
  | 0, 4 => 0xaa00aa00aa00aa0055005555555555005500550055005500333333003333330033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff
  | 0, 5 => 0xff00ff0000000000ff00cc00ff00cc00ff000000ff000000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aa00aaaaaaaaaa
  | 0, 6 => 0xff00ffff00ff0000ff00ff55ff55ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00aa00aa
  | 0, 7 => 0x50505055555555505050505050505050303333303033333030303030303030300ffffff00ffffff00ffff0000ffff0000ff33ff00ff33ff00ff00ffffffffff
  | 0, 8 => 0xf0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 9 => 0xf0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f00
  | 0, 10 => 0xf0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f
  | 0, 11 => 0x3300330033003300303030303030303022222222222222221111555511115555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 12 => 0x33333333333300003333333333003300333333333030303033333333222222223333333300000000333333003333330033330000333300003322332233223322
  | 0, 13 => 0x333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f3333333333ff33ff333333333333ffff3333333333333333
  | 0, 14 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc33773377337733773333ffff3333ffff3333cccc3333cccc
  | 0, 15 => 0x55555500555555005555505055555050555544445555444455550000555500005544554455445544550055005500550054545454545454545050505050505050
  | 1, 0 => 0x555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555505050505555555500000000
  | 1, 1 => 0x55775577557755775555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 2 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 3 => 0xa000a000a000a00099999999999999998888cccc8888cccc88888888aaaaaaaa8888888888888888888888880000000088880000888800008800880088008800
  | 1, 4 => 0xa8a80000a8a80000a888a888a888a888a5a5a5a5a5a5a5a5a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 5 => 0xaa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a0a8a88888a8a88888
  | 1, 6 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa00aa88aa00aa888888aa888888aa880000aa880000aa55aa55aa55aa55
  | 1, 7 => 0xaaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa0000a0a00000aaaa000000000000
  | 1, 8 => 0xaaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555
  | 1, 9 => 0xaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 10 => 0xaaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa55555555
  | 1, 11 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 12 => 0xaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaafafafafaaaaaaaaaaffaaff
  | 1, 13 => 0xafaaafaaafaaafaaababababababababaaffaaffaaffaaffaafaaafaaafaaafaaabbaabbaabbaabbaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaa
  | 1, 14 => 0xc3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafafafafaf
  | 1, 15 => 0xcc88cc8800000000cc88cc00cc88cc00cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8
  | 2, 0 => 0xcccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc00cc00cc88cc8888888888
  | 2, 1 => 0xccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00cccccc0000000000ccccc0c0ccccc0c0cccc8888cccc8888
  | 2, 2 => 0xcccccccc88008800cccccccc80808080cccccccc44444444cccccccc33333333cccccccc0c0c0c0ccccccccc00cc00cccccccccc0000cccccccccccc00000000
  | 2, 3 => 0xcccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000ccccccccc000c000cccccccc88888888cccccccc88880000
  | 2, 4 => 0xccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88
  | 2, 5 => 0xccccccccffffffffccccccccffffccccccccccccffccffccccccccccfcfcfcfccccccccceeeeeeeeccccccccddddddddcccccccccfcfcfcfccccccccccffccff
  | 2, 6 => 0xddddddddddddddddddddccccddddcccccfcfcfcfcfcfcfcfccffccffccffccffccfcccfcccfcccfcccddccddccddccddccccffffccccffffccccccffccccccff
  | 2, 7 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ececececececececececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaae0e0e0e0e0e0e0e0
  | 2, 8 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000eecceecceecceecceecccccceecccccc
  | 2, 9 => 0xf0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeee
  | 2, 10 => 0xf0f05050f0f05050f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0000000f0f00000a0a00000
  | 2, 11 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a0a0a0a0a0a0f0f0a000f0f0a000f0f08080f0f08080
  | 2, 12 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0e0e0f0f0e0e0
  | 2, 13 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f0a000a000
  | 2, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 2, 15 => 0xf0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f5f5f5f5
  | 3, 0 => 0xf5f5f5f5f5f5f5f5f5f5f5f555555555f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3f3f33333f3f33333f0fff0fff0fff0fff0f0fffff0f0fffff0f0fffff0f0f0f0
  | 3, 1 => 0xfafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0
  | 3, 2 => 0xfafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000
  | 3, 3 => 0xfcfccccc00000000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafa
  | 3, 4 => 0xfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccf0f00000fcfccccccccccccc
  | 3, 5 => 0xff00ee00ff00ee00ff00cc00ff00cc00ff00cc00ff000000ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefe
  | 3, 6 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa000000ff00ff00a000a000ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000
  | 3, 7 => 0xff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00
  | 3, 8 => 0xff00ffffff00ffffff00ff33ff00ff33ff00ff00ffffffffff00ff00ff55ff55ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000
  | 3, 9 => 0xffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff0fff0f0f0f0f0f
  | 3, 10 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000
  | 3, 11 => 0xffccccccffccccccffccccccff000000ffccccccccccccccffcccccc00000000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00
  | 3, 12 => 0xfff00000fff00000fff00000f0f00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00
  | 3, 13 => 0xfff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 3, 14 => 0xfffccccc00000000fffc0000fffc0000fffafffafffafffafffafffaaaaaaaaafffafffa00000000fffa0000fffa0000fffa0000aaaa0000fff0fff0fff0fff0
  | 3, 15 => 0xffff0000aaaa0000ffff0000aa000000ffff0000a0a00000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffc00000000fffcccccfffccccc
  | 4, 0 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000f0000000ffff0000eeee0000ffff0000cccc0000
  | 4, 1 => 0xffff00ffffff00ffffff0000ffffffffffff0000ffff5555ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 4, 2 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff3333ffff3333ffff0f0fffff0f0f
  | 4, 3 => 0xffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffcc0000000000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000
  | 4, 4 => 0xfffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeee00000000ffffccccffffccccffffccccffff0000
  | 4, 5 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffff0f0fffff0f0
  | 4, 6 => 0xffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaa00000000
  | 4, 7 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00003333
  | 4, 8 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00
  | 4, 9 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000
  | 4, 10 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c1549103782050023676d523ecde5001fb6e552498de50020070575440bb5002366b99e5d4de5001fb6f575378685001fb7059f548de5001fb6e575498de50022c6a975498845002367fdc15d502500236829c1498a550020a6e966470de5001ff70575464cf500236829c149893500236829ae5d4b250020a6cd75498de5
  | 5, 0, 1 => 0x21e829c15d4ab5002037b5c1498de5002066c952498de50020a6e966440de50023682975378735001fb5d526378345002366b95f418de5001fb70571488de5002066c975498de50023670575498c0500236829c15d4955002368294c498de500236829c15d49e5001fb705523786e50021e6b975418de5002026c975498de5
  | 5, 0, 2 => 0x1fe6c975498de5001fb70571440de500236705754988d50020a6d96a498cf5002066c9263784d5001fb6f575498de5001fb6b575498de50021e70552418de5002366a952434de50022c6a975498cc5002366a963434de5002367c5c15d52658d9e770575440bb60020675db25d5265001fb70575488da50022c6a975378685
  | 5, 0, 3 => 0x1fb70575440c3500236799c1498bb5002366ad75498de5001fb705a15d4de5002065d5263783850023670575378705002366b952498bb5001fb70575440da50021e7059e5d4de5001fb70575460bb5001fb70575488bb50023682926378585002067b9b2498de50021b70575498bb5001fb6f552498de5001fb751c15d5265
  | 5, 0, 4 => 0x1fb70552440bb50022c6a952498de50022c6a963498de5001fb70575440bb50021e7055f418de50023670555498de500236741c15492650020a705753786d50022c6a975498de5001c15d5263781f5001fb6f5263784d5001fb705a1548de5002365d5263783a500236829c15a902500236829ae5d4b55001bd5d526378205
  | 5, 0, 5 => 0x1fb705102ec4d5001fb705752ec6e5001fb54910378335001c15d5102ec2050020a6c96e440de50022c6a9263784d5001aa5d5263780e50020a7cdc1498a25001ff759c15d52650020a6c96e47cde50020a6e966498d450020a70575498885001fb6d575498de5001fb779c15d4de5002066c96e498de50022570552440de5
  | 5, 0, 6 => 0x236829c13dcde50021e70575418bb5001fb70510378575002066c951498de50020a7b54b440de5001fb705754408e50021670575440bb5001fb6f575498da50021e829c15d4b55002066c975498bb50021e70552498bb5001fb6f575488de5002066c975440de50020370566470de5002066c97547cde5001fb6f571498de5
  | 5, 0, 7 => 0x1b25d5263781c50022c77daa5d4de50020a7ddc15d4de50021b6a975498de50021e70575418c45002036e966498de50020a5d5263783750020370566440de50020a70575450de5001fc70575498de5001fb6f575498bb50020070552440de5001fb70552440845001fb6f575440de5001fb6b575440de500236829753f4de5
  | 5, 0, 8 => 0x23670526378565002066c975498d75002066c975498ba50022c6a975498bb5002066c9754988450022c6a975440de50020a759c15a92650021e76dc15d4de50020a6c96e498d7500236829c13787550020a70575498d050023677dc1548bb50022c6a975434de500236829b65d5025001fb7a9c1498de5001ff70575440cf5
  | 5, 0, 9 => 0x23682975498905001fb7055246cde5002066c975378685001ff6d975498cf50020a7b5c1498d450022c5d5263783b500236829ae5d4ab5001fb6f575498845002367057541cde5001fb70552488de5001fb6d575498bb5001fb5d5102ec3350021b70552498de50020a6d9955d52650023682975498b05001fb7055e440de5
  | 5, 0, 10 => 0x1fb70552440de50022c6a975428de5002366b952418de50020a70567498de5002367c9c1498a2500236829b65d50050020a70526378515
  | 6, 0, 0 => 0x20a70575498c40318008da0a705a757cde600236829c1688de15d8008da0a6e975498de600242829c15d4cf1a18008d9e45d4fb3781b68da0a70575498b51a1c008da0a6d97537868600236865c15d4bb1a1a36829c15d5262ec5f700236829c1689752a18008da0a70575498bb6002367edc15d5262ed80082975498de0cc0c600236829c1661102898008da0a70575498d36
  | 6, 0, 1 => 0x20a705753786e18d8008da0a705754ecbb600242829c1655754998008da0a705263684d600236829c1571263798008da0a70563440de600236829c1689752118008da0a705754988c68da0a7c14b498de135c008da2d6a975498de6001c1549263781b0318008da0a7055247cde600236829e46b9753798008da0a705753787260020a7edc15d5102ed8008da0a70575238686
  | 6, 0, 2 => 0x2367edc1549262ed80082952498de0cc0c600236829df704de1358008da0a705753ecab600236829c15d4de1918008da0a70575498a7600236829c1498ef1358008da0a70552498d3600236829c158d262ed8008e5c15d5103781b600236829c15d5003798008da035d52637833600236829c15491037980093a0a6c975498de600225829c15d5103798008d9fb70552440de6
  | 6, 0, 3 => 0x23670598498a206d8008da0a705a25488460023670575498de06d800829c1440de1340c600236829c1575263798008da2570552498de600236829f052d262ed8008d9db70552498de600236829c13786815d800829c15d4de1b80c600236829f052d103798008da0a6e952498de600236829d55d5262b18008da0a705a2548a860023670575498de0698008da0a70552498bb6
  | 6, 0, 4 => 0x1fb70575440de06d8008da0a70575498eb600236829c15d5442658008be2c6a975498de600236829c1599263518008da0a705752106860020a705754bcde0318008da0a6bd75498de60024e829b2549263798008da0a7a1c1498de6002368bd75498de0ed8008da0a7056c498de600236829c1498de1558008da0a5d5263b42760020a705262ec4d0318008da0a7059f5d4de6
  | 6, 0, 5 => 0x236829c15d5263958008da0a705754a0de600236849c15d5261f18008da0a70575498c4600236829c1605103798008da0a70575498e8600236829d770575441800829f370575498de60023682998498a20cd8008da0a70551498de600236829c13f0de1358008da0a5d52637833600236829f06e9263798007edc15d510378bb60020a76575498ae03180070581498de06c0c6
  | 6, 0, 6 => 0x23670526378571158008da0a7d5c1498a2600236841c1498de1158008da06705263784d60023670552498de06d8008da0a75575498ae6002427fdc15d52633d8008da0a70581498bb6002367fdb65d5263798008da1d70575418de60023670563498de06d800829fb5d51037833600236829b95d5263798008da0a7050d3784d600236829b65d52633d8008da0a705754e5106
  | 6, 0, 7 => 0x23682952498de0cd8008d9fb54926378336002367c14b498de06d8008da0a5d52628c3360020a705965d5260318008da0a58d263783360023670575498bb0818008da0a6c96e498de600236829c15d4c81a18008da0a705522106860020a7057537863031800829c15492f3780c6002367f9c15d5263798008da0a6f57537868600236829c167d523798008da0a6f975498de6
  | 6, 0, 8 => 0x236829c15d4d71a1800925fb70575498de60023682954498de0cd8008da0a70552498c4600236829d770575401800705263784d06c0c600236829c147cde1358008da0a70575498c9600236829c15d54626d80093a0a75db25d526600236745c1549263798008fe0a70575498cf600236829c15d50c379800949fb705754988460023d829c15d5262018008da2170552498bb6
  | 6, 0, 9 => 0x23675dc15d52606d8008da0a7057535068600236829c1621103798008da0a705754bcde600236829ba498de1358008da21829c15d4b5600236829c15d4de1b18008da0a70575498e4600236829c1498bb1358008d9fb705262ec4d60020a498de134330318008da0a6d9985d526600236829c1440de135a0a7eded70575498de700236829c15d4de1b98008da0a6e552498de6
  | 6, 0, 10 => 0x236829c15cd263798008d9ff7057549884600000819b25d5263794008da1870575498bb600236811c15d5263798008da0a70575500de60022c829c15d526379800829b65d5263780c60021970575498bb0318008da0a70594498a2600236829c1581263798008da0a76575498ae600236829c05d5263798008d9c15d5262387c6002527edbd5d5263798008d9c1605263781b6
  | 6, 0, 11 => 0x24e829b2498de1358008da0a6052637833600236705754408406d8008da0a75d7549833600236829c15d53f26d8008da0a705523786e600236829c16352637980087a0a70575440de600236829ae5d5262118008da0a705754ccde600236829c1498de0b18008da0a70598498a060020a705754988e0318008da0a765b65d526600236835c15d526379800925fb70552498de6
  | 6, 0, 12 => 0x22c829c158d263798008da0a7b9c1498bb600236829c1659754998008da0a5d510210336002207edc15d5103798008da0a705754988160023682975498de0d98008da0a705753786360020a70575498e20158008da0a705524bcde600236829c15d5263658008da0a7b9c1440de600236829c164d754998008da0a705754987e600236829c15d52638580087a0a70575498bb6
  | 6, 0, 13 => 0x236829c15d4f11a1800829c1498de15c0c600236829c35d526379800829c15e52637807600236829c15d5102d18008da0a70575498bf600236829c15c5223798008da0370575498b9600236705263784d06d8008da0a7b9ba498de600236829c15d4f21758008b20a70552498de600236819b25d5263798008d9ff70575464de68da0a70575434de1a1c008da0a76552498ae6
  | 6, 0, 14 => 0x236829c1659524998008da0a5d5263783460020a70575498840318008da0a7055f440de600236829c1548de18d80093a0a7b9b2498de600236829c1440de1158008da2170575418bb600236829263784d0cd8008da0a7bd4b498de6002368bdaa5d5262118008fa0a70575440de600236829c15bd263798008da0a704841a04d60023670552498de05d800829c14bcde1340c6
  | 6, 0, 15 => 0x236829c15d5262398008da0a7056a440de6002367edc15d5262398008da0a7057d498de600242829c15d52633d8008da0a70575498bd600236829c1585263798008da0a6d975498de600236829c15c5263698008da1970575498bb600236859c15d5262ed8008da0a7055f498bb60021e70575498de06d8008da1570575498bb600236829c1498bb1158008da0a705263104d6
  | 6, 1, 0 => 0x236829c15a92626d800829bd5d5263780c60023680dc15d5262118008da0a705753f8de6002365d5262103306d8008da0a70575428de600236829f47057549980087a0a5d52637833600236829c15a9262ed8008da0a791753ec846002367b9c1498de06d8008da0a7057537869600236829c15d5262e58008da0a72d753785f6001fb6c9aa5d5263798008da0a6b9753789b6
  | 6, 1, 1 => 0x23682982498de0ad8008da0a705752ac6860020a7e5c15d5263798008da1970552498bb600236829c13786e135800839c15d52637809600236829ee498de0cd800829c15d52b3780c600236829ed52d26379800829c15d5263200c60020a705524988403180093a0a5d52637838600236851c15d5262ed8008da0a5d5123783360020a70575464de03180087a0a70575498c46
  | 6, 1, 2 => 0x236829d2705754998008d9c1498de1141b600236829c1498de15d8008da0a705754f09b6002367edc1498de15d8008da0a70575454de60020a70575498d70318008da0a70575488da600236829c15d4ea1a18008da0a70575498a8600236829c15d4ff3798008da0a705524988e600236829d65d5262b980091a0a70575440de600242829c15492633d8008da0a6d952498de6
  | 6, 1, 3 => 0x236829c15d5262118008da0a70575498b36000007edbd5d5263794008da0a70575408bb60022c829c1498de1358008da215d50637833600236829c1589263798008da0a765262b84d600236829c15d548259800829c15d5263780e600236829c15d5102d58008da0a71975498de6002367055f498de06d8008da0a70596498a2600236829c14bcde1358009020a6c975498de6
  | 6, 1, 4 => 0x236881c15d50637980091a0a70552440de600236829c1619754998008da0a7059c440de6002368295f498de0cd800829c15d510378096002527edc15d4de1a18008da0a70592498a06001fb70575498de0018008d9c15a9263781b600236885c15d5063118008da0a498de11433600236829c15d4de10d8008de0a70575498de60020a70575498d4031800829c15d52d3780c6
  | 6, 1, 5 => 0x236829c15b5263798008d9c15f9263781b600236829c16592613580087a0a791c15d4de6002368296a498de0cd8008da0a704de18c4d600236829d76d9754998008da0a5d52637839600236829c15d4cc1a18008c20a70575498de600236829c1549262a18008da0a7055f498c460020a70575440de00d80082a0070575440de600236829d75d5262b9800829fb70575440846
  | 6, 1, 6 => 0x236829c1548de10d8008da0a70575498c8600236829c15d47c1a18008da0070552498de600236829c1549262118008da0a70571440de6002367edc1549262118008da0a70575498c1600236829c15d5193798008da0a7056349884600236829bd5d5263798008da0370575498d46002367edbd5d5263798008da0a6b575498de600236829c15d53d26d8008da0a5d526378306
  | 6, 1, 7 => 0x23670575408de06d8008da0a7c14b49884600236829c15d51c2ed8008d9c15d53137814600236829ae5d4de1a18008da0a70578498de6002367fdc15d4de1a180092a0a70566470de600236829c15c5262ed8008da2070575414de600236829c15d52622d8008da0970575498de600236829c15d4de1958008da0a70575498ba600236829c15d52b3798008da0a705a73d8bb6
  | 6, 1, 8 => 0x232829c15d5263798008da0a70552464de600236829c15d5273798008da0a6f552498de600236829d4705754998008da0a705753a89d60020a705a25d4de0318008da0370566498de600236829ec52d263798008da067056e498de600236705752ec6806d800829c1498841340c6001fb70575549103798008da0a6e975470de600236829c15d52635d8008d9c15d5262d41b6
  | 6, 1, 9 => 0x236829c15f1263798008da0a705262384d600236829c15d51e3798008da0a70575498d4600236829c15d52d3798008da0a78d753e8de60023670575440ea06d8008da0a70552498c860023682975498b50cd80090a0a7052633c4d600236829c15d49b1698008da0a70575498cb600236829c15dd263798008da0a6d9263784d60023682975408de0cd8008da19705262ec4d6
  | 6, 1, 10 => 0x236829c15d4de0a9a2c829c15d52637868700236705a73d8de06d8008da2176dc15d4de60022e7edc15d5263798008da0a70575498aa600236829c15492635d8008da0870575498de68da0a70575498de171c008da0a7058149884600236829c15d5222ed8008da0a705754a4de600236829c15b91f3798008da0a70559498de600236829c15d5263618008da0a5d4bb1a0336
  | 6, 1, 11 => 0x20e70575498bb0318008d9c15d51c3781b600236805c15d5263798008da0a77d753ecde600241829c15d52633d800829c15d54826c0c600236829c15b9262ed80091a0a705753786e60023670575418de0418008da0a70575460bb60023682975498de0c58008da0a70565498de60020a705a2548de0318008d9c15c5263781b6002368bdaa5d4de1a18008da0a7056e440de6
  | 6, 1, 12 => 0x236829c15d5022b98008da0a5d51c37833600236829c1685753798008da0a71175498de60023670575498de075800829c15d5262ac0c600236891c1549263798008da0a5c52637833600236829c160d753798008da0a705753786b600236829c15d5103698008da0a7057537824600236829a73d8de0cd8008da0a70552498d4600246829c1440de135800829c15d4de1a00c6
  | 6, 1, 13 => 0x236829c15d51030d8008d975378680cc1b600236829c1498841358008d9c160552498de600236829c15d5263b18008da0a70575438de60024e829b25b926379a367edf070575498bb700236829c15d5263c58008da0a705965a926600236829df705752ed8008da0a705754987b600242829d6705754998008d9ff70575498cf60020a70575498ea0318008da0a6f175498de6
  | 6, 1, 14 => 0x236829e45d4de1d18000022c6a975498de5002368bdaa5d5263318008d975498ea0cc1b600236829c160d52379a36829c15d50d3786f70020a70575440bb0318007edc16c952498de600236829c15d5263158008da0a76575408ae60020a70552378680318008d9c15d5223781b600236829f0705263518008e20a70575498de60023680dc15d4de1a18008da0a705a25d4de6
  | 6, 1, 15 => 0x236819c15d51f3798008da1c70575440de600236865c15d5262398008da0a6f5263784d60021e829c15d526211800829c15d5263300c6002368a1c1549103798008da0a7057f498de600236829c1688f63798008da0a6d175498de60023682975488de0cd8008da0a705a1548de6001fb70552499103798008da0a705a7378766002367056e498de06d8008da0a70595498a26
  | 6, 2, 0 => 0x236829c15d52631d8008da0a705755209b600236829c15d50d2ed8008da0670575440de6002368296e498de0cd8008d9ff705985d52660023670575498da06d80090a0a7056a498cf600236829c1689523798008da0a70535378426002367edc1689523798008da0a6d96a498de600236829c1498c81358008da2870552498bb600236829c1464de13580092a0a70526378526
  | 6, 2, 1 => 0x236829c1498d7135a36829e770575440de700236829c1688f43798008da0a70575378666000007edc15d5102ed4008d9c1549263780f600236829c1660a21a18008da0670575498bb6002367fdc1541263798008d9df705753781b60020a705754987c031800829c15d52633c04600236829ee705262118008da0a7057537868600236839c15d5262ed8008da1d70575498bb6
  | 6, 2, 2 => 0x236829c15d51f2ed8008da0a705754988368da0a6e975498de135c008da0a705754987d600236829df5d4de0cd80070575440de06c0c600236829c15d5263a9800829c15d5262f00c6002367fdd970575499800829ae5d5263780c600236829c15d51d3798008da0a70575490de60023682975498da0cd8008da0a70575498ab6001ff70575498de0318008da2c6a975498de6
  | 6, 2, 3 => 0x236829c1498841158008da0a5d52637832600236829c1561263798008da0a705525209b600236829c15d5262498008da0a705263784860024e819b25d5263798008da0a705754983f60024a829c1599103798008da0a7056337868600236829dc705753798008da21705754188468da0a70575498de1d9c008da0a705263504d6001c15d5262ec1b0318008da0a70570498de6
  | 6, 2, 4 => 0x236829c1549262ad800949fb70575498de600248829c15992637980082975498bb0cc0c600236829c15d5263a58008da0a6e975440de60024a829ba599263798008d9c15d52639c1b6001fb705aa5d5103798008da0a7055f49884600236829c15d5102ed80092a0a70566498bb6002367edc15d5102ed80082975440de0cc0c600236829c1548de1a18008d9fb70552378686
  | 6, 2, 5 => 0x236829c157110379800905fb70575498de600236829c161526211800829c1378681340c600236829c15d4fb2d58008da0a70575498b7600236829c15d52633180087a0a705753789b600244829c15d5103798008da0a7056a49884600236829c15d53621180093a0a6c97547cde600236829c1549263a98008d9c15d50d3781b600236829f052cde1a18008da0a6e975498bb6
  | 6, 2, 6 => 0x236829c15d5263098008d9c1549263784560023682926378a40cd8008d9c15d52637819600236819c1545263798008da065d52637833600236829c15d5261f18008da0a70552440bb60024e829b25d5262ed8008da0a7055c498bb60023682975434de0cd80093a0a6c975440de60023670580498de06d8008bdaa5d5263780c68da0a70552498de1d9c008da2854926378336
  | 6, 2, 7 => 0x236829c1688de1358008da0a70575498d6600236829c158d263318008da0a7056a464de600236829c1604de1a1800829c15992637802600236829c15d5262f98008da0a75dc15d46860023681dc15d5263798008d9ff70575498de600236829c15d4de275800949fb70552498de600236829c15d4de0f58008d9c15d51f3781b600236829bf5d5263798008da0a7055e498de6
  | 6, 2, 8 => 0x236829c15d5022118008d9c15d5262ec1260023670575498bb06d8008da0a6c975498d760020a7edc15d5223798005d5263783306c0c6002368297547cde0cd800829b25d5263780160020a705754bc9c031800829e45d4fb3780c60023670575440de06d800929c1599263781b600236829c1549263318008da0a70575498bc60021b829c15d5263798008da0a6b975498de6
  | 6, 2, 9 => 0x236829c15d5262c98008da0a70575440c460023682975498bb0cd8008d9fb5d5262ec33600236829c1548de0f58008da217057537871600236829c1498de1518008da0a6d575498de600236829de705753798008da0a705524987c60023682975440de0cd80092a0a599263783360020a705754bcbb0318008da0a70581498ea6002366e975498de06d80080dc15d5263780c6
  | 6, 2, 10 => 0x23b829c1498de1258008da0a70550498de600236829c15d52621d8008da2f6a975498de60023670552498bb06d8008da0a70569498de600236829c1378681358008d9c15d5263a813600236829c15209b1358008da0a729c15d4de60023670552440de06d800939b25d5263781b600236829ae549263798008d9c1571263781b6002367fdc1549263798008da0a70575444de6
  | 6, 2, 11 => 0x236829c1681753798008da0a705263a84d600236829c15d4de1898008da0a70575498e660025270575498de081800829c1661262880c600236829b85d5263798008da0a705714988460023682952440de0cd800829c15d5263780c60022c829c15d50d3798008da0a70575408a2600236829c1498ab1358008da0a799c1498de600236829c169cf62118008da0a57126378336
  | 6, 2, 12 => 0x236829e45d4fb3798008da2f6a963498de600236829c15d4bb1b98008d9c15d4841a01b6001c15d52f3781b0318008da0a705563786860021e829c15d4de1a18008da0a7057549882600236829c1498de1318008da0a704f63783c60023a82975498de0bd8008da0a705755049b600236829c15d51c2118008da0a705915d52660023682952498bb0cd8008da0a705754f9266
  | 6, 2, 13 => 0x1fb70552498de0318008da0a7b9c13786860023670575498e806d800949fb705263784d600236829bd5c526379800829c158d263780c60023680dc15d5263798008da0a705a257cde6002365d5263783306d8008da2f6a952498de600236829c1440bb1358008da0a7055749884600236829c15d5263818008da0a5d5263782e600236829c15d5323798008da0a705754bc9c6
  | 6, 2, 14 => 0x239829c15d5103798008b20a70575498bb600236829c15d5222118008da0a705263304d600236829c1645524998008da0a705a0548de60023670581498bb06d8008b20a70575440de60023682975210680cd8008d9fd70575498de600236829c15d52f2ed8008da0a76575440ae60020a5d52f37833031800829c1549263780c60023670575498c406d8008d9c1605103781b6
  | 6, 2, 15 => 0x236829c1698f53798008da0370552498de600236829e05d4fb3798008da0a705755109b6002367c9c15d5263798008d9c15d5262ec17600236549263783306d8008da0a7056e49884600236829c14987c1358008da0a70568498de600236829e4548fb379800829c15d5263781160023682975498c40cd800829c15d52e3780c60020a7c14b498de0318008da0a70575500bb6
  | 6, 3, 0 => 0x2368a1c1498de15d8008da0a6b9263784d600236899c1549263798008d9c15d4de1b81b600236829c15d4bb18d8008da0a705262f84d600236829f0498de1658008da0a70575498de600236829c157cde1a18008d9ff705263784d60023670575498de0718008da0a705965d51060024a829c1659664998008da0a7252637844600236829c1378681158008da0a70598498946
  | 6, 3, 1 => 0x236829c15a8de1a18008d9c1498bb1341b60020a70581498de0318008da0a77dc15d48460020a7edc15d510379800829d7705754980c600236831c15d5263798008da0a705754c0de600236829c15d51c3518008da0a7657549891600236829c162d754998008d9c1440de1341b600236829dd705753798008da0a6b975418de600236829bd5d5223798008da0a70598498a26
  | 6, 3, 2 => 0x236829262ec4d0cd8008da0a70575498a360020a70575440840318008da0a70563498de60022c70575498de06d8008da0a7057549828600236829c15d53b3798008d9d95d5262b81b600236829103784d0cd8008da037c1c1498de68da0a70575498ab1a1c008aa0a70575498de600236829753786e0cd8008d9c15d52f3781b6002368b9aa5d5263798008da0b70575498de6
  | 6, 3, 3 => 0x236829c1551263798008da0a7056e498d7600242829c15d51033d8008d981498de0cc1b600236829c15d5263298008da0a70575498db600236829b65d5103798008da117057537861600236865c15d5102ed8008da0a5d52f37833600236829bd5d5263698008da0a70552498de6002367edc15492637980087a0a6b975498de600236829f8705753798008da0a705753786f6
  | 6, 3, 4 => 0x236829c15d5262a58008da0a7057542cde60020a705263784d0318008d9c1659754981b600236829b65d52626d8008da287055249884600236705753786306d8008da0a5d5333783360023670575498de0618008da0a705754b8de600236829f052d263798008da2f6a9263784d600236829b65d5262ed800829fb70552440de60022c82975498de0cd8008da0a705754408e6
  | 6, 3, 5 => 0x243829c15d5103798008da0a6ed75498de600236829e43ecde1358008da216b975418de600236829965d5260cd8008da0a5d4de18c33600236829c1498de11d8008da197055c498bb600236819c15d5262118008da0a70572498de600236829c15d4fe2ed8008da0a70975498de600236829c15d4b51a18008da0a7057549886600236829c15493b3798008da0a70575434846
  | 6, 3, 6 => 0x236829c15d51f2118008da2870552498c8600236815c15d5263798008da0a6c575498de600236829c15d5361f18008da0a721c1498de600236829c15d5394998008da0a70575468de60023680dc1498de1358008da0a6b95f498de600236829c15d5262c58008da0a7051037857600236829c1605263798008d9263784d0cc1b600246829c15d5102ed8008da0a75dc15d5266
  | 6, 3, 7 => 0x236829753ecde08d8008da0a76d753ecde6002367057d498de06d800829ee705263780c600236829c15d510211800909c15d52633c1b60024a829c1599262118008d9b65d5263781b600236829c15d526215a36829ae5d526378687002367fdc15a9263798008da0a705263784e600236829c15a92633d8008da0a705262ec57600236829e35d4fb379800705754988406c0c6
  | 6, 3, 8 => 0x24282975498cf0cd8008da0a5d5262f433600236829d7705524998008da195d5262ec33600236829cd5d5261e98008da0a705754987f600236829ba5d526211800829c15d5103782060020a70575498de0298008da0a705a73d8ab60021f829c15d5103798008da0070575498bb60020a5d526210330318008da0670575498ba600236705754988e06d8008da0a70571378686
  | 6, 3, 9 => 0x24e829b25d5262118008da0a70592498a260023670552498de0818008da0a7055c49884600236829bd5d5103798008da0a70564498de600236829ad5d510379800885c15d5063780c600236829c15d5213798008da0a705263784d600236829c15d5263b98009060a70575498b8600236829754988e0cd8008da0a70594498a060023670575498de0798008da0670575498d76
  | 6, 3, 10 => 0x23689dc1549263798008da0a7057547cd760023970575498de05d8008da0a70588498de600236705753a86806d800829fb705103784d60020a7055f498de0318008da0a705985a926600236829c15d5192ed8008da0a70589498a2600236829bd5d5262ed800829c1498de1140c600236829c15d510321800829fb705753786e60024670575440de06d8008da0a70552440846
  | 6, 3, 11 => 0x236705754988406d8008da0a705263784f600236829c15592637980087a0a70575498de600236829ee52d26379800829c15a9263780c600234829c15d5263798008da0a70575440d760024682975440de0cd8008da1770575498bb600236829c156d26379800935fb70575498de6002368860a705752ad800949fb70571498de600236829c15e9263798008d9c1498de15c1b6
  | 6, 3, 12 => 0x236829c15d4da1a18008da0a5d526210336002207edc15d5263798008da0a7057549879600236829ee70526379a36829e45d4fb37868700206705b25d5263798008da0a705263784a600236829c15d51035180092a0a70566498d460020a705754bc840318008da0a70575448de600236829ae69d753798008da0a7056e3786860023682926378570cd8008da0a765c15a9266
  | 6, 3, 13 => 0x23670575498c806d8008d9c1549262101b60020a71575498de02180087a0a70552498de60023670575464de06d800949fb70575488de600236829c15d5262d18008d9bd5d5263781b600236829c15d5102a980093a0a6c975498d76002368a1c1689523798008da0a70575498ce600236829ba5d5263518008da0a7057537860600236829c15d513379800829c15d5263780b6
  | 6, 3, 14 => 0x23682975498c80cd8008d9c15d52635c1b6001fb705b25d5262ed8008da0a5492621033600236829d7705261358008da0a7055f498de60020a705752ec680318008da0a5d51937833600236829c1498de1158008da0a705754982660022c829c15d50a3798008da0a7057545cde60020a70575498b5031800829c15d5023780c600236885c15d50637980082a066c975498de6
  | 6, 3, 15 => 0x2368a1c1548de1a18008da1a70552498de600236829c15a9263798008da0a70526378536001fb70575499102eda36829f070575440bb700236829c15d5363798008da0a70575498d2600236829c15d4841b98008da0a791753ecb5600216829c15d510379800949fb70575498da600236705753a89d06d8008da0a70575498dd6002368294b498de0858008da0a6e966498de6
  | 6, 4, 0 => 0x20a70571498de0318008d9e770575498bb600236829c15d52f2118008da06705753786860020a705a73d8de0318008da0a7a9c1498de600236829c1689752ed8008da0a5d53437829600236829c15d5263718008da2170552418de600236829c1615263798008da0a7059a5d4de60023670575498d406d8008da0a5d5263783560023682975498d70cd8008da0a705102104d6
  | 6, 4, 1 => 0x236829c166952379800705753786806c0c600236829c15d52a37980090a0a6d975498cf600236829c15d5262998008da0a7b9d770526600236829c1498f01018008da0a705263784b600249829c153d26379800829c15d51c3780c60023670581498de0558008b20a705754988460023682975498d40cd8008da0a7057e498de600236829c1641262898008d9c1605262101b6
  | 6, 4, 2 => 0x236829c15d5263558008da0a705754988a60023680dc15d51c37980070575498ea06c0c600236829c15d4bb1a18008d9fb705752ec6860020a5d4de1a0330318008da0a70575498cd60023682975498ae0958008da0a705752106360024a829c1598de1a18008da0a705a2548bb600236829c15d5262d58008da0a77dae5d4de600236829c15d5023798008da1470552498de6
  | 6, 4, 3 => 0x236829cc705754998008da0a7057549841600236829c15d5233798008da0a70575440ea600236705a25d4de06d8008d9c1498841341b600236829c15d50d3318008da0a7059c498de60020a70575488de0318008da1d6a975498de60021e829c15d50637980087a0a705263784d600236829ba5d4de1a18008da0a70574498de600236829c15d5102ad8008da0a6a975434de6
  | 6, 4, 4 => 0x236829a25d4de0cd80093a0a6c97537868600236829c1549262d58008d9c75d5263781668da0a70575498bb1d9c008da0a4988413433600236829c1549023798008da0a5d5263b033600236829c161d261e18008da0a7055c3786860020a7056e498de0318009160a70575440de600236829c163d754998008da0a77dc15d4b268da0a70575440de1d9c007edc16f575498de6
  | 6, 4, 5 => 0x20a7edbd5d5263798009260a70566498de600236829b65d5262118008da0a7b149498de60020a70575498da0318008da0a70575498c66002527edc15d5103798008da2f77daa5d4de600236829c15d5262bd8008d9c15fd263781b600236829c15c5263798008d9fb70571498de600236829c1548bb1a18008da0a705133784d600236829c169cf63798008da217059e5d4de6
  | 6, 4, 6 => 0x236705aa549262ed800905fb70575498bb600236829c1610de1798008da0a70557498de600236705753786806d8009220a6c975498de600236705755209b06d8008da0a705755189a600236829c15d5103318008da21705063784d60020a77dc15d4de0318008d9c1689523781b600236829c1498de1198008da0a705a63d8de6002527edc15d5262ed8008da0a70575470de6
  | 6, 4, 7 => 0x221879c15d50637980091a0a705754408460023670575498ea2ed8008d9ff70575440de600242829c15d51933d8008da0a705262883e600236829b65d5193798008da0a7055e440de60023670575498ea06d8008da0a5d4de1a033600236829755209b0cd8008da1370575498bb600236829c15d5101f18008da0a705753786760023670575498ab06d8008da0a68952378336
  | 6, 4, 8 => 0x236705523786806d8008da0a704de15c4360024d829b25d5263798008a1c1549263780c600236829ae5d5262ed8008da0a70526210576002368bdaa5d50d37980092a0a7b5c1498de600236829c15d5152118008d9ff70575498bb60023682975498ab0cd8008da0a6b975440de60020a705754bd103798008da0a70575488de600236829c15d4c41a18008da0a70552470de6
  | 6, 4, 9 => 0x236829c15d520379800819c15d5263780c687a0a70575498de1a1c008da0a73975498ae60023670575498e906d80090a36829c15d502600236829c15b926379800829c15d50d3780c600236829c15d5183798008d9ff705754989b60023670575440bb06d8008da0a70597498a260023682975498ea0cd800829c15d52f3780660021e829c157d263798008da0a705754988f6
  | 6, 4, 10 => 0x236829c1408de1358008da0a77dc15d4de600236829d85d5262b9800949fb5d52637833600236829c15d5263bd800829c15d5103786360020a70553498de0318008da0a70552488de600236829b55d5262ed8008da0a70575498da6002367edc15d5263698008d9c15d5263301b60023682975440bb0cd8008d9c1549263a81b60020a7b5c15d5103798008da0a548de1a0336
  | 6, 4, 11 => 0x23670575498bb1f18008da0a70575498c360020e70552498de0318008da0a70569498bb600236885c157d063798008da0a704bb1a04d60020a705754989c03180090a0a7057549889600236705754987c06d8008da0a5d52633033600236809c15d5263798008da2f6a975440de60020a7057547cde0318009020a70575498cf600236829c1498b51358008da0a705753c4636
  | 6, 4, 12 => 0x20a70575498bb0318007edc15d5262ec0c600236829d95d4ae1a18008d9ae5d5263781b600236705813786806d8008b60a6c975498de60020a705754b0de0318008da0a705754dc77600236829c15d4de1a98008d9c15d4de2741b60020a70575440de0318008da0a70575464846002368bdaa5d5262ed8008da0a7057b498de600236829bd5d526211a0a7edf070575440de7
  | 6, 4, 13 => 0x236829c15d5163798008d9ff5d52637833600236829df705523798008da0a7057543cde600236829eb5d5263798008da0a7057546cde60020a6e975498de031a36829ed70575498bb70022c829c15d4de1a18008da0a5d5261f033600236829c1549263698008da0a70575498e3600236829c15d53e441a3680dc15d5263784d78da2170575418de1a1c008da0a70575404de6
  | 6, 4, 14 => 0x236829d0705754998008da0a6b975498c4600236829c1498af1358008da0a70575434de60020a7055c498de0318008da0370575440de60024a80dc1599263798008da0a791753ecbb6002365d5103783306d8008da1c70575498de6002368a1c1549263798008d9c1605263a81b60023683d75498de0b58008da0a70575498e7600236829c1569263798008da0a705753f0de6
  | 6, 4, 15 => 0x20a70552498bb0318008f20a705753786360023680dba5d5263798008da0a70526378a4600236829c1659751a18008da0a7051c3784d60023f829c1599263798008da0670575498de60022c705aa5d5263798008da0370575498bb60023670575444de06d80088a0a70575498de60020a70552440de0318008d975498bb0cc1b600236829c15d92637980087a0a705a75d4de6
  | 6, 5, 0 => 0x236829c158d0d379a36829c15d5263785b7001c15d5263781b0318008da0a7057547cde600236829c15d504379a3682975498fb3785f7002366a975498de0358008da0a70553498de600236829c15d52637d8008da0a705752fc68600236829eb549263798008d9c1378681341b600236829c15491b379a367ede770575498de700236829c1601263798008da0a70526378226
  | 6, 5, 1 => 0x236819c1549263798008d9f670575498de600236829c15d51037980092a0a70566498de60020a70575210680318008da0e70552498de600236875c1549263798008d9c1498ea1341b600236829c15490d3798008da0a3786813433600236829c1498de1418008b20a70575498cc600236829c15d5253798008d9c15d5263981b600236829c15d5262718008b20a6a975498de6
  | 6, 5, 2 => 0x236829c15d52c379800001fb70552440de500236829c1488de1358008da0a739753ecde6
  | 7, 0, 0 => 0x23670575498de06c0c70023d8da0a70575498de700236829fb7057537868700236829c1549263784d700236829c15d5263ecbb7000008da0a6e975498de600236829c15d52637852700236829d970575378687000008da0a70575498bb6000008d9fb70575498bb60000082975498de0cc0c600236829c15d54d498de700236829c15d5103ecde70020a70575499063780c700236829f070526378a27002428da0a70575498847
  | 7, 0, 1 => 0x236829c169d75498ab700236829c16c975498847002428da0a70575464de7000008da0a70552440de60000093a0a6c975498de600236829c15d5374988470024a8da0a70566498de78da0a70575599263784d8000008da0a7055c498de600236829c15d5263785d700236829c1498de2104d700236829c15d5103d4de700236829c169d7537868700236829c15d52621080700236829ee70575498de7002368a1c15d5263781b7
  | 7, 0, 2 => 0x236829c15d526378457002448da0a70575498de7002368660a7057549884700236829e370575440de700236829c15d566440de700236829c1498f03784d700236829c15d546498de700236829c15d5264408470023682975498de0cc27700236829f0705263784d700236829c16a975498de7000008da0a70552498bb6002367edc16a975498de7002368a20a5d5263783370023682975498de0cc0c700236829c15d526378497
  | 7, 0, 3 => 0x236829c16b975498de700236829c15d56a498de700236829c15d526418de700236829c16a952498de7000008da0a7057521068600236829c15d5483789b700000829c15d52f3780c600236829c1498de2884d70020a70575498de0300770024e8da0a6c975498de70023670575498fb3781b700236829c15d55f498de7000008d9c15d5263781b600236829c15d566498bb700252829fb70575498de7002368460a70575378687
  | 7, 0, 4 => 0x236829c15d53f498de700236829c15d5263a8de700236829c15d5263789f7002368860a7057537868700236829c15d526378217000008da0a70575498c4600236829c15d526378ab70023682975498fb378337002408da0a70575498de70023684e0a70575498de700236829d370575498de70020a70575498de33c0c70023670575498de06c1470020a715c15d5263780c78da0a705985d5263783e8000008da0a5d526378336
  | 7, 0, 5 => 0x23670575599263781b7000008da0a5492637833600236829c15d5262ec1b700236829c154926418de700236829c15d510378bb700236829c15d543498de700236829c15d526414de700236829c15d5262ec33700236829c15d5103781b70024a8da0a7057537868700236829c15d52f3780c700236829c15d51037833700236829ff70575498de7002368be0a7057537868700236829c1498de134427000008d9c1549263781b6
  | 7, 0, 6 => 0x236829c15d52637807700236829c15d52637859700236829c161d75498de7000008da0a705262ec4d6002368297559926378337000008da0a705103784d600236829c15d526378cc70020a705985d5263780c700236829c15d5262ec9b7000008da0a705753786e600236829c15d53a498de700236829c16a575498de7002368bdc16a975498de78da0a70575498de21068800236829c15d5103789b70020a7057552d263780c7
  | 7, 0, 7 => 0x2498da0a70575498de700236829e4705753ecde7000008b20a70575498de600236829c15d526378cf7002368be0a70575498cc700236829c570575498de700236885c15d526418de700236829c15d526378ad70020a765c15d5263780c7002528da0a70575498847000008da0a76575498ae6002368be0a6a975498de7002538da0a70575498de700236829c15d5263787c7000008d9c1605263781b6000008da0a705754bcde6
  | 7, 0, 8 => 0x8da0a7057537863600236829c15d548378687002368860a6b975498de700236829c16a9263784d70023670575498de2ec1b700236829c770575498de700236829c165175498bb700236829c15d571498de700236829c1498de13449700236829e970575498de700236829d570575498de70020a705a75d5263780c700236829c169d753d8de700236829c15d538498de70023670575498de0cc1b70020a7edc15d5263780c7
  | 7, 0, 9 => 0x236829c15d5262ecac7000008d9c1498de1341b6002498da0a70552498de700236829c167975498de70023682975498de2ec33700236829c15d54b498de700236829c1498de13445700236829c154926378cf70023682a0370575498de7002368b20a70575498de70023682975498de0cc1b7002368d60a70575498de7000008da0a705965d52660023670575498de26c1b7002528da0a6f575498de7002428da0a70575378687
  | 7, 0, 10 => 0x236829c16c975378687000008da0a498de13433600236829c1499063784d700236829c16a175498de78da0a70575498de1a04d800236829c15d53c498de700236829c15d52637899700236829c166175498de700236829e47057549884700236829c15d5263e0de70023682975498de26c33700236829cb70575498de70023689a0a70575498de700236829c161175498de700236829cf70575498de7002398da0a70575498de7
  | 7, 0, 11 => 0x2368660a70575378687000008da0a705754988e600221829c15d5263780c700236829fb70575498de700236829c15d56e498de70024e8da0a7056e498de70000090a0a70575498cf600236829c15d510378687000008da0a6d975498de600236829c15494b498de7000008da1970575498bb600236829c15d526408de700236829d970575498de700236829c169575498de700000829c15d5262100c6002368820a70575440de7
  | 7, 0, 12 => 0x236829c15d5262b89b7002368a20a705754988470024a829c15d5263780c700236829c15d5262100c700236829c15d53d498de700236829c15d5262ecae700236829c169d75498de70022f829c15d5263780c700236829c15d526420de700236829c970575498de700236829c15d510378ae700236829c16597559926700236829c166152498de700236829da70575498de700236829c15d52637877700236829c15d5262ec687
  | 7, 0, 13 => 0x2558da0a70575498de700236829c169d52498de7002368460a70575498de70023670575498de06c17700236829c15d5263e8de7000008da0a7052637857600236829fb70552498de700236829b26a975498de700236829c169d263d8de7002428d9ff70575498de70000091a0a70575440de600236829e170575498de7002428da0a70575498cf700236829d970552498de700236829c169975498de700236829f07054b498de7
  | 7, 0, 14 => 0x2468da0a70575440de7002368a1c15d552498de700236829c15d5263ec84700236829c166126378a2700236829c16b175498de700236829c15d5263785a70023c8da0a70575378687000008da0a705754988460023f8da0a70575498de70023670575498de1a01b7002368a20a70575498c870023682975498de0cc2b700236829c1498de33c4d700236829c15d5263789170024a8da0370575498de700236829c15d526470de7
  | 7, 0, 15 => 0x8da0a70575464de6000008da0a6f575498de60023682975498de2b833700236829c16c175498de700236829c15d526488de7002368be0a70575498de700236829c15d531498de700236829c15d526378787002428da0a705985d52670024e8da0670575498de70023682975498de1a03378da0a7057549906378688002368860a70575498de7002468da0a70575498bb7002438da0a70575498de70023670575498de2b81b7
  | 7, 1, 0 => 0x236829c164975498de700236829c15d5263782f700236829c15d52637820700236829c1661263784d70024f8da0a70575498de7002428da0a765c15d52670024e8da0a7057547cde70023687e0a70575498de7002528da0a7057537868700236829c15d526378007000008da0a70575498c8600242829c15d5263780c7000008da0a705524988460024a8da0a70575498de700236829c152d263784d70020a70575521263780c7
  | 7, 1, 1 => 0x24c8da0a70575498de70024e8da0a70575498bb7002368be0a70552498de700236829c15d526378977002368be0a70563498de700236829c15d5262ec8e700236829c15d5263781370024a829c15d566498de700236829c15d566498847000008da0a70575498d760023689e0a70575498de70024e8da0a70575440de700236829d670575498de7002368860a70552498de700236829c162575498de700236829e570575498de7
  | 7, 1, 2 => 0x236829c15d52637801700236829c169d263784d700236829e270575498de700236829c9705263784d700236829c164952498de70020a70575499103780c700236829c15d5103d8de700236829c15d4fb3789b78da0a70575498de28894800236829fb705263784d7000008da0a70575498d460024a8da0a70552498de7002468d9c15d5263781b70020a705b25d5263780c700236829d9705263784d700236829df70575498de7
  | 7, 1, 3 => 0x236829c15d51037884700000829c15d4de1a00c600236829c15d526378a170024a8da0a7c1c1498de700236829c15d5262103378da0a7c1c15d5263784d800236829c15d552498bb70020a70575498de03006700236829c15d552440de7002368620a70575498de700236829e47057537868700219829c15d5263780c7002468da0a5d52637833700236829d770575498de700236829c15d55c498de700236829c15d5263d8bb7
  | 7, 1, 4 => 0x236829c15d52637880700236829f070575498bb700236829b25d54b498de7002368ba0a70575498de700236829c15d5263b4de700236829f070575440de700236829c15d52626c84700236829c15d4de1a06370024e8d9c15d5263781b700236829c15d526434de700236829c15d52637815700236829c15d5262ec8470023682975498de0cc2d7002428da0a70575498de700236829c15d5262101b700236829c15d548498de7
  | 7, 1, 5 => 0x236829c15d510378a27002368860a705263784d7002428da0a70552498de700236829c15d52647cde7002568da0a70575498de700236829c16c975498de700236829c154948498de7002368a20a705753786870023670575498f63781b700236829c15d537498de70023686a0a70575498de700236829c15d4de1a00c7000008da0a705a25d4de600236829c167575498de70024e8da0a5d526378337000008da0a705262104d6
  | 7, 1, 6 => 0x24a8da0a705263784d700236829c15d52637806700236829c15d5262889b700236829c164175498de700236829df705aa5d4de7002368660a70575498de70023685a0a70575498de70023b8da0a70575498de7002368560a70575498de70023682975498f6378337002368be0a705263784d700236829c15d526440de700236829c15d5262eca270023670575549263781b700236829c15d526378297002368860a70575418de7
  | 7, 1, 7 => 0x252829c15d5263780c700236829c15d4fb378687002367c1c15d5263781b7002368c60a70575498de78da0a705a75d52637868800236829c15d4de1a05f7000008da0a705753786860022187a0a70575498de700236829c16c952498de700236829c15d54e498de7000008da0a705755209b600236829cd705754988470023683e0a5d526378337000008da0a705a2548de60023682975549263783370023670575498de2101b7
  | 7, 1, 8 => 0x236829c15d52637874700236829825d5263783370023670575498de2881b700236829c15d52637876700236705815d5263781b700236829f05d5263783370023688e0a70575498de7002368660a70552498de7000008da0a70575498ea600236829c15d5262ec4d700236829c154926440de700236829c15d526378407000008da0a70575498ab600236829c15d5103784d7002368520a70575498de70023682975498de210337
  | 7, 1, 9 => 0x236829aa5d5263ecde7000008da0a70575498cc60020a791c15d5263780c7002368860a7055f498de700236829c15d5663786878da0a70575498de2b891800236829c15d5262106870023682975498de2883370020a705754bd263780c700236829d7705b25d526700000949fb70575498de60023c8da0a70575498de78da0a70575498fb378748000008da0a70575440bb600236829d970575408de7000008da0a70552378686
  | 7, 1, 10 => 0x236829c16a975498bb7002528da0a70575498de7002528d9fb70575498de700236829c15d5262107a7000008da0a705754987c68da2f829c15d52637868800236829c16a975440de70023670575498de1341b700236829754d1263783378da21829c15d526378688002428da0a705263784d7002458da0a70575498de70023a8da0a70575498de700236829c15d5262b884700236829c1521263784d700236829c15d5263789a7
  | 7, 1, 11 => 0x236829c15d4de1a033700236829c166d75498de7000008d9c15d5262ec1b60023684a0a70575498847002418da0a70575498de700236829c16c9263784d700236829c15d5263783e7002478da0a70575498de7000008d9c15d5103781b6000008da0a6b975498de600236829c15d5263e4de70023682975498de13433700236829c15d541498de700236829c15d5263ccde7000008d9ff70575498de600236829c15d546440de7
  | 7, 1, 12 => 0x2368660a705263784d7002528da0a70552498de700236829c15d5263781670023b8da0a705263784d700236829c15d4de2ec68700236829c165d75498de7000008da0a5d51037833600236829c15d52637898700236829c15d510418de700236829c1499103784d700236829c15d526378b8700236829c15d4de1a01b700228829c15d5263780c700236829c15d5263786e700236829c15d526378b5700236829ef70575498de7
  | 7, 1, 13 => 0x236829c1498de13440700236829ee705b2498de700236829c15d510414de700236829c15d544498de7000008da2f6a975498de600236705aa5d5263781b7002368860a705a75d4de7000008da0a704de1a04d600236829e470575498de700236829c15d526378a0700236829c15d5263a81b700236829c15d52f498de700236829c15d4de26c687002468da0a70575498847000008da0a5d5262ec33600236829c15d526418bb7
  | 7, 1, 14 => 0x8da0a791753ecde60024e8da0a7057549884700236829e470552498de7002428da0a7056a498de700236829c154926378a070020a70575498de03005700236829c15d52637863700236829c15d52637896700236829aa5d5263783370020e829c15d5263780c7002368ae0a70575498de700236829c15d5263785770020a70575498fb3780c7002368420a70575498de700236829ed70575498de700000829c15d5263780c6
  | 7, 1, 15 => 0x24a8da0a70575470de700236829c15492637857700236829c15d510378cf70023670575498ea3781b700236829c15d54a498de700236829c15d52637827700000829c1549263780c6002368a20a70575498de700236829c15d52637838700236829c15d5263780c78da0a7edf070575498de8000008da0370575498de6000008d975498de0cc1b600236829c15d5263780470023670575499063781b700236829e070575498de7
  | 7, 2, 0 => 0x24e8da0a70575498d7700236829c15d5263785f7000008da0a70575498de6002368a20a70552498de700236829c1549263780c7002528da0a705263784d700236829c15d4f237868700236829d570575498bb78da0a705754991037868800236829c15d55249884700236829c15d54f498de78da0a7057552d263784d80020a70575599263780c700236829c15d52633cbb700236829c15d5263d8847002368297549906378337
  | 7, 2, 1 => 0x236829c15494f498de700236829c15d52637814700236829f07057549884700236829c166175440de700236829c15d52637805700236829fa70575498de700000829fb70575440de600236829c15d54b498bb70023682a0670575498de70023683a0a70575498de700236829c15d526378da700236829c15d5263783b7002368760a70575498de700236829c15d5263ecde700236829c15d54b440de7000008da0a70598498a26
  | 7, 2, 2 => 0x20a70575498de2ec0c700236829d970575440de7000008da0a70552498de6000008d9fb70552498de60020a70575498de06c0c700236829c16e975498de7000008da0a70563498de60023670575498de33c1b700236829c16dd75498de70020a70575498de0cc0c700236829ec70575498de700236829c15d5263d4de700236829c15d5262ec99700246829c15d526440de700236829c166175498bb700236829c15d4de2b8687
  | 7, 2, 3 => 0x236829c169d75440de70024e829c16c975498de700236829e370575498de700236829c15d566498de700236829fb70575498bb7000008da0a7c14b498de60023671dc15d5263781b70020a70575498de26c0c7002368ce0a70575498de70023682975498de33c33700236829d970575498bb700236829fb70575440de700236829e4705263784d7002368a60a70575498de700236829c15d52628884700236829c1549263ecde7
  | 7, 2, 4 => 0x2468da0a7057537868700236829c163175498de700236705985d5263781b700236829c166575498de700236829c169975440de7002398d9c15d5263781b700236829c15d526378237002368960a70575498de700236829db70575498de7002367057552d263781b700236829c15d52640cde7002368420a705263784d700236829c169d75498bb700236829ec70552498de78da0a70575498de26c96800000829c1498de1340c6
  | 7, 2, 5 => 0x8da0a7057544084600236829c15d52633cae700236829c15d535498de700236829c15d52637833700236765c15d5263781b700236829985d526378337002368a20a705263784d700236829c1498de1340c700236829c159952498de700236829c15d5103e8de7002368be0a70575434de7000008da0a70581498de6000008da0a75dc15d5266002368297552d2637833700236829c15d526464de700236829c15d5262104d7
  | 7, 2, 6 => 0x2368860a70575498bb70024e8da0a705753786870023d8da0a7057549884700236829fb5d52637833700236829c15d5263789b700236829c168975548de7002368860a70575440de700236829d95d52637833700236705a75d5263781b792a36829c15d5263784d800236829c15d526378bb7002367edc15d526378bb700236829f570575498de700236829c15d52637812700236829c15d5263781b7002367edc15d5263781b7
  | 7, 2, 7 => 0x236829c159926378a2700236829c16a9754988478da0a7057552d263785980024a8da0a70575498bb700236829c1549263781b78da0a791c15d52637868800236829c15d5063ecde700236829c1498fb3784d70024a8da0a70575440de7002368be0a70575498bb700236829c15492637833700236829a75d52637833700236829c15d526378b67000008da0a705263784d600236829d170575498de7002368be0a70575440de7
  | 7, 2, 8 => 0x236829c15d547498de700236829cd70575498de700236829d970575498ae700236829c15d549498de70020a70575498de2b80c700236829c165175498de7000008d9c15d5262101b600236829c15d5523786870000087a0a70575498de600236829c1549263789b70020a70575498de1a00c700236829c15d4f6378687002488da0a70575498de700236829c166175498ae70024a8da0a6e975498de700236829c154926378bb7
  | 7, 2, 9 => 0x236829c15d52637802700236829c15d526378c4700236829e470575498b57002368bdc15d5263781b700236705754c5263781b700236829c15d526378ac70024d8da0a70575498de7002528da0a70571498de700236829c1599263784d700236829c168975498de7000008da0a5d52621033600236829c15d52641884700236885c15d5263781b78da0a70575498f6378768000008da0a7b9c1498de600236829c15d4de210687
  | 7, 2, 10 => 0x8da0a705263784560020a70575498de030087002428da0a70575440de700236829c15d5263c8de700236829c15d548440de700236829c15d5263782b7002368be0a5d526378337002368860a70575498c47000008da2170575418de600236829c154949498de70024a8d9c15d5263781b7002368860a5d5263783370023687a0a70575498de700236829c15d5263780d700236829f07057537868700236829c1605263781b7
  | 7, 2, 11 => 0x2508da0a70575498de7002428da0a705754989b700236829c15d52637868700236829c15d5484989b700246829c15d5263780c700236829c15d4de1a05e700236829c15d4de1a061700236829c15d4de28868700236829c168952498de70023670575498de06c137002428da0a70575498bb7000008da0a7055f498de60024a8da0a5d52637833700236829c15d548498bb7002368820a70575498de700236829c15d526378177
  | 7, 2, 12 => 0x236829c162975498de700236829c16d975498de700236829c16c975440de700236829c1498de2ec4d700236829c161d754988470023e8da0a70575498de700236829c1498de1341b700236829c15d526378ae7002368b60a70575498de78da0a70575498fb378688000008da0a7056a498de600236829c14d5263784d700236829c1498de134337002528da0a70575488de70023682975498de0cc2f70020a70575498e23780c7
  | 7, 2, 13 => 0x23670575521263781b70024e829c15d5263780c7002368860a791c15d4de700236829c15d52637871700236829c15d526440bb7002368660a70575440de700236829c154926378687002528da0a70575498da700236829c15d4de1a04d700236829c15d52633c8470020a70575498de03009700236829d95d526378ae700236829c15d5263787a700236829c1498de26c4d700236829c15d5262107c700236829c16c975498bb7
  | 7, 2, 14 => 0x20a70575498f63780c700236829c15d54b498847002428da0a5d52637833700236829c165975498de7000008da0a705752ec68600236829755212637833700236829c15d5263780870022f8b20a70575498de7000008da0a70575498b56000008da0a70575408de60023670575498de06c15700236829c15d545498de70023684a0a70575498de700236829c154926378ae7002428d9c15d5263781b7002368660a70575498bb7
  | 7, 2, 15 => 0x23670575499103781b700236829c15d526378d17000008da0a705a73d8de600236829c15d4de1a05d700236829c15d5263784470020a70575549263780c70023682975498ed37833700236705b25d5263781b700236829c16617549884700236829c15d52637810700236829c15d526388de700236829c169d753ecde70024b8da0a70575498de700236829c15d52633ca27002468da0a70575498de7002368660a7055c498de7
  | 7, 3, 0 => 0x236829c15d5263780370023682a0070575498de700236829fb7057549884700242829c15d526378cf70023682975498de0cc297000008da0a70575470de6002468da0a70552498de700236865c15d526378bb700236829c15d52637809700236829d97057549884700236865c15d5263781b7000008da0a70571498de600236829c16a97537868700236829b25d5263783370020a70575498de2100c700236829c15d5263782d7
  | 7, 3, 1 => 0x20a705795d5263780c700236829c15d5263782578da0a70575498de26c68800236829c166175498a2700236829c169d7549884700236829c15d526378897002368660a5d52637833700236829c15d542498de70024e8da0a70575498de7000008d9c15d4de1a01b600236829c16f575498de700236829c15d5103789a70020a7c1c15d5263780c700236829c15d52621077700236829754991037833700236829c15d5263788e7
  | 7, 3, 2 => 0x2367edc15d552498de70024e8da0a70552498de700236829c15d563498de700236829c168d75498de700236829c1498de2b84d700236829d970575498a27000008da0a70575488de600236829c15d5263d8de7002528da0a70575498bb700236829c15d5263783c70020a70575498de2880c7000008d9c15d5263a81b6000008da0a5d4de1a0336002528da0a70575440de700236829c15d50637868700236829c1498de1a04d7
  | 7, 3, 3 => 0x236829c15d56b498de700236829c1549263d8de7000008da0a70575498da600236829c15994b498de700236829c15d5262ecb8700236829f05d54b498de700236829c15d52637884700236829e45d5263ecde700236829c15d5263d0de700236829c15d5103786e7000008da0a7056e498de6002418da0a70575498bb700236829c169175498de70023683e0a70575498de70023685e0a70575498de700236829c15d552498de7
  | 7, 3, 4 => 0x829c15d5103780c600236829c15d526424de70023a8da0a5d526378337002528d9c15d5263781b700236829c160975498de700236829c15d5263c0de7002368be0a7057549884700236829e470575498bb7002368920a70575498de700236829c15d5262eca0700236829c15d52621078700236829f070575498de700236829e470575440de7002368860a70575498847000008da0a77dc15d4de60020a70575498de1340c7
  | 7, 3, 5 => 0x236829c1498de134447002528da0a5d526378337002428da0a6d975498de700236829c15d526378a27002518da0a70575498de700236829c15d4de33c68700000829c15d5262ec0c600236829c15e575498de700236829c160575498de700236829c15d526378c8700236829c154926378847002468da0a705263784d700236829c1549263d0de700236829c15d52637894700236829c15d544498bb70024a8da0a70575498847
  | 7, 3, 6 => 0x236829b25d526378ae7002548da0a70575498de700236829ce70575498de7002368a20a70575440de700236829c15d5103780c700236829c165575498de7000008da0a70575434de60023670575498de06c1670020a7edc15d526440de700236829c15d534498de7000008da2870552498de600236829c15d526378d7700236829f070552498de70020a7edc16c975498de700236829c15d5263785e700236829c15d526378617
  | 7, 3, 7 => 0x236829c161175378687002368860a705753789b700236829d870575498de700236829c15d5263784d70024e8da0a705263784d700236829e770575498de700236829c154926378a2700236829c15d54b37868700236791c15d5263781b700236829c163975498de70020a705aa5d5263780c700236829c15d526378d47002368a20a70575498bb700236829c15d5262ec0c7000008da0670575498de600236829c15d526378427
  | 7, 3, 8 => 0x24a8da0a70575498d4700236829c1498f63784d700236829c15d548498847000008da0a70575440de60000092a0a70566498de600236829e45d5263783370000070575498de06c0c6000008da0a7057547cde600236829c16617537868700236829c15d5263780f700236829cb70575378687
  | 8, 0, 0 => 0x8da0a7057552126379e4a8da0a70575498de78da2f829c15d526379e368860a70575498de700236829c15d526211a36829c169d75498de78da0a7edc15d526379e36829d970575498de78da0a705985d526379e36829c15d54b498de78da0a70575498de33dc008da0a5d5263783368da0a7057549906379c008d9c15d5263781b68da0a705aa5d526379c008da0a70575498bb6
  | 8, 0, 1 => 0x8da0a70575498de06de36829c15d5263783378da0a7057559926379c008da0a70552498de68da0a70575498fb379c008da0a70575498de68da28829c15d526379e36829c15d5263780c70020a70575498de031a36829e470575498de794a36829c15d526379c008da0a705753786868da19829c15d526379e36829c15d526440de78da0a705b25d526379e428da0a70575498de7
  | 8, 0, 2 => 0x236829c15d510379a36829c15d5263784d78da0a70575498de289e36829f070575498de78da0a70575498de211e36829c15d552498de78da0a70575498f6379e4e8da0a70575498de791a36829c15d526379e36829c15d526378ae78da0a70575498de1a1c008da0a705263784d68da0a70575498de26de36829c15d526378bb7
  | 9, 0, 0 => 0x8da0a70575498de6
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
  | 0, 0 => 0x781fbc000000671c7b00000006db7600000079248900000018e38400000007e043000000001fc000000000003f
  | 0, 1 => 0xf038000030000ffffffff0000ff8000000000007fffff0000007fffff0000007ffffb0000007fffc00000007fe03f
  | 0, 2 => 0xffff80000000ff0000003f00f0fc00003c0000f380003b00cccb00003600333480000900ff0c7fffff00ff0c000004
  | 0, 3 => 0xffffffffc000fffff924bf00ffff87e07f00ffff801fff00ffff80003f00ffff80003f00ffff80003c00ffff800036
  | 0, 4 => 0x1c00cb001b40e30034f92489e300348004801fff0c0003841f000c000380ff000387e043ff000380004000ffffffffff
  | 0, 5 => 0xff00ff800000ff00f3801fc0ff0000001fc00000fc781fbc0000fc001f80e000f3801c7be000f3801c401c00cb06db76
  | 0, 6 => 0xff00ffffe03fff00fff93fc9ff00ff87ffc3ff00ff801fffff00ff801fc0ff00ff801fc0ff00ff801f80ff00ff801b40
  | 0, 7 => 0xe30300f92489e303008120011fff0c00e0041f0f0000e000ffffff801fffffff00001fffffffff801fc4ff00ffffffff
  | 0, 8 => 0xff000387e043ff0c0307e042ff000007e040000f0007e003e000f387007be000038700431c0c0306db761c0c0306c042
  | 0, 9 => 0xff0f0387ffc3ff0f0387e07fff0f0387e043ff0f0387e040ff0f0387e003ff0f0386c042ff0f03800000ff0f0007e043
  | 0, 10 => 0xffffff87e07ffff0fc07e07cff3f3787e04bffff0f87e047ff0fff87e043ff0f03ffffffff0f03f81fbcff0f03ffe4cb
  | 0, 11 => 0xff0018e00400f00c1803841ccc0800c30403333498208903330418e384033304182080ff0fff87ffc3000ffc07ff83
  | 0, 12 => 0x1fff0c18e3801fff0c18e0041fff0c1803841fff0c00c3041fff0c0000001fff0018e3841f000018e3801cff0818e304
  | 0, 13 => 0x1fffff98e3841fff0c7fffff1fff0c671c7b1fff0c79e78d1fff0c1fe3c71fff0c18ffc41fff0c18e3bf1fff0c18e384
  | 0, 14 => 0xe00030e10409ffff0f9fe3c7e0f00f9f03c7ffffff98ffc4e0fff398fc44ffff3c98e7841fffff98e3bf1f00f398e3bb
  | 0, 15 => 0xe33300792489e33034792488e30030f92489e30000792480e03330f92409003300792009e03034f90489003034780488
  | 1, 0 => 0xe33334ffe4cbe33334f93fc9e33334f924bfe33334f92489e33334f92480e33334f92009e33334f80488e33334800000
  | 1, 1 => 0xff333cf92789e3fffff924bfe3cccb7924b6e3ff3cf9248de33f37f9248be333fff92489e33334ffffffe3333486db76
  | 1, 2 => 0xc0001830ffff3cf9e78dfccc38e1c70dff3f37ffe4cb1c3c377ec4caff3f34f9e489ff33fff93fc91c33cb793b49
  | 1, 3 => 0xc0000000340333c71e38f20000f386187b0000c306db760000c30618720000c3000000000000061840000000060032
  | 1, 4 => 0x61b4000c0c3061876e3c3c8813b3500c0fc001fb41cc0cb001b7400c0c8001b3400c0c8000000000000001b00
  | 1, 5 => 0x1ccc0306c07600cc0006c03600cc0000000000000006c00000c0cb061b7600c0cb001b3400c0c8061b740000c3061b72
  | 1, 6 => 0xcccb06db7600ccc806db3600ccc306d87600ccc306c03600cc0006d8760000c306d87200000006d840e3cc3486c4b6
  | 1, 7 => 0x1ccc0806db441c0c0306db421c00cb06db401c000006db761c000006db401c000006c0001c0000001b001c0000000000
  | 1, 8 => 0x1cc0c806db401cc0c8001b341cc00006db741c00c306db721c00c306db401c000006db721c00c006db701c333486db49
  | 1, 9 => 0x1ccccb0000001cccc806db761cccc306db761ccc0006db761ccc0006db401ccc0006c0361cc0cb06db761cc0c806db74
  | 1, 10 => 0x1ccccb06c0361ccccb06c0001ccccb061b761ccccb001b341ccccb001b001ccccb0000341ccccb0618721ccccb792489
  | 1, 11 => 0x1ccccb06db7f1ccccb06db761ccccb06db761ccccb06db741ccccb06db721ccccb06db401ccccb06db361ccccb06d876
  | 1, 12 => 0x1cfcff06db7e1cccfb86db7f1cffcf06db761ccfcb86db771cccff86db761ccccb7fffff1ccccb07fb771ccccb06dff6
  | 1, 13 => 0x1ccfcb07fb771fcfcb06fb76ffccff86dff61cccff06dff61fcccf06dbf61cffff86db7f1cffff86db761cffcb06db7f
  | 1, 14 => 0x1f0ff060fc380000f0601c380000f0000000000000601c000000006000381fffcf1efbf61fffcf06db76ffcfcb87fb77
  | 1, 15 => 0xc300000000000067187b1f000c6703bbe00003e7007b00000067003b0000000000000000006700000000f3661c7a
  | 2, 0 => 0xe0ff0c671c44e00000671c40e000000000000000f3671c7b0000f0671c3b0000c367187b0000c367003b0000c3061872
  | 2, 1 => 0xe000f0671c7be000c3671c7be00000671c7be00000671c40e0000067003be00000000000e000f0671c78e000c3671c72
  | 2, 2 => 0xe000f3860032e000f3801830e000f3e10409e000f398e384e000f3870043e000f3801c40e000f380003be000f3800000
  | 2, 3 => 0xe000f3e7003be000f3e70000e000f3e61c7ae000f3e01c38e000f3e01c00e000f3e00038e000f3861872e000f3861840
  | 2, 4 => 0xe000f3e71c7fe000f3e71c7be000f3e71c7be000f3e71c78e000f3e71c72e000f3e71c40e000f3e71c3be000f3e7187b
  | 2, 5 => 0xe000f3ffffffe000f3fffffbe000f3fffc7fe000f3ff1fffe000f3e7df7fe000f3ff3cfbe000f3e7fc7be000f3e71ffb
  | 2, 6 => 0xe333f7ff3cfbe300f3ff3cfbff0ff3e7fc7bff00ffe71ffbe000ffe71ffbe300f7e71cfbe0ffffe71c7fe000ffe71c7b
  | 2, 7 => 0x1ccccb67db7f1ccccb06db7600cc0067c03fe0c0fbe71f7fe000f3e71f7b1cccfb66df7e1cccfb06db7600c0f8601f3c
  | 2, 8 => 0xfcccfbe71c7bfcccfb86db76fcccfb800000fc00f3e7df7bfccccb67df76fc000067df40e0ccf3e7dc7fe000f3e7dc7b
  | 2, 9 => 0xf0f0781c3c00f0c8781b3cfff003f8007c00f00078003c00f000000000000000780000fcccfbe7df7f
  | 2, 10 => 0x3034781f8800f00c781f84000f03f81f830000fc781f80000000781fbc000000781f80000000780000000000001b00
  | 2, 11 => 0xf0781fb80000f0781f80000000781fb800c0c8781fb400c0c8781f8000c0c8001b3400c000781fb40000c0781fb0
  | 2, 12 => 0xf0fc07e04300f0fc00000000f0f0781fbc00f0c8781fbc00f000781fbc00f000781f8000f00078003c00c0f8781fbc
  | 2, 13 => 0xf0fc781b3c00f0fc78003c00f0fc78000000f0fc601f3c00f0fc601c3800f0fc001b3400f0fc001b0000f0fc000034
  | 2, 14 => 0xf0fc781ffc00f0fc781fbf00f0fc781fbc00f0fc781fbc00f0fc781fb800f0fc781fb400f0fc781f8000f0fc781c3c
  | 2, 15 => 0xfffc781fbf00f0fff81fbf00fcff781fbe00f3fcf81fbd00fffc781fbc00f0fff81fbc00f0fc7fffff00f0fc793fbd
  | 3, 0 => 0xe3f3fcf93fbde3f3fcf9248900f3fc793fbd1ffffc78ffbc1fff0c78ff84fff0fff81ffc00fffff81fbf00fffff81fbc
  | 3, 1 => 0x1c000006db4000fcfc7edfbe00fcfc781fbc1cfccb7edb7e1cfccb06db7600fc007ec03e00f0ff7e1ffe00f0ff781fbc
  | 3, 2 => 0x1cfcff781fbc1cfcff06db761cfcff0000001cf0fc7edffc1cf0fc06db401ccccb7edff61ccccb06db761c00007edfc0
  | 3, 3 => 0xe000f3800000e000007f1fc000f0fc7f1fbf00f0fc781fbce0f0f3ff1c7fe000f3ff1c7b00f0007f003f1cfcff7edffe
  | 3, 4 => 0xe0f0ffff1fffe0f0fff81fbce0f0ffe71c7be0f0ff800000e0f0fc7f1ffce000f3ff1ffbe000f3f81f80e000f3e71c7b
  | 3, 5 => 0xcc007fe03f0000007fe03b0000007fe00000cc007fe0360000ffffe0000000007fe000000000000000fcfcffffdfff
  | 3, 6 => 0xff0067003b00ff0006c03600ff0006c00000ff0000003400ff00001fc000ff0000000000f0007fe03f00f0007fe03c
  | 3, 7 => 0xff007fe03b00ff007fe03600ff007fe00000ff007f003f00ff007ec03e00ff0078003c00ff0078000000ff0067c03f
  | 3, 8 => 0xffffffe03f00ff0c7fe03f00ff007fffff00ff007fe4bf00ff007fe07f00ff007fe03f00ff007fe03f00ff007fe03c
  | 3, 9 => 0xffc87ffb3f00ffc37ff87fe3ff34ffe4bfe3ff34f924891fff0c7fe3bf1fff0c7fe384ffff03ffe07fffff0387e043
  | 3, 10 => 0x1cffcb06db761cffcb0000001cff007ffb7f1cff0006db401ccccb7ffb761ccccb06db761c00007ffb401c000006db40
  | 3, 11 => 0xe000f3fffc7be000f3ffe000e000f3e71c7be000f3800000e000007ffc4000fff07ffc3f1cffcb7ffb7f1cffcb7fe03f
  | 3, 12 => 0x7fff80000000781f80fcfffbffff7fe0fff3fffc7fe0fff3ffe03fe0fff3e71c7be0fff3800000e0ff007ffc7f
  | 3, 13 => 0xfffc7fe03f00fffc781fbc00fffc00000000ff007fffbf00ff007fe03f00ff00781f8000f0fc7fffbc00f0fc781fbc
  | 3, 14 => 0xe000f3800000e000007fffc01cffff7fffff1cffff06db761cffff0000001c00007fffc01c000006db4000fffc7fffbf
  | 3, 15 => 0xff000006db40ff000006c000ff0000001b00ff000000003fff0000000000e0ffffffffffe0ffff800000e000f3fffffb
  | 4, 0 => 0xff00007ffb40ff00007fe000ff00007f1fc0ff00007edfc0ff0000781f80ff0000780000ff000067df40ff0000671c40
  | 4, 1 => 0xff00ffffffc0ff00007fffffff00007fffc9ff00007fffc3ff00007fffc0ff00007fffc0ff00007fff80ff00007ffc40
  | 4, 2 => 0xffcccb06db76ffcccb000000ffcc007ffff6ffc0c87ffff4ff00c37ffff2ff3334ffffc9ffff0c7fffc4ff0f03ffffc3
  | 4, 3 => 0xff00f3e71c7bff00f3800000ff00007ffffbff00007fffc0ff0000000000ff00f07ffff8ffcccb7ffff6ffcccb7fffc0
  | 4, 4 => 0xfff0fc7fffc0fff0fc781fbcfff0fc000000fff0007ffffcffccfbffffffffccfb800000ff00f3fffffbff00f3ffffc0
  | 4, 5 => 0xffff007fffffffff007fffc0ffff007fe03fffff00000000fff0fffffffffff0ff800000fffcff7ffffefff0fc7ffffc
  | 4, 6 => 0xffffff800000ffffff800000fffffc7ffffffffffc000000fffff3fffffffffff3800000ffffcb7fffffffffcb000000
  | 4, 7 => 0xffffff801b34ffffff861872fffffff92489ffffff98e384ffffff87e043ffffff801fc0ffffff80003fffffff800004
  | 4, 8 => 0xffffffe7df7fffffffe71c7bffffffe71c40ffffffe7003bffffffe01c38ffffff86db76ffffff86db40ffffff86c036
  | 4, 9 => 0xfffffffffb7fffffffffe03fffffffffe000ffffffff1ffffffffffedffefffffff81fbcfffffff81f80fffffff8003c
  | 4, 10 => 0xfffffffffffffffffffffffcfffffffffffbfffffffffff6ffffffffffc0ffffffffffbffffffffffc7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2a49140000002208100000002a4914000000000000000000084104000000000000000000000000000000000000
  | 0, 1 => 0x5018000030000002a49140000000000000000002a49140000002a49140000002a49140000002a49140000002a4914
  | 0, 2 => 0x555180002b00555180002b00505000002800555180002b0044410000220011108000090000002a4914000000000000
  | 0, 3 => 0x5551aa493f00555180002b00555180002b00555180002b00555180002b00555180002b00555180002b00555180002b
  | 0, 4 => 0x2c008a00124041002400048041002400048009000c00028009000c000280240002000040240002000040005551aa493f
  | 0, 5 => 0x6d00ae0016c06d00ae0016c06d00ae0016c04900ac2a5f944900ac0016806455f380146b6400a20014402c008a2a5b54
  | 0, 6 => 0x6d00ae2a5fd46d00ae0016c06d00ae0016c06d00ae0016c06d00ae0016c06d00ae0016c06d00ae0016c06d00ae0016c0
  | 0, 7 => 0x820300812001820300812001120a0000a000120a0000a0006d55ff8016eb6d55ff8016eb6d00ae0016c06d00ae2a5fd4
  | 0, 8 => 0xb60f0385a043b60e0305a042b60a0205a040920f0185a003a4555385006ba40503850043340c032ec956340c03048042
  | 0, 9 => 0xb60f0385a043b60f0385a043b60f0385a043b60f0385a043b60f0385a043b60f0385a043b60f0385a043b60f0385a043
  | 0, 10 => 0xb65f5385a06bb65a5205a068b61f1385a04bb60f0385a043b60f0385a043b60f03afe957b60f03afe957b60f0385a043
  | 0, 11 => 0x12aa0018e10409a00c18438418880808c304033314902089032204186184032204102080ff0faf85b6c3db0fad85b683
  | 0, 12 => 0x1baa0c18e3841baa0c18e3841baa0c18e3841baa0c18e3841baa0c10a2801baa0c18e3841baa0c18e3841aaa0818e304
  | 0, 13 => 0x1baa0c18e3841baa0c3aeb941baa0c32aa901baa0c18e3841baa0c18e3841baa0c18e3841baa0c18e3841baa0c18e384
  | 0, 14 => 0xc01130c10409bfaf0f9de3c7ada50f9d43c77faaae18f7c476aaa218f5445baa2c18e7841bff5d98e3af1bff5d98e3af
  | 0, 15 => 0xc33334d12489c33234512488c33334d12489c32224512480c23330d12409823310d12009c13134d10489413034500488
  | 1, 0 => 0xc33334d12489c33334d12489c33334d12489c33334d12489c33334d12489c33334d12489c33334d12489c33334d12489
  | 1, 1 => 0xcb333cd12689c37775d124abc366655124a2c33334d12489c33735d1248bc33334d12489c33334fb6d9dc33334fb6d9d
  | 1, 2 => 0x40c0221830dbbb3cd9e78dd89938c9c70df73f37d5a4cb753c375484cad33b34d1a489ef33bed136c9ae339ad13249
  | 1, 3 => 0xc0402a49342766c73638f22455d3a6187b2444c32e59762444c32618722444c3041062240082261850004441260832
  | 1, 4 => 0x2c808a2e5b5424c4c32e59768ac3c8ab7b3549c0ec2a5fb42cc0ca2a5b7408c0c82a5b3408c0c80012200880882a5b14
  | 1, 5 => 0x34cc432ec97610cc412ec93610cc410480221088002ec9142cc4cb2e5b762cc4cb2e5b762cc0ca2e5b742cc4cb2e5b76
  | 1, 6 => 0x3ccccb2edb7618ccc92edb3634ccc32ed97634ccc32ed97634ccc32ed97634ccc32ed9763488822ed95451cc652ecdb6
  | 1, 7 => 0x3c888a2edb543c8c8b2edb563c888a2edb543c888a2edb543c888a2edb543c888a2edb543c888a2edb543c888a049240
  | 1, 8 => 0x3cc8ca2edb743cc8ca2edb743cc8ca2edb743ccccb2edb763ccccb2edb763ccccb2edb763cc8ca2edb743c999aaedb5d
  | 1, 9 => 0x3ccccb0492623ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763cc8ca2edb74
  | 1, 10 => 0x3ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb269a723ccccb049262
  | 1, 11 => 0x3ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb76
  | 1, 12 => 0x3cdcdb2edb7e3cdddbaedb7f3ccccb2edb763ccdcbaedb773ccccb2edb763ccccb2edb763ccccb2edb763ccccb2edb76
  | 1, 13 => 0xbecfcbaffb773ececb2efb767dccef2edff67dccef2edff63dcccf2edbf63cdddbaedb7f3cdddbaedb7f3cdddbaedb7f
  | 1, 14 => 0x525af062bc384050f0621c384050f04014284000a0621c100050506208383feecf3efbf63feecf3efbf6becfcbaffb77
  | 1, 15 => 0xa455d3c5106ba455d3e7187b89555de70abba45553e7087b805551e7083b805551c5002b8000006708106454f3661c7a
  | 2, 0 => 0xe400a2671c50e400a2671c50e400a2451440e455f3e71c7bc055f1e71c3ba455d3e7187ba455d3e7187ba455d3e7187b
  | 2, 1 => 0xe455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3c5146be450f2671c78e444e3671c72
  | 2, 2 => 0xe455f3e71c7be455f3e71c7be455f3c5146be455f3cd556fe455f3c5146be455f3c5146be455f3c5146be455f3c5146b
  | 2, 3 => 0xe455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7b
  | 2, 4 => 0xe455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7be455f3e71c7b
  | 2, 5 => 0xe455f3ef5d7fe455f3ef5d7fe455f3ef5d7fe455f3ef5d7fe455f3ef5d7fe455f3e71c7be455f3e71c7be455f3e71c7b
  | 2, 6 => 0xe777f7f73cfbe777f7f73cfbf65ff3e7bc7bed55ffe71efbed55ffe71efbe555f7e71cfbe455f3e71c7be455f3e71c7b
  | 2, 7 => 0xbcdddbefdb7fbcdddbefdb7f90dd51efc93fecd5fbef5f7fecd5fbef5f7f7cdcfb6edf7e7cdcfb6edf7e48d0f86a5f3c
  | 2, 8 => 0xfcddfbe79e7bfcddfbefdf7ffcddfbc5966bfcddfbefdf7ffccceb6fdf76fc88aa6fdf54f4ddf3efdd7ff4ddf3efdd7f
  | 2, 9 => 0x49a0ac50168040f0f07a5d3c08f0d87a5b3c24f0527a497c00f0507a493c00f05050002800a0007a4914fcddfbefdf7f
  | 2, 10 => 0x49b0bc7a5f9c49a0ac7a5f9449a5adfa5f9749a0ac7a5f9449a0ac7a5f9449a0ac7a5f9449a0ac7a5f9449a0ac7a5f94
  | 2, 11 => 0x49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49e0ec7a5fb449e0ec7a5fb449e0ec7a5fb449e0ec7a5fb449e0ec7a5fb4
  | 2, 12 => 0x49f0fc5016a849f0fc5016a849f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc
  | 2, 13 => 0x49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc721eb849f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc
  | 2, 14 => 0x49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc
  | 2, 15 => 0x49f5fdfa5fbf49f5fdfa5fbf49f4fd7a5fbe49f1fcfa5fbd49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc49f0fc7a5fbc
  | 3, 0 => 0xcbf3fcfb7fbdcbf3fcd136a9cbf3fcfb7fbd5bfafc7affbc5baaac7aff946df0fe7a5ffc49f5fdfa5fbf49f5fdfa5fbf
  | 3, 1 => 0x7da8ae7edfd459fcfd7edfbe59fcfd7edfbe3cfcdb7edb7e3cfcdb7edb7e10fc517ec93e6df4ff7e5ffe6df4ff7e5ffe
  | 3, 2 => 0x7dfcff7edffe7dfcff7edffe7dfcff5496ea7df8fe7edffc7df8fe7edffc7decef7edff67decef7edff67da8ae7edfd4
  | 3, 3 => 0xedf5ffd516ebeda0ae7f5fd4c9f5fdff5fbfc9f5fdff5fbfe4f5f3ff5d7fe4f5f3ff5d7f80f551ff493f7dfcff7edffe
  | 3, 4 => 0xedf5ffff5fffedf5ffff5fffedf5fff71efbedf5ffd516ebedf0fe7f5ffcedf5ffff5fffedf5ffff5fffedf5fff71efb
  | 3, 5 => 0x92ff51ffe93f92ff51ffe93f92ff51ffe93f92ee417fe93692aa007fe91492aa007fe91492aa0055a000fdfdffffdfff
  | 3, 6 => 0x92ff51f7a83b92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51d5a02b92ff51d5a02b92ff51ffe93f92fa507fe93c
  | 3, 7 => 0x92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f
  | 3, 8 => 0x92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f92ff51ffe93f
  | 3, 9 => 0x9affd9fffb3fb6ffd3fff97fd3ff75ffedbfd3ff75d5a4ab9bff5dffebbf9baa0c7feb94b6ff53ffe97fb6ff53d5a06b
  | 3, 10 => 0xbeffdbfffb7fbeffdbd5b26bbeffdbfffb7fbeffdbfffb7fbeeecb7ffb76beeecb7ffb76beaa8a7ffb54beaa8a7ffb54
  | 3, 11 => 0xf6fff3fffd7ff6fff3fffd7ff6fff3f7bc7bf6fff3d5b46bf6aaa27ffd54d2fff1fffd3fbeffdbfffb7fbeffdbfffb7f
  | 3, 12 => 0xdbaaac7fff94dbaaac7fff94fefffbffff7ff6fff3fffd7ff6fff3fffd7ff6fff3f7bc7bf6fff3d5b46bf6fff3fffd7f
  | 3, 13 => 0xdbfffdffffbfdbfffdffffbfdbfffdd5b6abdbfffdffffbfdbfffdffffbfdbfffdffffbfdbfafc7fffbcdbfafc7fffbc
  | 3, 14 => 0xffffffd5b6ebffaaae7fffd4ffffffffffffffffffffffffffffffd5b6ebffaaae7fffd4ffaaae7fffd4dbfffdffffbf
  | 3, 15 => 0xffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae55b6c0ffaaae55b6c0ffffffffffffffffffd5b6ebffffffffffff
  | 4, 0 => 0xffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae77bed0
  | 4, 1 => 0xffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4ffaaae7fffd4
  | 4, 2 => 0xffeeef7ffff6ffeeef55b6e2ffeeef7ffff6ffeaee7ffff4ffeeef7ffff6ffbbbeffffddffaaae7fffd4ffafafffffd7
  | 4, 3 => 0xfffffff7befbffffffd5b6ebffffffffffffffffffffffffffffffd5b6ebfffafe7ffffcffeeef7ffff6ffeeef7ffff6
  | 4, 4 => 0xfffafe7ffffcfffafe7ffffcfffafe55b6e8fffafe7ffffcffffffffffffffffffd5b6ebffffffffffffffffffffffff
  | 4, 5 => 0xffffffffffffffffffffffffffffffffffffffffffd5b6ebffffffffffffffffffd5b6ebfffeff7ffffefffafe7ffffc
  | 4, 6 => 0xffffffd5b6ebffffffd5b6ebffffffffffffffffffd5b6ebffffffffffffffffffd5b6ebffffffffffffffffffd5b6eb
  | 4, 7 => 0xfffffffffffffffffff7befbffffffd5b6ebffffffddf7efffffffd5b6ebffffffd5b6ebffffffd5b6ebffffffd5b6eb
  | 4, 8 => 0xfffffffffffffffffff7befbfffffff7befbfffffff7befbfffffff7befbffffffffffffffffffffffffffffffffffff
  | 4, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 599 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 599 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 23 576 = true)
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
private theorem wjoin_384_599 : ∀ i, 384 ≤ i → i < 599 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_599 : ∀ i, 0 ≤ i → i < 599 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_599
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 599 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_599 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 599 then wireAt i else 0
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
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 32 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok z5_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c5 : span (Z 5) 7 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 167 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 167 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 167 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 167 → Z 5 i = true := z5_m2_0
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
private theorem z6_c41 : span (Z 6) 4 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1316 → Z 6 i = true := span_ok z6_c41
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
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1316 → Z 6 i = true := range_split z6_b40 z6_b41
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
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1316 → Z 6 i = true := range_split z6_m2_4 z6_m0_20
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1316 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1316 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 11 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 907 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 907 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 907 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 907 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 907 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18444716576952287232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444716576952287232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18444716576952287232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112451__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (29 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (29 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112451__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18444716576952287232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18444716576952287232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112451__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112451__k11

theorem PEqualNP.Outside.V_meta_112451__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340244966207146931354528059696361766912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112451__k11.Seven.upper, PEqualNP.Outside.V_meta_112451__k11.Seven.lower⟩
