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

namespace PEqualNP.Outside.V_meta_113657__k11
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
def goal_63 : Nat := 0xffffeca0fc800000ffffeca0fc800000ffffeca0fc800000ffffeca0fc800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (7, 23), (7, 39), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 48), (33, 37), (33, 49), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 52), (38, 39), (38, 46), (38, 54), (40, 42), (40, 56), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [5, 7, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 24, 25, 25, 25, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 38, 38, 38, 40, 40, 41, 41, 41, 44, 44, 44]
def r2sG : List Nat := [37, 23, 39, 26, 42, 27, 43, 28, 29, 45, 30, 46, 31, 47, 48, 49, 26, 50, 23, 27, 51, 28, 52, 23, 29, 53, 23, 30, 54, 26, 28, 56, 27, 29, 57, 48, 37, 49, 42, 50, 39, 43, 51, 37, 52, 39, 46, 54, 42, 56, 43, 45, 57, 45, 46, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [20955735404570, 16656255424293, 27582634137370, 27664137856304, 23266159761189, 23184974423319, 23253207357232, 27552805561628, 16643318755370, 23279093685276, 45174720436784, 38547685650474, 24296950278684, 24378487547184, 41945340192037, 16682025228074, 16600301774108, 20955735794967, 24352718071088, 27552906224924, 16587905051162, 45175056378396, 23240490621989, 16587484174108, 24365603560496]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 83
  | 6 => 800
  | 7 => 780
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x807a74d86a610fe7
  | 5, 0 => 0xc1f26838be72e73fbc06e7d2b7d3f60eb36c0afdb0b68054af500badab732be0a905a175a84ab352a6c5e7fba52258d4a3b16bc4a1c44ee19ce9c6b697ad746493fb258a8f3132fa8b6bbe018471d22383ac1cfc82f702527b69004f77a63fa07659f05b73bdc41372b248f4719a0c8e67ee562a64be07b6640324da632c0fc262573a7462531cc85fd9e9c25e56b734595b457857bccbeb515079bc4fb3ee284f29cdb14c6ec77548ea7d8244c38b39445d38563e400e9931b5e3ce307185e5304ad11e3048601d2c9686ad27d740212249b8ef210111c11fcacef91f44884e1f139f52145dcb03143fee201076ddb60524cb04030086590208b0e3011229d5
  | 5, 1 => 0xfcbe428af88a718df2f2f485f2f2dc26ece83fc3ebc3f881e727e803e2b4f8a8e1528627d9ae6e0cd965cc71d769ce4bd5aa9390d1199849c9f3ced3c50eb80fc3158424c23bd49fc23357bf
  | 6, 0 => 0x15c7d8c515ad423315231f5a14fbe9f214b67c2e1450c3d01405b5031388ab8e1300680312863a3c12529928117c6c9f11647fb01120eaba108d6dfb1065cf8310583fa8103ea61810306e620ff0c8140f3e842d0f1d4f220eea920e0ec97f570e62efad0e38b01a0ddbb0630dd920b80dc9ed240d8980780ce0e7820cc0f8d90cb26ec30c69ea6c0bed97cd0b0f92d60a8f191a09e33d1b094735c208df58de0890e91d07e8fdfb06fc084b06c3c1e406b19df906aa83e806a0f18c064e12bb0625450a05929b2f055c00da053de0eb0411e61803e762c7032c26c10268e32c025e508401d1a7a201cfc985015e878b00d2cec2008406df0081e95100094a57
  | 6, 1 => 0x28834bb52875243727b4092e27175de726c3059626b7adad2686b2d4265693b4264d853d262c23dc25cb7c4425939c47250324b124aecfaf247d35e923844d182332c8b522ff1e5d22cbf1f522620b69223d13082225c94e21c625b8215bed4a211edef620f75b5a209e212c2079e93120232cb22012dee12001fb171ffca32d1ff381511fa9db7a1f87832b1ef4fbe41eac8e6b1e9e9a411e19118e1e080dae1d9b67cf1d65378b1d5b138f1d544d791d2b5d6f1c1389a81a0409e419c2bfe619801457195d11de1939724f190f85b218ff53d018f7901a18a57000184b885618206c8b17b577ad17a4fc3a1766b2a6172c9edc16f2b71316290aac1627d0d1
  | 6, 2 => 0x3ba996df3b810c3b3ae911df3ae7d0a73ae393553a78491839d94ba639d5d0ac3882791f381b167138167ae6378b21f737866f113738c8fc37334e0e372947ae36a75b3736a04e4a363250b435bd609135a90238359e051435676a72353ea5f834ecdbd434d3cd2334cd8b4b34477e94343038db33905d71338dbb513335b1f23334e2be332e550833292e07331d4d4f3255c253321213ce315a4b0830f2750030d9089d30cbe07c305a5ddd3058c0652f5ab2ba2e672da42e63948d2e5ce8c32dd3b0c72d24525a2d15b2c82cab5dc82c6fcbe02bdc6d1a2bce28e12ba593ef2b90449d2b8f08662b2d316e2ae09e9729e98c4a2986c81e293ab39028b09942
  | 6, 3 => 0x51042cd05018a23e4fdd36e14fbb12c84fb632954f6cd6a04f4337e44eedba2b4ebb874b4ea54b154def34be4dea550b4da018084d94e8e84d5425494d4ed8184cf673834ce105324cca02a64c90df3d4c4ec5324c0777b84bac22324aef72714ae52d904a5bf59449d6c2f049363034491b744b490a157348dc2ce348d83da64768e3644745c1304718c65f46d93eaa46c276fb45ecefed452209ab44a77b0d44a080a4446a008d434afcaa42bb22d8427fa2ca41676f02411f39114114ea4140af25043f6dc2573f598c363f4d2ac13f331af23ef819793e3495853e2197f13e1787fc3dcee1bd3d973d023d75b7c83d0964093c9b23ae3c998df33c631bf2
  | 6, 4 => 0x63a95cdc6343286f62eade4c62d75178627534ba624a6bf461aa4e78615ffae861313ef8612fbfda60bfcbf3604a91e85ff46bb55fd341775fce5da45fb4ab965ee1a3815e4ce12b5df0df425dc0b3195d9d2f0e5d06d9565c7be4695c6f92b05c1e8b345bf7c11e5b0306465af6aeb75abdb0d15a9fccc95a4a35135a14b5e0592bda1e5918e547591381dd58c3bd3f57d4b4c7577bc00857701574575a7dd157561487574ccc7f56cf1f195672e7af55b48776557ba261550abdec54d31b005485cacc54835b5c546fa0ed5448f6175415a57f541366c453d9e84552f41fe152e5fe1d52d83cd95290449e52384ea751d9883e5183ee34515e6cf95150d9f7
  | 6, 5 => 0x7c948efd7c696c817ae098ff7a808d847a2ddffc79fd4a7279baccb278ed8fab78eaae9c788e6d4977d27680779a970a7730f7cf76e3448f762b425075f19626757b6326754db8f974fb71a573c1b73e73bdc41373aa2f2d738e49c9737d9e1e722597be7206a3bd715b5fcd70e8ab197094df4c6fa29ee66f8047b06e9c42ba6e67fb316e0456226de135ff6dc5ca206c7be8976c6352d66c08eb346b9577d26a937e0a6a77798b6a5b304c69ee0527695fe4d268fc363068d60ea468d384806817d747679aee0e671e27a76710b3c0664c1a9c662d86e865d63a9a65ab0aa86581a1616564cbee64cf1649648dba3964678459644cb1436403955063ce05fd
  | 6, 6 => 0x8e24b6c48e03bf888dd4abe98d87724e8d4421008d43efc38c6cdaab8c22ca0a8bcca44d8af03ffe8ae92c2b8a91fc518a90f35789b7e9ab896921c8890589f888f8e66888a54dd58847cad2883bcfd187bb583487613c02875f26c0875c9fc4875536438745cc1f8735fe3086f3200386ee53f285e4d3c685a6dfa285972e5d8587a68e855bc94d84f91ec584bd147584a4658f8459391a83cd53da83b994ca83aec6b883a5c4918398f88d833ea177832abff282e5648582b5cbb582954d8882435bd3822a77ed81f8d22381f7e2f181e036f781831c858115ff0681029ce3808bda1d802683fb801533007f8f54a47f4fc0ba7e685c9b7de4a6ad7d36d36a
  | 6, 7 => 0xa210f606a107b81fa07a0ca7a0570c04a05598a79f90bdbe9f5d440c9eceee459e7a808a9e687bc49d8c520f9cfe8efc9c64f7779c3e1d799b6f75cd9b3834b99b0c8a479af2fc579adad7779a9475c89a8472b59a61b0119a6137be9941429c993d5a9198bb67c1988bdc3d98465a7d9838bfd697f66f0a97eb23e59758a7fa9702e51d96cdb80d969ade589601fc7395a935f69569885d9551033e949861fc947052bf94649efa945f04c8945ed843945abb4d940a0bbf93bf2c8b938889679387f31392e3794a923b4d439228953391e5172691d02bb991c45f669183b6729176040691730067913376dd90dff35d90571a8c8fc15fa18f58018a8ebfe151
  | 6, 8 => 0xb51eae03b51e74c3b4a9ac4fb4909cdfb47eb3d7b4124c57b36c0afdb3487eb5b321bfb6b2e55436b2cad819b24c9dceb23e9c82b1acf4cfb18b9d34b17f4a1cb1072594b0b59da7b0b4d9f3b075012cb04949e8b043c4f8b01037e0aff18c23af93cdaeae898d7eadd15b64ad5e3b4dad30bc3bacf202e9ac9ed1a0ac65d5f9ac37cd3bac05f031ab6263abaad92bafaacf6b57aabbbd70aa7fd5c6aa35f153a9f65c2ca9f38682a9e238aca93f0c6fa8bef6f2a8b72938a7fe8f5fa791a954a7876473a76625afa74832bda7402b2ea71550b8a6fe2c77a67597d1a6402e78a53c8a08a52d92a2a44e6c8ea38efe62a2f6125ca2822732a258083ca2134456
  | 6, 9 => 0xca6a4f5aca30b0e2ca0f04f8c9ed3531c9883325c8f46d55c8e55ee7c8d6c0e0c8ce6585c861adecc81835dbc7af3e81c71c2625c719b06ec606effbc5938cacc4f8b4ddc4573584c44b3c18c444b9b7c3fc7435c3f44961c2f26ad5c2278493c183ea12c13dd85fc0703ce0c0507792c0365962c003e921bffae932bf176b9dbe4ce737be4c855bbe4b7f02be251f1ebe1a6529bdd1f6bdbdcb9d46bcf785dabca2df68bc82cd3abc75785abc526b07bb1e73e5bb1d02e4bae1668cbace3b01bab9d668ba7213bfba3f65f1b9e31327b9cb3344b8d98466b7ed4b8fb7d870d8b7b29f24b74203acb630370ab605221cb6043ba0b5a724e5b587f407b535631e
  | 6, 10 => 0xdcf881addcd8bc5fdca9a128dc8c2deedc0f5572db9a336ddb94e040db6c606cda80909dda5e0d86da499a3bd9c9a431d99b76ead8fdbd27d8f6c28dd8bcdf9bd8af0c8ed801cf71d7ecf578d7b0afd5d7a547b1d775e161d72b0c30d6f41cafd6e9ac51d6e942bbd6c76f17d643a811d5c70b38d5620d4dd49a26f2d48eede0d4813af0d3ca4879d3bfc934d3988779d38a77c7d355e9aed33f3190d3011eefd2e33d95d2ce36d3d2a19f05d2534c70d1d895e8d123383dd0fec72ed069b8bfd046bf35cff0f89bcfe7f674cfb5886bcf2736a8ced6efc8ce64c7f7cdfd96b0cd9e73b7cd537ae8ccb36bd2cc5fb16fcbf33513cbc3ee2bcb6d6a53caf4afa6
  | 6, 11 => 0xf582fd0ff55a79e4f50128d5f4d2b85ef48d1ed8f3521ca4f2ef1263f2993c92f27da12cf118a607f0fcf230f0c74a18f0afaa15efeea7d8ef924ed6ef370ff6ee8adc09ee4b6999ee086729ec793d68ec40473cebf5631aeba47f2aeb6d7619eb60b92eeaf69719ea18acbfe8ee5800e6e6fc24e6bd83fde6a3e1f4e689cb6ce6742d63e5d8ff68e59f57d4e598f35be58a3785e55cd9d3e546899ce4d0671ae4162ea8e36cdfd9e3451700e33301d0e3120e08e28233c5e224fbc1e21c3aa4e1fe0030e1c1a35ae1933521e1446d3ee13b3a0ee1091038e0d380e5e07e4a0ce03b2f70e0015e6edf580298df0a453fde17d9c7ddb835e9dd3e035ddd2e1100
  | 6, 12 => 0xffcd5bcdffc422c2ffbed04cffacf1c7ff6cf4caff63f199ff62afe9fed977edfebfab31fe216f82fe1b79eefe08e54afdfb2e21fcf7cf8afc7258b5fc194883fbb00253fad479e1fac1ce00fa7ab6a3fa407ab6f9fd64c9f8ce71c0f865492af7b39e94f777e805f719df12f6cbef38f6782336f66aa5d1f6561caff58341b2
  | 7, 0 => 0x1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a6103ea6180f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a8f191a0a4423ee0a37662809559fcd092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b8800065f23a30625450a05fd5b980580a2f7053de0eb050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x2783a86726e9630d26c4925a269d98d625f1c52f25b6467b2527789824fc49b024de89592458c7552452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e50d50c1e3e72911e268b4a1dc4750a1d96888e1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a0381c218fbccf418723762184b885616be2ba416a993be1660a9ab14ba503714b33fef148099ea145da40e13b45aae137a88fd13659f5c1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a11806bee
  | 7, 2 => 0x3bb48dc83b4b41b53b2b78583ae7d0a73aca590b39084ce838ed93633882791f3800e7bd37f376e3378b21f73728610b3726a6e335ee7aef35a0434c35847f2a35428393340c034a33cfe40333c9d70033c0338b33ab47e9337bd49d32b9f64d328c7aad3237c45431fb38f831b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2be3a8ff2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d0299997342962d87d293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd7
  | 7, 3 => 0x4cd677234c7f67984c2c42b44c06b8254baf24c14a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f330194887870648509f2348476cbe47df652a47cd49bb47b89e9c4769b0084745c13046e268c946aad186468a39f0467a57934650251245ecefed45dd3277455ae285453eb0fa45315ed0452209ab44a77b0d443626984421c37643839dd5437ad2c4434afcaa4318d0d442d7453842401eb941d1bbf6416bc30e4114ea4140cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413cc5ed543c87552c3bca0a20
  | 7, 4 => 0x6059882c6058469f603a407f600317915fd341775fa7d13f5f8f9c1d5ee98ae25ea5d7675e75f30c5e3d3ec55e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5a9fccc95a2630c3596a63ac58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d530589cf529f66c25283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064eedba2b4ec2265e4e0075444def34be4cf333df4ce29350
  | 7, 5 => 0x788a0f2b78247a4177d2768077c869c377a4d5ec7733446677161f997634d98b75a50a60758f9198753e177d74cbf73073c9d6b47333f1ae7220167d720dae277202970771c0409971b8f593717442d67147ddb07134d348709395f4704d82d86f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36d2c97716c6028536bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d38480672bcafc6710b3c06645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d863ce05fd62ec02f962c48a1a6222d9da61e3275261ae9954617cb57a613ba46160f571d2608d6d44
  | 7, 6 => 0x8f2ae6e28e2d73338dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e8786864c871cce66868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc98285997581e036f781c9af7b812502fb8115ff06804e352d800c08e37ed86a567ec4ae837e584d187df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7
  | 7, 7 => 0xa49b422ba45ad57fa3c0adf6a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a7a0451f0a9fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9cfe8efc9cd679fa9cc9eb919cb62c479c172ec79afd85b69ab8b7ce9a14481b99eeea2499a208f7997ef51b997cdd4f9949cbf999330d2b98c0fff4988f9868983672d697f66f0a978f8c239716e5d696f293b496d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df01922d4f2d9224dfdb91e51726917853b2914c0baa904ea41b901a8c90900c538b8f8d1c79
  | 7, 8 => 0xbca54e74bc5d01e8bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b630370ab5e5cf7cb511a1d5b43a8cbdb4368c92b32ec8b4b1928328b1679528b151fdb6b0d55eebb01eb719b01037e0afa94676aec04cbbae9f33ceae898d7eae7dab5fae5d2921ae54938badbee75dacfc9db3acfa5fb3ac724a76abd1ce00abadfb45ab083cc7aad70a0aaaca9169aab824efaaa2ac27aa62649ba9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada66b02e7a5bbe715a547fd17a52eefeda4ce7f55
  | 7, 9 => 0xd1fce127d1f178f1d14559c6d04b8feecff0f89bcfcea77fcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65ccde7602fcd974070cc576b08cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6d6c48fc60e06e4c5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc0703ce0c003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92
  | 7, 10 => 0xe4d2a62de4bbaa12e4716d0fe3b8f07de3b4f0e8e3451700e334c597e27d7739e26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0015e6edf1e7feedeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed3460116d29d4c98
  | 7, 11 => 0xfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7d55f41f78bea83f76d0a1af738a0e1f6a2d07af6782336f672b767f62e76c6f529912bf5013eedf50128d5f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7eae4bbcbeaddbe6fea18acbfe909a3aee8f85e2ae8e3d4aae8937318e78db220e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94
  | 7, 12 => 0xffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfdf88911fd53b015fcf7cf8afc3620f5fbdf5e92fbb216ad
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333
  | 0, 3 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 4 => 0xfc00fc00fc00fc00f000f000f000f000cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa005555550055555500550055005500550033003300330033
  | 0, 5 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00cc00ff00cc00ff000000ff0000
  | 0, 6 => 0xa0a0a0a0a0a0a0a050505050505050503ff03ff03ff03ff030f030f030f030f030303030303030300ffffff00ffffff00ffff0000ffff0000ff33ff00ff33ff
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000c0c0c0c0c0c0c0c
  | 0, 8 => 0xf5f5f5f0f5f5f5f0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0fffff
  | 0, 9 => 0x30f030f030f030f0303030303030303022aa22aa22aa22aa2222222222222222115511551155115511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 10 => 0x33333333333333333333333333330000333333330000000033333300333333003333000033330000333033303330333033223322332233223300330033003300
  | 0, 11 => 0x3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc333333333333ffff
  | 0, 12 => 0x55005500550055005454545454545454505050505050505044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc
  | 0, 13 => 0x55555555555555555555555555550000555555555050505055555555444444445555555500000000555550505555505055550000555500005550555055505550
  | 0, 14 => 0x5555ffff5555ffff5555aaaa5555aaaa55555f5f55555f5f55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f555555555555ffff
  | 0, 15 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa555f555f555f555f
  | 1, 0 => 0xa000a000a000a00099999999999999998888aaaa8888aaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 1 => 0xa0a0a0a0f0a0f0a0a0a0a0a0b0b0b0b0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a080808080a0a0a0a000000000a0a00000a0a00000
  | 1, 2 => 0xa8a8a8a888888888a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0
  | 1, 3 => 0xaaa0a0a0aaa0a0a0aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0
  | 1, 4 => 0xaaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0
  | 1, 5 => 0xaaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000
  | 1, 6 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa80808080
  | 1, 7 => 0xaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 1, 8 => 0xababababababababaaffaaffaaffaaffaaafaaafaaafaaafaaaaffffaaaaffffaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaabbbbbbbb
  | 1, 9 => 0xbbbbaaaabbbbaaaab0b0b0b0b0b0b0b0b0b0a0a0b0b0a0a0afafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeae
  | 1, 10 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 11 => 0xcc88cc88cc88cc88cc88cc00cc88cc00cc80cc80cc80cc80cc33cc33cc33cc33cc00cc00ff00ff00cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000
  | 1, 12 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0cc00ccc0cc00
  | 1, 13 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000
  | 1, 14 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00
  | 1, 15 => 0xccffccffccffccffccffccffccccccccccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccccffccccccffccccccccffffffffccccccccccccffff
  | 2, 0 => 0xeaeaeaeaeaeaeaeaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0dddddddddddddddddd55dd55dd55dd55cfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0f
  | 2, 1 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccceccceccceccceccceca0eca0eca0eca0
  | 2, 2 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecc
  | 2, 3 => 0xf0a0e0a0f0a0e0a0f0a0a0a0f0a0a0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccc
  | 2, 4 => 0xf0f0a0a0f0a0a0a0f0f0a0a0a0a0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 2, 5 => 0xf0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000
  | 2, 6 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0
  | 2, 7 => 0xf0fff0fff0fff0fff0f5f0f5f0f5f0f5f0f0fffff0f0fffff0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000
  | 2, 8 => 0xfaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3
  | 2, 9 => 0xfafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaa
  | 2, 10 => 0xfcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fc00cc00fc00cc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaa
  | 2, 11 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 2, 12 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 2, 13 => 0xff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00cc00ff000000ff00aa00ff00aa00
  | 2, 14 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 2, 15 => 0xff33ff33ff00ff00ff0fff0fff0fff0fff03ff03ff03ff03ff00ffffff00ffffff00ff33ff00ff33ff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00
  | 3, 0 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff80ff80ff80ff80ff55ff55ff55ff55ff555555ff555555ff33ff33ff33ff33
  | 3, 1 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000
  | 3, 2 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00
  | 3, 3 => 0xfff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 3, 4 => 0xfffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 3, 5 => 0xffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 6 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000
  | 3, 7 => 0xffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0a0a0a0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333
  | 3, 8 => 0xffffcc00cc00cc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 3, 9 => 0xffffeeeeffffeeeeffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 3, 10 => 0xfffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000
  | 3, 11 => 0xfffffff000000000ffffffccffffffccffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000
  | 3, 12 => 0xffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0
  | 3, 13 => 0xffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0
  | 3, 14 => 0xfffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffcccccccc
  | 3, 15 => 0xffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffcc0000ffffffffffaaffaaffffffffff00ff00ffffffffff000000
  | 4, 0 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x785b2559084785b2485084
  | 5, 0, 0 => 0x1e16c9785548c5001e16c9834e50b5001e15e11e3dc1c5001e16c9392f4605001a85e1353ccbd5001e15e1393dca55001e16c9784e47e5001e16c91d3dcbd5001e16c9784e4865001e16c920430f75001e16c97847cf75001e16b5783dc8c5001e16c9783dc945001e16c9783dc7c5001b25bd393dcbd5001e16c9543dc955
  | 5, 0, 1 => 0x1e16c9783dc475001e15e1253dcbd5001b25e1392f4595001784e4f72f41d5001e16c139364bd5001e14e4f72f4315001e159d393dcbd5785b25e1393dc946001e15e1392f45c5001e16c978334575001e16c8f72f4485001e16c954230575001e16c97849cf75001e15e1393dc765001e16c9543dca15001e16c91e3dc2c5
  | 5, 0, 2 => 0x1a85d1393dcb95001e16c91c420f75001e16c9533dc8c5001e16c978478575001a85d1353dcbd5001e16c954350995001e16c9783dccd5001e16c9783dc8e5001b25e1393dc735001e16c9543dc8c5001e16c934364bd5001e16c9543dc7d5001e16c8f7230355001e16c91c384a15001b2550f72300a5001e16c9543508c5
  | 5, 0, 3 => 0x1e16c9733dc8c5001fe765cb4e4bd5001f26c9783dc8c5001e16c9633dc8c5001e16c978478f75001b24e4f72f42e5001b25e1393b4bd5001a95e1393dcbd5001e16c939370bd5001e16c978354bd5001e16c91c3848c5001e16c9874e5095001b25e11e3dc0a5001e176d66478f75001e16c91c3748c5001e16c9784a4df5
  | 5, 0, 4 => 0x1e16c9393dc795001e1550f72301c5001e16c9563648c5001e15e139394bd5001e16c92037c9c5001e16c9393dc9d5001e16c9783dc8f5001e16c99b5650f5001e15e0f72f4445001e16c9213648c5001e16c99b4e5085001b25e0f723c0a5001e16c9782f4625001b25e1393dcaf5001e16b9393a4bd5001e16ad6a4e4bd5
  | 5, 0, 5 => 0x1b25e12f3dcbd5001e16c96a47cf75001b25e0f72f4415
  | 6, 0, 0 => 0x1e16c9784a4f72f5800785b25e1413dc6f6001e16c99b564d92f5800785b25e1393dca16001e16c9784e4bd17d800785b25e1723dc8c6001e172db25e0bd0fd800785b25e1393dcb16001f5745b25e0f72f58007adb25e1392b4576001e166d39364bd071800785c55e139290576001b24e4f72f42c0298006c978564f72f40a6001e16c9783dcbd241800785b25e1393dcb36
  | 6, 0, 1 => 0x1e15e1393dcbd071800785b25e1543dc8c6001e1709b25e13915d80078578470f72301c6001e16c9544e4f72f5800785bf5e1393dc886001fe765a84e4f72f5800785b25e1393dcae6001b25e13923057029800785b25e0f73243f6001f96c96e4e4f72f59e16c9a85e13943cf77001e16c978488f72f5800785b25e1393dcc86001e16c9783dcb90fd800785b25e1394248c6
  | 6, 0, 2 => 0x1b2645393dc9c029800785b25e1593dcbd6001e16c9a5470f72859fe785b25e1393dcb27001e176dae4e4f72f5800785b25e1391bc576001e16c91c3dc8c0b1800785b25ad393dcbd6001e16c99e5e0f72f5800785db4e4f72f4326001e16c9783dcbd10d800785b24e4f7318236001e16c978520f723180078578548f72301c6001e16c9784e5123dd800785b25651c3dcbd6
  | 6, 0, 3 => 0x1fe709a85e1393dd800785b25d1392f4576001e16c9754e4f72f5800785b24e4f71942c6001e16dd783dcbd0ed800785b25e139330576001e16c962550f7231800785c95e139390bd6001e16c9783a4bd0fd800785b25e1013dc8c6001e16ed784e4f71a5800785b25e1393dc936001e16c9523dc8c0b1800785784e4f71941c6001e16c9393dcbd0b1800785b25e1423dc6f6
  | 6, 0, 4 => 0x1783dcbd0fc1c029800785b25e1393dcaa6001e86c9784e4f72b5800785b25e1393a0bd6001e16c9a5550f72f58007f9a85e1393dc6f6001e66c9784e4f71ad800785b25e139230576001e16c978400f72f5800785b25e1393dc916001e16951c3dcbd071800785b24e4f72482c6001e16c9784e4f7215800785b25e1392a4576001e15e1623dc8c071800785b25e1391f4576
  | 6, 0, 5 => 0x1e16c9784908c15d800785b25e1393dc6c6001fe6a1744e4f72f5800785b25e1392d0576001d96c9393dcbd029800785b2550f72f48c6001b25e1393dcb2029800785b25e1393dc8a6001e16c9784e4f730d8007cde16c9783dc8c6001b23dcbd0fc2c0298007ade16c9784a4f76001e16c9784d4f722d8006c9784e4f73040a6001e16c9623dc8c0b1800785b261d393dc9c6
  | 6, 0, 6 => 0x1e16c9783dcc80fd800785b25e1393dcb06001e16c9784e50f211800785b25a9393dc6f6001e16c9534e4f72f58007f9a85e1393dc8c6001e16c9783dca10fd800785b25e1373dcbd6001e16c978468f7231800785c45e1393dca46001c55e1393dca4029800785b25e14e3dc8c6001e16c9784acf72f5800785b2645393dc9c6001e16f9784e4f72f5800785b25dd393dcbd6
  | 6, 0, 7 => 0x1e16c9785991e3dd800785b25e1393404c6001f5785783dc8c071800785b2550f72f43f6001e1749b25e0f729d800785b25e1393dc6d6001e16c9784e4f71a1800785b25e0f7230026001b25e1393dcc2015800785b25e1393dcb867bde16c9784e4f7231c00785b25e1393dc6a6001e16c9784e4f72fd800785b25e15c3dc8c6001e16c9784e4f733d8007e5b25b8f72f43f6
  | 6, 0, 8 => 0x1e16c9784e4f72c9800785b25e08c15c4e6001e16c8f72f43f0b19e16c9784e4f7230367001e176d664e4f71bd800785b25e1333dcbd6001e16c9784e4f7305800785b25e06f15c3f6001e16c96a4e4f72318007d5e16c8f72302c6001c26c9784e4f7029800785b25e1393dcca6001b25e13b3dcbd01d800785b25e1353ccbd6001e15e0f72f43f0719e16c9784e4f7330367
  | 6, 0, 9 => 0x1e16c99b4e4d91bd800785b25e1392f4586001e16c9864e4f72f5800785d272db25e0bd6001e16c978518f7231800785b2601392f4506001b25e139384bd029800785b262978478f76001e16c978330570fd8007adb25e1393dcad6001e16c9784d4f72e5800785c55e1393dca46001e15e1203dcbd071800785d96c9393dcbd6001e16c9393dcbd0b58006c9784e4f71bc0a6
  | 6, 0, 10 => 0x1e16c9784e5142f5800785b25e0f72f4466001b25e1393dca90298007e5b24e4f72f42f6001e16fd784e4f7291800785db599393dc8c6001b25e1393dc7d029800785b66c9783dcbd6001b25d1393dcbd029800785b25e08c15c3f6001e16c9784e4de2f5800785393dc6f0b01c6001e1715885e1393dd8006c9784e4f73300a6001e16c98b5a9393dd800785b2480f72f42c6
  | 6, 0, 11 => 0x1e16c97b4e4f72f5800785b25f5393dcbd6001e16c9895e1393dd800785c26c9784e4f76001e16c9924e4d92f5800785b25e13942c846001e16c9784e50f15d800785b25e1393ccb96001f06c9784e4ec2f5800785b24fcf72f4266001e16c9784e49915d8006c9784e4f72300a6001e1751ac5e0f72f5800785b25e139374bd6001e16c98a5e13915d8006cd784e4f72f4096
  | 6, 0, 12 => 0x1e1731784e4e42f58007f9a85e1392f4576001e16c9783dc8c0e58006a1784e4f72f4006001b25e1243dc8c029800785b25e1203dc9c6001b25e1393dcb4029800785b25e1392f4106001e16c9784e4f71bd8007d9e16c9783dc8c6001e16c939470e12f5800785393dc8c0b01c6001e173539390bd0b1800785b2644f72703f6001e16c9784e5191fd800785b266d393648c6
  | 6, 0, 13 => 0x1e16c9783dcca0fd800785b25e1393dc8c6785d26c9783dcbd0fdc00785b25e1393dc756001e16c5784e4f72f5800785b25e1393dca96001e16c9784e4f71f5800785b25d1393dcbd6001e16c9784f8f72f5800785b25a5393dcbd6001e16c9784e4f7331800785b2645203dc9c6001e16c9393dcbd0c1800771b25e1393dcbd6001b25e1393b0bd00d800785b25e139384bd6
  | 6, 0, 14 => 0x1e16c93937cbd0b1800785c55e0f72903f6001e16c978490f71f5800785b25e1393e0bd6001e86c9784e4f7225800785b26951c384bd6001e16c9783dc8c0cd800785d96c8f72f43f6001b25e0f71bc3f029800785b25e0f72c83f6001e16c9393dcbd09d800785b25e1393dc786001e15e13937cbd071800785b26951c3dc6f6001e15e1393ecbd055800785b25a9392f4576
  | 6, 0, 15 => 0x1e16c1784e4f72f58006c9783dccc0fc0a6001e16c978470f7285800785b25e1393dcc56001e16c962550d42f5800785b25e1393dcb76001e16c98b5e1393dd800785b25e1243dc8c6001e16c9784f0f72f5800785b258d393dcbd6001e16c9784e4f72d1800785b25e12c3dc8c6001e16c978578f7231800785b25e1243dca96001eb6c9783dcad0fd800785b25e1392104a6
  | 6, 1, 0 => 0x1e176d8a599393dd800785b265539364bd6001ea6c9784e4f72b58006c9784e5192100a6001f06c9784e4bd1698006c9783dc8c0fc0a6001e15e139390bd03d800785784d4f72f41c6001e176d664e4bd15d8007c9b25e1393dcbd6001e16c9784e5092f5800785b26951c3dc8c6001e15e162350bd0719e16fdb261d784e4f77001e16c9784e4f7261800785b25e1593dc956
  | 6, 1, 1 => 0x1e1749783dcbd0718006c9784e50f3dc0a6001ed6c9784e4f72f5800785b25cd393dcbd6001f0785b25a9392f5800785b25e13f3dc8c6001e1709b25e0f70fd800785b25e0f73308c6001b25e1393dc99029800785b260d393dc8c6001e16c9353dcbd0b18006c98a5e1393dc0a6001e16c962350bd0b1800785b25e1393dc246001f06c9783b0bd0fd8006c9784e4bd15c0a6
  | 6, 1, 2 => 0x1b25e1393dc8d029800785b25e11e3dcbd6001e16c99b4e50f365800785b25e1474e4f76001e16c978384bd0fd800785d26c8f72f42c6001e16c9914e4df271800785784e4f32f41c6001e16c9783dc8c1399fb785b25e1393dcbd7001e16c978504f72f5800785b25e1623dca16001e14e4bd15c2c071800785b25e0f71bc3f6001e16c9784e4ea2f5800785b25e13d3dc8c6
  | 6, 1, 3 => 0x1e172db24e4bd0b1800785784e4f72e41c6001e16c9784708c15d800785b25e1012f4386001e16c9783dca90fd800785b25e1493dc8c6001e16c9783dc7d0fd8007d5b25e0f72f4426001e1715784e4f71dd800785b25d0f72f43f6001e16c978480f71bd800785b24e4f32f42c6001e16c978588bd18d800785b25e0f73303f6001e172d784e4bd071800785b266d392f4616
  | 6, 1, 4 => 0x1b25a9393dcbd029800785b25e1393d4bd6001e16c9393dcb90b1800785b25e1393dc996001e16c9784e4f71c9800785b2629784e4f76001e16c978508f72f5800785b261d393dc876001e15e1243dcbd035800785b25e152230576001b25e1393dcad011800785b25e1392f4576001e170db25e1393dd800785b25e1393dca86001e16c9784e519211800785b25e0f72303f6
  | 6, 1, 5 => 0x1fe6a1784e4f72f5800785b25e162230576785b26a1784e4df2f5c00785b268d783dc8c6001e16c939484d92f5800785ba6c9784e4f76001e16c9393dcbd0ad800785b25e1393dc7b6001e1735784e4e41bd800785b25e0f72d03f6001e16c9784d0f72f5800785b25e1203dc8c6001e16c9784e4f71b9800785b25e139194576001e16c98c4e4f72f5800785b25e13943cf76
  | 6, 1, 6 => 0x1e16c9784a4f7211800785b25e0f72303b6001e16c9784e4f732d800785cd5e1393908c600000785b2550f7231400785b25e1393f8bd6001e16c9784a4f7291800785b24e4e92f42c6001db599393dcbd029800785d4490f72f42c6001b25e0bd15c3f029800785b25e1393dca26001eb705b25e1393dd800785784e4e92f41c6001e16c9a5470bd15d800785b25e1393dc8d6
  | 6, 1, 7 => 0x1e16c9784e50a2318007d5b24b8f72f42c6001e1765d26c8f72f5800785b25e13937c6f6001e15e1393dca40458004e4f72f42c0700a6001b25b9393dcbd0059e16c9784e4f72f4367001b266d39364bd0298007d5784b8f72f41c6001e16c96a4e4f72f58006c9783dc8c028076001b25e12e3dcbd009800785af5e1393dcbd6001e16c9784a8f7231800785b25d9393dcbd6
  | 6, 1, 8 => 0x1e16c9393dca10b18006c978470f72300a6001e16c9784e50d3dd800785b25e1393dc716001e176d664e4f72f5800785d972db24e4bd6001e16c9782f4570fd800785784e4f7310136001e16c978464840fd8007e56e4e4f72f41c6001e16c9783dcbd0e98007d5e16c978230576001e15e1293dcbd071800785784e4f72841c6001e16c9784e4f7089800785cd5e1392f45d6
  | 6, 1, 9 => 0x1e16c97856d392f5800785b25e10f3dc3f6001e16c9784e4bd1518007f9784e4f72f41e6001b25e1523dc8c029800785b25e1353dc6f6001b25e1393dcbd029800785544e4f72f41c6001e16c9784e4df231800785bf5e1243dc8c6001e16c9783dc990fd800785b25e1623506f6001e16c9293dcbd0b1800791b25e0f72f43d6001e16c98a5e0f70fd800785b255939364bd6
  | 6, 1, 10 => 0x1e16c9784e4fd2f5800785b266d39364bd6001e15e1391bc570718006c9784e4f71940a6001e16c9784e4f7135800785d2709b25e0f76001e16c9783dcbd0f9800785b25e0d42f4336001e16c9783dc8c01d800785b2565543dcbd6001e16c978480bd15d800785b25e0f7230496001e36c9393dcbd0a9800785b24e4f72b82c6001e16c97852d393dd800785b25e139438f76
  | 6, 1, 11 => 0x1e16c9914e50c3dd800785cb709b25e1396001e16c9784e4f31bd800785b25e1353dc8c6001e16c9593dcbd0b18006c978588f72300a6001e16c978588d4231800785b24e46f15c2c6001e1735ab5e1392f58007f9a85e0f72f43f6001e16c9744d4f72f58007d1e16c9783dc8c6001e1749b25e0f71bd800785393dcbd0b01c6001e15e1593dcbd071800785b24e4f72f4296
  | 6, 1, 12 => 0x1e16c9784e4f72f5800785b25f8f72f4396001e16c978548f71f5800785b25e15a3dc8c6001e16c978470f7231800785b24e4f72f41a6001e16c9974e4d92f5800785b25e0f732c3f6001e15e13923057071800785b26b1783dc8c6001e172db25e1391bd800785784e4f72441c6001e15e1393dc85071800785b25e11c3dc7d6001e16c987470f72318006c9a5470f72f40a6
  | 6, 1, 13 => 0x1e16c9784e4f3231800785b25e162384bd6001f0729b25e1392f5800785b25e1393e8bd6001e16c978590f7231800785b2645393dc7a6001e16c939230570b1800785b2651784e4bd6001e16c96a4e4e42f5800785b25d1393ccbd6001e16c978548f7231800785d45e0f72f4456001e16c96a3dcbd0fd800785b25e139498f76001e1749b25e0f7231800785b2694f72f4496
  | 6, 1, 14 => 0x1e16c9855e1393dd800785b25fd392f4576001e16c978588f71f5800785b25e1392f45b6001e16c9784c8f7231800785cb6c9784e48c6001e16c9784e4f7249800785c56a9784e4f76001e1645393dc9c0719e16c9784e4f73306f7001e16c978480f72b5800759b25e1393dcbd6001e16c9783dcbd039800785b25e1393dc656001e16c9915a1393dd800785da599393dcbd6
  | 6, 1, 15 => 0x1e16c9794e4f72f5800785b25e1393a46f6001e16c9784e4f7259800785b25e1613dc8c6001b25e0f72f43f029800785d45e1243dc6f6001e16c9964e4f72f58007d5b25e0f72300a6001e16c9a5470f72f5800785db598f72f43f6001e16c9783dcbd13d800785b25e1623dc8c6001e16c9784e4f72e9800785b95e1392f4536001e16c9784e4e02f5800785b25d1393dcb96
  | 6, 2, 0 => 0x1784e4f71bc1c029800785d45e1243dca96001e16b5784e4f72f5800785b25e15d3dcbd6001e16c96d4e4f72f5800785784e4f72c81c6001b25e1203dcbd029800784f72f43f0b01c6001e16c9784e50f37d800785b266cd92f43f6001e17356a4e4e42f5800785b260d393dcbd6001e1715784a4f729180079db25e1393dcad6001e16c9784d8f72f59e16a1935e1393dcbd7
  | 6, 2, 1 => 0x1e16c978588d4265800785b25e0f7230656001b24e4f71bc2c029800785b24e4f72c82c6001e16c9784d4bd15d800785b24e4d92f4206001e16c9934e4d92f5800785b25e1393a48c6001eb5e1393dcad0718007d5b25e12e3dc6f6001e16c9783dc7d195800785b25e1393dc706001e175178490f7231800785b25e0f72f4406001f9785b24e4e92f5800785d94e4f72f41c6
  | 6, 2, 2 => 0x1e1749b25e0bd15d8005e1393dc8c0700a6001e16c9784a4f71bd800785b25e12d3dcbd6001cd5e139390bd029800785b25e1393c8bd6001e16c9783dcbd0fd800785b25e1393dcc76785a8621784e4f72f5c007d5e16c9783dc8c6001eb6c9393dcad0b1800785c54e4f72902c6001f5785b25e0f72a5800785b2609393dc676001e16c9784e4f712d8007d5e16c9783dc7d6
  | 6, 2, 3 => 0x1e16c9544e4f71bd800785b25e1283dcbd6001fe6a1784d4f72f58006c9393dc8c0b00a6001e16c9783dc650fd800785c25e1393dc1c600000785b25e11e3dd400785d35e1243dcbd6001f56c9784b8f7231800789784e4f72f41b6001e16c9784e4e1285800785b25e13937cad6001e16c978514f72318007c1784e4ec2f41c6001f96c96e4e4f71bd800785b25e14c3dc8c6
  | 6, 2, 4 => 0x1f96c96e4e4f7231800785b25e1393dc666001e15e139384bd071800785b25e1293dc8c6001f56c9784b8f72d1800785b25e1392f4166001e1709b24e4f70b1800785b46c9393dcbd6001e16c9784e4f7281800785784e4f71bc1c6001e16c978480f72f59e16c978490f72303f7001e16c9815e1393dd80077db25e1393dcbd6001f06c9393b0bd0b18007dde16c9783dc8c6
  | 6, 2, 5 => 0x1e16c9544e4f7231800785784e4f71f41c6001b25e9393dcbd0218007f9a85e1393ccbd6001e16c939384bd0b1800785744e4f72f41c6001e16c978564e12f5800785b25e1393dc976001e16c9784e4f72b1800785b25e1393dc9f6001e15e1393dccc071800785b25e1392f4516001e16c9784e4b915d800785b24e4f71bc2c6001fe749a85e0f72f5800785b25e1593dc6f6
  | 6, 2, 6 => 0x1fe6a1784e4f72e5800785b25e1393dcbc6001e16c9393dc8c0b1800785b2470f72f41f6001e16c978564f72319e171db25e1393dcbd7001e16c9393dca90b1800785b24e4f71f42c6001fe72da85e1392f5800785b25e139410f76001e15e1393dc8c071800785b24e4f73302c6001b25e13937cbd029800785cd5e139390bd6001b24e4f736cbd029800785784e4f72a41c6
  | 6, 2, 7 => 0x1e16c978528f7231800785b25e1392f4526001b25e1353dcbd029800785b25fd393dcbd6001e4785b25e0f72318006c978588d42f40a6001e16c9784e518211800785b25e139428bd6001e16c978510f72f5800785b24e4ff2f4256001e15e1243dc8c071800785b25e1393dcbb6001e16c978555392f5800785784e4f72d01c6001e175178490bd15d800785b25e1393dc146
  | 6, 2, 8 => 0x1d26c9783dcbd029800785b25e13937cbd6001e16fd78490f72f5800785b24e4f736cbd6001e16c978338bd15d800785b25e139364b26001e16f5b25e1393dd8005e1392f4570700a6001fc785b24e4d92f5800785b25e1213dc8c6001e16c978481193dd800785b25e0f7330376001e16c9243dc8c0b19e16c9a85e1393dcb27001e15e13d3dcbd05d800785b24e4f72d02c6
  | 6, 2, 9 => 0x1e16c93f3dc8c0b1800785783dc6f0fc1c6001e16f9784e4f7231800785b25e1583dcbd6001b25e1393ccbd029800785c9599393dcbd6001e15e13d3dc8c071800785b25e1383dcbd6001e16c9664e4e92f58007c1b25e1393b0b26001e16c9784e4f72d58007e5d86c9393dcbd6001b24e4bd15c2c029800785b24e4f7270216001e16c97855cf72f58007d5b25e12e2f4576
  | 6, 2, 10 => 0x1e16c978588d42f58007e5b25b9392f4576001e15f1393dcbd065800785b25e1393dcc06001e16c8f71bc3f0b1800785b25e1433dc656001e16c9784a4bd15d800785b25e13942c806001e16c9784e4f722d80072db25e1392f40a6001ef6c9784e4ec2f5800785b25e139284576001e1765c26c9393dd800785b25e14d3dcbd6001e16c9784e4f7255800785b25e1393d0bd6
  | 6, 2, 11 => 0x1e15e0f72303f071800785b23dccc0fc2c6001e16c9784e4bd179800785cd5e0e42f43f6001e16c9783dcbd0f1800785b261d1c3dcbd6001e16c9544e4bd15d8007d1b25e12e3dcbd6001e16c9784e4fc2f58006c9784e4f72e40a6001e16c9784e4f729d800785b25e1353dcbd6001e16c9784e5023dd800785783dccc0fc1c6001e1765b24e4f71bd800785c56c978480f76
  | 6, 2, 12 => 0x1e15e13943cf70719e1765cb6c9393dcbd7001e16c9392f4570b1800785b25e1592f4576785b26a1784e4f7331c00785b24e5192102c6001e16c8f72303f0b1800785b25e1392f4566001e15e1393dc99071800785d26c9783dcbd6001e1629784e4f7071800785b25e1402f44e6001e16c9544e4f7265800785784e4bd15c1c6001e16c9784e5083dd800785784e5192101c6
  | 6, 2, 13 => 0x1e16c9784e51937d800785b24e50f3dc2c6001e16c978544f72318006c9784e4f92f4066001e16c9785650f3dd8007e1b25b9393dcbd6001d45e1243dcbd029800785db599393a4bd6001e16c9393dc990b1800785b25e1563dc8c6001e16c9784e4f32f5800785b2629393dc2c6001f06c9784e4ec1bd800785b25e13924c576001e1765b24e4f7231800785b25e0f7230366
  | 6, 2, 14 => 0x1e16c9783dcbd0d1800785b25e0f7230456001eb6c9784e4f71d1800785b25e0df2f43f6001f06c9784e4ec2318006c9784e4da2f40a6001e16c9784e4e11bd8007f9a84e4f72f42c6001e16c9784e4f7325800785b25e1393748c6001e16c9784e4f72e5800785b25e1393c4bd6001e16c9864e4f72318006c9784e4e92f40a6001e172db25e1392f5800785b25e1393dc126
  | 6, 2, 15 => 0x1e16c9784e4cf15d800785c85e1393dcbd6001e175178490f72f5800785b25e1393848c6001e16d5393dcbd0a1800785b25e1393acbd6001e16c9a04e4f72f5800785b25e12037cbd6001e1715b25e13937d800785b264539270576001e15a9393dcbd0718006c9783dcbd2400a6001e16c9393f8bd0b1800785b25e13940c646001e16c9784e5063dd800785b25d1393dc6f6
  | 6, 3, 0 => 0x1e16c9784e4da2f58006c9544e4f72f40a6001e16c9784e4f72f9800785b2470f73648c6001e15e0bd15c3f071800785b255139350bd6001e56c9784e4bd155800785b25d1393dc8c6001e16c9915e1293dd800739b25e1393dcbd6001e16e1b25e1392f5800785b25e13a3dcbd6001e16c9784e4e92f58006c9784a4f72f40a6001e16c9783dcbd0618006c9784e4f72840a6
  | 6, 3, 1 => 0x1e16c9783ccbd0fd800785b261139364bd6001e16c9393dcbd031800785b25e159350bd6001e1765b24e4bd15d8007d5b25e12e3dcbd6001b25e1391bc57029800785b25e1392c8576001e16c9393dcbd0d5800785b25e0f7338bd6001e16c8bd15c3f0b1800785b25e1393d8bd6001e16c9784e51e3dd8005e1393dcbd0700a6001e16c9784e4e22f5800785664e4f72f40b6
  | 7, 0, 0 => 0x7c1e16c9784e4f72f4578001e16c978589392f4577001e16c9784e4f71bc6b7001e16c9a35e1393dcbd7001e1751784e4f72f41c7001e15e1393dcbd0700a7001e6785b25e1393dcbd7001e16c9a85e1392f4577001e16c978490f72f43f7001e16c9784e4f72f4427785b25e1393dcbd2906f8001e16c9915e1392f4577000006c9393dcbd0b00a6001e16c9784e5203dcbd7001b25e1393dce42f40a7001eb785b25e1393dc6f7
  | 7, 0, 1 => 0x1e16c9784e5193dc8c7001e16c978599393dcbd7001e1751b24e4f72f42c7001e16c9393dcbd0b00a7001e16c9784e4f72f43d7001e16c9784e4f7230897001e16c978589393dc997001e16c9785b9393dc6f7000007e5b25b9393dcbd6001e16c9784e5033dc6f7001f5785b25e12e3dcbd7785b25e1394b8f72f43f800000785b25e1293dcbd6001e16c9784e4f72f44c7001e16c9783dcbd1bc3f700000785b25e1393dca16
  | 7, 0, 2 => 0x1f9785b25b9393dcbd7001e15e1393dcd92f41c7001e16c9784e52a3dcbd700000785784e4f72f41c6001fe6c9a85e1393dcbd7001e16e5b25e1392f4577001e16c9784e4f72f43b7001ee785b25e1393dcbd7001e1715b25e1393dc6f7001e16c9783dccc2f43f700000785b2551393dcbd6001e16c9784e5173dcbd7001e16c9784e4f73b06f7001eb785b25e1393dc8c7001e16c9393dcbd0b0237001e16c9a55e0f72f43f7
  | 7, 0, 3 => 0x1e16f1b25e1393dcbd7001e16c98a5e1393dcbd7001b25e1393dcbd2b40a7001e15e1393dcbd070157001b25e9784e4f72f40a7785b25e1524e4f72f436800000785b24e4f72f42c6001e16c9785a9393dcbd7001e16c9784e5303dcbd7001e16c9784e4f7390bd7001e16c9785b9393dc8c700000785b25e1593dcbd600000785b25e1391bc576001e16c9784e5192f4847001e16c9783dcbd2303f7001b25e1393dcbd028077
  | 7, 0, 4 => 0x1f5785b25e1392f4577001e16c9aa5e1393dcbd7001e1715b25e1393dc8c7001e176db25e1392f4577001e16c9783dcbd0fc387001e16c9784e50f3dcbd7001e16c9784e4f7310bd7001e16c9784e4f73b08c7001e16c9784e4f72f4877001e1735b25e1392f4577001e16c9915e1393dcad7001e16c9784e4f72f41f7001e16c9784e4f72f4997001e16c9393dcd92f42c7001e9785b25e1393dcbd7001e16c978564f7364bd7
  | 7, 0, 5 => 0x785b26a19b5e1393dcbd8001e16c9784e4f72f4077001e16c9784e4f72f4497001e16c97850d393dcbd7001e16c9394b8f72f42c7001e16c9784e4f72f4ab7001b25e1524e4f72f40a7001e16c9784e5073dcbd7001e16c978595393dcbd7001e176d78599393dcbd7001e16fdb25e1393dc8c7001b25e139470f72f40a7001e15e1394b8f72f41c700000785b25e139230576001e16c9784e5133dcbd7001e16c9784e4f738cbd7
  | 7, 0, 6 => 0x1e15e1393dcbd0b01c7001b26a1784e4f72f40a7001f0785cd6c9784e4bd7001f4785b25e1393dcbd7001e16c99b5e139364bd7001e16c9784e4f72f4ad7001e16c97a5e1393dcbd7001e1735784e4f7390bd7001e16c9784e4f72f49b7001b2645784e4f72f40a7001fe785b25e1393dc6f700000785b2645393dc9c6001e176db2599393dcbd7001ff785b25e1393dcbd7001e16c9784e4f72f4697785b25e1664e4f72f42c8
  | 7, 0, 7 => 0x1e1781b25e1393dcbd7001e15e1393dcbd2101c7001fe785b25d1393dcbd7001eb785b25e1392f4577001e16c9784e5192f4577001e1735b25a9393dcbd7001e16c978598f72f43f7001e15e1393dcbd2901c7001e16c97c5e1393dcbd7001e16c9784e5353dcbd7001e16c9783dcbd0fc3d7001e16c99f5e1393dcbd7001e16c98d5e1393dcbd7001b25e1624e4f72f40a7001e16c97858939350bd7001e16c9784e5053dcbd7
  | 7, 0, 8 => 0x1e16c9784e4f7358bd7001e16c9393dcbd2102c7001e16c9805e1393dcbd7001e1749b25e1393dcbd7001e16c978501393dcbd7001e16c9875e1393dcbd7001e2785b25e1393dcbd7001fe785b25e1393dc8c700000785783dcbd0fc1c6001e16c978569393dcbd7001e16c9393dcbd2902c7001e16c9784e51c3dcbd7001e16c9783dcbd0fc3b7001e16c9ac5e1393dcbd7001e1761b25e1393dcbd7001e16c9393dcbd0b01c7
  | 7, 0, 9 => 0x785c55e1393dca46001e16c9784e4f737cbd7001e16c9915e1393dcbd7001e16c978581393dcbd700000785d96c9393dcbd6000006c9784e4f71bc0a600000785b25e1393dcb26001e16c9785b9392f457700000785b23dcbd0fc2c6001e16c9783dce42f43f7001e16c978591393dcbd7785b25e1393dcbd15c3f8001e16c9784e50b3dcbd7001e16c9784e4f72f4827001e16c978549393dcbd7001e16c99b5e1393dc6f7
  | 7, 0, 10 => 0x1e16c9784e50c3dcbd7001e16c99b5e1393dc8c7001e16c978589393dcbd7001e16c9784e4f7230887001db6c9784e4f72f40a7001e16c9784e4f7398bd7001e16c97e5e1393dcbd7785b26a1784e4f7364bd8001e16c9925e1393dcbd7001e16c9784e4f72f4647001e1715b25e1392f4577001cd6c9784e4f72f40a7001e16c9a85e1393dcbd7001e16c9784e5323dcbd7000007adb25e1393dcad6001e16c9784e4ec2f4577
  | 7, 0, 11 => 0x201785b25e1393dcbd7001e16e5b25e1393dcbd7001e15e1393dcbd0701b700000785c26c9784e4f76001e16c9784e4f7360bd7001e16c96e599393dcbd7001e16c978588f7350bd7000007c1b25e1393b0bd6001e16c9985e1393dcbd7001eb785b25e1393dcad7000006c9784e4f72300a6001e16c978585393dcbd7001e16c9a55e11c3dcbd7001e1751b25e1393dc6f7001f56c9784e4f72f40a7001e16c9784e4f71bc0a7
  | 7, 0, 12 => 0x1e16c9784e4f73646f7001e16c978548f72f48c7001e1751b25e1393dc8c7001e16c9785a1393dcbd7001e16c9784e4f72300a7001e16c9784e4f72f44a7001e5785b25e1392f457700000785b25e1393dc6f6001e8785b25e1393dcbd7001e15e1393dcbd15c1c7001e1751b25e1393dca97001e16c9393dcbd0b0267001e16c9783dcbd2b43f7001e16c978470f72f48c7001e16c9784e4f72f47a7001e16c9784e4f73bcbd7
  | 7, 0, 13 => 0x785b25d1393dcbd6001e16c9393dcbd2702c7001e16c9785b1393dcbd7001e16c9784e4f73ccbd7001e176db25e1393dcbd700000785b25e1393dccc6001e16c9784e4fb3dcbd7001e16c9784e4f72f4657001e16c9a55e1623dcbd7001e16c9393dcbd15c2c7001e1735b25e1393dcbd700000785b25e139384bd6001ec785b25e1393dcbd7001e15e1393dcbd2701c7001f0785b25e1393b0bd7001e1751784e5243dcbd7
  | 7, 0, 14 => 0x1e16c978588f72f48c7001e16c9784e4f72f41e7001e16c978548f72f43f7001fa785b25e1393dcbd700000785b25e1393dc8c6001e172db25e1393dcbd7001fe785b25e1392f4577001e16c9784e4f72f4007001e16c9915e139464f77001f9785b24e4f7364bd700000785b25e1393dca96001eb6c9784e4f72f40a7001f5785b25e1393dcbd7001e16c978470f72f43f7001b25e139464f72f40a700000785b25e1393dc7d6
  | 7, 0, 15 => 0x785b25e139490f72f43f8001e16c9915e0f72f43f7001e16c9955e1393dcbd7001f7785b25e1393dcbd7785b26a1784e4f72f4848001e16c9784e4f72f4807001e16c9784e4f72f4137001f56c9784e52e3dcbd7001e16c9784e52e3dc6f7001e174db25e1393dcbd7001e16c98e5e1393dcbd7001e16c978515393dcbd7001e16c99c5e1393dcbd7001e16c9784e4f73648c7001e16c978531393dcbd7001e16c9784e4f72f42a7
  | 7, 1, 0 => 0x1c56c9784e4f72f40a7001f0785b24e4f72f42c7001e16c98f5e1393dcbd7001e16c9784e5293dcbd7001e16c9784e4f72f4017001e16c978588f72f43f7001e16c9995e1393dcbd7785b25e1393dcbd1bc3f8001e16c97e5e0f72f43f7001b25e1393dcec2f40a700000785b25e1243dc8c6001e16c9784e4d92f4847001e16c9a85e0f72f43f700000785b25e1393dcb46001f0785784e4f72f41c7001b25e16e4e4f72f40a7
  | 7, 1, 1 => 0x1e16c9784e4f73a4bd7001e16c9784e4f72f4177001e16c9784e4f72906f7001e16c9393dcbd0b0287001eb785b25e1393dcbd7001e16c9784e4f71bc1c7001e16c9784e5193dcbd7000006c9784e4bd15c0a6001e16c9784e4f72f4897001e16c9784e4f71bc2c7001e16c9784e52e3dc8c7001e16c9915e1203dcbd7001e1715b2645784e4f77001b25e1393dcbd028067001e1711b25e1393dcbd7001e16c99b5e1392f4577
  | 7, 1, 2 => 0x1e16c9785b9393dcbd7001e1751b25e1392f4577001e15e1393dcd42f41c7001e16c9784e5033dcbd7001e1719b25e1393dcbd7001e16c9784e4bd15c0a7001e16c978565393dcbd7001f9785b24e4f72f42c700000785b25e0f71bc3f6001e16c9784e4f72f46b7001f5785b25e0f72f48c7001e1769b25e1393dcbd7001e16c9784e4f7318bd7001e16c9784e4f72106f7001e16c9784e4bd15c557001f9785784e4f72f41c7
  | 7, 1, 3 => 0x1e4785b25e1393dcbd7001e1701b25e1393dcbd7001e16c9393dcd42f42c7001e176db25e0f72f43f700000785b25e0f73303f6001e16c9784e4f73b0bd7001e16c9784e4f72908c7001e15e139490f72f41c7001e16c9784e4f72f4257001e16c9784e4f72301c7001e16c9a55e1393dca17001e1735b25e139390bd7001e1735b25e0f72f43f7001e16c9784e4f73c0bd700202785b25e1393dcbd7001e16c9784e4f72302c7
  | 7, 1, 4 => 0x1e1775b25e1393dcbd7001e16c9784e4bd15c50700000785b25e1392f4576001e16c9784e5213dcbd700000785b25e139464846001e16c9825e1393dc6f700000785b25e0f72303f6001e16d5b24e4f72f42c7001e16c939490f72f42c7001e15e1393dcbd1bc1c7001f5785b25e0f72f43f7001e16c9784e4f72f4067001e16c9784e4f7230847001e16c978529393dcbd7001e1715b25e1393dcbd7001e1705b25e1393dcbd7
  | 7, 1, 5 => 0x1e16c93f4e4f72f42c7001e15e1393dcbd2301c7001e16c9784e4f72f4637001e16c9784e50f3dcd97001e15e13d4e4f72f41c7001e16c9a54e4f72f42c7001e173db25e1393dcbd700000785b25e13943cf76001e16c9784e4f72f437700000785b25e1393dc996001e16fdb25e1393dcbd700000785b2629784e4f76001e16c9393dcbd1bc2c7001fe6c9784e4f72f40a7001e16c9784e4d92f4577001e1695784e4f72f41c7
  | 7, 1, 6 => 0x1e3785b25e1393dcbd7001e16c9784e4f72706f77c1e16c9a85e1393dcbd8001e16c978464f72f43f7001e16c9784e4f72f4837001e16c9664e4f7364bd7001b266d784e4f72f40a7001e16c9784e52e2f4577001e16c9784e4f71bc577001e16c9393dcbd2302c7001b25e1393e4f72f40a7000007f9a85e1393dcbd6001f0785b25e1393dcb27001e5785b25e1393dcbd7001e16c9915e13937cbd7001e16c9784e4f72f4617
  | 7, 1, 7 => 0x1e16c9784e4f7230577001eb785c56c9784e4f7700000785b25a9393dcbd6001e16c9784e4f735cbd7001e16c9393dcbd0fc2c7001e16c9784e5103dcbd7001e16c9784e4f7344bd7785b25e1393dcbd2b46f8001fe785b25e1393dcbd7001fe785a85e1393dcbd7001e16c9784e4f71bc677001f0785b25e139364bd7001e15e1393dcbd0fc1c7001e16c9393fcf72f42c7001eb785b25e0f72f43f7001ef785b25e1393dcbd7
  | 7, 1, 8 => 0x1e16c9784e4ec390bd7001e16c9783dcec2f43f7001e16c9784e4f72f4a37001e16c9784e4bd15c1c7001d46c9784e4f72f40a7001e16c9784e4f72f45a7001e16c9784e4f72f49e7001e16c9784e4f72708c7001e16c9a45e1393dcbd7001e16c9784e4bd15c2c7001e16c978559393dcbd7001e16edb25e1393dc6f7001ea785b25e1393dcbd7001e16c9785b8f72f43f7001e16c9784e4f72f4367001f1785b25e1393dcbd7
  | 7, 1, 9 => 0x785db599393dcbd6001e15e1664e4f72f41c7785b26a1784e4f7350bd800000785b25e0bd15c3f6001e16c99b5e1393dcbd7001e16c9784e4f72f4887001e16c9784e4f93dcbd7001e16c9784e4bd210577001f0785b25e1393dc6f7001e1749b26a1783dcbd7001e1715b25e0f72f43f7001e16c9784e4f72f4197001e4785b25e0f72f43f7001e16c9784e4bd290577001e16c978545393dcbd7001e16c9784e4f72f4817
  | 7, 1, 10 => 0x1f0785b25e1393dc8c7001b25e1393dcbd028057001e16c9784e4f72f4557001e16c9784e4f72f47f7001e16c9664e4f72f42c7001b36c9784e4f72f40a7001e175db25e1393dcbd7001e16c9784e4f72f4457001b25e1393dcd92f40a7001e16ddb25e1393dcbd7001e16c9a25e1393dcbd7001e172db26a1784e4bd7001e16c9784e4d9350bd7000006c9784e4f72f40a6001e16c9783dcbd0fc377001e16c9784e5153dcbd7
  | 7, 1, 11 => 0x785b266d784e4f72f4208001e16c9784e4f72b4a47001e16c9784e4f73506f7001e16c9393dce42f42c7001e15e1393dcc42f41c7001e16c9784e51b3dcbd7001e16c9784e4f72f4237001e1751b25e1393dcbd7001e16c9784e4f72f42f7001e16c9784e4f72f40a700000785393dcbd0b01c6001e16c9784e4f72f4047001e15e1393dce42f41c7001e16c9975e1393dcbd700000785b266d39364bd6001f9785b25e1393dc6f7
  | 7, 1, 12 => 0x1e16c9784e4f72f4327001e1725b25e1393dcbd7001e16c9784e4f7364bd700000785b25e1523dc8c6001e16c9784e4f72f450700000785b25e1393dcbd6001e1751b25e1243dcbd7001fe785b25e0f72f43f7001e16c9784e4d02f457700000785b25e11c3dc8c6001f9785b25e1393dc8c7001e16c939470f7364bd7001e16c9784e5243dc6f7001e16c9784e4f72b4847001e16c9784e5233dcbd7001b25e1394b8f72f40a7
  | 7, 1, 13 => 0x1b25e1393dcbd0b00a7001e16c9784e5243dc8c7001e16c9a15e1393dcbd7001e16c9784e4f734cbd7001f06c9784e4f73b0bd7785b26a1784e4f72f43f8001e16c9784e4bd27057700000785b25e1393dc656001e16c9784e4f72f4157001e16c9a55e1393dc6f7001e16c9784e4f73508c7001e16c9784e4f72f4057001e16c9a75e1393dcbd7001e16c9ae5e1393dcbd7001e16cdb25e1393dcbd7001e16c9784e4f72f4b97
  | 7, 1, 14 => 0x1e16c9784e52e3dcbd700000785b26951c3dcbd6001e15f1784e4f72f41c7001b25e1393dcbd2100a7001e1779b25e1393dcbd7001e16c9393dcbd2b42c700000785b25e1623dc8c6001e16c99b5e0f72f43f7001e1755b25e1393dcbd7001e16c9784e4f72306f7001b25e1393dcbd2900a7001b25e1393dcbd0700a7001e16c9785c9393dcbd7001e16c9a55e139384bd7001e15e1393dcbd2b41c7001e16c9785c5393dcbd7
  | 7, 1, 15 => 0x1e16c978521393dcbd7001e15e1524e4f72f41c7001e16c9784e4f72307d7001e16c978551393dcbd7001e2785784e4f72f41c7001e16c9784e4f72f4207001e1745b25e1393dcbd7001e16c9935e1393dcbd7001e15e139470f72f41c7001e16c9784e4f7384bd7001e16ddb25e0f72f43f7785b25e1393dcbd2107f8000006c9783dcbd0fc0a6001e16c9a55e1393dc8c7001f96c9785b9393dcbd7001e16c99a5e1393dcbd7
  | 7, 2, 0 => 0x1e16c9784e4f72f4117001e16c9784e4f72f41c7001e16a1784e4f72f41c7001e16c9784e4f73303f7001e16c9784e5013dcbd7001e16c9784e4f72f42c7001e1645784e4f72f41c7001e16c9524e4f72f42c7001e1751b25e0f72f43f7001e16c9783dcbd0fc0a7001e16c9784b9243dcbd7001e176db25e1393a4bd7001e16c939470f72f42c7001e16c9784e4f73b8bd7001e16c9784e4f71bc3f7001f0785b25e1392f4577
  | 7, 2, 1 => 0x785b25e0f72f43f6001e16c9885e1393dcbd7001f9785b25e1392f4577001e6785b25e1393dc6f7000007d5e16c9783dc8c6001e16c9a84e4f72f42c7001e16c9784e4f72303f7785b26a1784e4f7390bd8001e16c9784e4f72f4847001e16c9914e4f72f42c7001e15e1624e4f72f41c77d5e16c9784e4f72f43f8001e16c9784e4f72f4a47001e16c9a65e1393dcbd77ade16c9784e4f72f46f8001e16c962551393dcbd7
  | 7, 2, 2 => 0x1b25e1393dcbd2700a7001e16c978539393dcbd700000785784e4f71bc1c6001e16c9784e5242f4577785c56c9784e4f72f46f800000785b25e1203dcbd67f9f0785b25e1393dcbd8001b25e1393dcbd15c0a7001e16c9784e4d42f4577001f3785b25e1393dcbd7001e16c978599393dc6f7785b266d784e4f72f4578001e16c9784e4e4364bd7001e16c9783dcd92f43f7001e16c9624e4f72f42c7001e16c9784e4f72f4a17
  | 7, 2, 3 => 0x1e176d784e4f72f41c7001e16c978599393dc8c7001e15e1393ecf72f41c7001e16c9784e4f72f49a7001f8785b25e1393dcbd7001fe785b25e1353dcbd7001e16c9784b8f72f43f7001e16c978571393dcbd700000785b24e4f71bc2c6001e16c9784e4f73906f7001e1735784e4f72f41c7001e16c9784e4bd1bc577001e16c9784e5183dcbd7001e16c9825e1393dcbd7001e16c9915e1393dc9c7001e16c9784e51a3dcbd7
  | 7, 2, 4 => 0x1f5785b24e4f72f42c7001e1731b25e1393dcbd7001e16c9784e4f72f41b7001b25e1393dcbd028087001e16c9784e4f7340bd7001e16c9784e4f72f4267001e176db24e4f72f42c700000785784e4f72301c600000785cd5e139390bd6001f5785784e4f72f41c7001e1735b24e4f72f42c7001e1729b25e1393dcbd7001e16c9784e4f72f40b7001e16c9a55e1392f4577001e16c9784e4f72f4027001e16c9784e4f72f4a67
  | 7, 2, 5 => 0x785b25e1393dcd92f4578001e16c978404f72f43f7001e16c9783dcbd0fc2c7001fe785b25e1393ccbd7001e16c9393dcbd0b02a7001b25e1393dcc22f40a7001fc785b25e1393dcbd7001e16c9784e4f72f457700000785b24e4f72302c6001e16c9784e5193dc847001e16c9784e4f73908c7001f06c9784e4f72f40a7001e16c9784e4bd15c4e7001e16c9784e4bd15c537001e16c9784e4bd230577001e15e1393dcbd070137
  | 7, 2, 6 => 0x1e16c9784e4bd15c3f7001e16c9784e4f72b46f7001b25e1393dcbd028097001e16c9914e4f72f49c7001e16c9784e4f72f4677001e16c9783dcbd2103f7001e16c9784e4f71bc697001e16c978519393dcbd7001e16c9785c1393dcbd7001e16c9783dcbd2903f7001e16c97850d393dc6f7001e7785b25e1393dcbd7001e16c9783dcbd0fc1c7001e16c9784e4f72f49c7001e1765b25e1393dcbd7001e16c9784e4f7230877
  | 7, 2, 7 => 0x1e16c978541393dcbd7001e16c939464f72f42c7001e16c9784e4f72f4087001e1715b25e1393dc84700000785b25e13937cbd6001e15e1393dcbd070177001e16c9784e5163dcbd7001e16edb25e1393dcbd7001eb785784e4f72f41c7001e1715b25e1393dca47001e15e139464f72f41c7001f96c9784e4f72f40a7785b26a1915e1393dcbd8001e16c9784e4f72f45d7001e1765b26a1393dcbd7001fe785b25e1393dcb97
  | 7, 2, 8 => 0x785b25e162350bd6001e16c9784e4bd15c4c7001e16c9784e4f72f4397001b25e139490f72f40a7001e16c9393dcc62f42c7001e15e16e4e4f72f41c7001e16c978549393dc6f7001e16c9784e4f72f40f7001e16c9784e4f7308bd7001f6785b25e1393dcbd7001e16c9784e4f72b48c7001f0785b25e1393dcbd7001e1715b25e1293dcbd7001b25e1393dcd42f40a7001e16c9784e51c3dc6f7001eb785b24e4f72f42c7
  | 7, 2, 9 => 0x1e16c9a85e1393dc6f7001eb6c9784e4f72f4ad7001e16c9393dcbd0b0257001e16c98a5e1664e4f77001e1715784e4f72f4a47001e16c9784e4f72f4097001e16c9915e1393dc6f7001e1715784e4f72f41c700000785b25e1353dcbd6001e16c978599392f4577001e16c96e4e4f72f42c7001b25e1393dcbd1bc0a7001e16c9784e4f72f4287001e1709b26a1784e4f77001e15e1393dcec2f41c7001e16c9784e4f72f4b27
  | 7, 2, 10 => 0x1e16c978549393dc8c7001e16c978589393dc6f7001e16c9784e4f72f4747001e1715b24e4f72f42c7001e16c9784e5113dcbd7001f9785b25e1393dcbd700000785784e4bd15c1c6001e16c9875e1393dc8c7001e16c9785d1393dcbd7001b2695784e4f72f40a7001e16c9784e4f71bc647001e16c9393dcec2f42c7001e16c9784e4f72f4777001e16c9784e51c3dc8c7001e16c9784e4f72f4037001e16c9ab5e1393dcbd7
  | 7, 2, 11 => 0x785cb6c9a85e1393dcbd8001e16c9784e52c3dcbd7001e16c978579393dcbd7001e16c9783dcbd2703f7001e16c9915e1393dc8c700000785b25e1393ccbd6001e16c9784e4f7350bd7001e16c9784e4f72f4337001b25e1393dcbd2300a700000785b24e4bd15c2c6001e16c9784e4e42f4577001e16c9783dcbd15c3f7001b25e13b4e4f72f40a7001e16c9784e4f72f421700000785d26c9783dcbd6001e16c9784e50b3dc8c7
  | 7, 2, 12 => 0x1e16c9a55e1393dcbd7001e1735b25e1393dc6f7001b25e1393dcbd0fc0a7001e16c9784e5313dcbd700000785b25e1393dcb96001e16c9a54e51c3dcbd7001e16c9784e4f72f46f7001e16c99b4e4f7364bd7001e16c9784e4f7348bd7001e16c978589393dc8c700000785cb6c9784e4bd6001e16c97857d393dcbd7001e16d5b25e1393dcbd7001e1709b25e1393dcbd7001e16c9784e5243dcbd7001e16c9a85e1393dc8c7
  | 7, 2, 13 => 0x1e16c9784e4bd2b4577001e8785b25e1393dc8c7001e16c9784ed393dcbd7001e16c9784f5393dcbd7001e16c9784e4f72f4a97001f0785b25e0f72f43f7001e16c9784e4f72f47d7001f5785b25e1393dc6f7001e16c9784e4f739cbd7001e3785b24e4f72f42c7001fe785784e4f72f41c7001e16c9784fd393dcbd7001e16c9784e4f7330bd7001e176db25e1393dc6f7001e1741b25e1393dcbd7001e16c9784e4f71bc657
  | 7, 2, 14 => 0x1e16c97853d393dcbd700000785b25e1393a4bd6001e15e1393dcbd070197001e16c9784e4ff3dcbd7001e1735b25e1393dc8c7001f9785db6c9393dcbd700000785d45e1243dcbd6001e16c9784e4f72f4b67001e16c9784e4f72f44e7001e16c9784e4f72f4537001e16c9783dcbd0fc397001fe785b24e4f72f42c7001f5785d46c9783dcbd7785d46c9784e4f72f43f8001e16c9784e4f72f48c7001fd785b25e1393dcbd7
  | 7, 2, 15 => 0x1e16c978501392f4577001e16c9905e1393dcbd7001e16c9784e4f72f43f7001f9785b25e0f72f43f7001e16c99d5e1393dcbd7001e16c978490f72f48c7001e16c9784e51c2f4577001e166d784e4f72f41c7001e16c978525393dcbd7001f5785b25e1393dc8c7001b25e1664e4f72f40a7001e16c9784e4f72f4b47001e16c9784e4f72f438700200785b25e1393dcbd7001e16c9845e1393dcbd7001e176db25e1393dc8c7
  | 7, 3, 0 => 0x1f5785b25e1393dcb47001e16c9783dcd42f43f7785b25e139464f72f44a8001e16c9784e5193dc6f7000007d5b25e12e3dcbd6785b25e1393dcbd1bc2c8001e16c9784e4f7230807001e16c99b4e4f72f42c7000005e1393dcbd0700a6001e16c978549392f4577001e16c9784e4f72f40d7001e16c9805e1392f4577
  | 8, 0, 0 => 0x785b25e139464f72f5c00785b25e1393dc8c67d5e16c9784e4f72f5de176db25e1393dcbd7785cd6c9784e4f72f5c00785b25e1393dc6f6785b25e1624e4f72f5de16c9a85e1393dcbd7785b2645784e4f72f5de16c978549393dcbd7785b25e139470f72f5de16c9784e4f72f4ad7001e16c9393dcbd0b19e16c9784e4f7390bd7001e15e1393dcbd0719e16c978599393dcbd7
  | 8, 0, 1 => 0x785b25e1393dcbd291de16c9784e4f72f41c7785b25e1393dcbd0b1de16c9784e52e3dcbd7785b25e1393dcd92f5c00785b25e1393dcbd6785d46c9784e4f72f5de16c9784e4f72f40a7001b25e1393dcbd0299e16c99b5e1393dcbd77f9e16c9784e4f72f5c00785b25e1392f4576785c56c9784e4f72f5de16c9784e4f73b0bd7785b25e16e4e4f72f5deb785b25e1393dcbd7
  | 8, 0, 2 => 0x785b25e1393dcbd0fdde16c9784e4f72f48c7785b2695784e4f72f5de16c9784e4f72f46f7785b25e139490f72f5de16c9784e4f7350bd77e5e16c9784e4f72f5df0785b25e1393dcbd7785b25e1393dcbd271de16c9784e4f72f4577001e16c9783dcbd0fd9e16c9784e4f72f4847
  | 9, 0, 0 => 0x785b25e1393dcbd6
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
  | 0, 0 => 0x1fe03f870000001c1f3c7e000007039cb367000000fc634c98000007e3e0c381000007e01fc0780000001fffc00700000000003fff
  | 0, 1 => 0xff1838000003811f07ffe01fc0781f07f80000007800fff81fffc00700fff800000007000007ffffffff000007ffffc000000007e0003ff8
  | 0, 2 => 0xe0f80000003f8700e7c01c1f3c7e00e7c000003c7e1c0737039cb3671c073000003367e3f8c8fc634c98e3f8c800000c98ff183fe3e0c381
  | 0, 3 => 0x7f8001fc000ffffffffffffffffffffffffc000fffff800003ffffffff800000000ff0007e0003ff8ff000000003ff8e0f8001fe03f87
  | 0, 4 => 0xffc01fff000700f8001fe0000700e7c01c1f00061c0730039cb367000730039c8007e3f8c81c634c9800f8c81c63400000183803e0c001
  | 0, 5 => 0xffffffffffff00ffffe0003ff800fff81fffffff00fff81fffc00700fff81fffc00000fff80000000000e7c01fffc0060000001fffc000
  | 0, 6 => 0x1c0737001c80600300c8e00340181fffffffffc0071f07ffe01fc0001f003fe000c000fffff81fffffffff00001ffffff8fffff81fffc387
  | 0, 7 => 0x1f07ffe01fc0781f07ffe01fc0001f07f8000000001c0737e01fc060000007e01fc0001f0737e01c80781f0007e00000780007c0001f0078
  | 0, 8 => 0xfffffffc7fccf81ffffffc7fc078ffffffe01fffffe0f807e01fff87ffffffe01fccf81f07ffffffffff1f07f81fe03f871f07ffe01fffff
  | 0, 9 => 0xe0f8001fe00387e0180003e003811c0737039c83071c003703808301e3f8c8fc634080e31808e06040801fffffffffc07f1ff807ffe0007f
  | 0, 10 => 0xff183fe3e0c381ff183fe3e0c000ff183800000000ff0007e3e0c380000007e3e0c000ff1807e3e00381ff0037e3808381ff0007e0000380
  | 0, 11 => 0xfff8ffffe3c381ff1fffe3ffc381ffffffe3e0ffff00e7c7e3e0fc7effffffe3e0c387ff183fffffffffff18381c1f3c7eff183fe3e0ffff
  | 0, 12 => 0xe30000e0000c98e0f8c01c630c98e0f8001c600c8000e0c01c030c18ff1fffe3ffc3f9e01fc003ff03f9ffffffffffc387ffe7c7fc1f0386
  | 0, 13 => 0xe3f8c8fc634c98e3f8c8fc634000e3f8c81c600c80e3f8c81c030c18e3f8c800000000e0f800fc634c80000000fc634000e3f800fc600c98
  | 0, 14 => 0xfffff8fc637fff1c0730fc637367fffff8fc634cf8e3f8cfffffffffe3f8cf039cb367e3f8cfffe3cf99e3f8cffc7fccf8e3f8c8fc637fff
  | 0, 15 => 0xfff8ffffe3cf991ce0f71f838f19fffffffc7fccf8fcff371c7c8ce0fff8fffc63cc98e3fff8ffffcc9fe30730e39c8c9fe3fff8fc7fcc98
  | 1, 0 => 0x3300e31f08e07c70e61c0730001c3367000700001c306600070000000000000000001c00000000000000306000000000003006
  | 1, 1 => 0x3803f8700000003e03387000007039cb3670000000380330700000003800000000000000030060000000000000000000003800000
  | 1, 2 => 0x700001c3066000000039c3307000000038033670300c8e383731f1c00370380b307000730039cb3071c0730038033670000001fe03f87
  | 1, 3 => 0x7038033071c0707001c33661cf8cf1c6373601c0007000033601c00000000000000000700000000000700039c336700070003803307
  | 1, 4 => 0x3803307000707039cb066e3f8cf039c8c98000007039c8000000000000000001c0707039c33671c0007038033671c000003803307
  | 1, 5 => 0x1c0730fc634c981c0730039c80071c0730000000001c0007039cb3671c0007039cb360000707039cb367000007039cb307000007039c8000
  | 1, 6 => 0x1c0737001c33661c0737000033601c0730039c33671c0730038033071c0730038000001c0730001c30661c0730001c00001c073000003006
  | 1, 7 => 0x1c0737e39ff37f1c0737039cbfff1c0737039cb3671c0737039cb3601c0737039cb3071c0737039cb0661c0737039c80001c073703803367
  | 1, 8 => 0x1f073fe39cf3671cffff1ffff3671c07ff039ff367ffffff039cbfff1f07ff039cb37f1c0737ffffffff1c0737e39cbfff1c0737e3fcf3e7
  | 1, 9 => 0x1c0737e3fcf367e0180003e0338700000003e033071f07ffe39ff37f1f07ff039cb3671c0737e39ff3671f0737e39cb37f1c07f7039fb37f
  | 1, 10 => 0xe7001c1c3c661fe03ffc00fc0600e0001c003c0600e000000000000000001c00000000000000003c00ff1f3fe3fcf3e7
  | 1, 11 => 0x700001c3c7e000000001c3c7800000000003c7e00183803e0fc79000007e0003ff80000001c1f3c7e00000000003c7800000000000000
  | 1, 12 => 0xe0001c1f3c060007001c1f3066ff18381c1f03810000001c1f00000000000000000000e7001c1c3c7e00e0001c003c7e0000001c003c78
  | 1, 13 => 0xe7c01c003c0600e7c0001c306600e7c7e3e0c38100e7c00000000000e0001c1f3c7e0007001c1f3c7e0000001c1f3c780000001c1f0000
  | 1, 14 => 0xe7c01c1f3c7e00e7c01c1f3c7800e7c01c1f3c0600e7c01c1f306600e7c01c1f000000e7c01c003c7e00e7c0001c3c7e00e7c000003c78
  | 1, 15 => 0xfff81ffffc7f00fff81c1f3c7e00ffc81c7f7c7e00e7f81c1ffc7efffff81c1f3fff00fff81c1f3c7f00e7c7ffffffff00e7c01c1f3fff
  | 2, 0 => 0x1ce7371f9cbf671c0737039cbf6700e0001f803f0700000003803f07e3ffc8fc7f7cfee3f8c8fc637cf81fe7fffc1ffc7e1f07ffe01ffc78
  | 2, 1 => 0x1c0737039cbf7f1c0737039cb3671c0737039cb3671c000700003f7800e7c01f9f3f7f00e7c01c1f3c7e00e7c01c1f3f7e00000003803f7f
  | 2, 2 => 0x1ce7f7039cb3671ce7f00000000000e7c71f9fbc7e00e7c01c1f3c7e1c07371f9fb3671c0737039cb3670000071f9f80001ce7c71c1f3f7e
  | 2, 3 => 0x3803f0700000003803307e007f8001fff80e0000000003f80e0000000000000000000000000001ce7f71f9fbf7f1ce7f01c1f3c7e
  | 2, 4 => 0x3803307000000038033071f07f81fe000780000001fe0000000000000000000e0e0001f803f87e0e0001c003f86e0000003803f87
  | 2, 5 => 0xe0f807e01fc078e0f80000000000e000001fe03f87e000001fe03f8000e0001fe03f0700e0001fe03c060000001fe033070000001fe00000
  | 2, 6 => 0xe0f8001fe03c06e0f8001fe03307e0f8001fe00000e0f8001c003f86e0f80003803f87e0f80000003f80e0f8001c003c06e0f80003803307
  | 2, 7 => 0xe0fff81fffff87e0f8c81fe37f87fffff81fe03fffe3f8c81fe03f9fe0f807ffffffffe0f8001fe03fffe0f8001fe03f87e0f8001fe03f80
  | 2, 8 => 0x1c0737039cb367fc000700003fe0e0ff001ffc3fe7e0f8001fe03fe7e3f8c8ffe37f9fe3f8c81fe03f87e0f8c01fe33f9ffff83fffe0ff87
  | 2, 9 => 0xfcff3000000000e0f8071ffcbf87e0f8001fe03f871c07371ffcb3671c0737039cb3670000071ffc8000fcf8071fe03fe7fc0737039cbfe7
  | 2, 10 => 0xe0f8001fe03f87e0e7c01c1f3ffe00e7c01c1f3c7ee0000000003ff800000000003c78fcff371ffcbfe7fcff301fe03f87fcff37039cb367
  | 2, 11 => 0xe0ffc000000000e0f8001fff3f87e0f8001fe03f8700e7c01fff3c7e00e7c01c1f3c7e0000001fff0000e0f8001fe03fffe0f8001fe03f87
  | 2, 12 => 0xffffe0000007000007e000000000000000000000fcfff71fffbffffc000700003ff8e0ffc01fff3fffe0ffc01fe03f87e0ffc01c1f3c7e
  | 2, 13 => 0xff00001fffc007ff000000000000e00007e0003ff8e00007e0003f801c0007e0003f78000007e0003c78000007e00000001c0007e0003360
  | 2, 14 => 0xff0007e0003f80ff0007e0003c78ff0007e0003360ff0007e0000000ff000000003ff8ff000000003f80ff000000003c78ff000700003360
  | 2, 15 => 0xff183fe0003ff8ff07ffe01ffff8ff003fe000fff8ffffffe0003fffff183fe0003ff9ff0007ffffffffff0007e0003fffff0007e0003ff8
  | 3, 0 => 0xff0007e3803fffff0007e0003ff8000007e3803307ff0707e01c3ffeff0007e0003ffefff8cffc637ff8e3f8cffc634c98ff183fe3e0fff9
  | 3, 1 => 0xff0737039cb367ff073000000000ff0007e39cbff8ff0007e0003ff81c0737e39cbf7f1c0737e39cb3671c0737039cb367000007e39c8000
  | 3, 2 => 0xff0007fc1f3ff8ff0007e0003ff800e7c7fc1f3c7e00e7c01c1f3c7e000007fc1f0000ffe007fc003ffeff0737e39cbfffff0737e0003ff8
  | 3, 3 => 0xe0f807ffe03f87e0f8001fe03f87000007ffe00000ffe7f7ff9fbfffffe7c7fc1f3ffeffe7c7e0003ff8ffe7c01c1f3c7effe7c000000000
  | 3, 4 => 0xffffc7ffff3fffffff37fffcbffffff807ffe03ffffff807e0003ff8fff8001fe03f87fff80000000000ff0007ffe03ff8ff0007e0003ff8
  | 3, 5 => 0x7e39c8000000007e00000000000001fff00000000001fe000000000001c1f0000000007039c800000000000003fff00000000000000
  | 3, 6 => 0x1f07ffffffc0781f07ffe01fc07800ffffffffc00700fff81fffc007000007ffffffff000007ffffc000000007ffe00000000007fc1f0000
  | 3, 7 => 0x7fffff307000007ffffc00000000003803307000707fffff066e3f8cfffffcc98e3f8c8fc634c98ff183fffffc381ff183fe3e0c381
  | 3, 8 => 0x3c7800e007fffffc061c0737fffff3671c0737ffffc0001c0737e39cb3671c0737039cb3671c0730000000001c0007fffff360
  | 3, 9 => 0x1ce7f7ffffff7f1ce7f00000000000e7c7fffffc7e00e7c7ffffc00000e7c01c1f3c7e00e7c000000000000007fffffc78000007ffffc000
  | 3, 10 => 0xe0ffc7ffffffffe0ffc000000000fcff37ffffffe7e0f807ffffff87e0f807ffffc000e0f8001fe03f87e0f80000000000e00007ffffff80
  | 3, 11 => 0xfff80000000000ffe7c7fffffffeff0737ffffffffff073000000000ff0007fffffff8ff0007ffffc000ff0007e0003ff8ff000000000000
  | 3, 12 => 0xfffff8001c3066fffff8fc634c98ffffffe3e0c381ffffffe01fc078fffff81fffc007fffff800003ffffffff800000000fff807ffffffff
  | 3, 13 => 0xfffff81c1f0000fffff800003c78fffff800000000fffff81c003c06ffffff039cb367ffffff039c8000ffffff00003360fffff803803307
  | 3, 14 => 0xfffff81fff3fffffffff1ffcbfe7fffff81fe03f87fffff81fe00000fffff800003f80fffff800000000ffffff1f9fbf7ffffff81c1f3c7e
  | 3, 15 => 0xfffffffffff367ffffffffffc000ffffffffe03ffffffffffc1f3ffefffffffc1f0000ffffffe39cbfffffffffe0003ff8ffffffe0000000
  | 4, 0 => 0xfffffffffffff8ffffffffffff87fffffffffffc7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24da415820000012c8d142a000003058c11220000006821048800000241200180000001200900280000000484000200000000000000
  | 0, 1 => 0x28081000000201050241200900780502400000005000291004840007002910000000050000036dad15aa0000036dad15aa000003692915a8
  | 0, 2 => 0x68691000002a054563412c8d3c7e456340000028542c2b13058c33672c2b100000224541404068210c984140400000081028081241200381
  | 0, 3 => 0x4a80012c0006d6b536dad3fff6d6b536dad3fff6d6b5000002a556d6b5000002a556d424369293ff86d424000002a506869124da43f87
  | 0, 4 => 0xbd9016d6000700b91016c4000700a580149600062c2f300694a247002d300694800741d0c810424810009088104240000018380240c001
  | 0, 5 => 0xbdbb7fffd5af00bdbb7b7bd5ad00bdb816d6c00700bdb816d6c00700bdb816d6c00700bdb81252c00500b5a816d6c0060094a816d6c002
  | 0, 6 => 0x140625001880600300c8a003401812bdbc96d6c0071204ac8012c00012002c8000c0006dfff816d6ea576dd6e816d6ea5228bdb816d6c207
  | 0, 7 => 0x1706eda01bc0781706eda01bc0781706ec8012c0501606ada01bc0681204ada01bc028170665a0198078170245a00900780506c1201b0078
  | 0, 8 => 0x57d6edb05bc8781796edb05bc0787f6ffda01bea7d7a6dbda01bea2d5746eda01bc8781706efedbfd5fa1706eecdb6d5d21706eda01bc078
  | 0, 9 => 0xa8b91257e40387a8181243600381382d360794830738083603008301829088d0624080821008c060408017bffdb6dfc07f17bb55b6cd007f
  | 0, 10 => 0xba183ec360c381ba183ec360c381ba183c8240c201ba102ec360c38092102ec360c180ba1816c3600381ba0836c3208381ba0006c1200380
  | 0, 11 => 0xba98bed362c381ba1cbec372c381ff7b7ec360ebd5d7736ec360e9d4ba393ec360c385ba183fefedd7abba183daecdd62bba183ec360c381
  | 0, 12 => 0xc34040e8210c98c1d0c078630c98c0d00058600c8041c0c038030c18bf1effe37bc3f9ad1ed3637b03f9babdbed7f6c387baa586d5b60386
  | 0, 13 => 0xc3d0c8f8634c98c3d0c8f8634c98c3d0c8d8624c90c3d0c8b8434c18c3d0c890424810c2d088f8634c88829088f8634488c3d040f8610c98
  | 0, 14 => 0xeffbd8f8636eddaebb98f86366cdc7d2c8f8634cd8c3d0cbfdef5dbac3d0cb95ce5932c3d0caf9634d98c3d0c9f86b4cb8c3d0c8f8634c98
  | 0, 15 => 0xfbd8fefb63cf9979c8f63b038f19d7d6edf87bccf8d4d62558788ce0d3d0ecf863cc98c3fdf8fef7cc9fc36d70eeb58c9fc3d4e8f873cc98
  | 1, 0 => 0x28000201003300863709c4fc70e62c2f11049c3267042701049c306604270000102044000401049c10220402010008306000210004843006
  | 1, 1 => 0x2829124fa4378728291247a43387282913078c33272829120784330728291207843307282910068432072829100200220500000207841102
  | 1, 2 => 0x2c2f11069c3267282d13079c33272c2b13078c33672b29daa787731f3829360784b307282d320794b3072c2b12078433472829124fa43787
  | 1, 3 => 0x382917078c33273c2707059c33663c928f114a73603c0207010833603c020400002240100007010811202c2f13079c33672c2f1207943347
  | 1, 4 => 0x382d360794b307142727079cb166514467079c9932100427079c9122100424021080003c2f17079c33673c2b17078c33673c2b1607843347
  | 1, 5 => 0x3c2f346a31a6cd3c2f340694a2473c2f340210a2453c2f37079cb3673c0627079cb3623c2f37079cb367382d37079cb327382d37079cb327
  | 1, 6 => 0x3c2f37079cb3673c2f370318b3653c2f37079cb3673c2f360794b3473c2f360794b3473c2f35069cb2673c2f35069cb2673c2f340694b247
  | 1, 7 => 0x3c2f37279db36f3c2f37079cb3673c2f37079cb3673c2f37079cb3673c2f37079cb3673c2f37079cb3673c2f37079cb3673c2f37079cb367
  | 1, 8 => 0x3e2f3f879cf3673cbfbf17def3673c2fbf079ef3677d6f77079cbb773d2f77079cb3773c2f376fbdb7ef3c2f376fbdb7ef3c2f3747bcb3e7
  | 1, 9 => 0xbe3f3fc7fcf3e7a8391247e43387a8391247e433873f2fffa79ff37f3f2fff879ef3773e2fbfa79ff36f3f2f77a79db37f3d2ff7279fb37f
  | 1, 10 => 0x12809142844e7011c9c3c6652e12c9c84fc0640e1001c843c0640e100100028040080001c84140240400008003c00be3f3fc7fcf3e7
  | 1, 11 => 0x4567412c9d3c7e4546412c9d3c7a4563412c8d3c7e455a792a49fc7945424369293df84542412c8d3c7a45424128093c7845424000002850
  | 1, 12 => 0x40e5813c9f3c2e04a7813c9f346e288c913c9f162b0084813c9f142a0084801012000045e7413c9d3c7e45e3413c8d3c7e45c2413c8d3c7a
  | 1, 13 => 0x45e7c01c963c5645e7c1149e387645e7c2513229d445e7c01012285445e7c13c9f3c7e45e7c13c9f3c7e45c6c13c9f3c7a45c6c13c9f3c7a
  | 1, 14 => 0x45e7c13c9f3c7e45e7c13c9f3c7e45e7c13c9f3c7e45e7c13c9f3c7e45e7c13c9f3c7e45e7c13c9f3c7e45e7c13c9f3c7e45e7c1381b3c7c
  | 1, 15 => 0x45fff93edffc7f45fff93edffc7f45f7c93cdf7c7e45e7e93c9ffc7e6defd13c9f3e7f45efd13c9f3c7f45e7c37dbf3dfe45e7c13c9f3c7e
  | 2, 0 => 0x7cef371f9cbf677c6f370f9cbf6768e9121f843f076869120f843f07c7f7c9fcff7cfec7d2c9f86b7cf857e7edbc9ffc7e5746eda81bfc78
  | 2, 1 => 0x7d6f772f9dbf7f7d6f77079cbb773c2f372f9db76f7d424729093f786defd33f9f3f7f6defd13e9f3e7f6de7c33d9f3f7e6d6b532f8d3f7f
  | 2, 2 => 0x7deff7179ebb777deff41212aa5555e7e73f9fbd7e55e7e53e9fbc7e3cafb73f9fb76f3cafb7179eb3671084a73f9f952a7de7c73d9f3f7e
  | 2, 3 => 0xe869124fa43f87a829124fa43787e844aa4932ff80e8400249203f80e8400000002a00800002492015807deff73f9fbf7f7deff53e9fbe7f
  | 2, 4 => 0xa8b9125fe43787a8b91217c433078592425fe415d28090025fe4158280900012400000e8e9125fa43f87e8e1025da43f86e869124fa43f87
  | 2, 5 => 0xe8f91132492a2de8f91012402a05e8f9125fe43f87e8d0025fe43f82e8f9125fe43f87c0f1025fe43d86a8b9125fe43787a8b9125fe43787
  | 2, 6 => 0xe8f9125fe43f87e8f9125fe43f87e8f9125fe43f87e8f9125fe43f87e8f9125fe43f87e8f9125b603f85e8f9101ec43e07e8f91217c43b07
  | 2, 7 => 0xe8fdba5ff6ff87e8f99a5fe67f87edfb525fe43fd7e9f9525fe43f97e8f9137fed3fafe8f9125fe43f87e8f9125fe43f87e8f9125fe43f87
  | 2, 8 => 0xbc2f374fbcb7e7fc420749283fe0ecff135ffc3fe7ecfb135fec3fe7ebf9daffe77f9febf9dadfe67f97e9f9d27fe73f9ffaf93edfe4ff87
  | 2, 9 => 0xfcff341250aa45f8fd375ffcbfa7f8fd365ff4bf87bcbf375ffcb7e7bcbf3717dcb3679094275ffc95a2fcfb175fec3fe7fc6f374fbcbfe7
  | 2, 10 => 0xe8f9137fed3fafede7c37dbf3ffec5e7c37dbf3dfeed424369293ff8c5424369293df8fcff375ffcbfe7fcff365ff4bfc7fcff3717dcbb67
  | 2, 11 => 0xedffd012522a55e8fd937fff3fafe8fd925ff63f87c5f7c37fff3dfec5f7c13edf3c7e8094837fff15aaedfb537fed3fffedfb525fe43fd7
  | 2, 12 => 0x922917e92915ad920007e92915a892000480000000fdfff77fffbffffd424769293ff8edffd37fff3fffedffd25ff63fd7edffd13edf3e7f
  | 2, 13 => 0xff424484842a52ff424480002a50ff4247e9293ff8fa4007e9293fa8ff4247e9293ff8d74247e9293df8d74247e9293df8be0207e92937e8
  | 2, 14 => 0xff4247e9293ff8ff4247e9293ff8ff4247e9293ff8ff4247e9293ff8ff4247e9293ff8ff4246c9203fd0ff4245a8093e78ff424781083b70
  | 2, 15 => 0xff5a7feb69fff9ff46efe93bfff8ff426fe929fff8ff6b57e9293ffdff4a57e9293ff9ff4247edad3ffaff4247e9293ff8ff4247e9293ff8
  | 3, 0 => 0xff6b57efad3fffff6b57eb293ffdba2917efad37afff6747edbd3ffeff6347edad3ffeffd2cff96b7ff8d3d0cff96b5db8ff5a7feb69fff9
  | 3, 1 => 0xff6f77879cbb77ff6f748210aa55ff4667efbdbffaff4667eb39bff8ff6f77efbdbfffbe2f37efbdb7efbe2f37879cb367920427efbd95aa
  | 3, 2 => 0xffc6c7fdbf3ffaffc6c7f93b3ff8d7e7c7fdbf3dfed7e7c5bc9f3c7e928487fdbf15aaffe347fdad3ffeff6f77efbdbfffff6f77eb39bffd
  | 3, 3 => 0xfaf917ffed3faffaf916dfe43f87929007ffed15aaffeff7ffbfbfffffe7c7fdbf3ffeffe7c7f93b3ffcffe7c5bc9f3e7effe7c490122a54
  | 3, 4 => 0xffffd7ffff3fffffff77fffdbffffffb57ffed3ffffffb57fb693ffdfffb56dfe43fd7fffb5492402a55ffd247ffed3ffaffd247fb693ff8
  | 3, 5 => 0x9294afffffd5aa9294affb7bd5a89294afffffd5aa9294aedff6d5829294adbedfd42a9294af97ded1229294ac9252c0009294ac9252c000
  | 3, 6 => 0x9796efffffd5fa9796edb25bc07892bdbfffffd5af92bdbc96d6c0079294afffffd5aa9294afffffd5aa9294afffffd5aa9294afffffd5aa
  | 3, 7 => 0xbabdbffffff7afbabdbffffff7afbabdbe97d6f30796b7affffff5eed3d4efffffddbad3d4ecfa73cc98ba9cbfffffd7abba9cbed372c381
  | 3, 8 => 0xd7d6edba5bfc78d2f5affffffdaebebfbffffff7efbebfbffffff7efbebfbffffff7efbebfbf97def367bebfbc9252e245be96affffff7ea
  | 3, 9 => 0xfffffffffffffffffffc9252ea55d7f7effffffdfed7f7effffffdfed7f7edbedffc7ed7f7ec9252e854d7d6effffffdfad7d6effffffdfa
  | 3, 10 => 0xfffffffffffffffffffc9252ea55feffbfffffffeffafdbfffffffaffafdbfffffffaffafdbedff6ff87fafdbc9252ea05fad4afffffffaa
  | 3, 11 => 0xfffffc9252ea55fff7effffffffefffffffffffffffffffc9252ea55ffd6effffffffaffd6effffffffaffd6effb7bfff8ffd6ec9252ea50
  | 3, 12 => 0xfffffd96defa77fffffcfa73eeddfffffed372ebd5fffffdb25bea7dfffffc96d6ea57fffffc9252ea55fffffc9252ea55ffffffffffffff
  | 3, 13 => 0xfffffdbedffe7ffffffdba5bfe7dfffffdba5bfe7dfffffc9ed6fe57ffffff97defb77ffffff97defb77ffffff935afb75fffffe97d6fb57
  | 3, 14 => 0xffffffffffffffffffffdffefff7fffffedff6ffd7fffffedff6ffd7fffffedb72ffd5fffffedb72ffd5ffffffbfdfff7ffffffdbedffe7f
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7bfffdfffffffb7bfffd
  | 4, 0 => 0xffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 515 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 515 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 504 = true)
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
private theorem wjoin_480_515 : ∀ i, 480 ≤ i → i < 515 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_515 : ∀ i, 384 ≤ i → i < 515 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_515
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_515 : ∀ i, 0 ≤ i → i < 515 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_515
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 515 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_515 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 515 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 2 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4_b0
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
private theorem z5_c2 : span (Z 5) 19 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 83 → Z 5 i = true := span_ok z5_c2
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := range_split z5_m0_0 z5_b2
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := z5_m1_0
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 800 → Z 6 i = true := range_split z6_m2_2 z6_b24
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 800 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 800 → Z 6 i = true := z6_m4_0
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
private theorem z7_c24 : span (Z 7) 12 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 780 → Z 7 i = true := span_ok z7_c24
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
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 780 → Z 7 i = true := range_split z7_m2_2 z7_b24
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 780 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 780 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446722774908010496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722774908010496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446722774908010496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113657__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (23 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (23 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113657__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446722774908010496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446722774908010496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113657__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113657__k11

theorem PEqualNP.Outside.V_meta_113657__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281974027397357692149773306781761536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113657__k11.Seven.upper, PEqualNP.Outside.V_meta_113657__k11.Seven.lower⟩
