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

namespace PEqualNP.Outside.V_meta_112718__k11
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
def goal_63 : Nat := 0xfffffcf0fc008000fffffcf0fc008000fffffcf0fc008000fffffcf0fc008000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 15), (7, 39), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41]
def r2sG : List Nat := [36, 37, 38, 15, 39, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 48, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 26, 28, 56, 27, 29, 57, 36, 48, 37, 49, 38, 42, 50, 39, 43, 51, 42, 44, 56, 43, 45, 57]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [27664070617648, 38530538480682, 45179183569956, 14401210882588, 38543424106538, 14341586428943, 15492537395738, 45140528863786, 25465097692208, 27548509810716, 45127440475178, 27548307951386, 25396731585564, 38543222057508, 15453529973796, 15453529054234, 25349116923674, 25336702315023, 45178997713456, 25336401107482, 27638335020080, 45230519688234, 25387938554895, 27664121080368, 15501127330330, 15543673950000, 45140325380138, 14401261932316, 14401716365850, 14341316942863, 12194002120730, 15569441991204, 12202222030634, 15492537391631, 15543874886698]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 23
  | 5 => 318
  | 6 => 2123
  | 7 => 1102
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1faa3b210afe2b0c
  | 4, 0 => 0xfd4b79e3f3cd4e67e4125bd4db287bb8bce773a0b8ed4ccfad91debe8c8c9dcd89dc507488003cf982ef7e566c39b4186bbe8e8d6a716f244e6fb3aa4e49a3fd4bd5c06b497a7471343ef5f5212483e21b74f6e40e4c7ef309289842
  | 5, 0 => 0x3154aa4f2f03ed372d0362e42caff19b2c4363de2b99626329ae17b22906159627d740212413eafa2377c1f52346638522db8c0e21d73f4821349c7f210111c11fcacef91f44884e1f139f521dee46831ddfdc721ce209c91cd7284a1bd890201bc0e4e11ab4ca271a72e81b19f3787919dd7a6f19a6b061177debec176ef74a1620b5ad15a9aede13e0ac1513ae514b133ad41a11aa65d1112fc61b1092e6b50f8fc4b50dd742780da40fcc0d5326bd0d276a900cd66e530b45882d0a6cc9a309ec1128064cc5af062a347b0524cb04051d746704ac57b2048e1fd00462a446040873c503d7143703008659025815690208b0e301a9aab80059c4fc004ee37d
  | 5, 1 => 0x6451484a63e29b7063a0d869636775e562531cc8621a567c5fd9e9c25fd1d48c5e73db5c5e6c24505e56b7345dbce25c5c37d7445b2f55815a87a9f35a6a6e375a1cc2c9595b45785953fdd958eb6c4457bccbeb5789e5d9566f438d55ca301355bf4e94538d9502515079bc4fb3ee284f29cdb14e7690984e5222a04d6ef0244ce79d254ac66ea249d3712d48ea7d8248cba8ab4891e65247c9037d46365c7f45f28b554522514a44b5c1cd449c4ff9448e2857436abe2042e5ea4b41db7dcd40348504402d279f3ec4aefe3e400e993e3489213ca11cc83c468f9b3b4810523b2907e3387e2cdb37e4f9b5362ef52e3570c0853446ac3a3335e16a32a283ae
  | 5, 2 => 0x99ad522998df534c987a710f983ea256979fec6097832620960c8579958fb10794e013a592d791c492d12c11920b0158918d6bff90532c988d1060158cc493f58916c5ec88c276cb87dcc04686ca8df9843eaef583e3530b81d68cb481b1d29a7f1e82c97d9d5ccd7d5f3fe47d4a842a7cac68067ac4b92d7a9a36d17a9865ae798440ac79125e5578d522bf78303de277e59faf7696b44e7659f05b75bc5a507556a843747cacf67477ff10746b8d66738e90ef735d018372b248f470a1adbe707991d66fa533046fa501996f465c026f1dc8d06f171b786c8e211c6c38a06b6c0e85766a42492c699d610c68ee786d684838f0682f8e6b67f2c743659c6bc6
  | 5, 3 => 0xc23e362dc23bd49fc23357bfc1fe8c33bfb2b443bf6a01a2bf60e69fbf60b9ecbe72e73fbe53fb98bd356096bcc4838fbbd210f6ba820659b9689e2eb90777fbb8896d13b81a3908b7d063b9b7173a7db6715f67b62283f8b5cd68b6b4905af8b40cb19ab39dd40eb243ecfab217f5d4b13d96a6b0b68054b0b13c70b09e4a3eaf500badae429ad5ae15b0ccad348eaaab732be0ab4943f9aade7866aac7cd51a908eb5ba905a175a8b702b8a84ab352a6b3929aa6309d40a5af96b3a579d938a540392aa3d99987a3cd772aa2db8b5da2d89362a2764f31a21b26bfa1e42f77a0a58d46a082f6ec9f9310ed9c7f332e9b6605009acd80ab9ab71e7899e784b1
  | 5, 4 => 0xfe96f458fcbe428afc84a2c0fbee4a0afba7756df99870e0f777320ef6c7d87df4f1b879f2f2f485f2f2dc26f23ca904f1ef9e45f1d452c3f0bb2996f09f25c3f0944444ef1dbd40ed0eb066ed06bd83ebeb8a70eb24b60bea6817a8ea02feb3e83637e9e7bf37cae7bc92d5e727e803e5bf6194e55a46cee518d219e48b34c4e36cc4dce2bd861fe2980ce8e1528627e0d34db3e01c070edf631e07de86d100dc35b09ddbabb00edb720207d92d94a2d769ce4bd75e413ed64aa0a6d5f0e2fbd5b21ed8d2573a2cd12e74c3cf896648ced685a4cd39813dcbe66215cacadfa2c8e62669c87cf934c6ee8030c62d1b01c50eb80fc3158424
  | 6, 0 => 0x730c5e906fc084b06ecf68806aa83e806aa428206a973f706a6587206963d760683a34e05d132ca05cfeca305bdb20605a0c9810578b83005460e0d053de0eb04eeec7d04d144fe04c24e3a04ac57b204a4860c045dd3cc045c690e04250de5041fddb20411e61803f7a40b03cc4e7a03aeb81103542181033acba0032c26c1032bb4cc02f084a502ee6f8502de112f0299e30a028e06ff0282d72b0276de4e025e5084023a834601f4ed6b01d1a7a201cfc98501b5721a01b0da2c01765b48015e878b013bad3a0135d8f1011524d30110f0d100d6807800d2cec2009a58ef0083fc0b008169d600668cc10059c4fc004ee37d0044de7a00276699001d606f
  | 6, 1 => 0xeabf9e60e84ae110e7c49d50e62efad0e38b01a0e35ce700e2757550de3fee00dd920b80dd09ea60da72ba50d8980780d5296360ce0e7820ce094770cc0f8d90cb2a2ff0cb26ec30c9536490c4f09050c4e1af20c3031440bed97cd0bcb2eff0bb5193e0b9a8fd50b8506bb0b72b0840b49dce00b38ebe60ae7db880ae3bb720ad0faae0aaa7d3a0aa819660a8f191a0a5e22ef0a52c01809e33d1b09dde17509d1bac309534d29094735c2093b5f450938680709308a8508eaca1708d010fd08cea775089e46ce0890e91d088fc13e08896db00885999c087edc3e083bce0d081ce2960815990b0813f2c107e8fdfb07deff4d07b39713078523f9076544d3
  | 6, 2 => 0x152f7b4815231f5a150af0cd14fbe9f214b67c2e1492531c14800fa2147ca2171478c2a5146edd9c1450c3d01440bb0014390a691435a8521426d7f9141710ed1406885c13ef796e1388ab8e133622cf132a9c22130cc59b1300680312f56ad912e4520812c37f9a127fcc1a125b452f1257206612529928123d766411ce2b67118661c7117c6c9f117702d2116d304411647fb011528662112d956e1120eaba10f64c7310e0d3ab10d5488e10b4450410b0d6d4108d6dfb10583fa81045747f103aa9c110306e62102a083d10130d2d0fabb6c30f6b3a320f6adb3d0f4cb4460f3e842d0f3a2f250f26d3440f1d4f220f1a6ba10eff6bfe0ecdba470ec97f57
  | 6, 3 => 0x1d0bcbe01ce209c91c7200081c6d42381c5f5fae1c4fd5821c37c9811c29f4031c1b380d1be83bb81b7d73ed1b2e92191af6a3d61ab036231a8473661a7543dd1a159d1d19f0ceac19e5543e19c2bfe619a6b06119a4b42119801457195fc4ba195d11de195ba19d1943efde1939724f19348110192481a61904cbc718f7901a18d5b58118a5700018846076184b8856184038d51801d73117f2a71617d8dfc617b577ad17a4fc3a178dd166177c84401766b2a61763909017616bc017442904172c9edc1705032816f2b71316ef6bb616e7c4d316de8eb4169a44a51692fa08163e42871631d049162950251627d0d115f5737515ec93e415c7d8c515b7f845
  | 6, 4 => 0x243361de24236c7f2418bf8f23fe273c23f743e123e1773223df3e7a239759de2391042423844d1823753b55235f77532332c8b522ff1e5d22fc112422ed074d22e375f822d90ce822cbf1f522c9984422c9969a22aa2c5a22620b692253b8b0223d13082225c94e2219ec76220256a921f09a2a21c625b821be2189215bed4a2152e59c2117784220e6cb18209e212c208757682079e9312012dee12001fb171ffca32d1fcdac661faaa9621fa9db7a1f84781b1f6655fc1f64287e1f4400ec1f1208151f01a0ae1efe0db01ef4fbe41eef67921ee34bfc1eb7d2601eac8e6b1e3f4d4a1e2b10ba1e19118e1e080dae1de9dcf51d9b67cf1d96888e1d5b138f
  | 6, 5 => 0x2c1706cb2bdc6d1a2ba593ef2b90449d2b7175392b2d316e2b0586a02ae931522ae09e972add4adb2abb28ac2aaf9c222a5e4fbe2a5da1ce2a348fdd2a24734829e98c4a29cdb0bc29ae17b22988b0dc2944d2ec293ab390291d7b1628c9695b28b0994228a600a228752437285a2d27282554e22822d4a227bc766a2761067a2747c8d4274262f9271c0af927175de7270e321a26de03ce26c3059626b7adad26acd48f269a6d5e2686b2d4264d853d262f3b9c262c23dc261b8db225bfb28025939c472583c12225826ef3257f8c19256163b2254d6443252f14f325049297250324b124fc642624d092db24b0f69a24ac9576247d35e92468e730244ca1a4
  | 6, 6 => 0x34477e94343038db3427cc5633d6f3c633bb875633a457e1339ae0f83399ddb333905d71338eee313382f504336a64763334e2be332cdc1133292e0733266d19331d4d4f331a168c32c6875432a9bdff32931cd8328f0b85327ceb593276173d32631be5321213ce31a5858a315a4b08315627e8310d84d530f26b6130d9089d30cbe07c30a56afb306914e63058c0653020e8263019c3242fbb95322f7dafa62f5a073d2f3f17542f3723002f085c782ec5bb312ea1ec212e85e4ec2e672da42e5ce8c32e4278472e2738662e1f77a52dd3b0c72dc80cf12d7e91402d512e302d35a2012d1bc1ab2d15b2c82cd4fb9f2cab5dc82c6fcbe02c6ac61b2c5227c9
  | 6, 7 => 0x3ad0183e3ac792173a8ed1a33a7849183a7091043a588f6b3a4db8bb3a3ec4f939efcfc439c998d039ace0643987995739846525397c2e233974e3e63958205139504fc2393de76a39107a1838f9ae0b38f5870538d81a4f3882791f3874e80b386a585f386754d3383c03dd381b167138167ae637e1877237afc7eb37a610c0378b21f73787ac1e37866f113758db663738c8fc37334e0e372947ae3724de2d36ba137536a75b373698c59b367d9033363250b435bd609135a90238359e05143582136a3574572e3571c98535676a72356243c9353ea5f8352b598735073c9e34d3cd2334cd8b4b34c87da234c590fd348f5927348b321434686829344a0420
  | 6, 8 => 0x417e354b416702884163ba0f4158d7a8414f5b9b411f39114114ea4140bba6ab407f84da4069bbff405d23c7403acdaa4023311f4018fc2640174a3b3fc95b313fb5dd1a3fa6ae2d3f7dbf8b3f6dc2573f4d2ac13f4716b73f349da03f2cff073ee2f4bb3ecc65433eb96c723e92487b3e7307f63e6a56283e5889e93e3740d13e3495853e2197f13e1787fc3e13f52c3ddcaf603db96b483d973d023d75b7c83d0964093ce7afbc3ce31c9c3cdc011d3c9b23ae3c998df33c631bf23c55f1333c370faf3c144d0b3bff9b4a3bd2ed453ba996df3b9222443b8209543b810c3b3b5429933b4da7f03b3b6e603b1828e53ae911df3ae7d0a73ae588ec3ae39355
  | 6, 9 => 0x4b86fea84b51c4584b367c5a4aef72714ae52d904ac8e6224a9814674a8175ff4a5bf5944a5051be4a3a347d49d6c2f049adbe0e49aa6efd498035794979c3194974297e49363034491b744b490a157348e048ae48dc2ce348d83da648cbcb904866a60f483c8d44481a46ba48055a2148052aaa47b015c247abf32c4771761f4768e364476695b34760095c475d3b6c4745c130472d29ea46eacb6646d93eaa46d6d10146c276fb4677a63245fb09f845f7fb9a45ecefed45a6b8fc45963613455891e0452dd6fb452209ab44f15a0144b4c3974471ded4445a1ada4444bb3743a44fc6434afcaa43176d06430b758942e77b4a427fa2ca4206553241d0b38c
  | 6, 10 => 0x5205b3f851d9883e51c3ae41518bc3c5515e6cf9511376e151042cd050f3d63550ef708950e9533d505e8cc2502222805018a23e501732fe501631724ffd24aa4fd792004fd23c924fbb12c84fb632954fb1818e4fa8ae874fa25b594f6cd6a04f5c44154f577c8a4f4d8fa84ee6f56b4edbf2174ed554144ea54b154ea3d3374e73139f4e2f67324e217a164e11a42f4def34be4dddbd3a4ddd40bb4da018084d95c9a24d84dce64d6835ec4d54c2514d5425494d4ed8184d4d36414d2cfd6a4d0e54054d0522bd4cf673834ce105324ca3c4bb4c78dc1e4c5f60794c4ec5324c41a5474c18075c4c0777b84be88e4d4bc75c214bbe19544bba3a834b9a13a2
  | 6, 11 => 0x587d810b587984ba585cb54c585b3212584e7c46584542ad5843f2b0583e299658346240581edb6c58040cce57e4acff57d4b4c75799dad3578abe42577fa7ce57701574575a7dd157561487572121135717daa556d28a0656c745bf56b8adc2567aaf725672e7af56301aa356268644562272e5561cc2b455ffe8ba55fa001055d85f3c55b48776557ba2615567bc59556673e8556649405539cb93550abdec54da633554d6aa0e54d31b0054a71777549e85825485cacc54835b5c547b520754592a365448f617541fe29d5415a57f541366c453d9e845539b2a71539a2d66535b9afd531b61cf52e5fe1d52d83cd9529b351c5247eb045246e07f52384ea7
  | 6, 12 => 0x615ffae8614757af61313ef861104d2d60c3e96260984bd1608d6a52606e855d604e749d5fff84315ff46bb55ff120485fd341775fce5da45fc9a70c5fb4ab965f6fc0175f642c385f634dc05f5e53d75f3c19ed5f23304a5f1a21be5ee1a3815e3d56ae5e047cd25dc0b3195d9d2f0e5d3f7c1f5d06d9565c8091a95c7be4695c76ac535c681c785c22b63d5c2041e55c1c1f025bbfac375b8cab0a5b6021595b419de15b0f21b05afda4c15abdb0d15aae4c025aaab28c5a9fccc95a82c9205a67f1405a4a35135a45ab1a5a3ab9d059f2bb2059d783b559d038e15951222e59417320592ec8b7592e0344592bda1e591381dd58d062a458c3bd3f58b8db0a
  | 6, 13 => 0x68d60ea468c940dd6846f5ca68427f50683820446817d74767ade17b679aee0e67712ced674de8f16710b3c06704377b66f62a3366dbc04c66c6b0286681e4f8668018586666b78a6652769c664c1a9c6632b3ca662d86e865ce415265ccf43a65acf12965ab0aa86592fe756581a1616564cbee654e7b19653823436537953b652de1ac652973c36521132164ffb33664cf1649648dba396486675a64678459645746f164498495642a547b6403955063ce05fd63cc1f8063b5c28c63a95cdc63a192d26361f6766354f842634afbfd62d7517862d0424562c1930362b6387f62ac4624627534ba6269df11624a6bf461aa4e78617e5c616176eefd61737be1
  | 6, 14 => 0x7152866a70e8ab1970caec667094df4c707e0a177079862870778bd6705fabec704b95257028ecde701b844b6fd9253a6fbb97076fa29ee66f96436a6f8e87076f8047b06f7dafcd6f6bc4636f1a40de6ef32a796ed980ac6ed5839e6eba0fb56ea7e2b36ea524106e9c42ba6e75901b6e67fb316e3f9ba66e0726606ddd1ae26d76f3076d3af7706c7be8976c6352d66c4deda66c2d9e096c02236f6bfa6d0d6bec80e66bdd55766baead9e6b9577d26b829f8a6b6be00d6b50fa1b6afd88186ae811116ae6f6f26ac7893a6aafcc266a937e0a6a77798b6a5b304c6a5b17906a42492c69ecb1ed69e5608369877c04692d3cc6690ea34068fc363068fc1259
  | 6, 15 => 0x79dcfad579cbbf4879baccb2791436eb790fd28278ed8fab78eaae9c78c8c11178a17520788e6d497801950377d2768077c9e2ae779c4eed7785e98e776ca1d1775fc3917730f7cf76ed538b76e3448f76d959267658c02e76522667760d33a87601fb9d75f1962675db4fb375d10a4a75c9bd8f75b70d84759d65f3758349f875464425750ac3d874fd45bd74fb71a574f23474749da263749bc67a745928af73c1b73e73afb86173abece173aa2f2d73a01f727391a299737d9e1e737be1037365bd01733edaf1732aadbb72ede9d372c51a3a72b547747270d7b87270a6507237ac4e722597be7206a3bd7202062f71f8f1c771ddad4f71c04099715b5fcd
  | 6, 16 => 0x830a29c582f9f87c82e5648582d2062982b5cbb582954d888256b78f824b88f582435bd3821b434281f8d22381f84dcb81f7e2f181ebdfc581e036f781db4401818f83b581831c858115ff0681049d6f81029ce380fb55b980bfad44808bda1d804c6a8f802683fb7fe38c177fbd70507f9118a47f8677f87f4005a57ee97d907e685c9b7e509ae17e4c1a387e2239197de4a6ad7dce46727dc90b447d3f37397d36d36a7d24f7ed7d20909e7cef36237cd6dda47cd2d2eb7ca64ce07c948efd7c8c76107c7748d37c696c817c088cdf7beb928d7bbcc2a87b8c3a637af0adf17aecbf2a7ae098ff7a8f0a027a808d847a59afaf7a2ddffc79fd4a7279e53736
  | 6, 17 => 0x89fb9d2b89ec9e8789e2b31789b7e9ab899ab1318955cc278921a23c890589f888f8e66888ca71bb88a54dd588a00abd88659a438847cad2883bcfd1882bd40887fc13f087f0a94d87c9e39987b7621e878245b787613c02875c9fc48759805b8756ee26871a62ca86ee53f2867defec867d3797864adbad8649fc98863c4b93863550b88601ea8a85d58be585c92b7c85bfb1f985add12885a6dfa2859f625c85972e5d859703a08587a68e84f91ec584c50b8584c0651184bd147584a4658f847c4d18846d7b4d846abfbb83d798bb83cd53da83c2499d83b994ca83aec6b88398f88d8369ee1c8364051983441bde833ea177833ccb088338e4aa83341544
  | 6, 18 => 0x9387f3139356fb899343bd6f93248d55930eec5892f8097f92e3794a92d7056692c49f5a9294944c92766803923b4d43921f6130921916fa9206d98e91d02bb991c45f6691bec33e91a67efe919d30bc9183b672917a79419176040691563981913376dd90f4a3c290dff35d90a1332690583bbe90571a8c90539ba6901c981a8fc3eaba8f9f458d8f68be378f5b1dec8f4ff6308f42f14c8f2c0d788f017eef8ef91c858ee7445a8ebfe1518e124cfe8e03bf888db529bc8d87724e8d5331338d38985f8cf9d6728ceca6aa8cc53a928c88fafd8c6cdaab8c6aa49d8c22ca0a8c1fe6898bcca44d8b67f2148afb80488af03ffe8a90f3578a27aab28a20c823
  | 6, 19 => 0x9a61b0119a6137be9a5f1f119a5e15a899e249eb99cf6c5a99be2ee29972bd209970388c996f2f4d9955506a9941429c993d5a91990f3f6698fb09d698f8281698bb67c19890d1ac98594b849857e66198465a7d984507759838bfd6982a006097f66f0a97eb23e597bcbf8d9769c8fa972b49bc96bfc6b2969ade5896855558965db8e5962ced2c9618f2c7960467d69601fc7395f373c695efeff19597bde8957a51329569885d956870619557d9409551033e9545b3bd952d84f894e8850394c54a44949861fc947052bf946d818494627244945f04c8945ed843945abb4d944c28d994281a869426b0f7940a0bbf93bf2c8b93a5f155938e4bc993888967
  | 6, 20 => 0xa1550e8fa138dcc6a137312ea12aa59aa107b81fa0ecfa3ca0e6f21aa07a0ca7a074ef02a067309aa063a2f1a05598a7a04686a99fd456449f9736709f90bdbe9f5d440c9f59e4c69f5933989f1ada149f15bd259efdfaec9eb5cfe19eaceaa39e7a808a9e687bc49e5499a99e2917319dfb0e8b9dcfbc789dc063eb9dbd4bc09d704a089d6fc8f59d5ddd8e9d4ec5969d1618869d07c8ca9ce920829cd3274e9cb62c479ca689659c7f332e9c79d4429c79a0d59c6bd0e49c64f7779c4fe18a9c3e1d799c341a279c2f7d309be5e6819bbd4d489b7a383c9b6f75cd9b6a65ea9b5d5b049b44c8329b0c8a479afc5c499af2fc579acf7e069a9475c89a8472b5
  | 6, 21 => 0xa9f38682a9e238aca9caba47a9c5e82fa9c0dd2ca9850113a9435ca8a918d80ca90b9588a8bef6f2a8731262a7ff474ca7fe8f5fa7e6d61da7d8973ba7af5e17a791a954a7876473a76714d6a76625afa74832bda7413c57a7402b2ea719dc19a71550b8a6fe2c77a6dedfa7a6d91a4fa6d4637fa68b4f13a6601db1a65e6afda659fc6ba6411feca6402e78a619ddb3a60e9a5ba5e78c65a5d39200a5bcd138a57bc4e7a552b688a52d92a2a46cdf88a44e6c8ea42185e1a41f11b2a41c0271a413ad02a3e15030a3df32f3a3a2a797a35f9fd5a30fd076a2effbcfa2d337a6a2b20ddea2875fbea2822732a2735fdda258083ca252df2ba1d60dc3a1914f45
  | 6, 22 => 0xb111525ab1110a61b1072594b0e08888b0c28d96b0b59da7b0b208f8b0b05f53b09f589bb0954e0ab06b085db0655dbeb04bb348b04949e8b043c4f8b032546bb01037e0aff18c23afbff875afacd222af8d2de0af7f88d6af51d5a9af18d220aebf4213ae40e6dbae2ec3cbae1a46bfade3b66aadd15b64adc437daadb5adc4ad98754aad8d5eedad89fd59ad5e3b4dad41bf5ead1ef860ad1a4d52acf202e9acc45963acb904a5ac8845bcac79d0f8ac44923cac37cd3bac262f76ac05f031abb598f2abaa3e3eaba085baab92581bab78ae7eab6ed3deab6263abab3a9b2aab31f666aad92bafaabbbd70aab6fb82aa7fd5c6aa380085aa35f153a9f65c2c
  | 6, 23 => 0xba3f65f1b9f80dc2b9eea151b9d56744b9cb3344b98710abb9740067b94377d6b8dffdc6b8d98466b87c9882b840e948b7ed4b8fb7dbe09bb7d870d8b7d6e8e9b7cd6d02b7cc6bbeb7b29f24b784a116b755253db74203acb7418188b72f1013b712e8fab709cdf7b6502d27b62a24beb6149ba4b6067ccdb6043ba0b5fee40cb5f92f41b5dd9537b5a988f9b5a724e5b587f407b57af67cb5777071b51eae03b4ff49ecb4de47eeb4d3b8d7b4909cdfb47eb3d7b4124c57b340b565b33b6ccfb321bfb6b2f9fbd7b2e55436b2cad819b2c4808eb2ac420db27834beb255c563b252d6bab23e9c82b22aedb1b20295ffb1acf4cfb190acfcb18b9d34b184f7d2
  | 6, 24 => 0xc0d0eb67c0a4473ec094a830c07d2ccfc0703ce0c06994fdc05321bfc0507792c0474ca5c0365962c02c271dc003e921bffae932bfecf632bf818b26bf585df2bf428c4bbf2582a5bf176b9dbee49a65be99c78fbe4ce737be4c855bbe4b7f02be1a6529bde87088bda88b5bbd84ffc2bd708139bd531483bd336f56bd20fbfebd1e8435bcfc5e97bcf785dabcdb4307bcbad3a3bca2df68bc8da53abc82cd3abc811ed7bc75785abc6ef27cbc61c022bc526b07bc4c2b63bc11f6fabbf2500fbbe22993bbdb6806bbda1b9ebb9e01f2bb9df1ffbb85e15cbb64dd77bb5f1f93bb4bcc41bb1d02e4bb03698cbb03507abae1668cbaca3eaabab9d668ba7213bf
  | 6, 25 => 0xc8bfb56bc8aeb713c861adecc828ca87c81f49fac7e142cfc7c2dff7c7b194f6c7af48afc7af3e81c73f404fc7324da0c7261422c71c2625c719b06ec6ff2340c6c5dee2c6b338f6c6afe9e5c68af379c65e3ff9c63b577dc606effbc59c8622c5938cacc56ca22bc536a0dfc4e4b633c4e4b0cdc4b41a90c49133a3c487868fc4726fc5c468db50c462f2bcc4573584c44b3c18c444b9b7c429391cc3fc7435c3d86648c3d57869c3a2eec4c386462ec364b02dc2f26ad5c2e24138c2d4eaadc2cf8e29c2c93be5c26fd132c25bd6cdc2278493c1fe8c33c1b2f97ec183ea12c16c928fc14dc08dc14a5b8ec1161de2c10baab8c107291bc0ed9045c0d9fedc
  | 6, 26 => 0xd15bff66d15bca1bd15456abd123383dd1132a8ad0fec72ed0ef8261d0747275d069b8bfd04f4769d046bf35d0425655d036affccff0f89bcfc5b973cfb5886bcf764727cf6a6ca5cf6027c4cf3c2a5fceff9216ced6efc8ce7d85b8ce64c7f7ce2d2e4bce18f1c9cdfd96b0cdd72715cd9e73b7cd6f5d7ccd42e197cd380d04cd1aeffccd1152c4ccf475fcccefe047ccd6cac3cc5fb16fcc5a1f5acc23ef13cc22b246cbec7053cbb96a99cb6d6a53cb6cee0fcb42f746cb386321caf4afa6ca97bbfdca8ab1a8ca6bfb37ca629f8bca3df291ca30b0e2c9ed3531c9e1d335c9dcccb0c8fd91fbc8f46d55c8e8569ac8e55ee7c8d75c1bc8d6c0e0c8d3dbd6
  | 6, 27 => 0xd8fdbd27d8f6c28dd8e398f2d8af0c8ed8997d34d88ea7e8d88e60f8d88dc970d84718c9d83c229cd801cf71d7ed2244d7ecf578d7b0afd5d7a547b1d7896a74d7884408d775e161d732f190d70c055fd6f7dcf9d6f41cafd6e942bbd66fbae1d66030a0d656ff04d643a811d634439fd62dfe99d5c70b38d5becfc7d5620d4dd5218509d4fd6b31d49a26f2d48eede0d46c1991d41d558dd3e3d855d3dd6a0ad3ca4879d3bfc934d3bb1c89d3b30d2cd3988779d36e230ad355e9aed3011eefd2faf011d2e33d95d2ce36d3d2a19f05d29ce071d27b0670d2594467d2534c70d24421bfd1ffb53ed1d895e8d1cf1f7dd19883dbd17e3002d17dc8abd16d98b7
  | 6, 28 => 0xe21c3aa4e1dd8b03e1933521e16589fde1629bf4e1377f07e12b4448e1091038e0fbf505e0f50ecae0d380e5e0d059afe0c609b9e0580566e04e7595e03b2f70e0063bfce0015e6edfb2d70adfac60a8df634ee1df580298df3a7fd2df31e557df1ac6fddf0a453fdebd7a25deba314fde8dd9a3de59eb53de5554a4de3adcd2de29729cde17d9c7de15b8ecddecb329ddbe194dddb835e9dd9afd6fdd8a942ddd2e1100dcf881addced4038dcd8bc5fdca9a128dc8c2deedc68c8a8dc3bf838dbeb0fa8dbb244cbdb9d19bedb94e040db7409d2da85435ada80909dda696530da499a3bd9fc28ebd9db5950d9d5f427d9c87b51d99c726ed994495bd92de8d4
  | 6, 29 => 0xe92b4558e8f85e2ae8ee5800e8e2d05ee894f86ce867989ce8490031e843adc7e83d2b9ce832a85be805aa34e788c630e7879311e77744a5e775cbafe757abd0e754bd06e74409ade73ffacae731a210e728949ce720010ae6f02eeee6e6fc24e6c6a498e6bd83fde6a54f96e6a3e1f4e689cb6ce66b32cee64b72b9e632b7aee62548ace6119e3de6063958e5c296c6e5aaba0ee5a50fd1e59f57d4e598f35be572c578e546899ce53d9b2ce52e107de507d126e5004e88e4d0671ae4cb52f2e480fe41e44e3babe4162ea8e4098050e3e13b34e39be048e3875fe0e3433d8ae33301d0e3120e08e2cd9d63e298795de29091b2e28233c5e235a5a9e224fbc1
  | 6, 30 => 0xf06c1d22f0354225f02f4b19f02f1c02efeea7d8efde14fdefd04255ef7652a0ef6dd6b2ef551625ef52b502ef451470ef265ff7ef1dbd40eef273bfeec1b166ee70bfd5ee484ac1ee1cb024ee1892baee086729edf5dd84edd0674eed73095eed559ca8ed3b2b25ed214f0ded1ce0b4ecf0a546ecd78c36ecac3067ec793d68ec696376ec550359ec40473cec23eb2febf69771ebf5631aebe5c09cebc46f2cebbdf64feba47f2aeb9b5368eb735b7feb6d7619eb60b92eeb605b08eb2b5246eaf69719eaadadfeeaac87b0ea915761ea87845bea7c6defea58f01ae9fd8954e9f6bdd6e9f56816e9eff5dce9cf6fdfe998859de950b0d4e945fffbe92ff9f7
  | 6, 31 => 0xf7fb6bf1f7f7cad5f777320ef7759eb3f7306ae8f73066ddf72fdda0f71b9671f719df12f6f43cdcf68d60bbf687f9d1f6846db8f6782336f6561caff63fdbb0f609a54af60545d0f58341b2f582fd0ff55a79e4f55268caf5392904f50128d5f4e73e58f4d2b85ef4ca4fddf4abc912f496cb4af48d1ed8f486283cf4289207f4170662f40755ddf3eaeba1f3521ca4f3336a6ff32371f6f308f2f9f305966ef2ef1263f2ecd598f2e0340cf2d68532f29b566af27da12cf23e2a50f202efb8f1f7af5cf1f50eeef1c8d2f0f19d343af1950e80f16f0b5cf15b797df14485cff1365513f126c3acf118a607f0fcf230f0d93679f0d3738cf0b411e2f0afaa15
  | 6, 32 => 0xff2c663afee8feb7fed977edfebfab31febdea76fe94fe9dfe858f6efe3526a8fe1b79eefe08e54afdfb2e21fdfabbebfdf5ad07fdd331f3fdd2ea63fd8d29f5fd40a6acfcf7cf8afcd77fedfcbdba03fcb17198fc9d3e49fc7258b5fc194883fc0b8b9efbf7d4cffbeef878fbdff09cfbb00253fba30bcafb872f22fb7ffb8ffb7326b3fb607e87fb57f77cfb43fd17fb42761cfb3bb51ffb1e27edfb07b27bfad479e1faaa67a9fa6726e9fa4e3850fa407ab6fa3207b8fa16c0defa0ed644f9fd64c9f964ae18f951bb47f90e07c7f90b500df8ea9930f8ce71c0f8c43d05f8c23d90f8b6e0daf8abbd26f891b54bf8867918f882e6cff821d21ff7fc4e9f
  | 6, 33 => 0xffe9bb3bffe65423ffc422c2ffbed04cffacf1c7ff982a3aff7c3e98ff6cf4caff63f199ff62afe9ff4095af
  | 7, 0 => 0xe6bec110e239eb20df434990cfc97570cdc55ab0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ad3837a0ab417a50a8f191a0a4423ee0a37662809559fcd092efea20916179c090f95ba08a9cc26089f33cb0889bb03086460ee084bb7c307fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b88000675dea205fd5b9805c16e280580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee503b6595c032f527402de112f027df79d024753ff01f8b0d30143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee00472e260028900600276699
  | 7, 1 => 0x1ca116c71c6d42381c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b1a0381c218fbccf418cba8c4188fb27018723762184b8856184038d518195e9a16beacff16be2ba416a993be16a849611660a9ab163e428715ecfb5014ba503714b33fef148099ea145da40e1426c87513d2224a13bcccb013b45aae137a88fd13659f5c1318f67212f56ad912718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26110e5d161109cf3b10f64c7310ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a60f1d4f220f13f97e0ee46b7e0ec8db060eaedc2b0e9dd9ce
  | 7, 2 => 0x29a703d0299997342962d87d293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af926e9630d269d98d625f1c52f25b6467b2527789824fc49b024de895924d092db2484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23e17732233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1fcdac661face0891f6655fc1e3f4d4a1e268b4a1dc4750a1d96888e1d919b581d51ade61d2c0395
  | 7, 3 => 0x378b21f73728610b3726a6e33702131136a436823686c9cc35f3c47c35ee7aef35a0434c35847f2a354283933499b06f348b321434225f2a340c034a33cfe40333c9d70033c0338b33ab47e93399ddb33380075e337bd49d332af0ac331a168c32f0feb832dbd398328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc310d84d530f9371a30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c6225072bf829422be958a62b832bec2b60b1d12b5a38e42b3059cf2b2bdc5c2ae931522addca162ada44522ac462452aac4f872a9081922a700210
  | 7, 4 => 0x4745c13047262b3a470a126f46e268c946aad186468a39f04650251245ecefed45dd3277455ae285453eb0fa45315ed0452209ab44f56578443626984421c37643839dd5437ad2c443511705434afcaa431ed64b4318d0d442e77b4a42d74538425fb333425f623e422a5d5741f7bc0441d1bbf6416bc30e4114ea4140cf7f42405b2760404afab33fe5749c3faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b38ed936338d81a4f38a530ae3882791f3800e7bd37f376e3
  | 7, 5 => 0x565c8c945637f07a55e5e1475597d1b05547b9d855152d4e54ebfe0954d31b005474257c5404d90853d9c15753c9293d530589cf528ae3b35283cb5c51f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4e0075444def34be4dbd02604d94237d4d10a3b14cf333df4ce293504cd50d014c7f67984c2c42b44c06b8254bbb63f04bba3a834b4314be4afeec724a3cd3554a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe47cd49bb47b89e9c47970275478290824769b008
  | 7, 6 => 0x6424cfef6403955063f86b9f63e804d863ce05fd62ec02f962c48a1a627070926222d9da61e3275261ae995461959945617cb57a613ba46160f571d2608d6d446059882c6058469f603a407f600317915fd341775fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e75f30c5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c909a9e5c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675bdd6f095b419de15acdc93c5ac0007d5aa9db335a9fccc95a2630c3598009fc592ec8b758f343c758c48c98589acb7d584e7c465795b1c4577ec4325717daa5570f4bc156e5014556b6aa0b56a42bcf566162e9
  | 7, 7 => 0x754f335c753e177d751d4ba074f2347474cbf73073cc3af873c9d6b4734110bf7333f1ae7306f3a572b011097270d7b87220167d720dae277202970771c04099717442d67147ddb07134d34870caec66709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6e86f1a16e67fb316e1475e36d7bfd536d2c97716c6028536c1b06786bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a10869769f57920698ccbd569312ed5683820446833eab167e78b16672bcafc6710b3c066dbc04c66c32836668268046681e4f86645b3a5662d86e866077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d6592fe7565440bea64de2bae648dba39
  | 7, 8 => 0x84a986b684941f588438049883cd53da83b40fc983673d73831a15d582859975823479d081e3a36a81e036f781c9af7b81752d298115ff0680b8d94280a0c4e6804e352d800c08e37fe38c177fba74437f29db1a7ed86a567ec4ae837ebdc4967e584d187e26d7447df19bd27d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7c088cdf7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b78247a4177f551e777d2768077c869c377a4d5ec7778a69a7733446677161f9976d6d9ae769f30807634d98b75a50a60758f9198
  | 7, 9 => 0x957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c894281a8693dd017f93d864889387f3139329d65f93248d559306df01922d4f2d9224dfdb91a67efe917853b29167163a914c0baa904ea41b901a8c909014d366900c538b8f8d75078f8d1c798dc45a808d8a8fee8d69d10f8cd412cf8ca504ad8ca0abdc8c2ce74c8c2983ba8bbdd7668b5ee6068b5e8acf8af4ea4189fb9d2b89b7e9ab899b077d898ed1d7896d46be89404f1a88ca71bb88a54dd5884a1a7e87d0b47b87a82f6b8786864c8756ee26871cce66871a62ca86e89b8e86c24e33868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a91
  | 7, 10 => 0xa264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea0ce4e93a0ca0feca05598a7a0451f0a9fa82ea49f59e4c69f58456f9f4d40e79f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79be0d8e19ba29a059afd85b69afc5c499acb4d9c9ab8b7ce9ab057009a8677eb9a8478e99a190d909a14481b99eeea2499e249eb99a208f7997ef51b997cdd4f9955506a9949cbf999330d2b992c389698eb3ddb98c0fff49847b04f983672d69831b2f1980c8a4997f66f0a978f8c23977d3d9c9716e5d696f293b496dc2e2596d76d9f96a2744c95fd810195efeff1
  | 7, 11 => 0xb1ce9eb1b190acfcb17e4e9cb1679528b151fdb6b0d55eebb0c1e12ab01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae7dab5fae5d2921adeb8e97ade3b66aadbee75dadb5adc4ad8192d2ad78ba00acfc9db3acfa5fb3acc109e7ac724a76abf8c158abd1ce00abadfb45aba19132aba085baab083cc7aad70a0aaaca9169aab824efaab6fb82aaa2ac27aa62649baa5c6920a9a272cca98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea66b02e7a659fc6ba5e78c65a5d39200a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3e15030a3c0adf6a33b3f73a326021fa2daddbea2c412e4a28dee75
  | 7, 12 => 0xc1e72d5ec1d46443c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc0703ce0c0689cc3c021465fc003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd531483bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc770586bc5d01e8bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10ba963ebeba72233dba4012e6b9fe2550b9cdc7a0b990d910b9586fefb8bf053ab8660fa5b7f033fdb7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b676c421b665dce9b645ef01b6149ba4b5777071b5183c56b511a1d5b4b799afb4b100a1b43a8cbdb4368c92b3f83c3eb32ec8b4b2d0f0e0b20d9da0
  | 7, 13 => 0xd0fa61ccd04f4769d04b8feecff0f89bcfcea77fcfab6502cf764727cf3c2a5fcf14380ccefdef5bcec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccd974070cd5739facd44cd80cc576b08cc42b533cc3398d0cbf350a5cbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca33a57dc9b9ab2ec927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc6d6c48fc5dfd410c5c1d921c54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec39557abc32c5e84c3210f03c300d66fc2605d6dc216fef1c200fca8
  | 7, 14 => 0xdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc3bf838dc2d1153dc07c560dbfb497ddbcd980cdbacb6aadbab524fdb7409d2db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4a036c4d4823c91d3e3d855d3c8b82fd37a265ed3460116d2af5e8dd29d4c98d29ce071d27b6f78d1fce127d1f178f1d16d98b7d14559c6
  | 7, 15 => 0xee0a67adedf56e48edc85178ed80b709ed66da21ed559ca8ec8750edebfb57f7ebf69771ebcf3f33eba48d01eaf7c09eeae4bbcbeaddbe6fea3a2400e9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee8490031e78db220e758e99fe74409ade6c6a498e6a3e1f4e65e2186e64adac5e6119e3de5e68811e5c8a6d5e5bf0f32e56514f8e535fe94e4fb287ce4bbaa12e47e11c5e4716d0fe3b8f07de3b4f0e8e3638e9fe334c597e27d7739e26f020fe26bf825e235a5a9e1933521e16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de09dfbcce0655558e04f2be7e0015e6edf1e7feedf1ac6fddeee27ec
  | 7, 16 => 0xfcee17a1fcd77fedfc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb579f69fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1af738a0e1f6a2d07af69b10b1f6782336f672b767f65560c0f62e76c6f5ef3d0af5aafe1cf529912bf5013eedf50128d5f4e98e04f4b826c9f48b452bf32371f6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514efa45349ef860791ef0811efef06b74aeecf8610ee4d150fee2bd2d8
  | 7, 17 => 0xfffb26d5ffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe6ceccffdf88911fda0718afd66995efd53b015fcf7cf8a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb02de112f
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff000000000000aaaa0000000000005555
  | 0, 1 => 0xaa00aa0000000000a0a0a0a000000000888888880000000077777777000000005f5f5f5f0000000055ff55ff00000000555555550000000055005500
  | 0, 2 => 0xff000000ff00000000ffffffff00000000ffffaaaa00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 3 => 0x50500000505000004444000044440000333333333333000033330000333300000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff
  | 0, 4 => 0x88880000888800007f7f00007f7f000077770000777700005f5f00005f5f000055ff000055ff000055555555555500005555000055550000550000005500
  | 0, 5 => 0xf0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aa000000a0a00000a0a0
  | 0, 6 => 0xffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000aaaa0000ffff000000000000ff00ff00ff000000ff000000ff00
  | 0, 7 => 0xaa00aa00aa00aa0055555500555555005500555555555500550055005500550033003300330033000f000f00ff00ff000f000f000f000f0000ffffffffffff
  | 0, 8 => 0xff00ff0000000000ff00cc00ff00cc00ff000000ff000000fc00fc00fc00fc00f000f000f000f000cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa
  | 0, 9 => 0xffff0000ffff0000ff55ff00ff55ff00ff33ff00ff33ff00ff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff00ff55ff00ff00ff00ff00ff
  | 0, 10 => 0x50505050505050503ff33ff03ff33ff03ff03ff03ff03ff030333330303333303030f0f03030f0f0303030333333333030303030303030300ffffff00ffffff
  | 0, 11 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a055505550555055505055555050555550505050555555555
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc
  | 0, 13 => 0xf0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0f0f5f5f
  | 0, 14 => 0x1515151515151515115511551155115511331133113311331111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 15 => 0x3330333033303330332233223322332233003300330033003030f0f03030f0f030303030303030302222aaaa2222aaaa22222222aaaaaaaa2222222222222222
  | 1, 0 => 0x33333333777777773333333333ff33ff333333333333777733333333333333333333333333003300333333330000000033333300333333003333000033330000
  | 1, 1 => 0x3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc3333777733337777333333ff333333ff33333333ffffffff33333333cccccccc
  | 1, 2 => 0x44cc44cc44cc44cc4444444444444444440044004400440040404040404040403f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 3 => 0x555055505550555055445544554455445500550055005500545454545454545450f050f050f050f0505050505050505050005000500050004c4c4c4c4c4c4c4c
  | 1, 4 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 5 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 6 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 7 => 0x707070707070707066666666666666665fff5fff5fff5fff5f5f5f5f5f5f5f5f5f005f005f005f005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff
  | 1, 8 => 0x8800880088008800808080808080808080008000800080007f7f7f7f7f7f7f7f77ff77ff77ff77ff777777777777777777007700770077007373737373737373
  | 1, 9 => 0x88888888888888888888888888008800888888888080808088888888000000008888880088888800888880808888808088880000888800008880888088808880
  | 1, 10 => 0x8c0c8c0c8c0c8c0c8c008c008c008c008a8a8a8a8a8a8a8a88ff88ff88ff88ff88cc88cc88cc88cc88aa88aa88aa88aa8888aaaa8888aaaa88888888aaaaaaaa
  | 1, 11 => 0xa0a00000a0a00000a080a080a080a080a000a000a000a00099999999999999998f8f8f8f8f8f8f8f8ccc8ccc8ccc8ccc8c8c8c8c8c8c8c8c8c888c888c888c88
  | 1, 12 => 0xa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000a0a08080a0a08080
  | 1, 13 => 0xa888a888a888a888a800a800a800a800a8008800a8008800a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0ffa0ffa0ffa0ffa0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aa
  | 1, 14 => 0xaa008800aa008800aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888a8a0a8a0a8a0a8a0
  | 1, 15 => 0xaa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00a000a000aa00aa0088008800aa00aa0000000000aa00a000aa00a000
  | 2, 0 => 0xaa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa00aa88aa00aa888888aa888888aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22
  | 2, 1 => 0xaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0
  | 2, 2 => 0xaaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000aaaaaaaa
  | 2, 3 => 0xaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 2, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555
  | 2, 5 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 2, 6 => 0xaaaaffffaaaaaaaaaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaaafafafaf
  | 2, 7 => 0xaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffff
  | 2, 8 => 0xafafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaf0faf0faf0faf0faf00af00af00af00aeaeaeaeaeaeaeaeabababababababab
  | 2, 9 => 0xbbaabbaabbaabbaabb33bb33bb33bb33bb00bb00bb00bb00babababababababab3b3b3b3b3b3b3b3b0f0b0f0b0f0b0f0b0b0b0b0b0b0b0b0afffafffafffafff
  | 2, 10 => 0xc0c08080c0c08080c0c00000c0c00000c000c000c000c000bfbfbfbfbfbfbfbfbbffbbffbbffbbffbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbaaaabbbbaaaa
  | 2, 11 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c888888888c8c88888c8c88888c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c080808080c0c0c0c000000000
  | 2, 12 => 0xcc00cccccc00cccccc00cc00ff00ff00cc00cc00cccccccccc00cc00cc00cc00cc00cc00cc008800cc00cc0088008800cc00cc0000000000cc008800cc008800
  | 2, 13 => 0xcc88cc88cc00cc00cc88cc8888888888cc88cc00cc88cc00cc888888cc888888cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0c
  | 2, 14 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00cc88cc88cc88cc88cc88cc88cc888888
  | 2, 15 => 0xccccc0c0ccccc0c0cccc8c8ccccc8c8ccccc8888cccc8888cccc888888888888cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333
  | 3, 0 => 0xcccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc88cccc8888cccccc00cccccc00cccccc00cccc8800cccccc00cc00cc00
  | 3, 1 => 0xcccccccccc00cc00cccccccccc008800ccccccccc0c0c0c0cccccccc8c8c8c8ccccccccc88888888cccccccc88008800cccccccc80808080cccccccc44444444
  | 3, 2 => 0xccccccccccccc0c0cccccccccccc8888cccccccccccc8800cccccccccccc8080cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc888888
  | 3, 3 => 0xccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccccffccccccffccccccccffffffffccccccccccffccffcccccccccccccccccccccccccccccc00
  | 3, 4 => 0xd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fccffccffccffccffccffccffccccccccccffccccccffccccccfcccfcccfcccfccceecceecceeccee
  | 3, 5 => 0xe0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0e0e0a0a0e0e0a0a0dddddddddddddddddddddddd55555555dddd5555dddd5555dd55dd55dd55dd55dcdcdcdcdcdcdcdc
  | 3, 6 => 0xececececececececececececccccccccececececa0a0a0a0ececccccececccccececa0a0ececa0a0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaa
  | 3, 7 => 0xeecceeccaa00aa00eeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ee00aa00ee00aa00
  | 3, 8 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecc
  | 3, 9 => 0xf000f000f000f000f000f000a000a000f000f00000000000f000a000f000a000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeecccccccc
  | 3, 10 => 0xf0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0f0a0a0a0f0a0a0a0f00ff00ff00ff00ff000f0f0f000f0f0
  | 3, 11 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f0a000f0f0a000f0f08080f0f08080f0f05050f0f05050f0f00f0ff0f00f0f
  | 3, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f0b0b0b0b0f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f080808080f0f0f0f050505050f0f0f0f00f0f0f0ff0f0f0f000000000
  | 3, 13 => 0xf0f0f0f0f0f0a000f0f0f0f0f0f08080f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f0a0a0a0f0f0f0f0f000f000f0f0f0f0f000a000
  | 3, 14 => 0xf0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 3, 15 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0
  | 4, 0 => 0xf8f8f8f8f8f8f8f8f8f8f8f888888888f8f8f0f0f8f8f0f0f8f88888f8f88888f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f5a0a0a0a0f5f5f5f555555555
  | 4, 1 => 0xfaf0faf0aa00aa00faf0aa00faf0aa00faaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00aa00aa00fa00aa00fa00aa00
  | 4, 2 => 0xfafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0
  | 4, 3 => 0xfcccccccfcccccccfc00fc00fc00fc00fc00fc00fc00cc00fc00fc00cc00cc00fc00cc00fc00cc00fafafafafafafafafafafafafafaaaaafafafafaf0f0f0f0
  | 4, 4 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0f0f0fcf0f0f0fcf0cc00fcf0cc00fcccfcccfcccfcccfcccfccccccccccc
  | 4, 5 => 0xfcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8
  | 4, 6 => 0xfefefefefefefefefefefefeaaaaaaaafefeaaaafefeaaaafe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcf0f0f0f0
  | 4, 7 => 0xff00aa00ff00aa00ff00aa00aa00aa00ff00a000ff00a000ff008800ff008800ff005500ff005500ff0000ffff0000ffff000000ff000000ff00000000000000
  | 4, 8 => 0xff00f000ff00f000ff00ee00ff00ee00ff00ee00ff00aa00ff00cc00ff00cc00ff00cc00ff008800ff00cc00fc00cc00ff00cc00cc00cc00ff00af00ff00af00
  | 4, 9 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff00a000a000ff00ff0088008800ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00
  | 4, 10 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff00a000ff00ff00ff008800ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000
  | 4, 11 => 0xff33ff33ff00ff00ff0fff0fff0fff0fff0f0000ff0f0000ff03ff03ff03ff03ff00ffffff00ffffff00ff33ff00ff33ff00ff00ffffffffff00ff00ff00ff00
  | 4, 12 => 0xffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff8888888888ff888888ff888888ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33
  | 4, 13 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0
  | 4, 14 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 4, 15 => 0xffccffccccccccccffccffccaa88aa88ffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffccaa88ffccaa88
  | 5, 0 => 0xfff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeffeeaaaaaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00
  | 5, 1 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0
  | 5, 2 => 0xffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffaaaaaaaaafffaaaaafffaaaaa
  | 5, 3 => 0xffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000f0f00000
  | 5, 4 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff00f0ffff00f0ffff0000ffffffffffff0000ffffaaaaffff0000ffff5555
  | 5, 5 => 0xffff55ffffff55ffffff5555ffff5555ffff555555555555ffff5500ffff5500ffff5050ffff5050ffff4444ffff4444ffff3333ffff3333ffff333333333333
  | 5, 6 => 0xffffa000ffffa000ffff8888ffff8888ffff888888888888ffff8800ffff8800ffff8080ffff8080ffff8000ffff8000ffff7777ffff7777ffff5f5fffff5f5f
  | 5, 7 => 0xffffaa88ffffaa88ffffaa00ffffaa00ffffaa00aa00aa00ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffff8080ffffa0a0ffff0000ffffa0a0a0a0a0a0
  | 5, 8 => 0xffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0
  | 5, 9 => 0xffffafafffffafafffffaaffffffaaffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaa
  | 5, 10 => 0xffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffcc00cc00cc00ffffc0c0ffffc0c0ffffc0c0ffff8080ffffc0c0ffff0000ffffbbbbffffbbbb
  | 5, 11 => 0xffffeeeeffffaaaaffffeeeeaaaaaaaaffffccccffffccccffffccccffff8888ffffccccffff0000ffffccccfcfcccccffffccccccccccccffffccccaaaa8888
  | 5, 12 => 0xfffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 13 => 0xfffffcfc00000000fffffafafffffafafffffafaffffaaaafffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffffa0a0fffff0f0ffff8080
  | 5, 14 => 0xffffff00ffffff00ffffff00ffffaa00ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfccccccccc
  | 5, 15 => 0xffffffff00000000fffffff0fffffff0fffffff0ff00ff00fffffff000000000ffffffccffffffccffffffaaffffffaaffffffaaffffaaaaffffffaaaaaaaaaa
  | 6, 0 => 0xffffffff50505050ffffffff44444444ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff0000aaaaffffffff00005555
  | 6, 1 => 0xffffffff88008800ffffffff80808080ffffffff80008000ffffffff77777777ffffffff5f5f5f5fffffffff55ff55ffffffffff55555555ffffffff55005500
  | 6, 2 => 0xffffffffaaaa0000ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa000a000ffffffff88888888
  | 6, 3 => 0xffffffffc0c0c0c0ffffffffbbbbbbbbffffffffafafafafffffffffaaffaaffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888
  | 6, 4 => 0xfffffffff0000000ffffffffeeeeeeeeffffffffeeeeaaaaffffffffccccccccffffffffcccc8888ffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 6, 5 => 0xffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafaaaaafffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f00000fffffffff000f000
  | 6, 6 => 0xffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffffaaaaaaffffffffff00ff00ffffffffff00aa00
  | 6, 7 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffffaa00ffffffffffffa0a0ffffffffffff8888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xbfee986ceffba21e3
  | 4, 0, 0 => 0x2ffbaab68792ffbaa588c4cf5cbf0fa79f3591400ca2e75912e4002ffa79e8591000cbee55912e400327ba9644b9000cbed47cd2e4cbeffaedf3591400bfebb86df34002ffa7a1b795000bfee8962334002fface58899000bfeb3879f34002ffaca58899000bfed2962334
  | 4, 0, 1 => 0xc369e962264002ffbaacd86d000bfe9e879e34002ffbaa1b84d32fc4a9e7cd645002ffba6588a9000bfedc9622c4
  | 5, 0, 0 => 0x29e879f333c1650031bbfe9e7a564500321b56587cd2e5002ffa7a58664ec5002ffa7a587cd945002fface587cd99500336a52587cd965002ffa79f35914d5bfeb6aba587cd996002ffa79f3731645002ffa7a58664ba5cbeffa79f3590c760029e929f36652e5002ffaee447cd995002ffa7a587ccd95002ffa69f35912e5
  | 5, 0, 1 => 0x2ffa7a58358675002ff8fdf3590355c66e3a7a587cd996002ffb4a587cd995002ffa7a3d7cd645002ffb369e7a5645002ffa7a1e7cd8b5c4affa7a397cd646002ffb9e587c1995002ffa79f333c555002ffb76587cdb35002ffa7a588cde350029e960d919c165002ffa7a447cd7d5002ffa7a557cd645002ffaea587cd995
  | 5, 0, 2 => 0x2ffa7a587ccbe5002ffa79d16652e5002ffa7a587ccdc5002ffa7a448b12e5cdaffba6587cd996002ffa7a58364675002ffa69644b8675002ffa7a2673ccf5002ffa7a1d7cd2e5002ffbaa58769995002ffa7a58898c550029e961f3658165002ffa7a647cd645002ffa7a1e7cccf50031bbfe9a7cd645bfe9e86df34b8a96
  | 5, 0, 3 => 0x2ffa7a1b7cccf5002ffa79e9590e45002ffa79e9590c75cdaffba6587c1996002ffa7a587ccd75002ffa7a587cd635002ffa7a587cd965002ffa7a1e7cd155002ffa79f34b8905002ffb72587cd775002ffbaa1b75d2e5002ffaee587cdb45002ffb369a7cd645002ffb76588b1c35002fface58664675002ff961f3665115
  | 5, 0, 4 => 0xcdaffbaa588c92e6002ffada58815995002ffba2587cd995002ff961f3664b35002ffa69f3590c75002ffb1e9e7cd645002fface587cdb75002ffa7a557cc845002ff86df34b8355002ffa7a587c1965002ffa7a3f7cd715002ffa7a1e33c675caaffa7a587cd646cdaffbaa588cccf600310bfe9e879f35bfe9e8fdf36649d6
  | 5, 0, 5 => 0xbfe9e961f0664a96002ffa7a1b7ccfc5002fface588cd5a5002ffa79994b8705002ffa7a5835c675002ffa7a3c7cd645002ffa7a587ccc05002ffa7a58658675cbeffaee587cd99600336a52557cd995002fface588cdf35002ffa7a1e7cd235bfe9e7a5644b8a96002ffba65875d995002ffa7a3b7cd645002ffa79f3590c15
  | 5, 0, 6 => 0xbfeb3961f3664a96002ffa71f35912e5002ffa7a587cd815bfebbaba587cd996002ff7cd994b84f5002ffbda397cd995002ffbaa58811995bfe9e961f3364a96bfe9a7cd644b8a96002ffa69e95912e5002ff8e9f36652e5bfe9e961f3664ec6002ff961f34b88c50032aa7a58781995caeffa7a3f7cd646002ffa5a557cd995
  | 5, 0, 7 => 0x2ffa7a58300675002ffa7a587a1995002ffaee587b59950032fb96586652e5002ff961d86652e500327baa586652e50029e961f34b8885002ffa7a58528915002ffa79e9590cf5002ffa7a3f7cd825002587cd994b8375002ffa7a347cccf500320b5a587cd2e500327a79f35912e50029e955f36641650032bb9e8e6652e5
  | 5, 0, 8 => 0x2ffb76587cd7a5002fface5881d995002ffa69f3590cf5002ffbaa9e86d2e5cbf2ba79f35912e6bfe9e879f333ca96002ffa7a1b7cca95002ffa69f36012e5002ffb76cd9622c5002ffa7a557cd995002ffa7a587cd835002ffa6e4e7cd995002ff7a5644b8355002ffa7a588cd595002ffa7a1b7ccf15cdaffbaa587cd966
  | 5, 0, 9 => 0x2ff961f3364355002ffa7a557c1995002ffa79f35904e5cbeffa79f3590e56002ffa79e9590fc500328a79e05912e50029e961f3664ae5002ffa7a1b7cce55002ffa79f34b8565002ffa79f06644850029a925e96652e5002ffbaa588aa135002ffa7a3f7cc915002ffb9e58775995002ffa79ec5912e5002ff961f0664355
  | 5, 0, 10 => 0x2ffa69f3590fc5002ffa7a585914a5002ffa7a537cd995002ffa7a55664675002ffa7a587ccda5002ffa79f3590d450030da7a587cd645002ffacdf3664485bfe9e961f3658a96002ffa79d05912e5002ffa79f3364485002ffada9e879f3500323a7a587cd865bfeea962316652e6bfe9e962317cccf600328b9e586652e5
  | 5, 0, 11 => 0x2ffa79e9590a95002ff961f3664265002ffa7a587c1645002ffa7a2473d2e5002ffa7a58664685cdb28a79f35912e6002ff960d919c355002ff975f35912e5002ffafa397cd645002ffaca587cd645002ff879f333c355002ffa7a1e795995002ffa7a407cd99500330bfe9e7cd645002ffbaacd9622a50029e8fdf3590165
  | 5, 0, 12 => 0x2ffa79e9591275002ffa7a587cd705002ffa7a467cd7d5002ffa79e9590e55002ff961f3658355002ffa7a587cc855002ffb52397cd2e5002ffa7a427cd2e500336b52587cd2e5002ffa7a588b18b5002ffa7a1e7cd7d5002ffa7a3f7cd645002ff7cd644b8365002ffaee397cd645c4ae3a7a587cd996002ffa78d919c485
  | 5, 0, 13 => 0x29e961f361d2e5002ffa7a587cd8c5002ffa7a40664675002ffa7a557cd63500295961f36652e5002ffa7a557cd965002ffa69f3590a95002ffa79e95cd2e5002ffa7a3f7cd745002ffa79f35a52e5002ffa7a587bd995002ffa7a5856d2e5002ffa79f3658485cdaffbaa557cd996002fface587cd645002ffa7a587cd955
  | 5, 0, 14 => 0x2ffa79e573d645002ffa7a587a999500336bd2e56652e5002ffa7a1e79d2e5002ffa69f3591275002ffa7a1e7ccc65002ffbaab6962335cbf12a7a587cd996002ffa69f3590e55002ffa7a587988450029e86df34b8165002ff975644b867500330a7a497cd9950029e7cd994b84b5002ffa7a587cd7e5002ffa7a1b7cced5
  | 5, 0, 15 => 0x2ffa7a3f7cd845002ffa69f36092e5002ffa5e447cd2e5002ffa7a1b7cd2e5bfe9e955f3664a96002ffb96395912e5002ffa79644b8695002ffbce397cd99500336bd2d97cd2e5002ffa7a437cd9950032fa51f35912e5bfe9e962017cd996002ffa7a58898c65002ffa7a087cd645002ffa7a587ccd85002ffa7a3f590675
  | 5, 1, 0 => 0x2ffb4ecd962335002ffa7a58360675002fface587cc84500336a52587c1995002ffb229a7cd645002ffba9cb5912e5002ffada588b1995002ffa7a585f8675002ffa7a1b84df35002ffa7a58630675002ffa7a547cd995002ffa7a587c0845002ffbaa9e878cf5002ffa79e94b8915002ffa7a584b89250029e961f3665205
  | 5, 1, 1 => 0x2ffaee588a9f35002ffb369e86df35002ff955f3664355002ffa7a588a9e55002ffa7a58799995002ffa79f36650150030da7a587cd995002ffa7a587cd9050029e7a5644b8165002ffa7a1b4b8675002ffa7a457cd995c3effa7a397cd646002ffa79f35349150031bbfe9e86df35002ff961994b86e5002ffa69f34b8915
  | 5, 1, 2 => 0x2ffad2397cd6450029e961f33641650029a7cd644b8165002ffa79e95912e5002ffa7a5836c5e5002ffa79f3664495002ffa7a587b9995002ffa7a787cd645002ffa7a2673cc75002ffa6a4e7cd995002ffa7a1e7ccc75002ffa7a586654a50029e961f0664165002ff961f35e12e5bfe9e961f3364576002ffa7a587cd8e5
  | 5, 1, 3 => 0x2ffb9dcf5912e50029e961e16652e5c4b09a7a587cd996cdaffbaa1e6652e6002ffa79e95d12e5002ffa7a587ccd65002ffa7a587c1995002ff741644b8355002b3961f36641650029e961994b86b5002ffa79f3664b75002ffa7a1e7ccc25bfe9e8fdf3590a96002ffaca587cd995
  | 6, 0, 0 => 0x2ffb36587cd0f211800a7a397cd644b8166002ffa7a588a9f33c5800bfe9e961f3664fb6bfee7961f36652e2a5c00bfe9e9616451c6760029e7cd994b848059800bfe9e911f3664fc6002ff961f359d2e0d5800bfe587cd99258356002ffa7a587cdc7591800002ffa7a587ccd9500000bfe9a7cd644b9400bfecd961f3210356c6effa7a587cd992a5c00c6effa7a587cd916
  | 6, 0, 1 => 0x2ffb629e961f3665800c3affa7a587cd996002ffa7a58955f3665800bfe9e961f3664cf600331bfe9e5912e19d800bfee5b369e9619960029e961f366515059800bfe9e962337792e60032bb8e9e961994b9affa7a587cd9949cab7002ff961f36657d0d5800c6e9e961f3478846002ffa05f35912e0d5affa7a587cd993f0577002ffa7a587cd9942daffa7a58664e52a49a7
  | 6, 0, 2 => 0x2ffa7a587cd992ed800bfe9e96164394676002ffb369ea39f3665800002fface587cd99500306bfe9e961f3665800c929e961f371d866002ffa79f366496121b19bfeeaa7a587cd997002ffb369e7cc84121800bfe9e961f34b88f6002ffa7a587cd99531800bfe9e96152210676002ffa7a727cd644b9affa7a587cd994fca970029e7cda44b848059800bfed9a7a584b8676
  | 6, 0, 3 => 0x2ffa7a6d961f3591800cc69e925f36652e6002ffa7a587cccf179800bfe9e961f36654160031ba7a58859f3665800bfe9e961f34b85f6002ffac69e961f3665800bfe9e961f37956460029e961f366552059800bfe9e9622a7cca96002ffa79f36657d121800bfe9e7cdcf590dd6002ffa7a587cd992c9800bfef48e5f36652e6002ffa7a587cda433d800bfe9e961f36650c6
  | 6, 0, 4 => 0x2ff961f36652e0d1800cc6ffb369e7cd6460029e961f339484059800bfe9e962207cd2e6002ffbaa9e9622a4b9800961f3664350a8166002ffa7a5866467041b12bfe9e962397cd997002ffa79f373d2e245affbaa9e962266652e7002ffa7a587cd643d5800bfe9e9619951067600314bfe9e961f3591800c76ffa7a58664676002ffada9e961f3591800bfe9e961f36653b6
  | 6, 0, 5 => 0x2ff961f3664b80d5affa7a587cd994b8597002ffbde397cd993f1800bfe9e879f36652e6002ffa7a587cd99521800bfe9e96207664c66002ffaee587cd9937d800bfe9e960fc210676caf1bbfeeaa7a58665c00bfecda7a587a599600336bd2947cd994b9800bfe9e961f3590dd6002ffa7a588b19933d800bfed9b369e961f36caeffb369e961f3591c00bfe9e961f36653d6
  | 6, 0, 6 => 0x310a7a587cd99059800bfe587cd994b83560029e961f3664fc059800c4aff961f366435600319bfe9e961f3665800c6effbaa5875d996002ffb0a9e961f3211800cdaffa7a587cd9660031abfe9e961f3665800bfe9e961f34b8916bfecda7a587cd992a5c00bfe9e961f3769996002ff961f3664350cd800bfe9e962056652e6bfebea7a587cd992a5c00bfe9e9623d7cd996
  | 6, 0, 7 => 0x2ffa79f3664b8121800a7a58939f3664166002ffa7a587cd99581800bfe9ea1e586652e6002ffbddf36652e141affa7a587cdaa6652e7002ffa7a587cd99509affa7a587cd99394a47002ffa79f36653f0fd800bfe9ea3dcf664cf60031bbfe9e961f3609800bfe5886999394356002ff9623f7cd990d5800bfe9e961f3709996002ffa7a587cdc3591800bfe9e899cf6652e6
  | 6, 0, 8 => 0xbfe9e7cd993f0a9275c00bfe9ea3dcf6650c600312bfe9e7cd99121800a7a587cd992741660029e9619933c67059800cda94961f35912e6002ffa7a586652e14d800bfe9e961f36653a6002ffbde9a7cd994b9b10bfe9e961f3664c270031bbfe9a961f3665800bfe9e961f32a4846002ff961f36912e0d5800bfe9e9622a7cce56002ffa7a587cd9922d800bfe9e919f36652e6
  | 6, 0, 9 => 0x2ffa7a64961f3665800bfe9e961f3664eb6002ffa7a588cdf331d800bfe9ea05f3590fc6002ffa7a1a664e5121800bfeb4a7a587cd996002ffa7a3f7cd99121800bfe587cd99268356002ffa7a397cd644b9800bfe948e5f35912e6bfebba7a587cd992a5c00bfe9e961f36c1996002ffa7a585a12e19d800bfe9e7cd994b84860029e9d1f3664fc059800bfecaa7a587cd996
  | 6, 0, 10 => 0x31bbfe9e961f363daffa7a587cd994b8a17002ffb5a587cd774b9800bfebfa7a587cd996cdaffa79f373d644b9c00bfe588b1994b8356002ffa7a586092e19d800bfe9e7cda44b84860032bbfee7961994b9affa7a587cd643f0a97002ff7cd993f0480d5800bfe9e961f3665366002ffa7a587cd9a4b9800bfeae961f3664a06002ffa7a587cd99455800bfe9e961f35911b6
  | 6, 0, 11 => 0x2ffa79f3664e9121800bfe9e955f36652e6002ffa829e961f3665800bfe9e7cd99268486002ffa9e586652e18daffa7a5884df3664597002ffa6a586652e19d800bfe9e961f36645d6002aea7a587cd99059800bfe9e961f36644a6002ffa7a587cd47211affa7a587cd994b8a87002ffa7a6f7cd993f1800bfe9e86df375d2e60031b961f366435059800c6f09a7a587cd996
  | 6, 0, 12 => 0x2ffa7a587cd99345800bfe9e961f362d776002ffa7a587cd18211800bfe9e9619962c676002ffa7a2c6652e121800bfe9e961f3591136002ff962137cd990d5800caf1ba7a58781996002ffa7a587cd99549affa7a587cd994b8587002ffa7a587cd99265800bfe9e961f32f08460033bbfe9e961f3591b2fbfeea961f36652e700336b0a94961f3665b36bfeea961ed6652e7
  | 6, 0, 13 => 0x2ffa7a447cd644b9800c269e961f3664a46002ff961f3664c60d5800bfe9e961f3394846002ff961f3664350a9800c6e9e7cd9912016600323bfe9e961f3665800bfe9e961f378d996002ffa7a587cd9939d800bfe8f73d994b8356002ffbaacd961d7665800caee7961e06652e6002ffa79f3664e8121800bfe9e7cd9934c4860029e962177cd99059affab69e961f36652e7
  | 6, 0, 14 => 0xcdaffbaa5873d994b9effa7a587cd644b8577002ffa7a587ccc2259800bfe9e9a9f3664fc600000bfe9e879f333d400bfe9e961f3591536002586652e19c35059800bfe9e9618f4b8676002ffa7a587cd99465800cc69e9c6497cd996002ffa7a587cd99379800c4a9e961f36651e600338bfe9e961f3665800bfef6a7a587cd996002ffb369e961f3609800cda94961f3664a96
  | 6, 0, 15 => 0x2ff961f3590cf0d5800002ffa7a58364675002ffa7a5866467085800c42ffa7a587cd996002ffa79f3664c6121800bfe9e961f3664fc6002ffbf69e7cd994b9800bfe9e961f3664bf6002ffa79f3664480a9affbaadb961f36652e7002ffa7a588cdf3309800a79f36653f120166002ffb9e587cd9933d800bfe9e961f349c846002ffb369a961f3665800bfe9e84df3664486
  | 6, 1, 0 => 0x2ff9c6587cd990d5800bfed1961f36652e6002ff961f3775990d5800bfe9e961f3494846002ffaaa9e961f3665800bfeb3961f3664cf6002ffa7a587cda43f1800bd29e7cd994b8166002ffa7a58939f3665800cc71ba7a497cd9960029e961f366523059800bfe9e961f3664e36002ffa7a8e8bdf34b9800bfe9e961f3665356bfe9e962037cd994b9c00a79994b867120166
  | 6, 1, 1 => 0x29e7cdcf5912e059800bfe9e961f36655c6002ffa79f3590cf121800b36587cd9943c166002ffa79f36652e189800bfe9e96215664e56002ffa7a747cd993f1800bfeb9961f36652e6002ffa7a577cd994b9800bfe9e961f36649d6002ffb9a9e961994b9800bfe9e961f3664a56002cd961f366435059800bfe9e9619933c676002ffb369e961f363d800bfe9e961f3664f86
  | 6, 1, 2 => 0x2ffbde397cd644b9800bfe9e7cddd664486002ffa7a587cdbd33d800c6effa7a587cc916002ffa7a587cdae665800bfe9e9622c664fc6002ffa7a447cd992a5800bfe9e961f36852e6002ffa7a1b7cd994b9800cda94961f3664e56002ffa7a58819f3665800bfe9e9d24e7cd9960032bb369e961e0665800bfe9e961994306760031bbfe9e879f3665800bfe9e961f16652e6
  | 6, 1, 3 => 0x2ffaba9e961f3665b36bfe9e961f37c199700336bfee5961994b9800bfe9e961f3664c4600331bfe9e7cd6431d800c6eff961f36643560029e961f34b87d059800bfe9e961f3665056002ffa7a587cd9953d800cc69e925994b8676002ffa7a5833c67179800b369e7cd99120166002ffa7a586654119d800bfe9e961f3665216002ffa7a587cdbb591800bfe9e9c5f3664486
  | 6, 1, 4 => 0x2ffa7a587cd99289800bfe9e961f36f9996002ffa7a587cd9947daffa7a587cda95912e7bfe9e961f35c52e2a5c00bfe9e961f36653e6cdaffbaa588cd994b9f36bfe9e962337cccf7002ffa7a587cd994c1800bfe9e961f36640760029e961f35912e059b2fbfe9e7cd995912e7bfe9e9622f7cd2e2a5c00bfe9e961f3665506002ffa7a58825f3665800bfe9e961f36654e6
  | 6, 1, 5 => 0x2ffa7a68961f3665800bfe9ea3dcf664fc6002ffa7a5885df3665800bfe9e879994b8676002ff961f36653f0d5affa7a587cd9931ca97002ffb969e9619945d800bfe9e961f3664a66002ffa7a587a599391800bfe9e961f36f1646002ffa7a587cd9927d800a7a587cd994cc106002ffa7a58839f3665800bfe9e961f3665296002ffa79f35912e1c5affa7a587cd9941ca97
  | 6, 1, 6 => 0x29e961f56652e049800bfe9e961f35f564600000bfe9e961f3659400cc6cda7a497cd996bfe9e961f370d991d1c00bfe586652e19c3560029e961993f067059800c529e962497cd996bfe9e961f36654715dc00bfee77cd994b8486002ffa7a587cd521e1800bfe9e961f35909660031bbfe9e8e5f3591800bfe9e9612e2446760031bbfe9e7cd99121800bfe9e9623e7cd996
  | 6, 1, 7 => 0x2ffa7a587cd991cd800bfe9e961eb6652e6002ffa7a582a48419d800bfe9e911f3664e56cbeffa7a587cd9933dc00b0a9e961f3664166002ffa7a588d5f3665800bfe9e7cd994fc486002ffa7a587cd99515800bfe9e961f3544846002ff7cd644b8480d5800bfe9e96199508676002ffb129e961f3665800bfe9e961f34b852600309bfe9e961f3211800c6effa79f3690486
  | 6, 1, 8 => 0x29e961f3664a9059800bfec0a7a587cd996002ffb369e961f3245affa7a588cd5a4b8a97002ffa7a587cd9948d800bfecfa7a587cd996002ffa7a395912e19d800bfe9e7cda44fc486002ffa7a5b7cd644b9800bfecda7a1e7cd996002ffa79994b867121800bfe9ea39cf6652e6bfe9e961f3664e515dc00bfef78e5f3664a96002ffa7a587cd99005800c6effa7a557cd996
  | 6, 1, 9 => 0x31ba7a587cd99479800ca6ffbaa586652e6002ffa7a587cdc7211800bfecd961f36650f6002ffa79f3664b8275800bfe9e961f3791996002ffafa587cd9943d800bfe9e6912e19c486002ffb76587cd7733d800bfecd961f3664356bfe9e961f3665152c9c00cc69ea2df36652e6002ffa7a586651519d800bfebe961f3664356002ffa7a587cd995e5800bfef4a79f36652e6
  | 6, 1, 10 => 0x2ffb96d9a7a584b9800bfecda79f3664486002ffa7a586655219d800bfe9e961f3590b86002ffa7a587cdca31d800bfe9e961f3664fa6002ffafa9e7cd99121affb5a9e7cdcf5912e7bfe9e961f36652e29dc00bfe9e981f34b87d6002ffa7a587cdce665800a7a587cd744b8166002ffb369e919f3665800bfe9e7cdcf5912e6cdaffa7a588c9f34b9c00bfe9e96147210676
  | 6, 1, 11 => 0x2ff7cd992a4480d5800bfecd9ae587cd99600312bfe9e961f3591800bfe9e961f35d0c86002ffa7a91961f3665800c2affa7a587cd996002ffbaa587b5994b9800bfe9e961f34b87d60029e961f366547059800bfe9e961f3664db6002ffb369e8e5f3591800bfed9a7a587cd146002ffa7a817cd642a5800a7a588cdf333c166002ffa7a697cd994b9800bfe9e961f3664206
  | 6, 1, 12 => 0x2ffb369e7cda4121800bfe9ea39e96652e6bfee5a7a586652e2a5c00a7a587cd992f0166002ffa7a5886964395800bfea6a7a586652e6002ffa7a588fdf3591800c96ffa7a587cd996002ffa7a583948419d800bfe9e961f35b52e6002ff9619919c350a9b1bbfe9e962037cd997002ffaee587cd990d5800bfe9e961f35912e6002ffb9e587cd993f1800bfec7a7a587cd996
  | 6, 1, 13 => 0x29e961f3664e5059800bfeb6a7a587cc846002ffbaa98961994b9800bfef4a79f36651a6002ffa7a587cd6b4b9800bfe9e9b6587cc846002a2961f36652e051affbaa58949f36652e7cdb2bbfeea961994b9c00bfe9e961f37112e6002ffa7a587cde5211800bfe587cd643f03560029e961f366518059800cc69e7cd994b84c6002ffaee587cd9943d800bfef78e5f3664e56
  | 6, 1, 14 => 0x331bfe9e7a5644b9800bfe9e961f3374846002ffa7a587cd99261800bfe9e961f35909a600310bfe9e9619919d800bfe9e961993f067600324a7a587cd864b9800bfe9e962267ccc76002ffaee9e7cd99121affa7a8b961f3664e57002ffbaa5889d994b9800bfe9e7e9994b8436002ffa7a587ccf5211800c52ffa7a587cc846002ffb369e955f3665affa7a8e7cd994b8a97
  | 6, 1, 15 => 0x33bb069e961f3665800bfe9e9624e664676002ffa7a588edf3665800bfe9e961f36dccf6002ffa7a588cdf362d800bfe9e7cd643f0486bfe9e961f3664e5209c00bfe9e961f36647a60029e961f366527059800cdeffa7a587cd996002ffa79f37a5644b9800bfe9e961fd7cccf6002ffa7a587cd99305800bfe9e961f3664f1600333bfe9e939f3665800bfebda7a587cd996
  | 6, 2, 0 => 0xbfe9e961e96652e2a5effb669e961f34b8a970031ba7a587cd64059800bfe9e979f35912e6002ffa7a5a7cd994b9800bfe9e962377cccf6cc6ffa79f35912e2a5c00bfe9e971f36652e6002ffbd29e7cd804b9800bfedfa7a587cd996002ffa7a587cd993a9800cae9e9622f7812e6002ffa7a6c961f3665800bfec2a7a587cd996002ffa7a588b1644b9800bfe9e9d9f35912e6
  | 6, 2, 1 => 0x29e961f366525059800bfe9e961f34b81d6002ffa7a587cd992a5800bfe9e961f3665046002ffa7a587cd99031affa7a587cd64394a97002ffa79f373d744b9800bfdf3664e5120356002ffb75f35dd2e121affa7a587cda84b8a97002ffa7a587cdc3211800bfe9e961f3664276002ffa7a74664fc19d800bfe9e961f3728c26002ffa7a817cd64395800bfe9e96199274676
  | 6, 2, 2 => 0x2ffa7a1e7cd993b9800bfe9e962007cd996002ffa7a8f73d644b9800cda94961f34b884600294961f36652e009800bfe9e961f35c4cf6002ffb9e5885df3665affa7a587fdf36652e7002ffa7a8e7cd734b9b36bfeea961f3664cf7002ffb76587cd77455800bfe9e9622f7cccf6002ffa7a5884df3591affaba9e961f3664cf7002ffa7a587cd2e181affa7a587cd994b8727
  | 6, 2, 3 => 0x2ff961f36652e191affa7a587cd992a4107002ffa7a587cd99079800a7a585912e19c166002ffa7a587cccf259800a7a587cd864b8056002ffa7a587cd744b9800bfeaea7a58664676002ffa7a587cda42a5800c6eff9619919c356002ffa7a587cd64319800bfe9e9623c7cd996bfecda7a5880df3665c00bfe9e961f35902a6002ffafa587cd993d9affa7a587cd6a4b8a97
  | 6, 2, 4 => 0x2ffada587cd995dd800bfe9e961f3665126002ffa7a587cd992f1800bfe9e961f3664ce6002ffb3a9e7cd99121800bfe9e9622c664a96002ffa7a587cdba33d800c6effa799919c486002ffa7a5885d9919d800bfe9e961f3665476c4affbde9e961f3665c00c6effa7a587ad996002ffa7a588cdf333d800bfe9e7cd994b84d6002ffa7a587cdf0665800bfe9e961f346c846
  | 6, 2, 5 => 0x2ffa7a586654519d800bfedaa7a587cd2e6002ffa7a3f7cd644b9800b369e961f3590166002ffa7a587cd99395800bfe9e962047cd996002ffa7a71961f3591800bfe9e961f3664b16002ffa7a587cddd591800bfe9d961f36652e6002ffa7a587cdad665b2bbfe9e9623f7cd9970033bbfe9e961f3211800bfe9e961f3665186002ffabe9e961f3665800c6effbd29e7cd996
  | 6, 2, 6 => 0x309a7a587cd99059800bfe9e961f3664b56002ff961f35c52e0d5800bfe9ea3dcf664a96002ffa79f36653f3f1800bfe587cd9d4b82c6002ffa7a447cd2e211800bfedd961f35dcfc6002ff9622f7cd2e0d5800c6effa79f373d64600309a7a587cd99025800c56ffa7a587cd996002ffa7a588cd5a33db36bfe9e961f3795997002ffa7a83961f3665800bfe9e6653f19c486
  | 6, 2, 7 => 0x29e9622a7cd2e059800bfe9e961f3664956002ffa6a587a5994b9800bfef4a79994b86760029e961992a467059800c6effa7a587cc7d6002ff961f3664c70d5800cc6ffa69f35912e6002ffa7a586652319d800bfecfa7a58664676002ffa7a587cd990a1800bfe9e7cd994b8446002ffa7a587cda4395800bfe9e961f3665276002ffa7a587ccc7245800bfe587cd9941c356
  | 6, 2, 8 => 0x2ff961f333c840d5800bfe9e961f46652e6002ffa79f35c52e121800bfecd9619943c676002ffb9e587cd644b9800bfe9e91df35912e600336bfe9e955f3665800c4a9e961f3664e26002ffa7a2f7cd2e121affa7a587cd994b8ab7002ffa7a8f73d744b9affa7a587cd824b8a97002ffb3658664670d5800bfeaba7a587cd9960031bbfe9e961f3591800c869e961f35852e6
  | 6, 2, 9 => 0x2ffa79f3664c7121affa7a587cda76652e7002ffa7a58935f3665800cae9ea39e06652e6002ffa7a587cd99495800bfe9e961a56652e6002ffa7a587cdb8665800bfe9e9622c664e56002ffa79cf5912e19d800a7a587cd99058156bfe9a961f36652e2a5c00bfe9e7cd9941c4860031ba7a586651e19d800bfe9e961f333c726002ffa7a587cd995f1800bfe9e961f36d0e56
  | 6, 2, 10 => 0xbfe9e961f36658b2a5c00cef36a52587cd996002ffa7a587cd994e5800bfe9e8ce1e5692e600324c6e9e961f3619800a7a587cdc7664166002ffb369e66467121800bfe9e961f3665286002ffa79e9665644b9800bfee5a7a58664cf60033abfe9e961f3665800bfe9e961f35913f6002ffa7a397cd6431d800bfe9e962327cd2e6002ffa7a347cd994b9800bfe9e961f3665026
  | 6, 2, 11 => 0x2ffa7a587cd99489800bfe588cd5a4b8356002ffb4e9e962334b9800bfe9ea39f3664cf6002ffa7a587cd993d1800bfe9e961644b8676002ffa72587cd994b9800bfef4b369e7cd996bfe9e961f36652e1d1c00bfe9e7cccf210486002ffa7a8e7cd9942d800bfe9e9612e1f46760029e9619951c67059800bfe9e9619936c676002ffa7a587a58f4b9800bfe9e9622e7cd996
  | 6, 2, 12 => 0x2fface587cd99569800a7a587cdca33c166bfe9e961f36652e2a9c00c929e961f34b88960029e9619939467059800bfe587cd774b81c6002ffb36ae961f3665800bfecda79f373d646002ffa7a5883df3665800bfeeaa7a58775996002ffbde397cd2e211800c9e9e961f36652e6002ffa7a587cd9333daffa7a587cd8f4b8a97002ffa7a588cdf3455800bfe9ea3dcf664e56
  | 6, 2, 13 => 0x29e961f379599059800bfe9e8cd5a4b8486002ffa7a587cd99105800cc6ffa79f3590cf6002587cd990d416041b1bbfe9e961f3664727ca2ffa7a587cd644b9c00c929e961864b8676002ffa7a587cdc031d800bfe9e9ce587cd9960029e961f34b884059affb8e9e961f3665187002ff961f3664c20d5800bfef79b6397cd996002ffa7a7a7cd644b9800bfe9ea3e3f7cd996
  | 6, 2, 14 => 0x2ffb0a9e9619919d800bfe9e9619951ce560029e961f3664f5059800c529e961f3664166002ffb369e961f3591800bfe9e961f3725996002b6a7a587cd99059800bfe9e961fb7cd2e6002ffafa9e961f3591800a7a6d961f3664166002ffb9e587cd992a5800bfecda7a587cc7d6bfe9e961f3664e50edc00bfe9e961e9664cf6bfee3a7a587cd99395c00bfed9a7a587cccf6
  | 6, 2, 15 => 0x29e961f3664dd059800bfe9e7cd99308486002ffa7a587cc96211800bfe9e979644b8676bfe9e961f3664cf2a5c00bfe587cd642a43560031bbfe9e961f35d1b36bfeea961f3664fc7002ffb769e879f34b9800ceeffa5a587cd996002ffa7a588bdf33f1800bfe587cd990d409600324bfe9e911f34b9affa7a587cd994b8a37002ffa79f3664d2121affa7a587cd994b8767
  | 6, 3, 0 => 0xbfe9e961f36651b2c1c00bfe9e961f36112e6bfe9e961f3664fc1d5c00cc69e925e96652e6002ffa79f3690d2121800bfe9e961f3665516002ffa7a587cd7d211800bfe9e961f36649e60029e7cd9912016041800c26ffa7a587cd9960031ba7a70961f3665800bfee5961994b835600320a7a587cd994b9800bfe9e7cd644b8036002ffa7a517cd994b9800bfe9e961f35c4fc6
  | 6, 3, 1 => 0x310bfe9e962337cd800bfebba7a587cd6460029e961f370d99059800bfe9e7cd642a44860032dbfe9e961e5665800bfe9e7cd99120096002ffa7a587cdca62d800bfe8e7cd994b8356002ffa7a588a9f34b9800c92cda7a587cd866002ffa7a587cd47365800bfdf34b884120356bfe9e961f36650c2a5c00bfe9e9621b7cd2e6002ffa7a58664a919d800bfe9e961f36653c6
  | 6, 3, 2 => 0x2ffa7a588cccf19d800bfe9e961f3664296002ffa7a587cdc7665800bfee7961f3664e5600331bfdf35912e0d5800bfef78e5f36651b6002ffa7a587cd99021800a7a587cd993981660030fbfe9e961f3665800bfe9e961f36cd996002ffa7a5882df3665800bfe9e961744b8676002ffa7a587cd99055800bfee5a79994b8486002ffa7a587cd99459800bfe9e9d1f35c4fc6
  | 6, 3, 3 => 0x32ba7a586652e1b1800bfe9a961f363d2e6002ffb36587cd992d1800a7a587cd9946c166bfecda7a587cd991c9c00bfe9e961f3664d96002ffa69f3665644b9800bfe587cd52210356002ffada587cd99325affa7a1e7cd994b8a97002ffa7a588cd2e24d800bfe587a5994b8356002ffa7a586654719d800bfed9961f34b8356002ffa7a587cd99165800bfe9ea05f34b8916
  | 6, 3, 4 => 0x2ffb369e961f35d1800bfef8a7a587cd996002ffa7a587cdaa665800bfeb3961f3664e56002ffa7a586992e179800bfe9e9622f85df36002ffa7a587cd995b1800a7a587cd6431c166002ffa7a587ccb8211800bfe9e96199460676002ffb36587cdc1665800bfe9e96210664e56002ffa7a58664bc19db28bfeeaa7a586652e7002ffa7a588cd5a3f1800bfe587cd64394356
  | 6, 3, 5 => 0x2ffa7a588fdf3211800bfe9e9622a84df36002ff961f366435041800bfe9e96226590e560029e961f36651e025800bfe9e961f34b8846002ffbba9e961dd665800bfec8a7a587cd996002ffbaa5875d9933d800bfe9e7cd5221048600312bfe9e961f3211800bfe9e961f3728cf6002ffa7a58664e519d800bfe9e7a5994b8486002ffb529e961f34b9800bfed9a79f34b8486
  | 6, 3, 6 => 0x2ff961f33f0840d5affa7a397cd644b8a97bfe9e961f3590fc2e1c00bfe9e961f3664ad6002ffa7a586652719d800bfe9e9b6587cd996002ffa7a587cd8233daffa7a587cd99430b57002ffa7a587cd2e20d800bfe9e9a9f3664dd6002ffa7a587cde5665800bfe5875d994b8196002ffa7a58868e5211800bfe9e7cd64394486002ffa79f86652e121800cee9e961f3664166
  | 6, 3, 7 => 0x2ffa7a6e7cd994b9800bfee5a7a58664fc60029e961f366510059800c6effa7a58590676002ffa7a587cd99375800a7a447cd994b8166bfe9e961f3665152a5c00bfe9e961f365d2e6002ffa7a587ccd919d800bfe9a961f3664cf6002ffa7a587cd993d5800bfe9e961e0775996bfeeba7a587cd994b9c00c52ffa7a587cd996cbf2ba7a587cd994b9c00bfeb6a7a587cd996
  | 6, 3, 8 => 0x2ffa7a588b12e211800bfe9e961f3664cb6002ffbaa397cd644b9affa7a5886a036652e7002ffb76587cd772a5800bfe9e96199494676002ffa7a587b1994b9800bfe9e7ccfc21048600000bfe9e955f3665400bfecda7a3f7cd646002ffa7a58899f333db1bc269e961f3664a97002ffa7a587cda24b9800bfe9e961f3664a16002ffa7a587cc9a211800bfe9e7cd99120106
  | 6, 3, 9 => 0x2ffa8e587cd994b9800bfe9e961e575d996002ffa79f3755644b9800bfeada7a587cd996002587cd9933c35059800bfe9e961f363ccf60031ba7a587cc84059800bfeb0a7a587cd996bfe9e961f36652e0f5c00bfe9e961f370d996bfe9e961f3665522a5c00bfe9e961f3664b96bfe9e962317cd994b9c00cc69a925f36652e6002ffa7a587cd99161800bfe9ea39f3664fc6
  | 6, 3, 10 => 0x2ffa7a8f73d2e211800bfe9ea32587cd996002ffb669e961f33f1800bfe9e999f3590cf6002ffa79f373d6431d800cc6ffa79f3590fc6002ffa7a587cd49211800cae9e961e0664cf6cdaffb96587cd994b9c00bfe9ea0a587cd996002ffa7a587cd99399800bfe9e962137cc84600336a52587cd994b9800ca29e961e06652e6002ffa7a587cd994dd800bfe9e962337cd236
  | 6, 3, 11 => 0x2ffa7a587cd6441d800bfe9e961f36650d6002ffa7a587cd9946d800c6ec1a7a587cd996002ffa7a587cd99139b36bfeea961f35912e700321a7a587cd864b9800bfe9e961f331884600331a7a497cd8f4b9800a79f3664cf120166002ffa7a587cc840a9b2fbfe9e961f3664e57002ffa7a587cd00211800bfe587cd824b8356002ffaee587cdd7665800bfe9e961e9664fc6
  | 6, 3, 12 => 0xc26ffa7a587cd9933dc00bfe9e7cd2e2447d6002ffa7a8f73d99375800bfe9e961f3664256c86ffa7a58899f34b9c00bfe9e961f3665596002ffa7a587cd6431d800c6effa7a588a9f36002ffa7a588b1c3665800bde397cd994b8166002ffba9d76652e121800bfe9e962235912e600316bfe9e961f3665b10bfe9e961f3664a97bfe9e961f3664fc2a5c00a7a584b88419c166
  | 6, 3, 13 => 0x2ffa7a58741994b9800bfef0a7a587cd2e6002ffa69f36652e121800bfe9e961f36654660033bbfe9e961f3665800bfe587cd993f8356002ffa7a58895644b9800bfed68e5f35912e6002ffb76587cd77395affa7a58939f3664a97002ffa7a65961f3665800bfe9e961f368d2e6002ffb369e9616419d800bfe587cd9962c356002ffa79f36092e121800bfedea7a587cd996
  | 6, 3, 14 => 0x2cda7a587cc84059800a7a58781994b8046002ffa7a71961f3211800bfe9b961f36652e6002ffa7a587cddd211800bfe9e961f36658a600331a7a497cd9933d800bfe9e961f34b8546002ff961f363d2e0d5800bfe9e959f36652e6002ffa7a587cd9944d800c72ffa7a587cd996002ffa7a8e85df3665800c26ffa7a58664676002ffa7a587cd643c1affa7a747cd993f0a97
  | 6, 3, 15 => 0x2ffa79f363d2e121800bfe9e9622f7cca960029e925f36652e00d800bfe587cd990d42160029e961f36657d059affa7a587cd994b85770029ea05f35912e059800bfe9ea42587cd996002ffa7a587cd9954d800cae58781994b8356002ffa7a587cd99441800bfe9e911f36652e6002ffa7a588a92e19d800a7a587cd99258166002ffa7a5851cd919d800bfe9e7cd9962c486
  | 6, 4, 0 => 0xbfe9e962177cd992a5c00bfe9e961f3590c260032ba79e06652e121800bfe587cd9933c356002ffa7a5871d9919d800c6effa7a587cc846002ffa7a587cd99351800bfe9e961f333c916002ffb5a587cd5f4b9800bfef4b969e6652e6002ffa7a588159933d800bfe9e961f35c4a9600303bfe9e7cd644b9800bfe587cd9943c216001f36652e12035059800bfe9e879f3664cf6
  | 6, 4, 1 => 0x2ff961f36650c0d5800bfe9e961f3765996bfe9e9c6587cd990f5c00bfe9e961f3665036002ffa7a587cd990f9800bfecda7a588a9f36002ffbaa5875d993f1800a7a587cd64058106002ffb76587cd2e235affa7a587cd994b8b07002ffa7a58664d919d800bfe9e7cd99120216002ffb369e961f3611800bfe9e961f3664ca6002ffb9e587cd2e211800bfe9e961f36d8e56
  | 6, 4, 2 => 0x2ffa7a587cda04b9800bfef4b669e7cd2e6002ffa7a584b88419d800bfee5a7a585912e6002ff961f3665380a9800bfef3a7a587cd996002ffa6a587cd993f1800bfe9e961ca33c676002ffa7a397cd6433d800cc6497cd994b8356002ffa79f3664cf121800bfe9e961f3590096002ffa7a587cd64589800c9affa7a587cd8b6002ffa7a587cd823f1800bfe9e961f34fc846
  | 6, 4, 3 => 0x2ffada9e9619919d800bfe9e9622f7cce5600304a7a586652e195affaba9e961f3664e57002ffa7a6d9619919d800bfe9e885f35912e6bfe9e962036652e269c00bfe9e7cda433c486002ffa79f36650c121800bfe9e961e5664676002ffa7a587cdbb665800bfe9e961f3590c36002ffa7a587cd992b1800a7a587cd992e0166002ffbde397cd994b9b36bfeea961f3665187
  | 6, 4, 4 => 0xbfe9e961f36a5994b9c00a7a588fdf3664166002ffa79f36653b121affbd29e7cd994b8a970029e961f36652e059800ceeffa7a587c1996002ff879f36652e0d5800bfe9e961f35c4e56002ffa7a58664f519d800c4a9e961f366416600314bfe9e9619919daffa7a587cd9948ca97002ffa7a588cd5a2a5800bfe9e96210664dd6002ffa7a8e7cd644b9b36bfeea961f3664e57
  | 6, 4, 5 => 0x29e961f36912e059800c06ffa7a587cd996002ffa79f36653d121affb36587cd9943ca97002587cd993f035059800a7a587cd994c8166002ffa7a58849f3665800bfe9e961f363cfc6002ffa7a587cdbc665800cdb1ba52587cd996002ffa7a588a5f34b9800bfe9e961f34b8816002ff961f34b8910d5800bfe9e9619937467600336961f36652e0e1800a7a5886999394166
  | 6, 4, 6 => 0x330bfe9e961f3665b36bfe9e961f3775997002ffa7a587a5644b9800bfe9e7e5f36652e6002ffa7a587cd9929d800bfee5b0a9e961996002ffa7a585692e145800bfe9e961f359d2e6002ffa7a587cd99259800bfecda7a587cc84600303a79f36652e11daffa79f373d644b8a97002ffafa9e961f3211800bfe9e961f3700cf6002ffa7a587cd99321b1ba7a587cd99478a97
  | 6, 4, 7 => 0xbfe9e961f35912e2a5c00bfe9e961f3665966002ffa7a757cd994b9800bfdf36652e1203560029e7cd993f048059800bfe9e962217cccf6002ffa7a587cd994bd800bfe9e7cd994b8466002ffa7a587cd9f4b9800bfe9e961f36657d6002ffa7a817cd644b9800bfe9e7cd2e244486002ffa7a5870d9919d800bfe587cca92103560029e961f36649a059800cae9e961e0664fc6
  | 6, 4, 8 => 0x2ff976587cd994b9800bfe9e961f3590106bfe9e962037cd9933dc00bfe9ea39f3664a96002ffafa588e5f3665800bfe9e96233568e56002ffaee9e961f3211800bfe9e7cca9210486002ff7cda44b8480d5800bfedda5e587cd2e6002ff961f3665150d5b12bfeeaa7a587cd99700336a52586652e19d800bfee5a7a58664a960029e9622c6652e059800bfe397cd644b8356
  | 6, 4, 9 => 0x331a7a497cd993f1800a7a587cd99318166002ff961f3665520d5800a7a587cd990a8166002ffa7a587cdd3665800bfe9e7cd99454486cdb28a7a587cd994b9c00c6effa7a447cd996002ffa7a58590c719d800bfee1961f36652e60029ea3dcf6652e059800c6effa6e587cd996002ffb66c2a7a587cd800a7a5884df3664166002ffa7a587b599395800bfe9e9619946c676
  | 6, 4, 10 => 0x2ffa7a7c7cd644b9affa7a587cd99394af7002ffa7a587cd992e1800bfe9e961f3714cf6002ffa7a586654619d800ceeffa7a58664676002ff961f3394840d5800bfe9e961e9664a96002ffb669e961f32a5800cdacda52587cd996002ff961f3664e70d5800cc6ffa79f3590a96bfec2a7a587cd992a5c00bfe587cd99344356bfe9e961f36652e2d9f1bbfe9e961f3664577
  | 6, 4, 11 => 0x2ffa7a587cd994b9800bfe9e879f3664fc6002ffa79f366552121800c4affa7a587cd996002ff961f36652e0d9800cae9e96217781996002ffa7a5e6652e185800bfef4a69f36652e6002ffa7a587cdbf665800bfe587cd994b81a6002ffaee588e5f3665800bfe9e9621a664bc6002ffa7a587cd990cd800bfe9e962287cd996002ffa7a587cda82a5800bfe9e7cd994b8316
  | 6, 4, 12 => 0xbfe9e961f3664e50f1c00bfe9e9e6587cd2e6002ffa7a447cd774b9800caaffa7a587cd996002ffa7a587ccfc245800bfe9e9621a664e56002ffbaa586652e1bd800bfe9e911994b8676002ffa7a587fdf3665800bfe9e9623f7cd9960029e961f3590cf059800bfe9e961f3771996002ffb969e96199395b2bbfeeaa7a585912e7002ffa7a58899554b9800bfe9ea3d994b8716
  | 6, 4, 13 => 0x2ffb56587cd644b9800a7a71961f36641660029e961f377599059800bfeea961d75912e6002ffa7a587cd9c4b9800bfe9ea39f3664e56002ffa7a587cda44b9800c42ff961f3664356002ff961f3664fc0d5800bfe9e9d1f3664b86002ffa7a587cd994c9800bfe9e961f3664246002ffa79f339484121800bfdf3664480d42a6002ffa7a58831f3665800bfe9e961f35a8a96
  | 6, 4, 14 => 0xbfe9e961f3665472a5c00bfe58664cf19c356002ffb76587cdc35ddaffa7a588cdf333ca97002efa7a587cd994b9800c6effa7a58210676002ffa7a586652e06d800bfe9e961f3664e96002ffa7a587cd99269800bfe9e9d23f7cd99600312a7a587cde0665800bfe58939f3664356002ffa7e587cd994b9affa7a587cccf2a496700324b5e9e961f34b9affa7a587cd744b8a97
  | 6, 4, 15 => 0x2ffb669e961f3395800bfe9e961f3664e86002ffb369e911f3665800bfe9e961f3664d36002ffa7a588b1994b9800cc6ffa79f3590e56002ffa7a397cd643f1800c42ffa79f3664486002ffa7a587cd99101800bfe9e961f36d12e6002ffa79f3664fc121800bfecda5a587cd996002ff9d1f3664fc0d5800c6effbde397cd996002ffa6a587cd644b9800bfe587cd99274356
  | 6, 5, 0 => 0x2ffaa6587cd2e201800cc6ffa79f3591276002ffa79f35912e1f5800b9e587cd994b8166002ffa79f3690fc121affb369e961f3664577002ffa7a587cd724b9800bfe9e961f362d646bfe9e961f3665182a5c00bfe9e939f3664486002ffa7a67961f3665800c6e9e961f3664166002ffa7a5f7cd2e211affa7a587cdac4b8967002ffa7a587cd2e229800bfe9e961e9664e56
  | 6, 5, 1 => 0x2ffaba587cd99085800bfe9e962137cd996002ffaba587cd990d5800bfe9e7cd644b850600339bfe9e961f3665800bfe9e961f3665096002ffa7a587a59949d800bfe9e7cd99274486bfe9e961f3664e52a5c00bfe9e999f3664c7600000bfe9e8fdf3591400bfe9e9fa587cd996002ffa7a587cd99469800bfe9e664cf19c486002ffa7a587cd994adaffa7a587cdab6652e7
  | 6, 5, 2 => 0x2ffa7a7b7cd994b9800bfe9e961f3664c66002ffa79f36852e121affa7a587cd9949ca97002ffa7a587cd990a9800bfe9e961f3590c56002ffa7a587cd99401800bfe587cd9947c356002ffa7a8f73d994b9800bfef78e5994b8676002ffa7a9a7cd644b9800a7a587cd994fc166002587cd644b835059800bfe9e961f3665496002ffa7a587cd991a9800bfef4a79f3664cf6
  | 6, 5, 3 => 0x2ffa7a587cd07211800bfeaea79f3664486002ffa7a587cd992adb1bbfe9e961f3590a97002ffa7a587cd822a5800bfe9e961f35902160031bbfdf3664480d5800bfe9e961f3664f26002ffa7a587cd804b9800cae9e961e05912e6002ffa79f373d6433d800a7a586652e19c166002ff962177cd990d5800c6effa7a817cd6460029e961f36641603d800bfeea961d7664a96
  | 6, 5, 4 => 0x2ff7cd994fc480d5800bfe9e961f3590cf6002ffa7a586649619d800bfecda7a58210676bfe9e961f3665252a5c00bfe9e941f35912e6002ffa7a587cccf1f5affa7a587cdc7664737002fface9e961f3665800bfe9a961f3664a9600310a7a587cd99479800bfe9e961f331c846002ffa7a587c1994b9800bfe9e7cd994f84860029e7cd644b848059800c46ffa7a587cd996
  | 6, 5, 5 => 0x2cda7a587cd99059800bfe9e961f35910c6002ff6652e19c480d5800bfe9e9624c7cd996002ffa7a587cd991d1800bfe9e9c6587cd996002ffa7a587cddd665800afa9e961f3664166002ffb729e961f3665800bfe9e961995f4676002ffa7a815912e19d800bfef7b36397cd996002ffb76447cd774b9800bfe9e85df3664486bfe9e961f3665182c5c00bfe9e961f3665436
  | 6, 5, 6 => 0x2ffbd1f36652e0d5800961f3664a90d4166002ffa7a587cd8f2a5800bfeea961d7665186002ffa66587cd994b9affa7a587cd994b85a7002ffa7a588ad994b9800bfe9ea3de96652e6002ffa7a487cd994b9800bfe587cd9948c3560031ba7a587cd99041800bfe9e961f36c5996002ffa7a588b1993c9800bfeb6a7a588cdf36002ff96df35912e0d5affa7a5880df3664fc7
  | 6, 5, 7 => 0x32ba7a58781992a5800bfe9e961992f09a6caeffa6a587cd994b9effa7a5885df3664587002ff976586652e19d800bfe9e961f3665896c86ffa79f373d644b9effbaa9e962265912e7bfecdaba587cd992a5c00bfeea961d7664e56bfedda7a58899f34b9c00cc69e925f35912e600331bfe9e7cd824b9800bfe9e961f366554600324a7a587cd8633d800bfe9ea01f35912e6
  | 6, 5, 8 => 0x2ffa6a587cd99395800aee9e961f3664166002ffb9e587cd994b9800bfe9e879f35912e6bfe9e961f3665232b5c00bfef7a7a3f7cd9960029e7cd992a448059800bfe9e961f34b8d96002ffb369ea05f3591800bfe9e7cd9948c486002ffa79f35912e0ed800c6effa7a587cd996002ffa7a777cd644b9800bfdf373d644b8356002ffa7a587cd82395800c6e587cd99478356
  | 6, 5, 9 => 0x29e961f3590fc059affa7a587cd9933c727002ffa7a587cd991b5800bfecd7cd9943c4860029e961f321016041800c6effa7a587cda46002ffa7a587cde2665800bfe9e98df36649d6002ff961f34b87d0d5800bfe9e961f3664a36bfecda7a587cd642a5c00bfe9e961f3308846002ffb35f3664480d5800bfe9e96233568f56002ffa7a587cd99001800bfe9e961993949a6
  | 6, 5, 10 => 0x2ffa7a586652e19d800bfe9e961f3665406002ffa7a587cc84025800c4affa7a58664676002fface587cd994b9800bfe9e961f3591606002ffa7a587cd9903d800bfe9e961f3664236002ffa7a58865f3665800bfe9e961f363cce6002ffa7a58664b819d800bfe9a961f3665276002ffa7a587cd994fd800c6e9e7cd99478486002ffa7a2673d644b9800bfe587cd644b8356
  | 6, 5, 11 => 0x31bbfe9e9622c665800bfe9e961f36649b6002ffb969e9612e211b3bcdaffbaa587cd9970029e961f3664fd059800961f3664e50d4166bfe9e9622a7cd2e2a5c00bfe9e9623f664676002ffa79f34b87d121800bfe9e961f363ce56002ffa7a587cd7433daffa7a58809f36652e7002ffa7a587cda44fd800b76587cd774b8166002ffa7a587cd924b9800bfe9e961e573d996
  | 6, 5, 12 => 0x32ba7a5878199395800bfe9e961f363d27600302961f36652e0c9800bfe9e961f35d10c6bfef5baa587cd994b9c00bfe9e9621a795996002ffa7a586912e19d800bfeb4a7a587cd646002ffa7a58879f333d800bfe9e96207664e56002ffa7a58821f3665800bfe58664fc19c35600324961f36192e0d5800bfe9e7cd644b848600331a7a497cd992a5800bfec6a7a587cd996
  | 6, 5, 13 => 0x33bbfe9e961f3659800bfe9e664fc19c4860031bbfe9ea3dcf665800bf29e961f36652e600324a79f36192e121800bfe9e962417cd2e6002ffafa9e961f3665800bfe9e879f3664a96002ffb929e961f3665800cbe94961f36652e6bfe9e961f371d992a5c00a79f3664e5120166002ffa7a586649a19d800bfec2961f3664356002ffa7a587cd64455800bfe9ea39f34b8846
  | 6, 5, 14 => 0xc26ffa7a587cd99395c00bfe9e961e94b8846002ffa7a587cd99429800c6e9e9619919c166002ffa7a587cd99355800bfe587cd992a4356002ffa7a587cd64549800bfef4a79f3664fc6002ffb96588e5994b9800bfe9e961994b8696002ffa7a587cd521f5800bfe9e961f32a4916002ffb369e961f3665800bfe587cd990d4276002ffa7a61961f3665800c22ffa7a587cd996
  | 6, 5, 15 => 0x2ff961f35d12e0d5800bfe9e96213664676002ffa7a33879f333d800bfe9e7cdcf590fc60032ba7a5878199495800c6effa7a587c1996bfe9e961f3728cf2a5c00bfe587cd640d42a6bfe9e961f36652e1ddc00bfe9e961f34b82d6002ffb369e961f3691800bfe9e7cd993a8486002ffb0a9e7cd99121800bfe9e912337cd2e6002ffa929e7cd994b9800bfeeaa7a1e6652e6
  | 6, 6, 0 => 0x2ffa7a58664c619d800c62ffa7a587cd996002ffa7a587cd995ed800bfe9e9619919c2a6bfe9e9b6587cd992a5c00bfe9e8e5f3590a96002ffaee9e961f3665800bfeb3961f3664c66002ffa7a588cde5665800bfe9e7cd992a4486bfe9e961f3795992a5c00bfed0a7a587cc84600336b9694961994b9800bfe9e7cd993f09d600331a7a497cd99395800bfe9e961f36649c6
  | 6, 6, 1 => 0x331a7a497cd9949d800bfe9e961f3210106002ffa7a587cd993cd800bfe9e961f36656e6002ffbaa588a9d74b9800bfe9e961f36651d600328bfe9e7cd644b9800bfe9e961f3665086bfe9e961f3664f52a5c00bfe587cd9951c356002ffb369e9622c665800bfe9e961f33f07d6002ffa7a587cd2e1f9b14bfe9e961f3664a97002ff962337cccf0d5affada9e961f3664a97
  | 6, 6, 2 => 0x2ffa7a58939f3591800c929e9622d7cd2e6002ff961f3665180d5800ccaffa7a587cd996bfe9e962037cd644b9c00bfe9e879f3664e56002ff961f3664bc0d5800a7a597cd994b8136002ffa79f35d12e121800bfe9e961f3665066bfe9e961f3664dd2a5c00bfe9e7cda42a448600310bfe9e961f3591800bfe9e961f3590fc6bfeae961f36652e281c00cc6ffa79f34b8916
  | 6, 6, 3 => 0x2ffa7a587cd64275800bfe9e9619950c6760029e961f366507059800bfe9e961f3664fd6002ff961f3664e50d5800bfe9e9616433c676002ffbaab6961f3665800bfe9e7cd9951c486002ffa79f372d644b9800a7a587cd714b81660031ebfe9e961f3211800bfedd961f35dd2e60029e7cd995992e059800bfe9e8cdf333c4860029e9622f7cd2e059800bfe9e961f3394916
  | 6, 6, 4 => 0x31bbfee7961f3665b2bbfe9e8e5f35912e7002ffa7a719619919d800bfe9e961dd664676002ffa79f3664bc121800002ffa7a1b7cd2e50029e961f3664c7059800cdad9a52587cd2e60030cbfe9e961f3665affa7a587cdc3664a9700324a7a587cd863f1800bfe9e9d1f3590fc6002ffa7a587cd990f5800bfecda7a8f73d996bfe9e961f3665521c9c00bfe9e961f36657a6
  | 6, 6, 5 => 0x32fbfe9e7cd644b9b12bfe9e961f3664847002ffa7a587cd99385800bfe9e961f36652d6002ffa79f3664e5121800bfe9e73d994b83960029e961f333c84059800bfe9e96226664e56cda94961f36652e2a5c00bfecca7a587cd996002ffa7a587cd4f1f5b09a7a587cd994b8a47002ff961f3664350a1800bfe9e7cd99460486002cda7a5866467059800bfe587cd9949c356
  | 6, 6, 6 => 0x2ffa7a587cd99335800bfe9e7cda4394486002ffa79f366527121800bfe9ea05f3590c76002ffb76588b1774b9affa7a587cd9946ca97002ffbaa5875d2e211800bfe9e961f3665246002ffa7a587cd990ad800bfe9ea05f3591076002ffaba9e961f3591800c6eff961f3590356002ffb369e961f0665800bfe9e8e5f3590e56002ffa7a498fdf3665800bfe9e879f34b8cf6
  | 6, 6, 7 => 0x31bbfe9e7cd64121800bfe9e961f3664ee6002ffa79f36912e109800bfee7961994b8676002ffa7a5885df3591affa7a587cd6431ca97002ffa7a584b8d919d800bfe587d9f36652e6002ffb3a9e961f3665800bfe9e961f36652c60031bbfe9e9619919d800bfeea961cb6652e600313bfe9e961f3665800bfe9e9621f7cd2e6002ff961f3665250d5affa7a587cd993f0727
  | 6, 6, 8 => 0x2ffa7a588a9f333daffa7a587cd994b8a57002ffa7a586653f19db3bbfe9e961f3664a97002ff961644b8670d5800bfe9e961f34b87f6002ffa7a5f7cd994b9800a79f35912e058136002ffa7a587cd743f1800bfe9a961f34b88460029e962335692e059800bfe9e7cd644b8436002ffa7a587cdc833d800bfec8a6a587cd996002ffa7a587cdb64b9800bfe9e962337cd7d6
  | 6, 6, 9 => 0xbfe9e961f3665072d9c00bfe9e961f3534846002ffab29e961f3665800bfe9e961f3664ef60032bbfe9e961e5665800bfe9e9619951c5b6002ffa7a586652e199800bfe9e961f352c84600300bfe9e961f3665800bfe9e7cd644fc4860029e961f3664c2059800bfe587dd994b82e6002ffa7a587cd8b211800bfeddaee587cd996002ffb0e9e961f3665800bfe9e7cd99494486
  | 6, 6, 10 => 0xcdaffbaa587cd994b9c00bfef4a79f35912e60029e961f3590a9059800bfe9e9622f7cd2e60029e961f366416025800bfe9e961f3591236002ffb36587cd990a9800bfeb8a7a587cd996002ffb9ecd961f3665800bfe9e5912e19c486002587cd2e21035059800bfe9e961f3608cb600334bfe9e7cd644b9800bfe9e949f3664fc6bfe9e911f36652e2a5c00bfefaa7a3f7cd996
  | 6, 6, 11 => 0x2ffb36587cd6443d800bfe9e961f36651c6bfe9e962037cd99395c00bfe9e7cd993f03c6002ffade9e961f3665800bfe9e962236652e6002ffa7a587cc84085affa7a587cd994b8a270032ba7a587812e211800bfe9e961f3665076002e5a7a586652e059800bfecd961f3590356002ffa7a587cd5233d800bfe9e961f35c52e600331bfe9e939f3665800bfe9e7cd995992e6
  | 6, 6, 12 => 0x2ffa7a587cd9921d800bfe9e8e5f36092e600324a7a587cd8648d800bfe9e961f3665266002ffb369e9619919d800a7a8e7cd994b816600309bfe587cd990d5800cc6f2a79f36652e6002ffa7a587cd992c1800bfebea7a586646760029e7cd2e21048059800c6e9e961f35911e6bfe9e961f36652e299c00bfe9e829f35912e6bfe9e961f36652e1d5c00bfe9e961f3664c76
  | 6, 6, 13 => 0x2ffa7a587cd99171800bfe9e961f3530846002ffa7a587cd993c1800bfe9e961f36592e6002ff9622a7cd2e0d5800bfecda79f3590486002ffa7a587cccf211800bfe9e96199354676002ff961992a4670d5800bfeb9961f3664e56002ffa7a587cd8246d800bfeeca7a587cd996002ffa7a58895994b9800bfe9e961f3664e46002ffb5a397cd994b9800bfe9e961f26652e6
  | 6, 6, 14 => 0x2ffa79f36653c121800bfe9e962036649a60031bbfedd961f35dd800a7a587a5994b8166bfe9e961f36652e1cdc00bfe9e961f36dcc66002d9a7a587cd2e059800bfedda7a587cd7d6002ffa7a587cd9902d800cc69e7cd644b8166002ffa7a587cd0c211800c26ffa79f3664486002ffa7a587cd991e5800bfef4b0a9e7cd996002ffa7a62961f3665800bfe9e962146652e6
  | 6, 6, 15 => 0x2ff9619951c670d5800bfef4a79f3664a96002ffa7a86961f3665800bfe9e962335692e6002ffb765889df34b9800bfe587cd990d42960029e961f3590e5059800bfe587cdc7664356002ffa7a2a7cd2e121affa7a39899f35912e700331a7a497cd2e211800bfebba7a58664676002ff96df36652e0c1800bfe9e961f3665316002ffa79992a467121800a7a587cd52210166
  | 6, 7, 0 => 0x2ffb0a9e961f3591affbca9e961f3664e57002ffa79f373d642a5800bfe9e879f34b8846002ffa7a587cd99309800bfe9e961f3664d26002ffa7a587cd9e4b9800c92ffa7a587cd8b6002ffa7a587cd9945d800bfe9e961f3664ff6002ffa7a58590fc19daffa7a527cdcf6652e7002ffba69e961f3665800bfe9e7cd644b813600336bfe9e961f0665800bfebca7a587cd996
  | 6, 7, 1 => 0x2ffa7a587cca91f5800bfe9e879f3664f56bfe9ea05f35912e2a5c00bfeeda7a587cd99600336a52587cd9933d800bfe587cd2e2103560029e961f33f084059affa7a587cd644b8b87002ff961f3728cf0d5800bfe58664e519c356002ffa7a587cda4349800bfe9e6654719c486002ffa7a587cd2e239800bfedd961774b8676002ffa79f371d99121800a7a587cd99058106
  | 6, 7, 2 => 0x314bfe587cd990d5800bfee5a7a586652e60031ba7a587cdc6665800bfeb6961f3664356002ffa7a588cdf3319800bfe6d961f3664356bfe9e961f35912e1c9c00cdae3961f36652e6002ffa7a587cd642a5800bfe9e961fd4b87b6002ff961f3795990d5800bfe9e961f3664096002ffa7a587cd99589800bfe9e961f3664bd6002ffbaa9e73d644b9affa7a587cd995f4a97
  | 6, 7, 3 => 0x2ffa7a58664e515db1bbfe9e961f36649d7002ffa79f34b884121800c429e961f3665866002ff961f3664dd0d5800bfe9e7cd644b8456002ffb169e961f3665800bfe9e7cdca33c486002ffa7a447cd993dd800bfe9e961f3664c36002ffa799939467121800bfed3b36587cd996002ffada587cd9943d800bfe9e9623379d2e6002ffa7a587cd99451800bfe587cd993d4356
  | 6, 7, 4 => 0x2ffa7a588cd5a319800bfe9e961f3591476002ffa79f3664f5121800bfe9e9622a7ccfc600314bfe9e7cd99121800bfe9e9b6397cd646002ffada9e7cd99121800bfe9e961f3454846002ffa7a6d7cd99121800c929e961f3618a96002ffa7a78961f3665800bfe9e7cde5664486002ffb76cd961f35dd800bfe9e961f33ac846002ffa7a8e7cd994b9800bfef4a79f3664e56
  | 6, 7, 5 => 0x2ffa7a587cd642f1800cc6ffa79f35912e6002ffa7a58889f34b9800bfecd962117cd996002ffa7a527cd644b9800bfeb5a7a587cd996002ffa7a5886199395800a7a587cd9b4b8116002ffa7a587cd992d9800baa5875d994b8166002ffa79f3664dd121800bfe9e961f36655d6002ff961f370d990d5800bfe9e962335fd2e6002ffbde397cd824b9800bfe9e7cdcf590e56
  | 6, 7, 6 => 0x2ffb9e588bdf34b9800bfe9e961f3548846bfe9e961f3665252b1c00bfe587cd994dc356002ffa7a447cd9933d800c6effa7a587cd716002ffa7a587cd64461800bfe9e9a5f3664e56002ffa7a587a5994b9800a7a587cd824b8166cdb1bbfeea961f3665c00bfed9a7a587cd2e6002ffa7a587cd99089800c6effa7a588bdf36002ffa7a58891f34b9800bfe9e7cda24b8486
  | 6, 7, 7 => 0x2ffa7a587cd99251affa7a587cd994b8a97002ffa7a587cd914b9800bfe9e7cdc3664486c4affa7a587cd992a5c00bfe9e961f3665576002ffa7a587cd64395affa7a587cd9933c5770029a961f36652e059800bfe9e961f86652e6002ffa7a397cd2e245800bfe9e999f3664fc6002ffb769e9622c4b9800bfe9e961f36a12e6002a1a7a587cd99059800bfe9e961f33947d6
  | 6, 7, 8 => 0x2ffa7a587cd6b395800bfe9e961f35912760029e961f36658b059800c92ffa7a1e7cd2e6bfe9e962007cd994b9c00bfea37cd994b8486002ffa7a587cd6a4b9800bfed0a7a587cd996002ffa7a2a86df34b9800bfe587cd9946c356002ffa7a587cdca5f5affa7a5886999394a97bfe9e9623f7cd992a5c00a7a587cd990580d6002ff961f3210350a9800a7a587cd990580e6
  | 6, 7, 9 => 0x314a7a587cd993e5800bfe9e961f359095600324a7a587cd86395b12bfe9ea3e587cd997002ffa7a587cd99041800a7a587cd654b8166002ffa7a587cda8269800bfe9e9622f4b86760031bbfe9e961f3659800bfe9e961f35d0a96002ff961f3590c70d5800bfe9e9c9f3664fc600336a51f36652e121800bfe9e961f3665446bfe9e961f36912e2a5c00c76ffa7a587cd996
  | 6, 7, 10 => 0x2ff961d06652e0d5800bfecba7a587cd9960033bbfe587cd990d5800a7a587cd993401660031ba7a587cd992bd800bfe9e9619931c676002ffa79f36651b121800c42ffa7a587cc846002ffa7a587ccfc211affb369e961f36649d7002ffa7a587cd9907d800a7a587cd8f4b816600314a7a587cd99479800bfe9e9619941c676cdaffa7a1e7cd994b9c00bfe9e961714b8676
  | 6, 7, 11 => 0x2ffa7a5833c8419d800bfe9e961f35cd2e6002ffbaa9e9623333d800a7a587cd99084166002ffa7a587cdac259800c6effa7a588cd5a6002ffa7a587cd2e219800bfe9e7cd6431c486002ffa7a587cddb665800bfe9e961f3665886bfe9e9622c6652e2a5c00bfe9e9624e7cc8460031ebfe9e961f3665800002ffa79e95912e5002ffa7a587cd64495800bfe9e961fc7cd2e6
  | 6, 7, 12 => 0x33bbfe9e7cd99121affa7a587cd99394727002ffb369e9622f7cd800bfe9e961f3665346002ffa7a587cccf145800bfe9e961f36ad996002ffa7a587cdbd31d800bfe9e961f35bd2e6002ffbde397cd9933d800cb2ffa7a587cd996002ffa7a747ccfc211800bfe447cd994b8356002ffa7a587cd99019800bfe9e961f3274846002ffa7a587cd53245800bfe9e7cda34b8486
  | 6, 7, 13 => 0xbfe9e961f36652e2d5c00bfe9e961f36640a6bfe9ea3dcf6652e2a5c00bfe9e961f36152e6002ffa7a5892df3665800a7a587cd9933c166002ffa7a587cd64489800c429e961f3664cc6002ffa7a897cd994b9800bfe9e9621a775996bfe9e962137cd992a5c00c72ffa79f366448600331bfe9e7cd744b9800bfecda7a587cd716002ffa79e073d644b9b36bfeeab36587cd997
  | 6, 7, 14 => 0x2ffbe69e961f3665800bfeedb9e587cd9960029e961f36650c059800bfe9e961f3540846002ffb56587cd994b9800bfe9e961f3538846002ffaba9e961f3211800bfeea961d76652e60031bbfe587cc840d5800bfe9e961f35d0e56bfe9e961f3664c62a5c00bfe9e961f36197d6002ffa7a587cd4f211800bfea57cd994b8456bfe9e961f3664a90a9c00bfe9e961f35a12e6
  | 6, 7, 15 => 0x2ffa7a817cd6433d800bfe9a961f36652e600000bfe9e961f0665400bfe9e7cd994b83a6002ffa869e961f3665800c6effb969e96199600336a52587cd993f1800bfecda7a587cd966002ffaa29e961f34b9800bfe9e9621c7cd2e60033bbfe9e955f3665800bfe9e911f3665156002ffa7a58664ff19d800bfe9e961f36092e6002ffa7a586652e0bd800bfee7961cf6652e6
  | 6, 8, 0 => 0x2ffa7a1e7cd5a4b9800c6effa7a8e7cd996bfe9e961f3590cf2a5c00bfdf3664cf120356002ffa7a587cd99035800bfe9e961f36640e600305a7a587cd2e209800a7a58664670581060031bbfe9e7cc84121800bfe9e961f3664e06002ffa7a588bdf33cd800bfe9e7cd993504860030bbfe9e961f3665affa7a587cd644b8767002ffa7a5885df3211800bfe9e96199308676
  | 6, 8, 1 => 0x2ffa7a587cd993f9800c1effa7a587cd996bfe9e9c6587cd992a5effa7a587cddd664a97002ffa7a5866467025800bfecda7a588cd5a6002ffa7a587cd9952d800bfe9e961f36649760029e879f36652e059800bfe9e93a397cd996002ffa7a587cd9962d800bfee7a39f36652e6002ff9612e210670d5800c26ffa7a587cd64600320a7a587cd644b9800bfe9e961f36d5996
  | 6, 8, 2 => 0x331c6effa79f3591800961f36652e0d4166002ffa7a587cd8f4b9800bfe9e8fdf3665646002ffa7a587cd993dd800bfe9e962367cd996002ffa7a587cd754b9800bfe397cd994b8176002ffa7a587cd99535affb5a9e962267cd2e7002ffa79f34fc84121800a7a587cd2e244166002ffa7a587cd654b9800bfe9e961642a4676bfe9e961fe7cd994b9c00bfe9e961f3731996
  | 6, 8, 3 => 0x301bfe587cd990d5800bfeea9621375d996002ffa7a587cd23211800bfe9e7cd994b8556002ffa7a8e6652e19d800bfe9e7cda04b8486002ffa79f3691644b9800bfee0a7a587cd7d6002ffa792e21067121800bfe9e961f36612e6002ffa7a587cdd2665800bfe9e961f3664c560031bbfe9e961e9665800bfe9e961f3664d060031bbfed9a7a587cdb2bc6effa7a587cd647
  | 6, 8, 4 => 0xbfe9e961f3664216002ffa7a587cdb9665800bfe9e999f35912e6002ffa79f36652e061800bfe9e962265692e6002ffa7a586652e1f1800cdaffaee587cd996002ffbd29e7cd2e211800cae9e961e06652e60029e961f32a484059800c3effa7a587cd646
  | 7, 0, 0 => 0x31bbfe9ea3e587cd997bfe9e961f36652e33ca9800000bfe9e961f3664cf6002ffa7a94961f34b8847002ffa7a5875d994b8677002ffb369e961f35912e7002ffa7a587cd994b86c7bfe9e961f36652e43ca98002ffa7a74961f34b884700000a79f36652e120166002ffa7a587cdd46652e7002ffa7a587cd865912e70029e961f3665774b816700331bfecda7a587cd997bfe9e961f36652e2a43580031bbfe9e961f3664a97
  | 7, 0, 1 => 0xcc69e925f36652e6002ffa7a587cdac664a970032bbfe9e961e06652e7cdaffa7a587cded6652e8002ffa7a587cd994b8787002ffb369e961f36655a7002ffa7a586652e2a467700000bfe9e961f36650c6002ffa7a587cd993f0c77002ffa7a588cdf34b8847002ffa7a587cd992a4a47002ffa7a8d961f36652e7002ffbaa587cd994b8357002ffa7a587cd99590cf7002ff961f36652e0d416700309bfe9e961f36652e7
  | 7, 0, 2 => 0x2ffa7a587cdc76652e7002ffa7a587cd99618a970031bbfe9e961f3664e57002ffa79f36652e1203f7002ffa7a81961f3664fc7002ffa7a8f961994b8677002ffa7a587cdca664e57002ffa7a588e5f36652e7002ffa52588e5f36652e7002ffbaa9e7cd994b8487002ffb369e961f375d997002ffa79f36652e120167002ffa7a587cd994b8657002ffa7a587cd99394e27002ffa7a588cdf3664f57002ffa7a58925f3664a97
  | 7, 0, 3 => 0x29e961f36652e05812700331bfe9e925f36652e7002ff961f3665644b8357002ffa7a587cdde6652e7002ffa7a587cd644b891700000bfe587cd994b835600000a7a587cd993f016600336a7a94961f36652e7002ffaa69e961f34b8847002ffa7a587cd994b863700321bfe9e961f36652e700000bfe9e961f34b8916002ffb369e961f3664a97cdaffa7a587cdcf6652e8002ffa7a58665474b867700000bfe9e879f36652e6
  | 7, 0, 4 => 0x29e961f36652e47816700000bfe9e8e5f35912e6002ff961f36652e0d42c70029e966587cd994b8167bfe9e9621a7cd994b857800000bfe9e7cd994b8486002ffa7a58911f36652e7002ffa7a587cde56652e7002ffa7a587cd995dd2e7002ffa7a58925f3664e5700000bfe9e961f32a4846002ffb369ea3e587cd997002ffa7a587cdca4b8cf7bfe9e98e587cd994b8a98002ffa7a586652e394677002ffa7a587cde0664cf7
  | 7, 0, 5 => 0x324bfe9e962337cd2e7002ffa7a587cd993f0167002ffa7a587cdbd6652e7002ffa7a587cd994e12e7002ffa7a587cd99618e57002ffa7a587cd994b8dd700000bfe9e7cda44b8486002ffb769e961f34b8847002ffa7a587cd994b839700000bfe9e961f3665156002ffa7a587cd994b8f57002ffa79f3665644b84870031bbfe9e961f366467700314bfe9e961f36652e7002ffada9e961f36652e7002ffa7a6d961f36652e7
  | 7, 0, 6 => 0x2ff961f3781994b835700000bfe9e961f339484600000bfe587cd990d42a6002ffa7a587cd645552e7002ffa7a588b1995dd2e7002ffa7a587cdc36652e7002ffa7a587cd995d92e700336bfe9e961f35912e70032bbfe9e961f34b884700000bfe9e961f3665526cdaffa7a588cdf36652e8002ffa7a96961f36652e7002ffb369e961f3664e57002ffbde9e961f34b8847002ffa7a586652e19c5e7002ffbaa9e961f3664fc7
  | 7, 0, 7 => 0xbfe9e961f36652e3f0a9800000c42ffa7a587cd99600000bfe9e961f3664fc6002ffa79f3781994b8487002ffa7a587cd994b91b70029e9621a7cd994b8167002ffa7a587cd9943ccf7002ffa7a587cdb26652e7002ffa7a588e1f36652e7002ffbde588e5f36652e7bfe9e961f36652e2a4848002ffa7a587cd9933c357002ffaee9e961f3664e570029e961f373d994b8167002ffa7a587cd6457d2e7002ffa7a587cd9933c487
  | 7, 0, 8 => 0x336bfe9e961f3664a97bfe9e961f36652e2a49d800000bfe9e9d1f3664fc6002ffbde9e8e5f36652e70033bbfe9e961f36652e70031bbfe9e962397cd99700000bfe9e961f36649d6002ffa7a587cd994b8a0700000bfe9e9619933c67600000bfe9e9624e7cd996002ffa7a587cd994b8127002ffa7a587cd994b8717002ffa7a5880df36652e7002ffa7a587cd99590fc7002ffa7a587cd644b8c77002ffb369e961f3664677
  | 7, 0, 9 => 0x2ffa7a6f961f36652e70029e962337cd994b816700000c6eff961f3664356002ffa7a588cdf35692e7002ffa7a587cdaf6652e7002ff961f36652e1203570029ea52587cd994b816700324bfedda7a587cd2e700329bfe9e961f36652e7002ffa7a81961f35912e7002ffa7a587cd994b91e7002ffbde9e961f36651b7002ffa7a59961f36652e7002ffb76587cd995dd2e7002ffa7a587cd994b8f970029e9d2587cd994b8167
  | 7, 0, 10 => 0x2ffbfa9e961f36652e7cdb2bbfe9e961f36652e800000bfe9e962177cd996002ff961f36652e33c3570031bbfe9e961f34b8847002ffa7a587cdca4b8847002ffb769e911f36652e7002ffa7a588e5994b8677002ff961f36652e43c357002ffa7a5b961f36652e700000a7a587cd644b8166bfeaea7a587cd994b8a98002ffa7a587cded6652e7002ffa7a586652e19c65700000bfeaea7a587cd996002ffa7a88961f36652e7
  | 7, 0, 11 => 0x2ffa7a6a961f36652e700302bfe9e961f36652e700336bfe9e961f3664e5700000bfe586652e19c356c92ffa7a587cd994b8a98002ffa7a5889df36652e7002ffa79f36652e43c487002ffa7a587cdcf6652e7002ffa7a586652e19c637002ffa7a98961f36652e7002ffa7a587cde0664fc7002ffbca9e961f36652e7002ffa79f36652e12035700000c6effa79f36644860031bbfe9e961f37959970031bbfe9e961f3665777
  | 7, 0, 12 => 0x2ffa7a588ddf36652e7002ffbaa9e961f35912e7002ffa7a587cd644b81670031bbfe9ea5a587cd997002ffa7a587cdc7665867002ffa7a587cdb76652e7002ffa7a587cd994b8c97002ffa7a58869f36652e7002ffb369e962397cd99700000bfe9e7cd994fc486002ffa7a81961f3664a97002ffa7a587cd995792e7002ffa79f36652e33c487002ffa7a60961f36652e7002ffb969e961f36652e7002ffa7a587f5f36652e7
  | 7, 0, 13 => 0x2ffa7a587cde96652e700000bfe9e7cdcf5912e600331bfe9e961e96652e700000c6e9e961f36651e6002ffa7a587cd864b884700000bfecd961f36650f6002ffa7a587cd995c52e7002ffa7a74961f36652e7002ffa7a588bdf36652e700000bfecd961f366435600000bfef4a79f36652e600000a7a587cd992a416600000bfe9e961f3665236002ffa7a58925f34b884700000bfe9e6652e19c486002ffa7a58665774b8677
  | 7, 0, 14 => 0x2ffa7a587cd99394df7002f7a7a587cd994b8167002ffa7a587cd995f52e700000bfe9e961f34b87d6002ffa7a587cd993f0357002ffa7a5e961f36652e7cc6ffa7a587cd994b8a9800000bfecda79f3664486002ffb369e961f3665777002ffa7a5885df3781997002ffa7a76961f36652e7002ffa7a587cd994b8967002ffa7a587cd993f0487002ffb369e961f34b8847002dda7a587cd994b8167002ffa7a94961f36652e7
  | 7, 0, 15 => 0xa7a587cd99394166002ffa7a588c1f36652e7002ffa7a8f961cf6652e70033bc6effa7a587cd99700310bfe9e961f3664cf7002ffa7a587cd993f0cf7002ffb5a9e961f35912e7002ffbaa9e961f3664a970032ba7a587cd994b8167002ffa7a587cd992a4167002ffa7a587cdba6652e7002ffa7a587cd9943cfc700000bfe9e961f35912e6002ffa7a587cd9933c847002ffa7a81961f3664e57002ffa7a588cdf36652e7
  | 7, 1, 0 => 0x2ffa79f36652e120437002ffa7a586652e478677002ffa7a587cd994b8b87002ffa7a587cd996352e70033dbfe9e961f36652e7002ffaa69e961f36652e7bfe9e961f375d994b8a98002ff961f36652e0d432700000bfec2a7a587cd996002ffa7a587cd995852e7002ffa7a588cd995692e700000bfe9e961993f0676bfe9e961f36655a4b8a9800000c929e961f36192e6002ffa7a7d961f36652e70031bbfe9e961f36651e7
  | 7, 1, 1 => 0x2ff961f36652e3f0357002ffa7a587cde05912e70031bbfe9e961f373d99700324bfe9e961f36192e7002ffbaa587cdd76652e7002ffa7a587cd99590a97002ffa7a58869994b8e57002ffbaa9e961f3664e57002ffa7a588fdf36652e7002ffa7a587cd99394167002ffa7a587cd994b872700305bfe9e961f34b884700000bfe9e961f3664a9600312bfe9e961f36652e7002ff961f36652e210357002ffbaa9e961f3665187
  | 7, 1, 2 => 0x2ffa7a587cd9964d2e7002ffbde9e961f36652e7002ffb369e961f36651e700000bfe9e961f366547600324bfe9e961f3664cf7002ffa7a587cd9d6652e700000bfe9e962337cccf6002ffa7a587cd994b89a70033bbfecda7a587cd9970031bbfe9e9621a7cd99700331bfe9a961f36652e7bfe9ea3e587cd994b8a98002ffa79f36652e210487002ffb769e961f36652e700000bfe9e961f35d12e60031fbfe9e961f36652e7
  | 7, 1, 3 => 0xbfe9e961f3664e560031bbfe9e9d2587cd99700331bfe9e961f363d2e7002ffb669e961f36652e700336bfe9e961f34b8847002ffa7a587cd994b802700331bfe9e7cd995912e700000bfe9e961f36651860031ba7a587cd994b81670032bbfe9e961f36652e7002ffa7a5873d994b86770029e961f3729994b816700000bfe9e961f3664bc6002ffa7a587cd993f0f67002ffa79f36652e3f0487002ffa7a5891df36652e7
  | 7, 1, 4 => 0x32ba7a587cde06652e7002ffa7a587cde0664a9700000bfe9e961f3665276002ffb9e9e961f36652e7002ffa7a70961f36652e7002ffa7a5881df36652e7002ffa7a84961f36652e70031bbfe9ea52587cd997002ffa7a587cd99590e57002ffa7a5884df36652e7002ffa7a587cd994b8477002ffa7a587cd994b8387002ffa7a58869994b8677bfe9e961f36652e394a98002ffa7a587cd9954884700333bfe9e961f36652e7
  | 7, 1, 5 => 0x2ffb369e9621a7cd997002ffa7a587cd993f084700331bfe9e961f3664cf700324bfe587cd994b83570029e962497cd994b8167002ffa7a587cd644b90f7002ffa7a74961994b8677002ffa7a7a961f36652e70032ebfe9e961f36652e7002ffa7a587cd644b835700000c6effa7a587cd646002ffb369e961f373d9970031bbfe9e962337cd997002ffa7a587cd644b8487002ffa7a587cd994b8c67002ffa7a587cd994b82a7
  | 7, 1, 6 => 0x2ffb269e961f36652e7002ffa7a81961f34b8847002cda7a587cd994b816700000bfe9e961644b867600324bfe9e7cd994b8487002ffa7a71961f36652e7002ffa7a587cddd6652e7002ffa7a587cd994b8037002ffa7a588cd994b8677002ffa7a7f961f36652e7bfe9e961f36652e2a4678002ffa7a5e961994b86770029e961f3665864b8167002ffa7a587cd644b8cf7002ffa7a94961994b867700000bfe9e961f3665256
  | 7, 1, 7 => 0x2ffb369e962337cd997002ffb369e961f36657d7002ffa79f36652e1204570031bbfe9e961f36652e7002ffa7a587cd992a4357002ffa7a587cdd7664cf7002ffa7a587cdca6652e700000a7a587cd2e210166bfeeaa7a58925f36652e8002ffb369ea52587cd997002ffa7a587cd994b8e27002ffa7a587cd992a4487002ffa7a587cde0664e57002ffa7a587cd99568cf7002ffb369e9d2587cd9970029e961f36652e058117
  | 7, 1, 8 => 0xbfe9e961992a4676002ffa7a587cd994b8a47c26ffa7a587cd994b8a9800000c26ffa7a587cd996002ffbd69e961f36652e7002ffa7a587cd994fd2e70031bbfedda7a587cd997002ffa7a587cd9933ca97002ffa7a587cd2e210827bfeeaa7a587cd996192e800000bfecda7a587cd6460033bcdaffa7a587cd99700331bfe587cd994b8357002ffa7a587cd996092e7002ffa7a587cd994b82e7002ffa7a587cd9943ca97
  | 7, 1, 9 => 0x2ffa7a587cd9963d2e70033ebfe9e961f36652e7002ffa7a587cd99394487002ffa7a58925f36652e700324bfe9e961f3664fc70032bc6effa7a587cd997002ffbaa9e961f34b8847002ff961f36655a4b8357002ffa7a587cdac6652e7002ffb4e9e961f36652e7002ffa7a587cd2e210167002ffa7a8f961f3664cf700000bfe9e9622a7cd2e6002ffa7a58899f36652e700331bfe9e7cd994b84870031bbfef7a7a587cd997
  | 7, 1, 10 => 0x304bfe9e961f36652e7002ffafa9e961f36652e7002ffa79f36655a4b8487002ffbde9e961994b867700000bfe9e9619951c676002ffa7a587cd996192e7002ffa7a587cd9943ce5700000bfe9e961f371d996002ff961f375d994b8357002ffa7a587cd994b842700333c6effa7a587cd997002ffa7a587cd99394357002ffa7a8f961f36650c7bfe9e962397cd994b8a98002ffb769e961f35dd2e7002ffb769e961994b8677
  | 7, 1, 11 => 0x2ffa7a587cdd56652e700000bfe9e961f3728cf6002ffb76cda7a587cd997002ffa7a63961f3664a9700000bfe9e96199394676002ffa969e7cd994b8487002ffa79f375d994b8487002ffbaa588e5f36652e7002ff961f36652e2a43570032bbfe9e961994b8677002ffa7a587cd994b8117002ffb369e9623f7cd997002ffa7a587cd99394cf7002ffa7a58845f36652e7002ffb369e961f36652e7002ffb069e961f36652e7
  | 7, 1, 12 => 0xc52ffa7a587cd996002ffa7a66961f3664cf700331bfe9e961f3664fc700000bfeb6a7a587cd996002ffaee9e961f36652e700000bfe9e9b6587cd996002ffbdecda7a587cd997002ffa79f36652e2a448700336a7a587cd994b8167bfe9e961f3665774b8a98002ffa7a587cd644b8847002ffa3e587cd994b835700000bfe9e961f3795996002ffbea9e961f36652e7002ffa7a587cd2e2107d700000bfe9e961f34b8846
  | 7, 1, 13 => 0x31bbfe9e961f3729997002ffa7a587cd99568fc700000bfe9e961f370d996002ffa7a587cd994b8917002ffa79fa7cd994b8487002ff961f36652e394357002ffa7a587cd994b8937002ff961f77cd994b8357002ffa7a587cd9933c677002ffa7a8f7cd994b8487002ffb829e961f36652e700000bfe9e961f3664dd6002ffa7a587cd644b8fc70032bbfecda7a587cd997002ffa7a587cd994b85b700000bfe9e961f3664f56
  | 7, 1, 14 => 0x2ffa7a58729994b8677002ffa7a587cd994b8cc7002ffa7a397cd995912e700000bfe9e961f36651b60029ea06587cd994b8167002ffa7a587cde04b8847002ffa7a587cd992a4847002ffa79f36652e3944870029e961f366d994b8167002ffa7a71962497cd997002ffa7a587cdd7664fc700000cda94961f36652e600324bfe9e961f3665237cdaffbaa9e961f36652e800305bfe9e961f36652e7002ffa7a74961f35c52e7
  | 7, 1, 15 => 0x2ffa7a8f961f3664fc7002ffa7a587cd992a49d7bfe9e961f36652e2a4a0800000ceeffa7a587cd99600324bfe9e961f35912e70031bbfe9e962497cd997002ff961f36652e19c357002ffb369e961f3775997002ffa79f3691994b8487bfe9e962037cd994b8a98bfedda7a587cd994b884800000bfe9e961f3590c760031bbfe9e961994b867700322bfe9e961f36652e700303bfe9e961f36652e7002ffa7a587cd993f0a97
  | 7, 2, 0 => 0x2ffa7a587cd994b857700326bfe9e961f36652e7002ffa7a587cd993948470031bbfecda7a587cd997002ffa7a588e5f3664cf700000bfe9e911f36652e6002ffa7a587cd9957d2e7002ffa79f36652e19c487002ffb369e961f3729997002ffa7a587cdc06652e7002ffa7a587cd995552e70031bbfe9e961f3665867caeffa7a587cd994b8848bfe9e961f36652e478a9800336bfe9e961f36652e700336bfe94961f36652e7
  | 7, 2, 1 => 0x2ffa7a587cd994b8c77002ffa7a58665864b8677002ffa7a587cd994b90e700000bfe587cd9933c356002ffa7a587cd2e21035700000c6effa7a587cc846002eaa7a587cd994b8167002ffa7a587cd994b8897002ffa7a587cd994b9077002ffa7a587cd993f0e57002ffa7a8e961f36652e7002ffa7a587cd2e210487002ffa7a58885f36652e7002ffaba9e961f3664a9700317bfe9e961f36652e7002ffa7a58925994b8677
  | 7, 2, 2 => 0x2ffa7a81961f36652e7002ffa7a587cd994b8df700000bfe9e7cd9933c486002ffa7a587cd995dccf7002ffb369e962497cd997002ffa7a587cd9b6652e7002ffa7a587cd2e33c84700331bfe9e961f35912e700324bfe9e961f3664a97bfe9e961f373d994b8a98002ffb969ea52586652e7002ffb369e961994b8677002ffa7a587cd994b830700304bfe9e961994b8677002ffa7a587cd2e43c847002ffa7a58861f36652e7
  | 7, 2, 3 => 0x2ffa7a8b961f36652e7002ffb669ea52587cd2e7002ffa7a587cd645692e700000a7a587cd994b8166002ffa7a586652e19c5b7002ffa7a587cd993f0677002ffb36c1a7a587cd997002ffa7a587cdc56652e7002ffb369e961f3665867002ffa7a58841f3664fc700000bfef78e5f36652e6002ff962397cd994b8357002ffb769e962337cd2e700000bfe9e9612e210676002ffada9e961f3664cf7bfe9e9621a7cd994b8a98
  | 7, 2, 4 => 0xbfe9e961f36652e2a496800324bfe9e961f3664e5700000bfe9e961f36649660029e961f36652e05810700000bfecda7a587cc846bfe9ea52587cd994b8a98002ffa7a587cdd75912e7002ffa7a587cd994b8827002ffa7a587cd994b8c27002ffa7a397cd994b8487002a2a7a587cd994b8167bfe9e9d2587cd994b8a98002ffbc69e961f36652e7002ffa7a587cd994b86f70029e961f3665644b8167002ffa9e9e961f36652e7
  | 7, 2, 5 => 0x2ffa7a587cdcd6652e7002ffa7a587cd994b83f7002ffb82cda7a587cd997002ffbaa9e961f36652e7002ffa7a587cd994b84c7002ffa7a587cd994b8167002ffa7a587cd644b8a9700000bfdf36652e120356002ffa7a587cd994b8097002ff961f3665774b8357002ffa7a7c961f36652e7bfe9e962337cd994b8a9800000bfe9e961f36657d600000bfe9ea05f35912e600331bfe9e961f3664a97002ffbeacda7a587cd997
  | 7, 2, 6 => 0xbfe9e961f3664b8600331bfe9e961f3664e57002ffa7a588e5f3664fc7002ffa79f373d995912e7002ffa7a587cdd7664a97002ffa7a587cd99478cf700326c6effa7a587cd997002ffa7a587cdd66652e7cc72bbfe9e961f36652e80029e961f3781994b8167002ffa7a587cd99568a97002ffa7a8f961f35912e7002ffa79f3665774b848700336c6effa7a587cd997002ff961f3665384b8357bfeeaa7a587cd995912e8
  | 7, 2, 7 => 0xbfe587cd993f0356002ffa8a9e961f36652e7002ffa7a587cd994b92a7002ffa7a587cd994b8507002ffb5a9e961f36652e7002ffa7a587cd995912e700000bfe9e9621a664e5600000bfe9e9623f7cd99600331bfe9e961f3665277002ffa7a587cd994b87d700000bfe9e961f36652e6002ffa7a587cd644b8e5700000c4affa7a587cd996002ffbaa9e961d76652e700336bfe9e961994b8677002ffa7a587cd524b8847
  | 7, 2, 8 => 0xbfef7a7a587cd994b8a9800324a7a587cd996192e7bfe9e961f36652e2a49a8002ffa7a587cd2e3f084700336bfecda7a587cd997002ffa7a587cdcf664cf700000bfe9e961f36649a6002ffa7a587cd994b82c70031bbfe9ea06587cd997002ffa7a8f961f3664a97002ffa7a587cd99568e57bfedda7a587cd994b8a98002ffa7a587cd994b8107002ffa7a93961f36652e7002ffa7a9a961f36652e700000bfe9e961f36912e6
  | 7, 2, 9 => 0xcaeffa7a587cd994b8a98002ffa7a58941f36652e7002ffa7a587cd9933cc97002ffa7a58869f3664cf700314bfe9e961f3664fc7bfeeab8e9e961f36652e8002ffa7a8f961f35d12e7002ff961f36652e47835700000bfe9e9622c6652e6002ffa7a5893df36652e70029e961f36652e120167002ffa7a587cdd7664e5700000bfe9e7cd993f0486002ffa7a8a961f36652e7002ffa7a587cd995612e7002ffa7a587cd995dcfc7
  | 7, 2, 10 => 0xbfe9e961f36642a600000bfe9ea3dcf6652e600331bfe9ea3df36652e7002ff96e587cd994b83570029e961f36652e33c167002ffbee9e961f36652e7002ffa79f36652e47848700000bfe9e962137cd996002ffa7a81961994b8677002ffbba9e961f36652e7002ffa7a587cd99394a970029e961f36652e43c167002ffa7a587cd993f0dd7002ffa7a587cd644b86770029e961f36652e0d416700000c6e9e961f3664166
  | 7, 2, 11 => 0x2ffa7a587cd994b83b7002ffb8e9e961f36652e7002ffa7a77961f36652e70031bbfe9e961f3664167002ff961f373d994b8357002ffa7a587cd995d12e7002ffa9e9e961994b8677002ffa7a94961f3664cf70031bbfe9e961f366409700000a7a586652e19c166002ffa7a8f961f3664e5700331a7a58925f36652e700000bfe9e961f3664c66002ffa7a80961f36652e7002ffa7a74961f3664cf7002ffa7a587cde06652e7
  | 7, 2, 12 => 0xb369e961f366416600000bfe9e9c6587cd99600000bfe9e961f3775996002ffa79f373d994b8487002ffa7a587cd9962d2e7002ffa7a587cd992a467700324bfe9e961f34b8847002ffa7a58835f36652e7002ff9621a7cd994b835700000bfe9e961f3590cf6002ffa7a587cd99394bc7002ffa7a58879f36652e7002ffa7a588cdf3664cf7002ffb369ea06587cd99700302bfe587cd994b83570031bbfeeaa7a587cd997
  | 7, 2, 13 => 0x2ffa7a587cd994b8217002ffa7a587cd994b835700000c6effa7a587cd996002ffa52587cd994b8357002ffa7a587cd9951c677bfe9e961f3729994b8a98002ffa7a588e5f35912e7002ffa7a587cd99478fc7002ffa7a587cda66652e7002ffa7a587cd994b8487002ff9d2587cd994b8357002ffa7a587cd993f0f97002ffa7a1a7cd994b8487002ffbaa9e961994b8677002ffa7a586652e19c167002ffbde9e961f36092e7
  | 7, 2, 14 => 0xbfe9e961f36653f6002ffa7a587cd994b8cf700000bfe587cd644b8356002ffb369e961f3664167002ffa7a588a9f375d2e7002ffa7a747cd994b8487002ff962337cd994b835700321bfe9e961f35912e7caeffa7a587cd994b86780031bbfe9e961f3665647002ffa7a587cd994b90f7002ffa7a92961f36652e7002ffa7a587cda44b848700000bfee7961f36652e6c6effa7a587cd994b8a98002ffa7a33879f36652e7
  | 7, 2, 15 => 0xbfe9e961f36b1994b8a9800000bfe9e7cd644b8486002ffa7a587cdcf664fc7002ffa7a587cd775912e7002ffa7a58665644b8677002ffa7a337cd994b8487002ffb769e961f3664cf7002ffa7a587cd994b90c700000bfe9e961994b8676002ffa7a6b961f36652e7bfe9e961f36652e2a4a4800331bfe9e961f34b884700309bfe9e961f3664a97002ffa7a947cd994b8487002ffa7a587cd99394677002ffbaacda7a587cd997
  | 7, 3, 0 => 0x2ffa7a587cdd74b88470031bbfe9e961f3781997bfecda7a587cd994b8a98002ffa7a587cd990d42a700000bfecda7a587cd99600000bfebea7a587cd996bfe9e961f3665864b8a980029e961f36652e210167002ffa7a587cdbd5912e70032bbfe9e961f3664cf7002ffa7a587cd5a4b884700328bfe9e961f36652e7002ffa7a58869f3664fc7002ffa7a588e5f3664a97002ffbde9e961f3664cf7bfe9e962497cd994b8a98
  | 7, 3, 1 => 0x2ffa7a587cd995dca97002ffb76587cd994b8357caeffa7a588e5f36652e8002ffa7a94961f3664fc7002ffa7a587cd2e2a4847002ffa7a587cdc86652e7002ffa7a587cd9933cc67002ffa7a63961f36652e7002ffa7a74961f3664fc7002ffa7a5881df3664cf7002ffa7a587cdcb6652e70029e961f36652e3f0167002ffb9e587cde06652e7002ffb369e961f3665647002ffa7a58855f36652e700000bfe587cd992a4356
  | 7, 3, 2 => 0x2ffa7a8f961f34b884700000bfe9e961f3590fc6002ffa7a587cd994b8047002ffa7a587cd994b9157002ffa7a81961f3665077002ffbde587cd994b8357002ffa7a588cdf3664fc70031bbfe9e961f36658b7002ffa7a588e5f3664e57002ff961f3675994b8357002ffa7a587cd994b8f670032fbfe9e961f36652e7002ffa7a58781994b8677002ffa7a588a9f36652e700000bfebba7a587cd99600000bfe9e7cd992a4486
  | 7, 3, 3 => 0x31bbfe9e961f3664357002ffb369e961f3781997002ffa7a587cd644b91e70029e961f36652e058137002ffa7a587cd995492e7002ffa7a587cd994b8437002ffbde9e7cd994b848700000bfe587cd993943560031bbfe9e961f3664487002ffb769e961f366515700000bfedd961f35dd2e6002ffbbacda7a587cd9970032bbfe587cd994b8357002ffb769e7cd994b8487002ffb5e9e961f36652e7002ffa7a587cd994b8177
  | 7, 3, 4 => 0x334bfe9e961f36652e70031bbfe9e961f3664cf7002ffa7a587cd994b884700000bfe9e7cd99394486002ffa7a587cdca664cf7002ffa7a587cd995dce5700324a7a587cd994b8167002ffa7a587cd2e2107b7002ffa7a587cd2e210807002ffa7a587cd994fc487002ffa7a587cd2e394847002ff961f36652e0d42a70031bbfe9e961f36650f70032bbfe9e7cd994b8487002ffb6e9e961f36652e7002ffa7a587cd994b8327
  | 7, 3, 5 => 0x2ffa7a587cdcf5912e7002ffa7a58829f36652e7002ffa7a58939f36652e7002ffa7a586652e43c677002ffa7a5880df3664a9700310bfe9e961f36652e7002ffa7a586652e19c35700000c6effa7a58664676002ffa7a587cd994b8fc7002ffbd29e961f36652e7002ffa7a587cd99394dd7002ffa7a58699994b8677002ffa7a586652e19c487002ffa7a587cd993f0b87002ffa79f36652e1204770029e961f3665334b8167
  | 7, 3, 6 => 0x2ffb369e961f3664217002ffb369e961f3664357002ffbd29ea51f36652e7002ffbde9e961f3664fc7002ffa7a58869f35912e7002ffa7a58925f3664cf7002ffb369e961f3664487002ffa7a587cd2e210677002ffa7a587cd99478a97cdaffa7a587cd994b8a980029e961f36652e058147002ffa7a747cd994b8fc7002ffa7a587cd994b89d7002ffa7a586652e33c677002ffa7a587cd992a4a07002ffb769e961f3664fc7
  | 7, 3, 7 => 0x2ffa7a74961f35912e700000bfe9e961f3665076002ffb369e961f3664cf700000bfe9e961f35c52e6002ff961f36652e0d42e7002ffa7a587cdc66652e700336bfeea961f36652e700000bfe9e9622f7cd2e6002ffaba9e961f36652e7002ffa7a587cd99618cf70031bbfe587cd994b8357002ffb369e961f36650f70032bbfe9e961f3664fc7002ff961f3729994b835700331a7a587cd994b8167002ffa7a587cd994b88d7
  | 7, 3, 8 => 0x2ffa7a587cd994cd2e7002ffa7a588cdf35912e70032dbfe9e961f36652e7002ffa7a587cd99478e5700000bfe9e961f333c84600324bfe9e961f36652e70029e961f36655a4b8167002ffa7a587cdcf664a97002ffa7a587cd99590c770031bbfe9e7cd994b848700000bfecda7a58664676002ffa7a94961f35912e7002ffa7a5885df36652e7002ffa79f3729994b848700000bfe9e961f3664c76002ffa7a587cd994b8137
  | 7, 3, 9 => 0x2ffa7a497cd994b84870029e961f36652e2a4167002ffa7a587cd994b8457002ffb0a9ea52587cd997002ff961f3665864b8357002ffa7a587cd994b923700000bfe9e962335692e6002ffa7a587cd2e210787002ffa7a587cd994b86170029e961f375d994b8167002ffbaa9e961cf6652e7002ffa79f36653f4b8487002ff962497cd994b8357002ffa7a58869f3664a97bfe9ea06587cd994b8a98002ffa7a587cd994b81c7
  | 7, 3, 10 => 0x2ffa7a587cd994b805700000a7a587cd99058106002ffa7a97961f36652e7002ffa7a94961f3664a970031bbfe9e961f3664847002ffa7a587cd645852e70031ba7a587cd994b91e7002ffa79f36652e12042700000bfe9e961f3664c26002ffa7a6d962397cd997002ffb36587cd994b90f7002ffa7a588bdf37812e7002ffa7a587cd994b8147002ffa7a74961f3664a97002ffb36587cd994b8357002ffa7a588e5f34b8847
  | 7, 3, 11 => 0xbfe9e961f36640960031bbfe9e961f3664fc7002ffa7a588cdf3664a97002ffa7a587cd994b8af7002ffb369e7cd994b8487002ffa7a587cdc16652e700331bfe9e961f36652e700000bfe587cd2e210356002ffa7a587cdca664fc7002ffa7a6a961f3664e57002ffa7a58949f36652e70029ea3e587cd994b8167002ffa7a587cd992a4967002ffa79f3665864b8487002ffa7a587cd994b8b47002ffa7a587cdcf664e57
  | 7, 3, 12 => 0x29e961f36652e39416700000bfe9ea39f36652e600000bfe9e7cd2e210486002ffa7a587cd774b8847002ffa7a586652e2106770029e961f57cd994b8167002ffbaa9e962336652e7002ffa7a587cd994b83c7bfeeaa7a587cd994b8a98002ffa7a587cd9933ccc7bfe9e961f36652e2a41680031bbfe9e9624e7cd99700000bfee5a7a586652e6002ffa7a587cdb7664e5700000bfe9e961f3590a96002ffa7a58869f3664e57
  | 7, 3, 13 => 0xcc6ffa79f35912e6002ffa969e961f36652e7002ffb0a9e961f36652e7002ffa7a587cdd76652e7002ffa7a58925f3664fc7002ffa7a94961f3664e5700336bfe9e961f3664cf7002ffa7a587cddf6652e7002ffbde9e961f35912e7002ffa7a588b1f36652e7002ffa7a586652e3f0677002ffa7a74961f3664e57002ffa7a587cd99058107002ffa7a587cd995692e7002ffa7a587cd994b8517002ffb769e961f35912e7
  | 7, 3, 14 => 0x2ffb369e961f3664fc7002ffafa9e961f3664fc7002ffa7a8f7cdcf6652e7002ffa7a587cd994b8a97002ffa7a817cd995912e7002ffa7a587cdc3665777002ffa7a587cd995592e7002ffa7a587cd99618fc700000bfe9e961f3590e56002ffa7a588cdf3664e57002ffb369e961f366484700000bfe9e961f354884600000bfe9e961e96652e600000bfed9a7a587cd2e60032bbfe9e961f35912e7002ffa7a588b5f36652e7
  | 7, 3, 15 => 0x2ffbde9e961f3664a97002ffa7a8e7cde06652e7002ffa7a588cdf34b8cf7002ffb8a9e961f36652e7002ffa7a587cd992a49a700000bfe9e961f33f0846002ffa7a8f961f36652e7002ffb769e961f3664a9700000bfe9e961f36641060032dc6effa7a587cd997002ffa7a587cd9933cc7700324c6effa7a587cd9970029e961f36652e19c167002ffa7a587cde76652e7bfe9e961f3665644b8a98002ffa7a58781cf6652e7
  | 7, 4, 0 => 0x2ffa7a587cd2e47884700312bfe9e961f3664e57002ffa7a587d5f36652e7002ffa7a587ddf36652e7002ffa7a587cd994b918700324bfe9e961994b8677002ffa7a587cd994b8bc70032bbfe9e961f3664a97002ffa7a5884df375d997002ffa7a81961f3664cf7002ffa7a587cd995fd2e700303bfe9e7cd994b8487002ffa7a587cd99568c6700336bfe587cd994b8357002ffa7a587e9f36652e7002ffa7a587cd9951d2e7
  | 7, 4, 1 => 0x2ffa7a587cdca5912e7002ffa7a587cd9933cc27002ffb769e961f3664e5700331bfef7a79f36652e700000bfeea961d76652e600331c6effa7a587cd997bfe9e961f3781994b8a98002ffa7a587cd994b927700000a7a587cd9933c166002ffa7a587cd994b87b7002ffa7a587cd994b8807002ffa7a586652e19c61700336bfe9e7cd994b84870032bbfeeaa7a586652e7002ffa7a587cd994b8e5700335bfe9e961f36652e7
  | 7, 4, 2 => 0x2ffa06587cd994b8357002ffa7a58841f36652e70032bbfe9e961f3664e570029e962397cd994b8167002ffa7a587cd994b925700000bfe9a961f36652e6002ffa7a587cd994b85e70033cbfe9e961f36652e7002ffa7a66961f36652e7002ffbde9e961f3664e57002ffa7a58859f36652e70031bbfe9e961f35912e700000bfe9e961f36092e6002ff961f36652e0d430700324bfecda7a587cd997002ffa7a587cda46652e7
  | 7, 4, 3 => 0x31bbfe9e961f375d99700000bfe9e961f363d2e6002ffa7a58869f34b8847002ffa7a587cd994b8197002ffa7a58899f35912e7002ffa7a60961f34b8847002ffa7a587f5f34b8847002ffa7a72961f36652e7002ffbaa9e961f3664cf7002ffa7a587cd994b867700000bfe9e961f36658b60031bbfe9e961f36655a7002ffa7a587cd9933c16700331bfe9e961994b8677002ffa7a85961f36652e7002ffa7a587cdcf4b8847
  | 7, 4, 4 => 0x2ffa7a587cdc0664fc700000bfe9e961f36642160032bbfe9e961f3665257002ffa7a586655a4b8677bfe9e961f3729994b8728002ffa7a587cdca664a9700000cae9e961e06652e6bfe9e961f36652e2a448800336bfe9e961f3664fc7002ffa7a587cd99394c67002ffa7a58925f35912e7002ffa7a587cdcf664dd7002ffa7a817cd994b848700000961f36652e0d4166
  | 8, 0, 0 => 0xbfef7a7a587cd994b9effb769e961f36652e7002ffa7a587cd992a5800bfe9e961f35912e6bfe9e962337cd994b9effa7a94961f36652e7bfe9e9d2587cd994b9effa7a58869f36652e7bfe9e961f373d994b9effa7a587cd994b91e7002ffa7a587cd993f1800bfe9e7cd994b8486bfe9e961f3665774b9c00bfe587cd994b8356bfe9e962397cd994b9c00bfe9e961f3664cf6
  | 8, 0, 1 => 0xbfe9e961f3781994b9effa7a587cd995912e7002ffa7a587cd994b9affbaa9e961f36652e7bfe9e961f36652e059c00a7a587cd994b8166bfe9ea06587cd994b9f36bfe9e961f36652e7002ffa7a587cd2e211affb369e961f36652e7bfe9e961f3665864b9effa7a58925f36652e7c6effa7a587cd994b9effa7a587cdca6652e7002ffa7a587cd99395b2bbfe9e961f36652e7
  | 8, 0, 2 => 0xbfe9e961f36652e395effa7a8f961f36652e7bfe9e961f36652e2a5effa7a587cdd76652e7bfe9e961f36655a4b9f31bfe9e961f36652e7c92ffa7a587cd994b9effa7a587cd994b8fc7bfe9e961f36652e211c00bfecda7a587cd996002ffa7a586652e19daffa7a587cd994b8cf7bfe9e961f36652e43deffa7a587cd994b83570031bbfe9e961f3665affa7a587cd994b8487
  | 8, 0, 3 => 0x2ffa7a587cd994b8677
  | 9, 0, 0 => 0xbfe9e961f36652e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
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
  | 0, 0 => 0xcc0e301400000303380640000fc3c31f00c0003f00fc03e0000003fff0007c000000003ffff0000000001ce680000000038c65
  | 0, 1 => 0xe00001ce0000000cc00701a00000303000e600003f3f3ffc670000fccffe3f9400007ffff8c7f00001cccde31940000700038c60
  | 0, 2 => 0x3ff000000007c0003fffffffff0000fffff1ce680003ffffc00000000fc000fff8000000ff03fc1f000003c3ce0ff000038ccc8739a
  | 0, 3 => 0xe301401c0000038064fc0ffc3c31f00ff03c000007c03fffffc03f00f83fffc00003ffffffff0000000f800ffc0fffc001f
  | 0, 4 => 0x3800000000e63fffc00003ffe7fc7f00000ff19ffffc000038fe51fff00000e31fc71cc733378c651c7300000e31947000000038c60
  | 0, 5 => 0x3fc0ff07c000000003fc1f03f003c3ce0ff00fc00000383fce38ce33321ce6b8e3000000739ae000000001ce00000000000701a
  | 0, 6 => 0xfffffffff00003fffc0ffffffffffff00000ffffffffc00003ffe0ffff000001ce6bfffc000000000fc00fc000fff83f00000003ffe0
  | 0, 7 => 0x38c033320006871cc033378c6500731cccde319401cc033340005000f003c30000c0ffc0fffc001f03ff0003f00003fffffffffffff
  | 0, 8 => 0x3ff00000000000fc00fffc001c000003fff000000fc00fff0001f000003fc00007c0fc00f0f0001ce38c033321ce680e338ccc8739a
  | 0, 9 => 0xfc0003ffffff807ffc0ffff8c7fffff03fff1f07c0ffffffffffff03fffc000fff800ffc7ffff8c7f03ff03fffe31fc0ffc0fffc001f
  | 0, 10 => 0x1c731c00d00183ffffffffc7c1ffffffffff0007ff03ff000c7c03fffffc00300f83f03ff0f0c7c03fc0ffc00300003fffc0ffffffff
  | 0, 11 => 0x3f003c3ce0ff00fc0000f003e0e38ce00321ce6b8e338ccc8739ae38ce003200e0071cc7333400651c731c00de319471cc733378c65
  | 0, 12 => 0xfffffc03f00f83fffff000003e0ffff00000000000003ffffc00000000fc03f00003f003f0003ffe0fc00fc00000f800fc0000f383fc
  | 0, 13 => 0xfffffc03fffffc0003f00fffc1ffffffc03fe3f97fffffffffffffffff03fc0ff07ffffff33ff8fe5fffffffff00ffffffff00ff8fe5
  | 0, 14 => 0x1c731c0cd0318471cc733340c051c0f1c3c30300c71cc703078c651c031cccde3194700c703040c01fffffffff00ffff003fff0003ff
  | 0, 15 => 0xfc00fc3c01f00ff033f0c087c02fc00fc0001f000000000f03fc1f0000003c01f00f8e3380c08739ae00ce33321ce6b803380c087002
  | 1, 0 => 0xfc0ffcfcfff19ff03fffffc7c1ffc0ffc3c3ff19ff03ff0f0c7c03fc0ffc0001f003f03c000000000fc00fc3c31f0000003f0f0c0000
  | 1, 1 => 0xfc7ffcfcf1f01ffffff0ffc7c03fffffc3c3ffffc0fc3f0f0f83fcfc7ffc3c3ff19ffffff0f0c7c1ffc0ffffffffffff03c0f0f383fc
  | 1, 2 => 0x3f003c3ce01f001c0030338064000000000e01800000030038004fffffc3ff1ff8c0fc000ff07fe3fffffffff1f07fffc3ff0f07c1c
  | 1, 3 => 0x1c001ccc0e319471c0730338c641c001c000e318001c0033338c65000003fc0e307c0000033038c05000000000e30000fc0030f383e4
  | 1, 4 => 0x1c731c000e318071cc033038c051c7300c0ce019071cc0000000001c001cccde31800000733378c0500701cccde01900000733340000
  | 1, 5 => 0x1c73fffffffffc71cf8ccc8739a1c73fcfcfff19c71cff33ff8fe51c731ffffe31fc71cc73337ffff1c731cccde319471cc733340000
  | 1, 6 => 0x1f8c1f332e31e871fc73f3f8c671fff1ccffe3197fffc73337ffffe38c1cccd1ce6bf1fc73337fc67ffff1cccde3f947ffc733378c7f
  | 1, 7 => 0xfc0ff01f81f383c3bf066fffffffffe3ffffffff33ff8fe5fc00fc000e3f838e33833cb8f85fc7ffcccfe31947ffc7ffff8c7f
  | 1, 8 => 0xe0000000c000001800000000000003fffff3fffffe7fffffffffff1fff1fff3f3ffc67fc00fc000ff183f03ff3f0ffc07
  | 1, 9 => 0x3800303000e600e00000000380038003000000600e0000000000000000303000e0000000c0c000180000030300000000000c0000398
  | 1, 10 => 0x3f00003c00f8000000000003e0e38ce303200e600ffc0fffc039f03f003c3c00e700e300ccc8039ae38c030301ce680e038ccc8739a
  | 1, 11 => 0x33000000000000c00070180000000001c0007e0c7c3c40f99ffffff03f00fe00fc00f0f003fc03f00303c00fe00e000c0c003f8
  | 1, 12 => 0xe38c033001ce6800038ccc8739a0000033001c06800000000070000000030000006000000000000000000033001c00000000cc000018
  | 1, 13 => 0x380030301ce60000000000738000000000000e0071cc7cc34707ae00ce33021c0680ffc0fffc701f000003fc01c07c0e300ccc8701a
  | 1, 14 => 0xe000000e0000038000000000380033301ce680e000cc00701a03800303000e6000000ccc0701a03800333000e6000000cc00739a
  | 1, 15 => 0xe38ce00321ce038e3380000739ae000e33321ce6b8003800007380e000000001c0038000000000380e00000000000000003800007000
  | 2, 0 => 0xe380e30301ce638e03800007380e3800303000e6380038c0c073800380e303000e6380038c0007398e073e0ccd1ce17803380c087382
  | 2, 1 => 0xe3332000000000000000000e380e33301ce6b80038cc00739ae000e00001ce0380000cc00701ae000e33001ce0000038cc00701a
  | 2, 2 => 0x33001c06800038ccc870000380e333200e600e000c0c003980000e333200e0000038ccc800181c73e3332e319400038ccc8739a
  | 2, 3 => 0xe38c000001ce6b8e30000000000e000e33321ce6b8e038ccc87398e000e33321ce0380038000073800380e33321ce6800038ccc8701a
  | 2, 4 => 0xe38ce00001ce038e300ccc0739ae38c033001c06b8e30000007000e38c0303000e638e30000000380e38c03000000638e30733378c65
  | 2, 5 => 0xe38ce3fff1ce7f8e338ccc8739ae38ce33321ce038e338ccc8701ae38ce333200e638e338ccc80000e38ce33001ce6b8e338c0c07398
  | 2, 6 => 0xffffe33321ce6bfe3f8ccc87f9bffffe33321cfeb8fff8ccc8739fe38cffffffffff8e33ffffc739ae38cff3f31fe6f8e33fccfc73fa
  | 2, 7 => 0xe3ffe3fff1ce7f8fff8ccc8739ae38ce3fff1ce6b8e338ffc8739fe3fce3f3e1ce7b8e3f8cfcc739be3ffe333f1ce6bffff8cccbffff
  | 2, 8 => 0xffffff33f1cfebffff8ccc8739ae38cff33f1ce6bfe33fccc873fafffffc03f1cf83f003f000073e0e3fce333e1cfebfe3ffcccc739a
  | 2, 9 => 0xff8cff3321fe6bf03ff0f0c7f83fc00fc0001fe038e338cfc87f9bfc0fff3c31f06c00000ff007c1f0000033c01f06fffffffffc73ff
  | 2, 10 => 0x3c000006000000f0000000000000000e0003fffffcffc7ffbfffffffff1fe7ffe3ffcfcc7f9bff8fe33321ce6b8e33fcfcc739a
  | 2, 11 => 0xe000f0c3839c03800303000e600e000f0c00398fc0fffc03e007000000f003801c000003000000600000000000000
  | 2, 12 => 0x3f000000e0ff00003f0003ffe0000003c3ce0ff000000000383e000000000000e000000000000380000000000000000000000000380
  | 2, 13 => 0x38000000e0f800e000c0c00398000003030e0f800e000c0c00398000003000e0fe001c00303383e4000f003c3e0f8c0fc0000f383e0
  | 2, 14 => 0x3c3c000000000000000000038003c30e0ff000000f00383fc000000000e0f8000000f00383e0038003030e0fe00e000c0c00398
  | 2, 15 => 0x3c3ce00700fc00f0f003f8038003c3c00e600e000c0c00398000003c3c00e0000000f0f00018007003c3ce0193f03c0f0f07c03
  | 3, 0 => 0x3f0fc3c31f00c0fc0000000000000003c3ce0ff00e000f0f383f8038003c3c00e6000000f0f383e0000003c3c00e0000000000383e0
  | 3, 1 => 0x3f000000e0f800fc000000038003f003c00e00700fc00c0f003f803f00303000e600fc000000038003f003000000600fc0030338064
  | 3, 2 => 0x3f003c3ce00700fc00f0f0039803f003c3c00e000fc00f0f0001803f003c3c000000fc00f00383fc03f003030e0fe00fc00c0c00398
  | 3, 3 => 0x3f303cfde0ff40ffc0f0ff83fcffff03c3cffffc0ffc0f0f383ff03f0fffffffffc0fc00ffff83ff03f003c3ce0ff00fc00f0f383e0
  | 3, 4 => 0x1c731fccde31f7ffffff0ff83fcffffffc3f00f800ffc0ffff83ff03ff03c3ce0ff00fc00ffff83fc03f003ffce0ffc0ff00fcfb83fe
  | 3, 5 => 0x3f00fc07800000cc00701a000003f001c0687fcc7f3f78ffd1ff31cccde319471cc7f3f78c651c731cccde3f940fc00f3f38ffd
  | 3, 6 => 0x3f003f3cfcff80fc00f0f383fc03f0033001c0680fc00fcf383fc000003f3c1c06b8e338fccbf39ee38ce33321ce6b8e338fcc8739a
  | 3, 7 => 0xe3f0e00001ce0380038f0f07380e38ce3332fcfeb8e338ccc8739ae38ce33321ce6b800380003f3e0e000e00001ce038003800007380
  | 3, 8 => 0xe3fce33321ce6b8ff000000000003f0e3f3ee0ff00fc00f0f383fce38ce3f3e1ce6b8e338ccc8739a0000e3f3e000038fc38f0f3f3fc
  | 3, 9 => 0xff0000000000007000000000000000000000000007000000000000000038ff38fcfbf3fee3fce3f3e1ce6b8ff00f0f383fc
  | 3, 10 => 0x3fc0000000000000000000000003c00ff07000000cc03fc1a0000033001c06800000cc00701a03ff0003fff000000000003fc1f
  | 3, 11 => 0x3fc0ff00000000ff03801c000003fc01c06800000cc00701a000003fc01c00000000ff000018000003fc0e3017fffc0ff0003e0
  | 3, 12 => 0x3c00e007000000cf007c1b0000033001c0680000000007000000003000000600000033038c050000fc03f00f800000000000000
  | 3, 13 => 0x3fc01c00000000ff000018000003fc00000000000f003fc1c000003300ff06800000cc00701a000000000ff0000000000007000
  | 3, 14 => 0xffff03fc0ffffffffc00003ffff0000fffffffffc00000fffffc1f000003fc0ff07c00000ff03fc00000003fc0e007000000ff00701a
  | 3, 15 => 0x1c731ffcde319471cc73337fc65fc0ffffc3ff07ff03ff0f0c7c03fc0ffffc31f00c0ffc0fffffc1f03ff03fff0007c00000fffffc1f
  | 4, 0 => 0x38003ff0ffe7c0e000c0c00398000003ff0ff07c0e000ffc003981c731ffcdff1fc71cc0ff03fc1f1c73033001c06871cc733378c65
  | 4, 1 => 0xe000e00001ce0380038ff007380e38ce3332ffe6b8e338ccc8739ae38ce33321ce6b800380003ff80e000e00001ce038003800007380
  | 4, 2 => 0xe38ce33321ce6b8e300000000000000e3ff2ff07c00000ff03fc1fe38ce3ff21ce6b8e338ccc8739a0000e3ff20000380038ff03ff9f
  | 4, 3 => 0x3f003c3ce0ff0000000003ffe0000000000e0f8000000000383e0000000000e0f838e338ffcbff9fe38ce3ff21ce6b8e300ff03fc1f
  | 4, 4 => 0x3ffc0000000000ff03ffff000003fc0ff07c00000000383e0000003fc0ff07c00000ff0383e003f003c3cffff00fc00f0f383fc
  | 4, 5 => 0x3f003c3ce0ff00fc00ccc0739a03f0000000000000000fff3fc1f000003fc0ff07c0fc00fff383fc03f003c3ce0ff00e000fff0739a
  | 4, 6 => 0xe3fce3ffefffff8ff38ccc8739ae38ce3ffe1ce6b800380003ffe003f003ffcffffc0fc00fff383fc03f003ffc000000fc00ff03fc1f
  | 4, 7 => 0xe000fc0001ce0380038000073800000fc0001c0000003f000003801c00fc000e31800ffff0000001f0000fc000000000000000000000
  | 4, 8 => 0xfc000ff0038003f0003f3e0e000fc0001ce000003f000383e00000fc00000e0000000000383e0000000000e0f83f003f000073e0
  | 4, 9 => 0xfc0000000e0f83f003800007380fc00000001c003f000000000380fc001c000e3183f0000fffc001ffc0000000000000003f0003ffe0
  | 4, 10 => 0xfc00fc000ff003f003f000383e0fc00fc0001ce03f003f00007000fc00fc00000e03f003f00000000fc0000000fff83f00000003fc00
  | 4, 11 => 0xfc0ffc000fff83fffff00ffffe00000fc03f00003f03ff000fffe0fffffc000ffffff03ff0003ffe3fc00fffffffffff003f0003ffe0
  | 4, 12 => 0xff3001c06bfe03fc0c3fff8ff800303000e600e03fc0c00398fc73fcccdfff97f1cc733378c651c73fcccde3197f03ff0f0fffe3
  | 4, 13 => 0xfc00ff332fff83f003f0003ffe0e38cff3321ce6b8e338ccc8739a0000ff33200003f003fcc03fffafc00fc000fff83f0000cc00701a
  | 4, 14 => 0xffc3c00003f003ff003fffcfc00fc000fff83fe33fcccbfffaff8cff3321ce6bfe33f0003ffe0ff8ce33321ce6bfe30000000000
  | 4, 15 => 0xfff003c3ce0ff3ffc38c0c07398fff00000000003f003ff0f3ffe0fc00fc000fff800fc3ff0f383fc03f003c3ce0ff38e03ff0f07398
  | 5, 0 => 0x3fc0ff07f8003fff00739a0000fffc000003fff3ffcfbfffefffce33321ce6b8e33ffcf8739afff0ffc3cffff3ffc3f0003ffe0
  | 5, 1 => 0xfc00fffc0ffffff003f0003ffe0fc0003fc0ff07ff0038cc00739afc000000000003f003fff03ffe0fc00fc000fff800003fff03fc1f
  | 5, 2 => 0x3c3c0000000038ccc80000000000000ffffc0000000000000fff0ffffcffffffe33fffcbffffff8ce33321ce6b8e33fffc8739a
  | 5, 3 => 0xfffff0007c0003ffffc00000000fffc0000000003ff0f000000000ff332000000003f00000000000003ffc0000000000ff000000
  | 5, 4 => 0xfffffffff00f83fffff00fc03e003fffffff0007c0ffc0fffc001f0000fffff0007c0003fffffffff0000fffff1ce680003fffff8c65
  | 5, 5 => 0x1ffffffffe31fc71cffffff8c651c731cccde31947003fffff8c600000fffffe301401c3fffff8064fc0ffffff1f00ff03ff0f0c7c03
  | 5, 6 => 0xfffff1c0000e03ffffc039803800303000e600003ffffc03800000fffff000600003ffffc0000fc7ffffffff19ffffffffff8fe5
  | 5, 7 => 0xe380fffff1ce638003ffffc7380e000e00001ce000e03ffffc739a0000fffff1c0680003ffffc00180000fffff0000000000cc00701a
  | 5, 8 => 0xe38cfc0001ce038e338ffc8739ae38c03fc01c06b8e338fcf8739ae38c03c3c00e638e338ccc8739ae38c00000000038003ffffc739a
  | 5, 9 => 0xfffffffff1cfeb8fffffffc739fe38cfffff1ce6b8e33ffffc7380e38cfffff1c06b8e33ffffc0398e38cfffff000038e33fccc8739a
  | 5, 10 => 0x3f000000000000003fffff83e00000fffff0000000000000383e00000fffffe00700003ffffc00180000fffff00003fe3fffffc7f9b
  | 5, 11 => 0xe3fcfffff1ce6b8ff38ccc8739a03f0fffffe0ff00fc3ffffc039803f0fffff000000fc00fff383fc03f003c3ce0ff00fc38ccc80398
  | 5, 12 => 0xfffff0000000000fff3fc1f000003fc0ff07c00038ccc8701a000000000000000003ffffffc000000fffff000038ff3ffffff3fe
  | 5, 13 => 0x3f000000000038e33fffffff9fe38cfffff1ce6b8e338ccc8739a1c73fffffff1fc0003ffffffc1f0000fffff1c0680003ffffc0018
  | 5, 14 => 0xfc00ffffffff83f003ffffc7380fc00fffff00003f003f0003ffe0fc00e33321ce03f00000000000003f0fffffffffc0fc00f0f383fc
  | 5, 15 => 0xffff0000000003f003ffffffffffc00fc000fff83f000000000000fff0fffffffff3fe33ffffffffaff8cfffff1ce6bfe338ccc8739a
  | 6, 0 => 0xffff00cc0e3017fffc030338064fffffc3c31f00ffffff00fc03e0ffff03fff0007ffffc00003ffffffff000001ce6bfffc000038c65
  | 6, 1 => 0xffff0000000e03fffc0c0000018ffff0000000003fffff3f3ffc67fffffccffe3f97fffc7ffff8c7fffff1cccde3197fffc700038c60
  | 6, 2 => 0xffffe333200003ffff8cc00739affffe30301ce63ffff800007380ffff033301ce6bfffc0cc00701affff000001c003fffc0c0c00398
  | 6, 3 => 0xffff03c00e0073fffffcfcc7f9bffffff33f1cfebffff8fffc739fffffe33321ce6bffff8ccc87380ffffe33321c06bffff8ccc80398
  | 6, 4 => 0xffff0000000003ffff8fcfbf3feffffe3f3e1ce6bfffc0f0f383fcffff03c3c00e63fffc0f0f00000ffff00000e0f83fffc000000000
  | 6, 5 => 0xfffffc00000003fffc0fff3ffffffffe3ff2ffe7fffff8ffc8739affff03fc0ff07ffffc0ff00701affff03fc000003fffc00003fc00
  | 6, 6 => 0xfffffffffe3197ffffffffc0000fffffffc0fffffffffff0f3fffcffffff332fffebfffffccc8739afffffc000fff83fffff00007380
  | 6, 7 => 0x3fffffffffffe0fffffffffff07ffffffffff83fcfffffffff1ce6bffffffffc7380fffffffff1c06bffffffffc0398
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8440410000000110110020000048140090000000900500120000000000000000000000009088000000000242200000000000000
  | 0, 1 => 0x611102c620000104400b08800002101024620000131511242000002c45441480000031111042000000c444410800000311110420
  | 0, 2 => 0x95000000005c0001b5551b5a800006d5546d6a00001b5551252000006d5546d6a0000125501b488000025414646a0000184440b188
  | 0, 3 => 0x811000008201410c00000200444805481401b00d201400000480325202401400d8094800000092c8252000000009000254000000017
  | 0, 4 => 0x21800000024a61b4d4000024a474c35000009211cb4c4000020a450cb5000008215c30c4311130c650c3100000821143080000020840
  | 0, 5 => 0x489549540ff27d225400002d89f25b025414e4ff096c00000292dc6184611103ce69861000000d29a61000000034a21021000000d09a
  | 0, 6 => 0x6db56d554dbdddb6d400002dadf6db500000b6b7db6d400002dadf6db500000b6b7db6d4000024a576d206d554fffa1b48000002dac8
  | 0, 7 => 0x28c022220004831cc02226084500530cccd41094014c022240005000f002830000c0928000ac0000024a0002b00001b6d5b5553ffff
  | 0, 8 => 0x2df02aab0005c0b680aaac0014024a02aab000000b540aaa00017009502a800005c0b400a0a00014638c0222234a680a318ccc8b19a
  | 0, 9 => 0x6f6a02aabb6b203bfc0aaae08574adf02aab1205c0b7dbfffdb5bf02df6ffff6d6fc0b7c3bbbd043702df02aab0005c0b7c0aaac0017
  | 0, 10 => 0x14621400d001836b7e4aaac481792df92aab0005f603e4000c4803b52a9000300902402b6050c2400900a9000300001bffc0aaaedadf
  | 0, 11 => 0x27602543c64fa09d80900f00360e38ca003234e6a8c23844c8b388a308a003200c0051cc5223400651c731400d821945188711350460
  | 0, 12 => 0xb76ab403f00d82ddaad00fc0360b76a9002b00902492bf55fd2520924ab403f00482d483f5551b7e8b520b401400d809fc0900f293fc
  | 0, 13 => 0xffffb403fb6fff6b7ed00fed9bfbf7bb403f82d96ddabf55fdb7e8b76ad956b6db22ddaaf11fd0760b76ab403f00d82ddaad00fc0360
  | 0, 14 => 0x1c631c0cd03184614c623240c05180f182c30300c70cc603060c4518031c4c543084600c603040c01b7ffb6abf00dded6d6daa500377
  | 0, 15 => 0xd805d83c01b00f603360d086c02d800d81401b001225520f02fc9f4805483c01b00f863300c08f29ac00ce13123c62b003300c086002
  | 1, 0 => 0xd80fdc7c75b08f603f60f0c6c03d80fd83c31b00f603f60f0c6c03d80fd83c31b00f603e40a0c4803d80ad83c31b002402b60f0c2400
  | 1, 1 => 0xd85fd8bcb1b01f693f60fac6c03fdbfd83c3bfb7ed6eb60f0eb6dcdc3fd83c39b11f627f60f0c6c17d80ffd7d77f6af603ed5a5dd9ab
  | 1, 2 => 0x6f006c2cc01d011c0130330064042004404c01800040030030004ff6ffc3ff1bd8dbd95b0ff06f63dadfdabeb1b05f6b436a5a06c14
  | 1, 3 => 0x1c311ccc4c319471c0731330c641c201c444c318031c4333330c6508950aec0c305c2044233030c05080008440c30009dc0930f30364
  | 1, 4 => 0x1c731cccdc319471cc633270c451c7314c8dc219471cc4222608451c621cccdc3180614c733370c2514721cccdc11904108733350420
  | 1, 5 => 0x1c737ddddef7b471cdc6666b9cd1c735cdcdcb19471ccf33770d651c731cccdc319471cc733379ced1c731cccdc319471cc733370c65
  | 1, 6 => 0x1eac1e666c31c871fc73b3f0c671e7b1ccefc3195f7dc73337deff71c61cccd75ae971dc733374c673d731cccdc399473dc733370c77
  | 1, 7 => 0x481548fc0db01f11f313c3b6066bfffbeeffc3ddefdeef33ff0f65bd20bc454c3d82ac66a33cb0f059c7b9cccfc31947bfc7bbbf0c77
  | 1, 8 => 0x21002101024e2002000c000909800000100024223fdfff3fff6f67deffdefefdb1df71ff73f3f6c67dc20dc544db183607f63f0f6c07
  | 1, 9 => 0x23802303024e608e008c0c0939823800302024a608e0008080021023002303024e200a008c0c091980200230300040086008c0409398
  | 1, 10 => 0x27602503c24fa094809405093e8a388a303224e608f7c8eaec939f23d02383824e708e308c8c8939a63842303034e688e018c4c0b398
  | 1, 11 => 0x433000800102010c400f0984000411003c220ee0cec3c49f99b7eab703f24fe09fc09e0f093fc27e02703c24fe09e809c0d093f8
  | 1, 12 => 0x6184433003ca6902118cc40f19a4084433003c26902110cc00f09a4084032003426902100880040124000433003c22002010cc00b098
  | 1, 13 => 0x6380631303ce61840184440f3882100611102ce2153995cc34f0fac08cc33023c2690b7d0eeacf09f409543b803c27d0a310cc88f09a
  | 1, 14 => 0xa100e11102ce2200038444021006384633303ce698e110cc80f29a63842323034e690a118ccc0f19a2380633302ce6186118cc40f39a
  | 1, 15 => 0xe308e11323ce23861384440f39ae100e11103ce23840384440f388e100c11003ca23840284040d388e1008000010803000384440f188
  | 2, 0 => 0xe380e31303ce638e038c4c0f398e380a303034e638c038c4c0f388a380e31302ce6386038c440f398e153e19993ce37843384c48f38a
  | 2, 1 => 0x8208e3332084020822088880000e384e33303ce6b86138cc40f39ae184e33103ce6b86130cc00f29ae100e33103ce2302138cc40f19a
  | 2, 2 => 0xc28cc33223c26b08238ccc8f188a388e33322ce628e228c8c89398a308e33322ce220a238ccc8b1988e39e33328a51608238ccc8b188
  | 2, 3 => 0xe38c8222234a6b8e32088884212e38ce33323ce6b8e238ccc8f398e308e33323ce238c238ccc8f388e38ce33323ce6b0a338ccc8f19a
  | 2, 4 => 0xe38ce33323ce6b8e338ccc8f39ae38cc33223ca6b8e330cc88f29ae38ca323234e6b8e328c8c8d39ae38c8322234a6b8e32399994632
  | 2, 5 => 0xe38ce33323ce6b8e338ccc8f39ae38ce33323ce6b8e338ccc8f39ae38ce33323ce6b8e338ccc86312e38ce33323ce6b8e338ccc8f39a
  | 2, 6 => 0xefbde3332bef7fae378ccc8fb9be7ace33323cf6b8e778ccc8f39fe38cef7767deeb8e33bddd9f7bae38ceb3723de6b8e339ccd8f3ba
  | 2, 7 => 0xe3dfe3bbb3ce7f8f7f8eeecf39fe3cee3bbb3ce6b8e778eec8f39fe3dce3b3a3ce7b8e3f8ceccf39be3cee333b3ce6bbef78cccafbdf
  | 2, 8 => 0xf7eef733f3cfebdfbbcccecf3daf3cef733f3ceebdeb3dccd8f3faf76af513f3cfa3d483d4450f3e8e7ece733e3cfebce3bcccccf39a
  | 2, 9 => 0xfb8cfb3723fe6be43fe4f4cff8bf900f91503fe23ae37acfc8ff9bd88fdb3c33f26d22552ef00fc9f48854b3c03f26fdfffdeefcf3ff
  | 2, 10 => 0x8003c006426000000f0010000000001400e4223ffbffcffcfffbfbdffbbfb3fe7fee3fecfccff9bfb8ff33b33ee6fce3becfccf79a
  | 2, 11 => 0x25414404808e408f0c3939c239023830a4e708e008f0c19398909a93c03e427002400f003909c009003800a427002400a0020014
  | 2, 12 => 0x25b025414e4ff09481b5553b7e8252025414e4fa094809505393e8252025414e4fa094808404293c82520000008090084009505193a8
  | 2, 13 => 0x27a027434e4fe09e808c0c293d8272027434e4fa08e009d0d193b825a027414e4fe095c09707393ec252f25697e4fac9d80950f393e8
  | 2, 14 => 0x24027c3c4048009000a0a0000027b027c34e4ff096c09f05393fc25b027c14e4ff094809f05393e827a027434e4fe09e809d0d393f8
  | 2, 15 => 0x2d027c3ce46f09f809f0f193f823c027c3c64ee08f008e0e09398234027c3c64ea00b009f0f191b8067027c3cc059129149f0f14923
  | 3, 0 => 0x27f04a968899509fc00a0a2025427f027c3ce4ff09f809f0f393f827e027c3ce4fe09d809f0f393e8276027c3ce4fa09d809f0f393e8
  | 3, 1 => 0x27f027c3ce4ff09fc09f0f393fc27f003c28e4b709fc09e0f293fc27f023838a4f709fc08e0e293dc27f003828a4b709fc01b0b30274
  | 3, 2 => 0x27f027c3ce4ff09fc09f0f393fc27f027c3ce4ff09fc09f0f393fc27f027c3cc0dd09fc09f0f393fc27f027c3ce4ff09fc09f0f393fc
  | 3, 3 => 0x27f327cbde4ff49fe89f0ff93fc6ff527c3cf6ffc9fd49f0f393ff27f06fd7cedff09fc09f0f393fc27f027c3ce4ff09fc09f0f393fc
  | 3, 4 => 0x1cf31fccde73f6dfeadf0ff93fcb76ab7c3f40d809ffc9faff93ff27ff27ebfe4ffc9fe89faff93fc27f527ebce4ffc9ff09f8fb93fe
  | 3, 5 => 0x409443f00fc27902510ec02f09e408443f007c268ffccff3f79ffd3ff31ecedc39d479ccff3f70d653d733dcdde7fb4bfc4bf3f39ffd
  | 3, 6 => 0x67f467f3cfcff99fd09f8f3d3fe67f443b28bcb789fc19fcf3b3fc42c467f3c7c6eb8e738fccbf39ee39ce3b32bce7b8e338fcc9f39a
  | 3, 7 => 0xe7f0e3938bcf738d039f4f1f3a8e7ace7736fcfeb9eb38cccaf3dae38ce77367ceeb948395453f3e8e520e1110bcf23840395451f3a8
  | 3, 8 => 0xe7fce3b3abcf7b9ff20a8aa4256a7f8e7f3eecff29fe29f8fb93fce3cce7f3e7ceeb8f338ece8f39a8248e7f3e484839fc39f4f3f3fc
  | 3, 9 => 0x480049540ff221200104402f88848000000092001000125501f488000049540490039ff39fcfbf3fee7fce7f3efcffb9ff29f8fbd3fe
  | 3, 10 => 0x4bfc04900000000aa00000048904bd40ff27122112dd03fc9a488443300be26902112dd01f49a4a4a4956bff221225525503fc9f
  | 3, 11 => 0x48004bfc0ff22002412ff03b49c40844bfc07d26902110ee00f09a40004bfc07d22002012ff01b49808114bfc0cb01494812ff012640
  | 3, 12 => 0x489503e80f627d22552ef02fc9f489543b80be27d22550ee02f89f489503a80b627d22542bb034c17489526a94924dd22540aa024817
  | 3, 13 => 0x48954bfc0ff27d22552ff03fc9f48954bfc0db05d22552ff03fc9f48954bfc0ff27d22552ff03fc9f48954bfc0ff27d22552ff03fc9f
  | 3, 14 => 0x6db54bfc0ffb7db6d40aa02dadf48956ffd4ff6fd22552ff03fc9f48954bfc0ff27d22552ff03fc9f48954bfc0ff27d22552ff03fc9f
  | 3, 15 => 0x1c735ffcdcb19571cd77737fcedd89fdbfc3ff27f627f6af0e6c17d80fdbfc35b00d2b7d2ffaffc9f4adf02aab9205d2b7d2ffaffc9f
  | 4, 0 => 0x6b956bff0ffe7dae548eac2db9f4a956bff0ff67c8e01affc1b7985cf75ffcdff3fd73dd6ff27fcdf5cf753b89be37d73dc7bb374c77
  | 4, 1 => 0xe995e3b90bee7f8403aff41f788eb8ceb772ffe6bae338cccafb9ae38ceb7727de6ba403a5543ff88e900e1110bee238403a5541f788
  | 4, 2 => 0xeb9de3bb2bee7fae760aa8a4a17ca9debff2ff67f2a772ff8bfc9fe38cebff27de6b8e338eec8f39a8208ebff249403a657aff43ff9f
  | 4, 3 => 0x27f06fd7cedff1b481b5553ffe86d206d554fffa1b48095053dbe825206d554edfa3ae77affcbff9feb9debff2ffe7fae772ff8bfe9f
  | 4, 4 => 0x2406fffc49481b6d5bff53ffff6db54bfc0ffb7db6d49fa53dbff48956ffd4ff6fc9481bff53b7e86ff06fd7cffff1bfc09f0f3dbfc
  | 4, 5 => 0x6ff527ebcf6ffdbfd58eee2fbdf6ff502aa89295d2b55bfff3fdbf4ad54bfe8ff27c9fc1bfff3b7fc27f027ebce4ff18f11bfff1f7ba
  | 4, 6 => 0xeffdefffefffffbff78eeeafbdfe3ccefffe7deebb483b5553ffe86ff56fffcffffdbfd5bfff3ffff6ff56fffcdbdddbfd52ffa3fedf
  | 4, 7 => 0xf100fd5547dea3c403c4440f388d000fd5547d6a2c403f5551b7a89c20fd554cb5824257f555125379000fd554494824002400000000
  | 4, 8 => 0xd800fd554ff6a3d483f5553f7e8f520fd554fdfa2d483f5553b7e8b520fd554edfa2d483f5553b7e8b520b5414e4fa3d483f5551f7e8
  | 4, 9 => 0xfd20b5414f6fa3f483c4442fbc8fd20d1100beb23f482c4042dbc8fd209c444d3983f482400024a40fd209000092903f483f5553ffe8
  | 4, 10 => 0xfd20fd554fffa3f483f5553ffe8fd20fd554fffa3f483f5553ffe8fd20fd554fffa3f483f55536f60fd20fd554fffa3f48365503fec8
  | 4, 11 => 0xfd2ffd7d7fffaffdabf55ffffe8924afd57f49483f4abf555fffe8fdb5fd554ffffff497f5553ffebfd20fd554fffa3f483f5553ffe8
  | 4, 12 => 0xd084ff7547d6ebfe83fd5d3fff8ffa0b3030b6f62ce03fd5d1b7b8fd73fddddfffb7f5ce733374e659c73fddddcb597f4bff5f5fffeb
  | 4, 13 => 0xff28ff776fffa3fca3fdddbffe8f38cff7767deebce33cccc8f39a9208ff77649483f693fdd53fffafda4ff754fffebf6934cc02fada
  | 4, 14 => 0x9240ffd7c49483f6c3ff553fffcfdb0ffd54ffff3feb3fdddbfffaffacff776fffebfeb3fdddbfffaffacf3332bef6bfeb24888a4a52
  | 4, 15 => 0xfff0b7c3cf6ff3ffc3ce4e2fbdcfff09282892953fd83ff5f3ffe8ff60ffd7cfffa2dfc3ff5f3b7fcb7f0b7c3ce4ff3cf03ff5f1f7b8
  | 5, 0 => 0xd895dbfc0ff27fc613fff51f7ba9000fffd449483fff3ffdfbfffefffcf3b3abef7bcf33ffdf9f7bafff0ffd7cffff3ffc3ff5f3fffc
  | 5, 1 => 0xfdb5fffd4ffffff6d7fff53fffffdb5dbfc0ffb7ff6d7cee42fbdffdb592a809295ff483fff53ffe8fd20fffd4fffa36257fff53fdbf
  | 5, 2 => 0x924ab7ebf40482492bceeec2100924a92aab24222492a4aaac0000fff5ffffcffffffef7fffdbffffffbdf3bb2bef7fce33fffd9f7ba
  | 5, 3 => 0x924afffff49482492bffffd2520924afffff49482492bffffd2520924afffff49482492bffffd2520924afffff49482492b6ffad2400
  | 5, 4 => 0xb76afffff49d82ddaadaafc036092dffffff494de4b7e4aaac001792dffffff494de492bffffdb5a8924afffff6d6a2492bffffd2520
  | 5, 5 => 0x9efffffffcb5de79effffff2d659e7b9eeefc319679abfffff2d609a5bfffffcb49659ebfffff2564da4ffffff5b48f693f6afac6c03
  | 5, 6 => 0xd24afffff7d6a2cf2bffffdb7b8b3cab3abb24e62cd2bffffdb7a892cafffff6d6e2492bffffdb5a8de7ffffffdb59efdeffffff2f65
  | 5, 7 => 0xf3cafffff7dee3cd2bffffdf7a8f34af3bbb3ce23cf3bffffdf7bad2cefffff7d6eb4b3bffffdf5bad2cefffff594cb4b3b4eeacf09a
  | 5, 8 => 0xf3cefffff7deebcf3beffedf79af3cedbfeb7da6bcf3bdfefdf3baf3ceb7ebf74eebcf3bceeecf39af3ce92aab1084bcf3bffffdf7ba
  | 5, 9 => 0xf7eefffff7dfebcf7fffffdf7bff3cefffff7deebcf3bffffdf7baf3cefffff7deebcf3bffffdf7baf3cefffff59ccbcf3bffffdf7ba
  | 5, 10 => 0xb7fa92aab80952ddabfffffb7e8b76afffffc9d82ddaadfaff93e892dafffffed6f24b6bfffffb5bc92dafffffc94d3ef3fffffdffbb
  | 5, 11 => 0xf7feffffffdffbdffbceeeef3deb7fafffffedff2dfebfffffb7fcb7fafffffc9dd2dfebfffffb7fcb7fab7ebfe4ff2dfebceeeeb3dc
  | 5, 12 => 0xdadffffffdb4df6b7fffffffdbfdadfdbfebff27f6b7fceeeef99fdadf92aab9205f692bffffffda8da4afffffdb483dffbffffff7fe
  | 5, 13 => 0xffff92aab9295fef7ffffffffbffbdffffffffeffef7fceeeefb9fdefffffffff7ff6b7fffffffdbfdadffffffff6ff6b7fffffffdbf
  | 5, 14 => 0xff6affffffffa3fdabfffffffe8ff6afffffdbd83fdabfffffffe8ff6af3bbbbef23fdaa4aaae4a40fffffffffffffffffedfaffdbff
  | 5, 15 => 0xffff92aab9295fffffffffffffffffffffffffffffffe4aaae4a57fffafffffffff3ffbbffffffffaffeeffffffffebffbbceeeefbda
  | 6, 0 => 0xffff9aeebd395ffffe5babf4a77ffffdabeb9b95ffffedaafe4b77ffff92aab9295ffffe4aaaedadfffff92aabb6b7ffffe4aaae4a57
  | 6, 1 => 0xffffb3abbb6f7ffffe4eaaedadfffff93aabb6b7fffff7bfbf6e77ffffbeeffd3ddffffe7bbbf4e77ffff9eeefd39dffffe7bbbf4e77
  | 6, 2 => 0xfffff3bbb9ad5fffffceeeefbdffffff3bbbbef7fffffceeeefbdffffff3bbbbef7fffff4eeaefadfffffd3babbeb7ffffeceaeedbdf
  | 6, 3 => 0xffff93eabf6b7fffffeefeeffdffffff7bbfbefffffffceeeefbdffffff3bbbbef7fffffceeeefbdffffff3bbbbef7fffffceeeefbdf
  | 6, 4 => 0xffffdbfebdb95fffffdfefffbfffffff7fbffeffffffedfaffdbffffffb7ebff6ffffffedfaff4b77ffffb7ebff6ffffffedfaff4b77
  | 6, 5 => 0xfffffffffdbddfffffffffffffffffffbffbfff7fffffeffefffdfffffdbfebffb7fffff6ffaffedfffffdbfebdb95fffff6ffaffedf
  | 6, 6 => 0xfffffffffdbddffffffffff6f77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 7 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 831 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 831 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 15 816 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_831 : ∀ i, 768 ≤ i → i < 831 → wireDOK i = true := range_split wjoin_768_816 wcheck_816
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_831 : ∀ i, 0 ≤ i → i < 831 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_831
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 831 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_831 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 831 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 2 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 23 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := z4_b0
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
private theorem z5_c9 : span (Z 5) 30 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 318 → Z 5 i = true := span_ok z5_c9
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 318 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 318 → Z 5 i = true := range_split z5_m2_0 z5_m0_4
private theorem z5 : ∀ i, 0 ≤ i → i < 318 → Z 5 i = true := z5_m3_0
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
private theorem z6_c66 : span (Z 6) 11 2112 = true := by decide +kernel
private theorem z6_b66 : ∀ i, 2112 ≤ i → i < 2123 → Z 6 i = true := span_ok z6_c66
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
private theorem z6_m1_16 : ∀ i, 2048 ≤ i → i < 2123 → Z 6 i = true := range_split z6_m0_32 z6_b66
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2123 → Z 6 i = true := range_split z6_m5_0 z6_m1_16
private theorem z6 : ∀ i, 0 ≤ i → i < 2123 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 14 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1102 → Z 7 i = true := span_ok z7_c34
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1102 → Z 7 i = true := range_split z7_m0_16 z7_b34
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1102 → Z 7 i = true := range_split z7_m4_0 z7_m1_8
private theorem z7 : ∀ i, 0 ≤ i → i < 1102 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 17 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 49 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 49 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 49 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446740710683082752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740710683082752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446740710683082752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112718__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112718__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446740710683082752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446740710683082752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112718__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112718__k11

theorem PEqualNP.Outside.V_meta_112718__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112718__k11.Seven.upper, PEqualNP.Outside.V_meta_112718__k11.Seven.lower⟩
