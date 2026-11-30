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

namespace PEqualNP.Outside.V_meta_112355__k11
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
def goal_63 : Nat := 0xfffffffefefef800fffffffefefef800fffffffefefef800fffffffefefef800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (16, 17), (16, 18), (16, 20), (16, 48), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 16, 16, 16, 16, 24, 24, 24, 24, 32, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 18, 34, 11, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 40, 11, 13, 25, 41, 11, 14, 26, 42, 17, 18, 20, 48, 25, 26, 28, 56, 33, 34, 36, 40, 48]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [26427102726929, 10033163406376, 11132706955554, 9926208922123, 11132674837288, 35223430574113, 7834172137764, 7740070309900, 26418495949586, 26431768764689, 9939093430540, 35287603422256, 35214842138913, 35214590479396, 11034174755339, 26418882881548, 9926208925707, 35321929798689, 11025720553484, 7735775601675, 35227441564712, 7834172074018, 35287604531504]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 8
  | 5 => 490
  | 6 => 1649
  | 7 => 928
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdaf41a95d7947785d6b2df56af59f242aa1ea3f4681822a652af168b0a61e4b6
  | 5, 0 => 0x217134c02135358421116828210111c120e00192204d2abb1fcacef91f8eb80a1f44884e1f139f521d00ec271cf129281bb3b8d21b27e1791a85aaba19c7952519743572178391821758cf281711577c164565221523be9d14bcbe951432a9fd14064c991357a2b6132332ec12b6d5f212aa16c7122ea075110c81bc10a9052910a2d7e6105b3d3c0f9a9b160ef666ae0de1a7770d2184d80d1b3ecf0c0502460bbcbba10b8a882e0b3a715f0a54116709f5515109b8b9b608fa279f08bbb60c0889c6d107d65d66074d3b480749957c067b6c4c0653204a063affa0062591a40588b09705487f550524cb04039f32be03796e8f030086590208b0e301d15658
  | 5, 1 => 0x44599ffc434fc8494251db90419fd8d040e86c4540c48dec409b438b408c7b5c40700db6401bf17b400868933fa0d7f33f70a4233e400e993cb17c243bc9d4013bbe17263b0594c43ada66063a91d487394f41c9393d965d38ba38d0389811ca3838a92b370def8736c961f036a4583a359bf7e9356c98eb35629725353aa89b34beb5fe347a71ec3437e2803365aa76330ad20b32eb0e9032c3a1c831f33ef931cc641231caf74031bcd8622f7c393d2f196c1e2deff8082c6a77f52b718e242ac51b3d297dd494296710562882285027d74021278f2007267806a825fe81c325a8c431259c2a8e24775dce2393acae2379962623550037230374f922d30a88
  | 5, 2 => 0x6466d1c564220e7c632b9d7362dc74a362531cc861ef5f4761d76a686174c6ce61745e226132a06c60c8963d608ab4bc60030ef45ff1cbad5fd9e9c25f9b340c5e7c4aec5e56b7345d9ff92d5d810bf85cfa93435c9a741c5c846d1e5c3c012c5c10d9575b20c7135a6a6e37599af0335888473f57f0183757bccbeb5791d49a572dfe5e55fd3b79559e1a2a55488c67552097f05455d33f52ec5fb5515079bc5136d058512e625350a9d2b65055425550534e354fe9295e4fa380e84f4763954f29cdb14d27ef454d18d20b4bc625bc4bbde54e4bb6d0324ac018ca48ea7d8248dd628748bccaf1489d43b5486875044770f2ed453db3c644f547d444ed5095
  | 5, 3 => 0x87c7e36c85b0bbc8855a0dac84a151be8456606d8389c1d78382800a8292c9a5825b45ab81ceca1281ca70dc81bf243b8026b7f67ffcf2bb7f1313787e0612dc7d55e4b77c9f72bb7c53ff687b9916c77b2cee8d7b1162ab7a9a3ab879f16b8d79bc003578b615c2787959c4782b293f77de1dc277d79b6177bed80c77abfcaf76c66b177659f05b7652dfce75c9ca9874c7c550745341b573a06907729ddbaf72784c56726a278872558f15723493aa70101ca8700d18096fac6ae66eb8e92f6db2ff7f6d5a98666c3a2ddc6bf9c1306b2997a56a9aa8b56a33190d69873eaf69707a716880fbd9685f2ea467c4fbb4674e1a78668e1ced660f2b5f6558b963
  | 5, 4 => 0xa77b858ea6d8569ca6bb0a37a6834f7ca62e3942a5d05f8ca50add1fa4e351bfa4a9c512a4703be0a3dbf447a34232a3a2893d22a21a05c8a17cd8b6a0992796a051c1309f59450e9f50d3879eb739ec9e10bf209e044fdb9de2462a9da1d97e9d2f65209d0499719c02e7819bfd86389b0052de9aa4accb99fe4d2099f6a410978b25a2971db7639693872195d02e2095847ceb94d97fb1949b8fc994844710945fe02e94525d29933a69fc92e2b18092b94ea0925f668f905eac70905cb8508fe9e4878f50cdb08f1e54b98f0bad8e8e8f97fc8de25d3f8d1083f08c54094c8bcc6c4d8ad68c478ab74a9f8a150d9e899d165b898828968905837288c23689
  | 5, 5 => 0xc871df45c7a0b545c780be11c6ddece3c5e16257c5505b79c5153fa3c50eb80fc4777d2ec45106bcc3f89bf0c395c8a3c3870074c3158424c2b9356dc1fac2bcc1c6d95ec184892ec0e147c6bff60beebf7a3732be99a0debe72e73fbe14be5dbd74f29abc83f5cebc381b75bb7c5740bb17ce42ba1ee1c6b9cff67ab83b4468b7e1057cb7d063b9b7987a88b64c508ab4c57c58b4a45cfdb3cc613bb2dd0d99b206a5c8b1fa8e92b0b68054b076a921b06babbdb02940f8af500badaf4c4f97aefb8eecae5ba9deae4c19bcacc0d828ac7d7c3cab8cb1f4ab732be0ab6221a3ab27c0beaa8d2c56aa6fd7eba94ac580a905a175a8c7c35fa84ab352a7d8ed6d
  | 5, 6 => 0xeaa69d77ea60134eea5f90f0ea0121c3e9b38133e9853410e93ddfd0e92c4260e8edf69be782fc76e74ffafae727e803e6e1c0b7e6851416e5d9c9a7e58305fde579d39ee50c95cde314a647e2df7d25e25e344be1f8cf0ee17cdc71e1528627e01e0d70df7e5024df7a13bbdf39a70fdec61852de833513dd914d75dcc282c7dc4d3967db41e18ddadc81fbdacdb9ccd99bf005d7996a11d769ce4bd73cc546d725962cd715e106d5e5f376d5ddc246d5bf1e8dd5288a90d4725457d44d467ad40d697dd37ed4cdd302f7ead278efd3d266eaa4d127e511cfcf1620cef8c77cce234197cd629f71cc4cde7dcc0c35b0cb4bdb2acb04b16dcaf38a42c8c74b52
  | 5, 7 => 0xff83a14dff4b5eeffcebf0a5fcbe428afcb74de9fca74fd1fc7d9276fafc2aa9faa65650fa839bbafa1a3029f9123919f8844c2ff798fe70f69aee1ff4dd1649f4c8b208f4958c78f478dc3ef3d8d1aef3a2db0af2f2f485f2f2dc26f2db0d1df2cf4580f2b0ca33f1daad20f1b36e47f1377f62f117c66ff0b2bbacf00deebcef84dcbdef34b2f4ef2e73adeef44648eed42098ee842306ee74c28cedf6f04eedd658b8ece17079
  | 6, 0 => 0xaf843b20a857b820a450ed2098ce866096438660954448a094735c2091e2cdc088fc13e08896db0087e210f0864c5f2085625f70854beec084de90c0846951a076544d307605b53075782810749226c073d06f207034b7f06fc084b06c73e9906ac1f1606aa428206a973f7065d3d5905d132ca05b40a5504acf974049fe932049ba3aa045dd3cc041ed5b40413870c03f7a40b03e6330803dff73f0397f222038203d6032c26c1030645f902e750dd02c7c3f70291f5960276de4e02620266025e508401f6967501d1a7a201cfc98501ca443901bb348101915bcb015e878b01245a2b01050fb400d31b4700d2cec2009da5a0009c4fc8007a657e006e7ed5
  | 6, 1 => 0x1501900414d9ca7014b67c2e149c5354147ca2171456a98c144353ac143e88e213ba07fc13a0d241139bfebd13416f15133ebc01130cc59b12e4520812948a1e128c7367125c166f125299281238fa5011cf4e8511647fb01101255510f0018d10db8f9d10d8d95310c1541c10c0b8a910b4450410b0d6d4108d6dfb107ccc2b10583fa810398f910fce385e0f6adb3d0f3e842d0f1d4f220f1b2db00f0ea32e0ee4c90c0ebc62820e7613eb0e62efad0e38b01a0e1623980dff27980dd920b80d8c2bd40d8afd610d8980780d4965320d3b0df90d1c1bd70ce0e7820cb26ec30c8aade10c47e22d0bed97cd0bbcbba10b6e52590b447d0d0b3bc1bf0b38ebe6
  | 6, 2 => 0x1f5043851f1208151f01a0ae1ed5cce91eac8e6b1ea91a451e647e261e4028de1e30b3241e2da6641de9dcf51ddcb4371d5b138f1d3d16731d25ea6d1cf129281cab25791ca390a31c76a24a1c6133741c5e45b51c404ed91c37c9811b69c04a1b2ebe321a85aaba1a7543dd1a3bbaf11a30478719ffae0b19dd435619a1ae541980755219801457195ba19d191cdc0d18f7901a18dca3b618ac0f7318a57000183b6e9417febdff17a4fc3a177c84401768039c17616bc0174baffd16e7c4d316c82cb916aaaaf1169a44a5168abb4f168272041642b0ca1602441e15f978b815dd518d15caaa6215c7d8c515c787bd1575aca9154f9ea2154d1ebe1504032d
  | 6, 3 => 0x29136dc029034fd228ea49a228b2c6c828a600a2287874442875243728739c872841f54c27ff3c41279cba0a276be6b8271c0af926eca7fb26d00eb32670b70f2664087a264d853d263971db25bcaa49259485e1254a09ad2507bdf724f23b8224a57f7924775dce242390d32418bf8f241148c523f9281b23c5874923c3623923ad9a9323a8f4ed2393acae23844d18233463e322ed074d22d30a8822b8718f22a98a43227d76022253b8b02251ff68224712a0223f0fc42226ea7e22094a8b220256a921ad41212197108521282dff20ee334f20aaa0c6209e212c208757682080c80320548b492012dee1200ac8892001fb171fea49071faaa9621f94a264
  | 6, 4 => 0x339ae0f83386b1233334e2be333277b333292e07331d4d4f32931cd83246f3b83214d910321213ce31e189b7318274493146676331445117312ed4bf3124982130cf848730cbe07c30ca8a8030a56afb3093d18330843acc306914e6305ded263058c06530408269302e7d3a2f927d0e2f86c0332f085c782eef77a72ecc58342e672da42e61a2d32e5ce8c32e488faa2df5eb342d9753702d7c113b2d4998e92d15b2c82d06d4eb2cce854d2ca2a8022c80afb72c6fcbe02c1706cb2bc607db2ba593ef2ba24e932b68c1e62b51c90e2b2d316e2b1a8a432b0586a02abb43152a9e4c0a2a5e4fbe2a5da1ce2a14711329faa0ef29e98c4a297dd494293ab390
  | 6, 5 => 0x3e2197f13e1787fc3dc1e23a3d988b833d7fc27f3d5e68a43d192f863d0964093d0139a53cf125383ce31c9c3ca6a8643c9b23ae3c998df33c42916b3c32255f3bebdee63b9222443b58021d3b1828e53ae911df3ae7d0a73ad5297c3a3ec4f93a14cbfd3a01f24639c3d618399c0a6d398dcbf83983696c3963151439506fb638efa1533882791f38518c2f383c03dd381b167137f3088337f15a1e37d9a93537b7b63c37866f113763829b372dd58e372947ae370d76eb36c3ffbe36a75b373687f2d8367ff6ad3649c6393629ec0a3600bce335bd609135776c7c3575707e355c5a49355085cb353ea5f8350a92f034477e9433bb875633b1403633a554dc
  | 6, 6 => 0x479f79bd476695b34737352d4736f6234705726646b58931466710ac4656d1594620ac9d45c0774645a3a21b4573acdd456a0da9455665ca454a8f0c45178d9044f547d444de0cc844d3bb3144a9534d4471ded44461a85d444ca6ac443e6ee94419554743ce69ec43bb798643a44fc6438696ef437d7be6435bf6eb433b7a23433749574319c2e04251db9042504f2d42266d5541f6af7241e9a8c4419aab8e419002c4417e354b4158260c411f3911411328b240e4399240dc38dd40a70fbb40998d9240816ce83fc061a43fa6ae2d3f847cf53f6dc2573f6d5bb43f658c073f4d2ac13f446f073f349da03edf0a0e3ecf576d3e8a38803e62c4513e5889e9
  | 6, 7 => 0x51d9883e51d53b5d51c3ae4151b92cca51aa1af15191d923518c98525166948f51554ac750f19bae50d2440450a658f45096d81650800a0a4fc932774fa8ae874fa780704f7b00dd4f7339c94f73099e4f4763954f32cd1d4edf59054ed554144e11a42f4e0bf1d54dddbd3a4dd581524d9404604d6d785c4d5425494d4ed8184d3a61b84ce105324cbbd8de4c41a5474c1e72c64c1d44bf4b8ffcad4b86fea84b6a24814b4823bb4b1775224b1234654aef72714ae52d904ab798c44a923ef74a8e219c4a3793cc49d4a192497971f74928430f49109226490a157348dc2ce34866a60f4827a5e4481299d448092e6f47f4547f47f2a32a47e8a62f47abf32c
  | 6, 8 => 0x5d2a777a5d06d9565d017bdb5c76ef205c22b63d5be77e025b8cab0a5b6021595b419de15b2f8bbf5b2f67305abdb0d15a9fccc95a82c9205a7fbe6f5a6ee2675a6d8e545a58b6fe5a45250c599f16e6598f40cb5983aba25948ee2a592e0344592bda1e591381dd58c3bd3f57e6e1e557ada84e579e8b145782090f57701574576df88e5723efd856d28a0656bf066156b8adc25694a492566ef9fc564bdec556301aa355d8b48355d3cf2355b4877655b13bb6557a1c47555e41545545d1d3550c1dc6550abdec54d31b005448f6175415a57f53f90e2253d9e845530dcc5552f0d9d752e5fe1d52d83cd95290449e522e89ff521be2d451fdb54b51e7ed3f
  | 6, 9 => 0x6647b120662e14cb660f2b5f65c3b99765a6801c658562766581a161657d22846564cbee6558b96365342028652973c36511281264e4416864cf164964a54ffb6498cad7649790ec648dba396466d1c5641ab2e0640395506402923663a95cdc639bd41963767e4c6361f6766354f84262fb132762d7517862d0424562ab791062900cb26269df1162697a546216db62619b7ecf615ffae8615a6a8f61313ef860ccd6ee60bdcb9f60970308602ebe426023d333601c48fc5ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965fa652865f634dc05f6056255f5e014b5f278b3d5edb8c485eaeb2225e5dcc0f5e1ea9b05e1deb845dc6910e5dc0b3195d454e92
  | 6, 10 => 0x70622a806ff6330b6fde726c6fbb97076f9c06236f8047b06f0680f26ea7c7856e90cd746e769ed16e75901b6e7097bf6e67fb316e67d6a26e6652de6ddd8f946db1567c6da0bd8b6d622dac6d5a98666d36c1c66d1f1ce36d07e3fc6ce34f076cbc1b146c9066906c73f9c46c6352d66c19d4586c0345aa6be3b5806bdd55766b8e682c6b50fa1b6b0ef0bb6af087916aed17256ae811116ae617c06ae2d1656a9ec9ab6a937e0a6a7784b66a270e136a068ca269fd30a169eb9c1569e439ed69c2a685699eb8cf69441dab692ce4c4691f1f18690203f568d60ea4689c041f681207296806c50167804c4c677550d3672575146718f1a366c1ba3566bc3e34
  | 6, 11 => 0x78eaae9c78e44bd1788e6d497875334a78634ea778456df87838b88877d79b6177c9e2ae77ab4a157730f7cf771adf507713dfa7770b906e76f9ab1f76ed538b76bfe6e576aa0718767f7a39766b6d2c76603bd676178598760d33a87609313775c9ca9875c9bd8f75b1bfe5756cde63752061be750ac3d8750a9f4874c11024748df5c5740cf7b8737be1037362fa85734368da72e4e7ad72b5b260728857397284512b727e8ec5724ab4bd7237ac4e722597be7213fbba720714e97206ea507206a3bd71eaf3d271e6862171b0b9f071aeb491715b5fcd7157192271406e98711e8dc470d5fa2370d54a9770be493a7094e4687094df4c707dbe047071a95d
  | 6, 12 => 0x83b2c971833ea17783240ece82e5648582b1dc98823ef064822cd11881f8d22381e036f7818f83b58189933781831c85811c92cd8115ff0681029ce380d92cfd808bda1d8085e7d9804f83a1803226f5802683fb7fd69ac67f4d7e597f33bddd7f0bc3167eff31c87ee5a12e7ed8fabe7e820ec47e20f2177e14bd517de025977d92c6597d36d36a7d2293997ca64ce07c7ba70d7c696c817c2afac07beb928d7bd473917bb688c17bb4f0b37b86494d7b54894c7b4a4ea87af13ac27ae098ff7ac4318f7aa8afce7a4ed5db7a3223ef7a2e81887a2ddffc7a0d9b9679fd4a7279da817f79cbbf4879c8215079c6cb7879baccb27995a45379134aa078ef740f
  | 6, 13 => 0x8d50bbf48d43cbd38d1d29358d1083f08cf9fc748ce0feb48cc53a928c66b7398c22ca0a8bf8ad168bf354c18bcca44d8b7b6bd98b7127fa8b4211188b0dc3298af03ffe8aa3be528a90f3578a27aab289fc6bb889e2b31789b7e9ab8964c0c9895ab51288a54dd588659a438847cad287dc393387db9dc087be881287b7621e876e5c8d87613c02875c9fc487516d7e8733c81787252bc486f4177c86ee53f286e1e76186a9da7986707ac785b2a79685aeb48985a6dfa285972e5d8587a68e8583242f857d16f88560112c85266f5f84bd147584b5e4a384a4658f84941dc18474fd3c846abfbb84632c0e845e68fa8441b93e8402d46c83d2338383cd53da
  | 6, 14 => 0x969ade58962ced2c9629fe6695e7615d95b72b5d957c15e995771fea9569885d9567ab6f952d84f895284da59526b55494e8850394a0a44b949861fc945f04c8945ed843944c28d993e0a13b93be574b93a3241d938889679387f313936636a1932a29bb9306338592f8097f92e3794a92c656829294944c924d9c7592443288923b4d439223c7119206d98e91d02bb99193c3f39171fda3913376dd90d264a1908582799054a3699032fec590057e1c9000bee28fb924738f846af88f48c3a58f3df72d8f2baa478f1b5b5b8f123dc68ef934e88eee96fb8ee7445a8ebfe1518e9c40878e5fd7478e13a5858e03bf888defd2ca8db529bc8d827fa68d7d9de3
  | 6, 15 => 0x9f5d440c9f5933989f550afc9f4c8d889f1280a39f0a00199ec735319eb5cfe19e7a808a9e687bc49e3ad0d49e3239a79e17cbfc9dcffb299dc023059db01bae9d7d37fe9d6fc8f59d686a899cd7c86e9ccb56669cc9dd879c9d303b9c9444759c64f7779c3e1d799bf4a0bd9be5e6819b718e509b50b54e9b362e0c9b140d329b0878569af3f66e9af1a6d19aa936e49a91fdfd9a6f9d909a15892299e249eb99d686b999d51c76999166979985a9bc9975a2759970388c996f2f4d9941429c993d5a9198cd275a98681648985cb85e98594b849838bfd6981fe6559796d86c97963cf997620dce975b2ed4974135d9973574c89728d2d09716d45f970528f3
  | 6, 16 => 0xaa9cce58aa4d5ccaaa0c4fd3a9f65c2ca9f38682a9dadee4a9d900c1a9ce55c2a9c271cda9b0d389a9728335a910634ea8f75ae5a88a08e4a8860ce2a7f96cc7a7b51e29a791a954a7876473a7402b2ea719dc19a70e1893a6f02346a6d91a4fa6d8569ca6cf8c91a6c1cf20a688a08aa6402e78a60e9a5ba5e78c65a5860be7a55a74b0a533cea9a52d92a2a500f4f5a46fa7c0a4647e00a42185e1a3d3b762a34e9104a2f7c798a2ef7a07a2da9a60a2b4e32ba2893d22a2845312a243994ca1e855f9a188d53da17bc44da14033bda116c3ada109bfc6a0e6adc7a0c89a53a055e729a05598a7a04686a9a00a35f49fc4c4d59f90bdbe9f6cb7db9f676b66
  | 6, 17 => 0xb4c57c58b4b6824db429f758b41f1d39b41e81c6b415a8f4b4124c57b3ffa52cb38e569bb342a566b33b6ccfb2e55436b2d771ebb2bf1c7bb2ac420db2a22fb2b2426f8bb21d65d5b210546bb1d533d4b1acf4cfb18b9d34b184f7d2b17ffef1b13bb3ffb1290343b1072594b0b3f24bb0a4597bb09e4e83b0651da6b053bdd7b04949e8b01037e0b00776ebafe7dc87af2f7e1baef5f4e9aee7049faedd91c4aebf4213ae71654cadd15b64ad6b137ead5e3b4dad0ef62bacf202e9accb79afacc5852fac905595abe6bf91aba6a522aba5be20aba085baab68eedfab6263abab3a9b2aab32ee62ab2d3a89ab0c0567aaef81dbaaceac6baac1c22eaabbbd70
  | 6, 18 => 0xbffce274bffc5d1abfebd4b2bfd040cabfcef5f8bfcb3d1cbf818b26bf2582a5bf17dff2befa3302bea15e51be521a44be4b8b82be4b7f02bd9f050dbd62c6a2bd50df20bd2e45bdbcff705abcbad3a3bc51f8d3bc4af4cebc381b75bc03baedbb9007bbbb7f30e1bb678bc3bb343a5ebb1d02e4baf6df54baed8d9bbae1668cba76dc02ba07fc03b9f80dc2b9d86bedb9829e9cb9775e80b93ec057b8d98466b8b723fbb8ad7f39b8991715b88b60e6b8749894b82568bab80183a2b7ed4b8fb7e9bb8ab7daa464b7d870d8b79c51ffb755253db74203acb6f90bc9b6e20e49b60a8fb4b5ad79c7b5a1dc84b587f407b55163dcb51444fbb5058be7b4f590f4
  | 6, 19 => 0xc94ada6fc9189a62c91682c8c90bced1c8f46d55c8d6c0e0c8ce6585c8c0480dc88cb24ac861adecc857506ec83637e1c828ca87c81f4512c800e6b7c7faaba3c7c2dff7c7b194f6c7a76919c7838ac0c756f138c74e1866c71c2625c709aed7c664dd68c65fd4c7c65e3ff9c64db234c606effbc5974038c5938cacc58c8e4ac5769d1cc54c2219c548ee76c4f08e1ec4cb4fdac4bf4ebec4bce472c48f42f4c4573584c455af83c444b9b7c441f0d2c4300942c3d6bdf5c396b020c395c8a3c3870074c2e73f12c2d37d44c290f99bc288d0d5c26fd132c1e9a112c1c6e78bc19962dac183ea12c10baab8c0d262bac05ef8b4c059da27c058edbcc003e921
  | 6, 20 => 0xd27b0670d2534c70d23446f3d1d895e8d1a36cc6d163a5ecd14eb55bd123383dd0fec72ed09f2edcd069b8bfd046bf35d031ba1ed01d21abd0169b68cfee193acfd61482cfb99d44cf9752e0cf86958bcf7e45bacf5833fccf3c2a5fcf257720cefd3637cefc70a2cec92872cea0ddaece9abd74ce97dc3dce88bd04ce5ac5afce0cb97dcdfd96b0cddca8c4cd991f3bcd4d26edcd391f2cccde465accd6a789ccc8eefccc9b7c2ecc807bc5cc679555cc5fb16fcbf93cb1cba52834cb8a1c1fcb7a9215cb6d6a53cb65d691cb3a35afcb222afccaeed997cad50ff3cac03323cabd5f0aca7fc677ca317b3bca1a7dbbc9d7e03fc9c153c6c9b844c8c9973af8
  | 6, 21 => 0xdb9deedcdb8c67d2db1d774ddafe01e9da35f109da23c0eed9fc28ebd9ebb406d97dc208d960ce75d9609cc9d907e69cd8f6c28dd8e4a7ffd8da3da0d8d3399bd8af0c8ed8997d34d88dc970d884918bd86e62a1d84718c9d833f3e3d801cf71d7ecf578d7d8b0b6d7b1e63cd7a547b1d79fa714d7884408d775e161d775d268d74aa279d6e942bbd694bbb3d640ec5ad6306b5ad62dfe99d608516dd5f2bbd5d5c70b38d5becfc7d5a5b058d58a6a76d5620d4dd5218509d4fd6b31d4e17625d48eede0d46c1991d4686ee3d3dd6a0ad3ca4879d3c7c166d3b30d2cd3988779d391ae26d3915d2ed38e3526d36b7282d3011eefd2b9bc7bd28779c3d27ce222
  | 6, 22 => 0xe5c296c6e598f35be564be65e55372d5e546899ce50916fee507d126e5004e88e4c5bc9de49c155ee475dcafe4109370e3c75c06e3a619cfe39f8ad2e3918820e3120e08e2fafe00e2e12118e268e454e25fbd7fe235a5a9e23592efe21c3aa4e1f565bfe1c8b963e1933521e1783493e16d968be14a12a0e11ef245e1091038e106812ce09de5b2e077b685e05f02c2e05874dde0580566e047c9dbe03dd0ede0015e6edfb2d70adf86b6d1df722cd0df31e557df2b6e53df0a453fde94d1bede83eaa5ddee4a8cddecfb32ddb835e9dd88b0f3dd793310dd2e1100dce21ef4dce13289dcde9eaedcc9f9a2dc8c2deedc711ea0dc68c8a8dbd5f4c0dbad9e1a
  | 6, 23 => 0xef1976a2eef44648eee60d8ceee49c29eec62f2ceec1b166ee9607f2ee3f258fee086729edd55083ed9a5f50ed65362eed4fa638ed4f0ac5ed186046ece57c22ece3ed54ecb21760ec993de7ec77459cec765e07ec2b8227ebe02e10ebc46f2ceba9efd5eb6d7619eb485ef3eb418217eb3e776aeae10b50ead81686ea94fe4aea8e0162ea58f01aea47d847ea208e79ea04092de9ffccc4e9eff5dce9c195fce9bf6018e982bcb2e908ee1ce8e2d05ee8b8f977e8ac5fd4e7eb92a8e7aa6fc9e7934fefe7879311e77744a5e754bd06e74fbb2ce6dc491ce6b9c008e6b34bcce6ae5d5de6a3e1f4e689cb6ce682e3b7e65b3ebbe65a30e0e5f0f680e5e696c4
  | 6, 24 => 0xf8ce71c0f821d21ff7e8d76ff7c9f6a1f7759eb3f74b6dc7f74817c6f71b773df719df12f7122462f6f17fddf6d32e34f6b8ca74f69aee1ff6893ee3f6846db8f6561caff639a125f61e1f9cf60d851df55a79e4f52c5680f5170febf503743ff50128d5f4feef41f4e549f9f48d1ed8f486daccf4336173f4289207f3fdc3b5f3c398d9f397c0b6f38566fef373afa4f32330cff2ef1263f2ecd598f2cf4580f2a62dacf219efbff1b36e47f17caa61f16f0b5cf16779c0f159a589f123be55f118a607f0e30667f0c12065f037184ef026f925f019f2f3f019a1fbf0026914eff5c5e6efeea7d8efeca372efcc3f19efbb2d48ef924ed6ef7aad3bef34b2f4
  | 6, 25 => 0xffef6679ffe1985effbed04cff995fd2ff982a3aff6cf4caff63f199ff62afe9ff549f7cff446b4cfee8feb7feda0947febdea76fe9d1a96fe94fe9dfe80ce65fe29f2fdfe1b79eefe08e54afdea9b4cfddea7e5fdc28486fd54fe89fd12f81efd0636a6fcf7cf8afcebf0a5fce9afccfc9d3e49fc606629fc545ee9fc194883fb7b3aa1fb696c14fb266cfffaf6f7b6fab00132fa4e3850fa407ab6fa2839c3fa1a3029fa11661efa0a95c6fa03a8adf9ba6bfdf97d1e85f979ff51f8e35ce1f8dc9939
  | 7, 0 => 0x11f189ee11e6145c11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628096d50b6092efea2090f95ba089f33cb086460ee07fa652907ca88f7073a15cb072cc77206fc084b06edc88306beed7b06ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac049fe93204971f27048961b6041f65f1040f9ee503ce0a45027df79d024753ff0143c50100fce9f100d2cec200bf5a2e00a9b6ee009da5a0003f178200276699
  | 7, 1 => 0x2427675d241d4e53241544ca241148c523f9281b2388da5b23625cbf233e2fb22286e1542284770822641004224712a021bd913e216e0155216351582151742e20c46e7420aaa0c6209774912061d50f2050636b20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1cbeb3591c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3bbaf119ffae0b19421b8b18fbccf418b7c2af1872376217a1d4e016beacff16be2ba416a993be1660a9ab15ecfb50157dfcbb14ba5037148099ea145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a
  | 7, 2 => 0x328c7aad3237c454323001793222731331fb38f831e189b731d4a15631b123d5317830773155c7bc30cbe07c30ad9865308d52963058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2da2f9af2d9753702d15b2c82cec9af42c90bb082c7a8afd2b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029c0cf4729a703d029999734293ab3902901c84528f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727ab0f7f2783a867271c0af926e9630d269d98d6265444e025f1c52f25c8794d25a0b522252778982507bdf724fc49b024de89592458c7552452cdc4
  | 7, 3 => 0x468a39f045dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d442d7453842771327425f623e423d6f4541d1bbf641b38e97416bc30e40cf7f4240cad1fc405b27603ffd25853faa0f863f904bf93f594dd23f3fdaf63f3b30063f08f0b43eca61bf3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73ad5297c3aca590b3aa8c51f3a90ed8d38ed93633882791f380b27cc3800e7bd37f376e33728610b3726a6e33709155635ee7aef35a0434c35847f2a3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d32f27bec32dbd398
  | 7, 4 => 0x5795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b0555e41545547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d52d4c1bf51faf40951f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e5096d816507949fc506dc042505828d05040efe95004196a4fed32064f7b00dd4e0334ef4e0075444dbd02604d3a61b84cf333df4ce293504cbbd8de4c7f67984c6f61cd4c2c42b44c06b8254b169d5b4a3abaf449f6935349f314bd49d7509b49a63be64964c3174926913c490ff18948f3301948bee9cf48a89de648509f2348476cbe47cd49bb47b89e9c4769b008473ddc2347262b3a46e268c946aad186
  | 7, 5 => 0x6b39c3ea6ae617c06a7a24be6a108697698ccbd569312ed56903545568bfd648672bcafc6645b3a565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62ab7910626c9aee6222d9da61e3275261ae9954613ba46160f571d260cdd88f608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f91d6cf5f634dc05ee98ae25ea5d7675e099f4d5df407db5dc6910e5d1606c25cf912485ca19bdd5c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c3598f40cb58f343c758c48c9858b27c66584e7c46
  | 7, 6 => 0x7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7783c2b2a7826769478247a4177c869c377bc7acf77a4d5ec7778a69a7733446677161f9976ee8a9776e6d03675cfafc575c9ca9875a50a60758f9198753e177d743fcba073e3ebe173c9d6b47333f1ae72b5b260724ed3ca7220167d7213fbba720dae277202970771c0409971819a92717442d67147ddb07094e468709395f4704d82d870008ce66fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316dfd63636d9d83796d2c97716d15c5bb6cde8b086cbc1b146c83f5186c72d7106c32b7616c1b06786bdd55766bd916aa6b528ff76b51130e6b50e7f4
  | 7, 7 => 0x8b5e8acf8af4ea418a5dd6a789b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd58865dea0884a1a7e879233e5871cce66868fea9e8654e00086304c0485a4aeb38583242f856bdd2585644ca08533794e851cbea0850f19b08505f60184b43a9184a986b684941f588402cd1183cd53da83b40fc983843cdf831d3b7982859975823ef06481e036f781c9af7b8191497781752d298115ff0680e9279b80d92cfd804f83a1804e352d800c08e37ed86a567ec4ae837e6f39f97e584d187e20f2177df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c8ac5427c70acdb7c4e6ee57c30160c7c12c6ab7bd473917bbdec157ba446cd7b3afd9f
  | 7, 8 => 0x9d6fc8f59d4c0f8b9cd7c86e9cd679fa9cc9eb919cb62c479ca69ca49c172ec79b140d329b13b0519afd85b69ab8b7ce9a8677eb99eeea2499e249eb99a208f7997ef51b9949cbf999330d2b98c0fff498995e8e98758bd3983672d69796d86c97963cf99794ee85978f8c23977fb57d9716e5d696d76d9f96a2744c960124e295fd810195d896cc95a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893d864889387f3139306df019274261d922d4f2d9224dfdb904ea41b900c538b8fdbfeaa8f8d1c798f2ae6e28ee8e5178dc45a808d69d10f8cebc3b88ca504ad8c2ce74c8c2983ba8c1022408c0f4c408b7127fa8b5ee606
  | 7, 9 => 0xb151fdb6b0d55eebb01eb719b01037e0afa94676af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadeb5be3adbee75dad78ba00ad0ef62bacfc9db3acfa5fb3ac107241abd1ce00abadfb45aba085baaaceac6baaca9169aab824efaaa2ac27a9578f43a94dc2fda9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa3bb02e7a33b3f73a2c412e4a2a59f5ea291472fa264a4c8a2421a9da23ba399a228bd1ea1e0e7dda1537116a13c7f5ea0fedbeda05598a79fb13b5a9fa82ea49f58456f9f47bbb29f1e908b9e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c
  | 7, 10 => 0xc3d6bdf5c3c4d2fec32c5e84c3210f03c3188758c2605d6dc216fef1c200fca8c1fede47c18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc058edbcc0579f48c003e921bf8b44f0bf1e0518be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b68e750ab5eea7e8b5e5cf7cb5ae747bb514b6b7b511a1d5b43a8cbdb4368c92b41f1d39b3f83c3eb38e569bb32ec8b4b193d19c
  | 7, 11 => 0xd5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4fa9da8d4d32304d4a036c4d3c8b82fd3915d2ed37a265ed3460116d2cbfd42d29d4c98d2869fc0d1fce127d1f178f1d14559c6cffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccd974070cc576b08cba5222acb685021cb54035dcb222afccafe545ccafd6bbdcaf3b50fcaeed997caae8294ca821623ca472c2aca3c7572ca317b3bc927175ac9202378c85a12cdc8261d77c756f138c74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c54ce7a6c54bd80dc5475b0fc53ce369c505a0b5c4cc410ec4421c25c40e18f6c3f5a761
  | 7, 12 => 0xe5bf0f32e4bbaa12e4a979f7e49c155ee4716d0fe3b8f07de36a6108e344a98ee334c597e27d7739e26bf825e235a5a9e1933521e1850cb0e17d8ef4e16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edf5125cddeee27ecde776508de5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc12fa66dc07c560dbacb6aadbab524fdb399693dafbf2fedab80af6da86b7b4da1fed82d9a901d0d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed878299ed70322bed6abde67d62ae13dd608516dd6046ff9
  | 7, 13 => 0xf6a2d07af672b767f62e76c6f5ef3d0af566c459f5013eedf50128d5f48b452bf36c26d6f33eb280f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf03126f1f019a1fbf002dfd9f0026914efea776eefe7f471efa6e514ef860791ef0811efeee60d8ceecf8610ee4d150fee2bd2d8ee0a67adedf56e48edc85178ed80b709ed66da21ec993de7ec8750edebfb57f7ebdb381beb0f7187eae4bbcbeaddbe6fead81686eac18f0ae942fe6fe909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e7934fefe766eb92e6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5
  | 7, 14 => 0xffbd0a64ff9b4bc7ff7b92f2ff63f199feae405dfe80ce65fd54fe89fd53b015fd2be6b5fd05c88afcf7cf8afc3620f5fc02636afbdf5e92fbcc473afbb216adfb75c936fb579f69fa9f5b04fa7b7eeffa42ca62fa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aaceac6baab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003333ffff0000000033333333000000000fff0fff000000000f0fffff000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa000000005555ffff
  | 0, 2 => 0x33330000ffff000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff
  | 0, 3 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000ffff00005555000055550000333333333333
  | 0, 4 => 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f0
  | 0, 5 => 0x3300ff003300ff00330033333333330033003300ff00ff0033003300330033000f00ff000f00ff000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f
  | 0, 6 => 0xcc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa005500ff005500ff00550055555555550055005500ff00ff0055005500550055
  | 0, 7 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f0
  | 0, 8 => 0x333033303330333030333330303333303030f0f03030f0f0303030333333333030303030f0f0f0f030303030303030300ffffff00ffffff00ffff0000ffff00
  | 0, 9 => 0xa0a0a0a0a0a0a0a07070707070707070555055505550555050555550505555505050f0f05050f0f0505050555555555050505050f0f0f0f0505050505050505
  | 0, 10 => 0xf000f000f000f000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa
  | 0, 11 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff00
  | 0, 12 => 0x11111111111111110fff0fff0fff0fff0fff0fff000000000fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f0
  | 0, 13 => 0x22222222aaaaaaaa2222222222222222151515151515151513131313131313131111555511115555111133331111333311111111555555551111111133333333
  | 0, 14 => 0x3300ff003300ff0033003300ff00ff0033003300330033003030f0f03030f0f030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa
  | 0, 15 => 0x3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc3333333333333333333333330000000033330000ffff00003333000033330000
  | 1, 0 => 0x4444cccc4444cccc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff
  | 1, 1 => 0x55550000555500005500ff005500ff0055005500ff00ff0055005500550055005050f0f05050f0f050505050f0f0f0f050505050505050504c4c4c4c4c4c4c4c
  | 1, 2 => 0x5555ffff5555ffff5555ffff000000005555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa5555555555555555555555550000000055550000ffff0000
  | 1, 3 => 0x80808080808080807777777777777777707070707070707066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 4 => 0x99999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888888888888888888888880000000088880000888800008800880088008800
  | 1, 5 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 6 => 0xaaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ff00aa00ff00aa00aa00aa00aa00
  | 1, 7 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0000ffffffffaaaa0000aaaa0000
  | 1, 8 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0a0a0a0a
  | 1, 9 => 0xaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaafafaaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaaaaaaaaa
  | 1, 10 => 0xbabababababababab3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaff00ff00ffaaff00ffaaff00ff
  | 1, 11 => 0xc3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbb3333bbbb3333
  | 1, 12 => 0xcc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00ff00cc00ff00cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8
  | 1, 13 => 0xcccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc0000ffffffffcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 1, 14 => 0xcccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0c0c0c0ccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0
  | 1, 15 => 0xccccffff0000ffffccccfcfcccccfcfcccccccccffffffffccccccccfcfcfcfccccccccccccccccccccccccccccccc00cccccccccccc8888cccccccccccc0000
  | 2, 0 => 0xcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fccffccffccffccffccffccff00ff00ffccff00ffccff00ffccfcccfcccfcccfccceecceecceecceeccccffffccccffff
  | 2, 1 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555dddd5555dddd5555dcdcdcdcdcdcdcdcd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcf
  | 2, 2 => 0xee00ee00ee00ee00ececececececececececececccccccccececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaa
  | 2, 3 => 0xeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaa
  | 2, 4 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeececeeeeececeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 2, 5 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeececececeeeeeeeeeaeaeaea
  | 2, 6 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f00ff00ff00ff00ff000fffff000fffff000ff00f000ff00f000f000ffffffff
  | 2, 7 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000
  | 2, 8 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 9 => 0xf333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0ff00fff0ff00fff0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fffff0f0fffff0f0ffff0000ffff
  | 2, 10 => 0xf8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333
  | 2, 11 => 0xfaeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0
  | 2, 12 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0
  | 2, 13 => 0xfafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf8f8fafaf8f8fafaf0f0fafaf0f0
  | 2, 14 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafafaf8f8fafafafafafaf0f0fafafafafafaaaaafafafafafaaafaaa
  | 2, 15 => 0xfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcecfcecfcecfcecfcccfcccfcccfccc
  | 3, 0 => 0xfcfcfcfcececececfcfcfcfcccccccccfcfcfcfc00000000fcfcfcccfcfcfcccfcfcf8f8fcfcf8f8fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcecec
  | 3, 1 => 0xfefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcf8f8fcfcfcfcfcfcf0f0fcfcfcfcfcfcccccfcfcfcfcfcccfcccfcfcfcfcf8f8f8f8fcfcfcfcf0f0f0f0
  | 3, 2 => 0xfefefefefafafafafefefefef0f0f0f0fefefefeccccccccfefefefeaaaaaaaafefefcfcfefefcfcfefefafafefefafafefef0f0fefef0f0fefeccccfefecccc
  | 3, 3 => 0xff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfc
  | 3, 4 => 0xff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff000000ff00ff00ff0000000000
  | 3, 5 => 0xff0fff0f0f0f0f0fff0fff00ff0fff00ff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000
  | 3, 6 => 0xff88ff00ff88ff00ff55ff55ff55ff55ff55ff5555555555ff55ff00ff55ff00ff33ff33ff33ff33ff33ff3333333333ff33ff00ff33ff00ff0fff0fff0fff0f
  | 3, 7 => 0xffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00
  | 3, 8 => 0xffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 9 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00
  | 3, 10 => 0xffeeffeeaaaaaaaaffeeff00ffeeff00ffccffccffccffccffccffccffccff00ffccffccff00ff00ffccffccfcccfcccffccffccccccccccffccffcc00000000
  | 3, 11 => 0xfff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeffeecccccccc
  | 3, 12 => 0xfffafffaf0f0f0f0fffafffaaaaaaaaafffaff00fffaff00fff0fff0fff0fff0fff0fff0fff0ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000
  | 3, 13 => 0xfffcfffcff00ff00fffcfffcfcfcfcfcfffcfffcf0f0f0f0fffcfffcccccccccfffcff00fffcff00fffafffafffafffafffafffaff00ff00fffafffafafafafa
  | 3, 14 => 0xffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 3, 15 => 0xffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffff
  | 4, 0 => 0xffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff8800ffff8800ffff5555ffff5555
  | 4, 1 => 0xffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 4, 2 => 0xffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 4, 3 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffff0000ffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000
  | 4, 4 => 0xfffffafaaaaaaaaafffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f000000000
  | 4, 5 => 0xfffffcfcffff0000fffffcfcfcfcfcfcfffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafaffff0000fffffafafafafafafffffafaf0f0f0f0
  | 4, 6 => 0xffffff00fffff000ffffff00ffff0000ffffff00fff0ff00ffffff00ffccff00ffffff00ffaaff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 4, 7 => 0xffffffccff00ff00ffffffccccccccccffffffaaffffffaaffffffaaffffff00ffffffaaffff0000ffffffaaff00ff00ffffffaaaaaaaaaaffffff00ffffff00
  | 4, 8 => 0xfffffff0fffffff0fffffff0ffffff00fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccffffff00ffffffccffff0000
  | 4, 9 => 0xffffffff88880000ffffffff88008800ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 4, 10 => 0xffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888
  | 4, 11 => 0xffffffffcc000000ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaa8888
  | 4, 12 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeee0000ffffffffccccccccffffffffcccc8888ffffffffcccc0000ffffffffcc00cc00
  | 4, 13 => 0xfffffffffcfcfcfcfffffffffcfc0000fffffffffafafafafffffffffafa0000fffffffff8f8f8f8fffffffff0f0f0f0fffffffff0f0f000fffffffff0f00000
  | 4, 14 => 0xffffffffffffcc00ffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9d6296a58e49d62e8a5a949ba306a57449d62e6a57449b62a6a58e49b22b6a58e49be2f6a57449c5f77b9e84
  | 5, 0, 0 => 0x2488e20e5a0fb5002488a9a963974500261865a95d1465002487dd8e5d00f5002488e1f76395e500248861a9639745002488e18e5d02550025a871a9518fb5002186a5463200550024887de4638c85002487dda93ecac50025a835a9639465002487dda96386d5002487dda93ec9a5001f7689463ecc850027a90df73ecc85
  | 5, 0, 1 => 0x27589da9518fb500275855a95d1465002677dde45d0fb5002717dde13ec925002578e20e518fb5002758b9a9518c85002487dda95e5745002487dda965d8e50026a891a93ecc8500275859a9518c850026787da95d0fb5002487dda96395f5002487dda95e048500275885a95d0fb5002488e21f5d0fb5002677dda96395e5
  | 5, 0, 2 => 0x263861a93205d5002487ddc76395b5002488e1743ec125002488ada963963500268899a95d0fb50027590da93ecc85001f76a5741080e5002638e218518c85002487dda94484250026a7dde23207b500257839a93ec5d5002758ca0a518fb5002487ddd26a5745002487dda961d7450025a7ddc55b8fb5002488c9f7639745
  | 5, 0, 3 => 0x2487dda9634c85002487dda95bd2c500248899743ec0f5002486a5463ecbb500261865a9608c85002677dda95d07b5002487dda95189c5002677dd8e3203d5002487dd333ecc85002487dda9518a75962487dda95192c600275885a93ecc85002676a58e320255002487dda95d0fe500261865a9518c8500248899df594fb5
  | 5, 0, 4 => 0x275889a93ecc8500268899a93ecc859d66a8c1a93ecc86002636a546320175002487dd46320815001f76a58e320045002697dde43ecc85002487dda96397059d66a865a9638c86002758a1a93ecc85002487dda95d042500275855a9518c85002756a5463ec1b50026e7dda96397450026a8e2243ecc85002677dde43ecc85
  | 5, 0, 5 => 0x2488dda9638c850026e8c1a9518c85002758e2213ecc8500268899a9594fb5002487dda964d74500248899eb638c85002488e219519205002758a6216a4fb5002618e219518c85002487dd5a4b03d50024887da9639745002487e9f76397450026a7dde25d0fb5002486a55a4b02550027590e383ecc850024887de4578fb5
  | 5, 0, 6 => 0x2488e1f75d0425002487dda7639745002758e215518c85002717dda5638c85002487ddd55d5745002487dd785d03d50025a7ddc5519275002637ddd3620c85002638bda9518c8500261865a93205d50026c839a9518fb500257839a96394650025a8a9a9518fb5002717dde13207b5002486a5785d02550021f6a58e3200e5
  | 5, 0, 7 => 0x248895a9638c85002486a58e3201550026a7dde23ecc85002488bda9639745002488e2035192c5002688e2263ecc850025a835463ec3d5002487dd8e1203d5002576a5463ec19500275855a93205d50024863974094225002488e1dd5d0fb50024887da93ec485002486a5463ec955002486a58e120255002759aa385d0fb5
  | 5, 0, 8 => 0x2486a5463207e5002617dda9639745002677dda96389250026a891a9638c85002488e1913ecc850024887de45e0c85002487dda9639665002487dcfb32063500275829a95187b50020a6a5463ec005002677dcfb320285002487dda94b04e50026a891a9618c85002758f9a9518c850024887da9638c85002487ddc5639745
  | 5, 0, 9 => 0x279922385d0fb500263861a9620c85001f76a58e4480e50026a7dde95d0fb5002717dde8784fb5002577dda9639745002697dda95d0fb500248671463ecc85002677dda9320425002717dde15d0fb5002757c5a96397450026e899a93ecc850026a7ddef3ecc8500248899df638c85002487ddf05d5745002677dda95d0fb5
  | 5, 0, 10 => 0x26787da9638c85001a9518fb320265001f76a5744580e5002487dda96396a500275885a9638c850027588da93ecc85002758fa38518c85002488e21f638c85002487ddee6a57450025b7dda9638c850026a891e23ecc85002758ba216a4c859d6507dda95192c60025a8eda9518fb500248518fb3204050026a7dcfb320295
  | 5, 0, 11 => 0x2717dde13ecc85002488e19b639745002486a58e32c255002677dde4638c85002486a53b3ecc850025a835a95b8fb50026a915a93ecc85002196a5463200650026991df73ecc85002487dda9611745002488e219608c850026a7dde33ecc85002487ddee7a1a95001f76a58e3240e5001f76a5463207c5002488e19f5d0fb5
  | 5, 0, 12 => 0x2487ddc1639745002487dda95d1165002487dd8e5783d500248639740f4255002266a4fb320035002488e18e320125002698e1f75d0fb500268899a9638c859d66a8c1a9638c860026a7dde93ecc85002486a58e5782559d648865a96397460027582da9518fb5002678e1f75d0fb5001f76a58e5d00e5002487dda9639125
  | 5, 0, 13 => 0x2717dde170cfb5001f76a5463ec935002758b5a93ecc85002487dda9639745002488e1f76396a5002488998e3200f500257839463ec3d50026c8ada9518fb50026a8a9a95d0fb5002488b9f76a5745002487dda9601745002487dda912042500263861d3518c8500275886156a4c85002487dda9638c950024887d743ec3d5
  | 5, 0, 14 => 0x2387dd8e5d00e5002488e1f76391250026a911f73ecc850020e6a5463ec0850026d7dda96396b5002756a546320185002487dda95ccfb500263861463203d5002487dde86a58e500248865cf519205002488e1f76117450024887da95e1745002488e2265d07b500275829a9518fb500261865cf518c85002718d9c3518fb5
  | 5, 0, 15 => 0x2487dda66397450026a8a9a93ecc8500257839a9519225002488e1f75d11650027585da9518c85002246a4fb320025002487dda95d04750027190df73ecc850026a7dde2638c85002487dda960d2c5002488e2265fcc85002488e2065d0fb500248811a95d0fb5002487dda95a52c5002487dda955d2c50026a7dde2618c85
  | 5, 1, 0 => 0x2487dda9639285002677dda9639745002758e20a518fb5002759aa38638c85002488e2265a8fb500248891a9639745002488e1f7639745002487dda96655a5002718d9e13ecc85002717dded3ecc85002717ddee784c850025a6a5463ec1a50025a835a9519275002487dda9629745002677dde4578fb50026a890fb3203d5
  | 5, 1, 1 => 0x261865463203d500238899743ec0e500268899df3ecc8500248835a9639745002487dde5639745942488e1f75192c60025a835a95187b50026c7dda963974500275829a93ec5d5002486a5743f8255002487ddea6395b5002488e1dd638c850025a835c5518fb5001f76a5743f00e50026e899a9638c850026a7ddef638c85
  | 5, 1, 2 => 0x2758e5a9518fb50027586da9518c850026a891a95b0fb500248839c1519225002487dda9568675002488a5f76a58e5002487dda9578425002486a574108255002488d9a9639745002677dda93ec485002487dda96396d500267790fb320255002487dda6638c85002488ba297dda95002686a4fb32012500275884fb3203d5
  | 5, 1, 3 => 0x263861a9518925002488e2265d0fb500248865cf608c8500268898fb3203d5002697dda9638c859ae487dda95d0fb6001f76a55a4b00e5002648e1463ecc85002488e226638925002717dde1638c85002717dde73ecc85002717dcfb3202a5002677dda9638c85002487dda95d0fc5002487dd741083d500275855463203d5
  | 5, 1, 4 => 0x26a895a93ecc85002616a5463201650026c899a95d0fb5002717ddd170d465001f76a5785d00e59d6488c1a9639746001f26a5463ecc85002637ddd35192650024887da96395e5002487dda95d12450027992238638c85002677dde45e0c85002487dd46398c85002488e226320425002487dda937cc85001f7790fb320045
  | 5, 1, 5 => 0x275829a9639465002758ca213ecc85002758e638518fb50026a891a93ec925002487dda95692c50026d8a9a9518fb5001f76a58e1200e5002488e19f638c850024887de45d0fb5002758b1a9518c85001f7518fb3203e50026f8bda9518c8500275869a9518fb500264839a9518fb5001f76a5463d0c8500248899e55d0fb5
  | 5, 1, 6 => 0x2718d9d1518c850026c899a93ecc85002717dde1744c8500269899a93ecc850026a8bda93ecc85002488c1a95f5745002758ca15518c85002488e20e519225002698e1f7638c850024883da9638c85002487dda95e17450026a788fb320255002487dda9458485001f7788fb320025002678e1f7638c850024e7dda95192c5
  | 5, 1, 7 => 0x2676a5743ec25500257839a95187b500275885a93ec925002487dd8e5d0225002487ddeb639745002487dda96498e500261865a9518925002487dda9320835002487dde2639745002758860a6a4fb5002488e226594fb50025a835a9518fb5002487dda9638485001f76a5463ecc150024887da95d07b50024887d8e3203d5
  | 5, 1, 8 => 0x268899a93ec925002488e1f75e1745002487ddcf639745002487ddef6397459d66a865a95d0fb6002759223863974500257839a95a0fb500263871a9518c8500275855a9518925002677dde43ec925002677dd743ec3d5002488e1f75692c5002487dda95d1295002488e211638c85002758560a6a546500263861a9519265
  | 5, 1, 9 => 0x2487dda966174500264865a9518c850025a8e20d518fb5002488e1f76384850026f7dda961574500248899df5fcc85002486a4fb320605002698e2263ecc85001f7784fb3200150026a919f73ecc850026a7dde25b0fb5002487dda95d06c5002677dda95e1745002756a4fb32014500248805a95192c5001f76a5743ec045
  | 5, 1, 10 => 0x2758a5a9518fb5002487dda96390f5001f7639740f40e5002487dddf639745002487dd8e4483d50021f6a5743ec0e5002488dda95d0fb5002487dd463ecb450025a835a93ec5d5002487ddc46a58e5001f76a58e5780e5001a9639740940e50026787de43ecc85002486a58e44825500271784fb3202550026a891a93207b5
  | 5, 1, 11 => 0x2487dde9639745002487dd744583d5002388998e3200e5002487dda9638cb500263861a95d14650025a8f20d518fb5002717dda063974500248839c15a0fb5002487ddd3639745002517dda95d0fb5002717dda55d0fb5002486a5463b8c85002488e226639745002486a5744582559ae487dda9639746002488e226610c85
  | 5, 1, 12 => 0x2487dda96384d50024887da95d0fb500268899a95fcc8500248895a95d0fb50026e865a9518c85002486a5743ec1550024887da9638925002487dda96395e50026a91a243ecc85002486a58e5d025500263901a9518c8500257839c1518fb500275831a9518fb500275885a93207b5002216a4fb3200050026a7dde23ec925
  | 5, 1, 13 => 0x2488e226638c859ae487dda9638c860026a891a95d0fb50020d6a5463ec07500257839a9518fb500275829463ec3d5002487dda95d1135002488e2263ec485002156a546320005002677dde43207b50024887da9320425001f76a4fb3205e5002487dd463ec98500261865a9519205002487dd8e5d03d50026a6a4fb320135
  | 5, 1, 14 => 0x26a8bda9638c850026390618518c8500263861a9518c85001f76a5403ecc85002487dda963923500248899df5d0fb5002687dda9639745002487dda75d0fb5002487dda96252c500268899a93207b5
  | 6, 0, 0 => 0x26a881f76a4fb321800939f76a5463ecc860025a7dda9518bf1ed800921d5518e33202569aa487dda95d0fb28dc00922456a5463ecc86002487dda93b4c81758009220e6a5462e07b6002487dcfb3205d089800921f77156e3ecc86002577dda9519223218007dd463ecc80f40e6002487dddf518fb321800921f7518fb320b16002487dd4640cfb321800921f778d463ecc86
  | 6, 0, 1 => 0x248705463ecc809580098df76a546498f26002487dda95192724980098e48861a9518c86002487dda9518fb35d8007dda9638c80380b6002488e1f7620fb321a6b921f76a5463ecc87002487dda93ecd4321800922157dda93205d6002487dda9639742fd800921f76a56e3207b6002677dda9638fb32180092e487dda95d0fb6002487dda96393d321800921f7745c36a5466
  | 6, 0, 2 => 0x2487dda9518fb339800922387dd8e3205d6942487dda963946321c00922387ddd1518c86002487dda9519233ed8009a1f76a574518fb6002717dda0518fb321800921f76a5785d1466002487ddd3518fb321800969f76a56b518fb6002487dda9518c8151800921f76a5744dcfb6002487dda95fd46249a487ddd16a5463203d7002487dde45792f3ed80092238899463ecc86
  | 6, 0, 3 => 0x2487dda9639744bd800921f777d65518fb6001f76a578518c80398009220e6a5683ecb86002487dda95d0fb13da75922306a58e518c87002758c9f1518fb321a4e921f76a5463ecc87002487dda95dd46321800922267dda95fcc8600248819f76a5743ed800921f77a5463ecc8600248518fb24825089800921f76a546490c86002488f9f76a546321800921f76a546364c86
  | 6, 0, 4 => 0x2487dda9558fb121800921f75d14e3ec3d6002486a5743ecab095800921f773cfb3205d6002487ddc5518fb249800921f76a58e5d0e06002487dda95191f3ed800921a9518fb320256002487ddd16a4c817580092238899393ecc8600248829f76a5461ed8000026a891a93ecc8500275922383ecc8175800922388993e3ecc86002487dda96397d5d1800921f76a5583ecc86
  | 6, 0, 5 => 0x1f771d463ecb0039800921f76a58e448c860024887de4518fb321800921f76a4fb320456002488e1f6518fb321800921f76a5462487b6001f76a9463ecc8039800921f76a57451922600257839a9518fb2e1800921f76a599639746001f76a58e4bcc8039800921f7771a93ecc86002488e1463ecc8105800921f76a58e518486002487dda9518fb1b5800921f7518fb348346
  | 6, 0, 6 => 0x1f76a546488c80398009222a6a574518fb600248801a9518fb23d800921f771da9639746002487dd74518fb03d800921f75d0fb2ac3d6002488e1f7579463ed8007dda9639743200e6002637ddd06a546321800922186a574518fb6002486a54632053095800922385d1463ec256002487dda9519103ed800921f76a4e53205d6002487dd463ecc80f5800921f7791a53ecc86
  | 6, 0, 7 => 0x2487ddb26a546321800921f76a55f518fb6002487f1a93ecc8169800921f7518c814c3d6002487dda9518fb145800861a9518fb3200e6002527dda9518fb3218008e1463ecc80940e6002487ddf16a58e5d1800921f76a58e3200b6002487dda95192b32180099df76a55e518fb6002487dda9638c8199800921a9608fb3202560026a922246a4fb321800921f7518fb320336
  | 6, 0, 8 => 0x24881da9518fb3218009aa387dd3f3ecc86002486a565518fb095800921f76a597518fb6002487dde1745a9321800921f76a55e3ec5d6002486a5743ec5d095800922406a5463ecc8600275829f76a5463ed8009d66a7dda9638c8600275829f16a5463ed800922387dd5a3ecc86002617dda9518fb249800922387dd463e8c86001f7518fb3200f039800921f76a55a4b0fb6
  | 6, 0, 9 => 0x248839a9518fb3158006a4fb3205d0940e6002717ddc3681463ed8009d5f46a5463ecc86002757c5a9518fb249800921f76a58e1744f6002487dda94bcfb121800935f76a5463ec916002487dda95d116321800921f76a58e438c86002487912f3ecc80958009aa246a53f3ecc86002488d9d16a5463218007dda95b1463ec0e6002487dda95a0fb249800921f7608fb3203d6
  | 6, 0, 10 => 0x2488ba217dda932180095df76a5463ec926002487dda95e1743ed800922306a57d518c86002637dda9518f8321800921f76d1463ec92600248911f7518fb3218009223872d463ecc86002488c9f75d1463ed80000261865a9518c85002487dd65518fb0f58009a1f76a5463ecc86002487ddc151922321800921f76a578518c86002487dd743ec5d0f5800921f7775a9638c86
  | 6, 0, 11 => 0x2486b1a9518fb321800921c36a5463ec25600248841a9518fb321800921f76a9463ecc86002327dd463ecc8039800921f76a5745b8fb6002487ddb7518fb321800921fa7dd463207b6002487dda96392f321800922016a5463ecc86002487dde261946321800899f76a5743ec0e6001f73ecc81743d0398009221973d463acc86002487dddf3ecc817580000275885a93ecc85
  | 6, 0, 12 => 0x2487ddc768d463ed80098648865a9518c86002488ada958d463ed80092238898fb3205d6002487dda95191b321800921f76a58e5d0c860020e6a5463ecb8039800921f7518fb3205860024887da9518c81ed800921f76a58e380c86002487ddc7518fb2c1800922217dda9638c8600248815a9518fb321800921f76a58e548c860024888df76a4fb3218009223e8e1f7518c86
  | 6, 0, 13 => 0x248865f76a58e5d1800921f77ad8e518c86000009d6156a5463214009c5f7680fb3205d6002487ddd33ecc8175800921f770d463ec3d60000099df7790fb3214009d60a6a5463ecc86002487dda94d4fb321800921f76a5613ecc86002487dda951902321800921f76a4fb320396002487dda951922321800921f77898e518c86001f76a56e3ecc8039800921f771d5b518fb6
  | 6, 0, 14 => 0x2488e1f7518921ed8007dda9518fb328096002676a5463ecc8095800922387dda9639746002488a9a9518fb32180098df76a574518f26002487dd463ecc803d800921f7791784bcc86002487dd8e518c8089800002487dda95d0425002687dda9595463ed8009d648885a93ecc8600248861a9518fb32180092238518fb320256002487dda9638fb121800921f76a5463202e6
  | 6, 0, 15 => 0x2487dda951929321a56922387dd463ecc87002488e1bd518fb321800921f77154649cc8600248891463ecc80f5800921f76a4fb3208b6002487dda9518da1b9a50921f76a5464b0c8700248839c1518fb2e18009d6638e1463ecc860026a921f76a58e5d1800922307dda95d0fb6002487dda95b1463ed800921fc7dda95d0fb6002487dda96394332180092241861463ecc86
  | 6, 1, 0 => 0x2487dda92487b175800991f76a5463ecc8600248899f76a58e249800921f76a58e5d15a60020a7dda9518fb0398009a9f76a58e3200e6002487dda963d463ed8009d648855a9518c86002719a9f76a5743ed8009220b7dda9518fb6002487dda9518c811180099df7518fb3203d600267921f7790fb3218007dda951cfb3200b6000009a2266a4fb321400921a93ecc8174256
  | 6, 1, 1 => 0x2488c9f7518fb3218009c636681463ecc86001f76a5463ec920398009be487dda96397460025c7dda9518fb321800922267dda95d0fb6002717dde1680fb321800921a93205d14c256002487dcfb3205d0f5800921f76a54b3ecc86002487dda951892109800921f76a58e620c869aa488c1f76a58e321c009223866d463ec926002487dda9518fb1a5800921f7721463ecc86
  | 6, 1, 2 => 0x2487dda9580fb321800969f76a5463ecbf6002487ddcf639463218009a248899a93ecc8600248835463ecc80f5800921f76a570518fb6002487dda9519261eda487dda9639755d0c8700248839a9518fb2e1800921f77bd8e518c869d66a865a9518fb321c009d66a899a93ecc8600248899f76a4c81098009c5f7781463ecc86002759223863946321800921463207b094226
  | 6, 1, 3 => 0x248899a9510fb32180099df76a578518c86002487ddd5518e3249800921e16a4fb320256002487ddbb518fb32180092221855f76a4c86002487dda95192c281a50921f76a55a3ecc87001f76a5463ecc8011800921f76cd46320756002487dda95b8fb3218009a2387dd463ecc86002488e1f75e146321800921f76a58e3d8c8600279921f76a58e321800921f73205d14c3d6
  | 6, 1, 4 => 0x2487dda95e0c81758009aa487dda9618c860025d921f76a58e321800921463ece4320256002487ddc1518fb2498009c5f7518fb3203f6002488e1f76392f321800921a9518fb13c2560027092238518fb3218009aa487dda93ec486002487edf76a4fb321800922266a58e4e4c8600248518fb2483d095800921f7799a9518fb6002487ddc5518c81ed800921f76a5463206c6
  | 6, 1, 5 => 0x9d6487dda95192a3edc0098df76a5463c8c86002487dda9638c8225800922266a57d3ecc86002487dd4e3ecc80e180092236518fb3203d6002488e1f76397432180096a487dda9639746002677dda96392f321800922267d5a93ecc860026f7dda961546321800921f76a58e5d12c6001f86a5463ecc8035800921f7784fb3203d6002687dda93ecc8175800921f76a546484c86
  | 6, 1, 6 => 0x2617dda9518c81ed800921f76a599518a36002488e218518fb3218009a9f76a5864fcc86002487ddbe6a5463ed8009220a7dda9518fb60026a921f76a58e321800921f76a5463ec706002487dda966146321800921fa7dd74518fb6002487dda96395e519800921f76a59f638c86002488e1f751922321800921a963974518256002488b5f76a4fb321800921f7518fb13c3d6
  | 6, 1, 7 => 0x2487dda9518c8061800921f76a5463ec926002487dda95a0c81ed8007dda9518fb3b0c86001fa7dd463ecc8039800921f7639745183d6002487dd463ecc81d980092219518eb3203d6001a96394632025039800921f76a5a55d0fb6002487dda9519201ed800921f76a594639466002487ddc73ecb0175800921f76a5464b09e60024887da95d1463ed800921f7518fb3202f6
  | 6, 1, 8 => 0x248861a93ecc8175800922383ecc81742560021f6a5463ecc8039800921f76a555518fb6002488e2266a5743ed8009d5f16a5463207b60026a7dda96393f32180098e487dda9519266001f16a5463ecc8001800922376a5463ecc8600248891a95b1463ed800921f76a5a0639746002487dda9488c8175800921f76a58e568c86002488e1f75b1463ed800921f76a546320556
  | 6, 1, 9 => 0x248839f76a58e5d180095df76a5463207b6000009a9f7788fb321400921f7759463ecc86002487dda95189214d800921a9518fb320106002487dda9639743c98007dda95d1461ec0e6002487dcfb3205d03d800921a9518fb3205b6002487ddb8518fb3218007dda9518f23200560026e7dda9518fb321800921f76a5464487b6001f7639463203d039800921f777d8e518c86
  | 6, 1, 10 => 0x9221f6a58e32140092238899f75d0fb600248839f76a546489800922388998e518c86002487dda9608fb249800921f76a5893ecc86002486a546458c80958008e1463ecc80380d6002486a5744bcfb095800921f76a5073ecc86002487dda9559461ed800921f76a56c3ec5d60026a7dda95d16b3ed800921f76a58e5d1636002486a552518c8095800985f76a546480fb6
  | 6, 1, 11 => 0x2488e20e518fb2e1800922177dda9518c86002486a5463ec48095800921f7549463203d6002717dda063946321800921f774d8e518c860026a7dda9614fb321800921f76a5745192769d6487dda95192c28dc00921f76a546358c86002387dd463ec92039800921f76a5755d0fb6002488d1f7518fb321800921f76a546470c86002517dda9518fb3218009c5f7695463ecc86
  | 6, 1, 12 => 0x2485d1463ec25089800921f76a4fb320496001f76a54649cc80398009aa487dde23ecc86002488e1f75b8fb32180096a487dda95b8fb6002487dde44bcfb249800921a9519003201e6002486a586518c8095800921f7519163203d60025a8e1f7518fb2fd800921f76a57f5d1466002487dd744bcfb0f5800921f7719463ecc86002488eda9518fb321800921f775da9518fb6
  | 6, 1, 13 => 0x2487e9f7518fb3218009220e6a4fb2e05d6002486a58e518c8095800921f7619463203d6002487dda9638c8081a6396a487dda95192c7002487dda95d1083ed8007dda95fd463200e6002486a5463ecc81e580095df76a5683ecc86002487dd464c4fb321800921f7518fb1203d6002488c9f73ecc81758007dda93ec921740e600248899f76a5653ed800921f7755463c4c86
  | 6, 1, 14 => 0x2486a5463ecc805d8009221f6a5463ecc86002487dda96395e3ed800921f771574518fb60000099df76a5743ed400921a9639743ec25600248895a9518fb321800921f76a58b518c860026a7dde24fcfb321800518fb320250880e6002487dda9418fb321800921a9518fb320156002487dda9518fb149800921f771d463ecc460025a7dda93ecbf175800921f76a54628c676
  | 6, 1, 15 => 0x2486a58e378c8095800921a9518fb32064600248845f76a58e32180092238899743ecc86002757cda9518fb3218009ea317dd463ecc86002487dda9518fb1c5800921f76a5785d12f6002487dda95d1461ed800921f7755463dcc860025a835a9518fb2fd800921f76a553518fb6002487dd8e518c80f58007dda9518fb3207f6002638e1f7518f23218007dda9519263ec0e6
  | 6, 2, 0 => 0x9aa487dda9638c828dc0098df76a4f23205d6001f76a5463207b0398007dda95192c28c0e6002637dda9518c81f580092238518fb3200d6002486a5463acc8059800921f7639743ec3d6001f7715463ecc80398009223866d463207b6002667dda9518fb321800921f76a54644cc86002488e20a7dd463ed8009aa488e1f7638c86002486a4fb1744f0958009220d6a56e3ecc86
  | 6, 2, 1 => 0x271921f770d463ed800922385191e3ecc86002487dda95192a3ed8009a9f76a56b3ecc86002487dda954146321800922386a1463ecc8600267921f76a5743ed8009aa246a5463ecc8600248891a9518fb249800921f73ec5d13c3d60024b921f76a58e321800921f7638de3203d6002488cdf7518fb321a75922036a5463ecc87002488e1f7518fb249800921f76a566518fb6
  | 6, 2, 2 => 0x24887de44bcfb321800922388998e3ecc86002687dda963946321800921f76a58e4dcc86002487dda951927321800921f76a5745a0fb6002557dda9518fb321800969f7709a9518fb600248885a93ecc809580097df76a5463ecc86002487dda7518fb3218009d6487dda9639746002617dda95d1463ed80099df76a5463ec926002488d5f7518fb3218009220a7dda93ec5d6
  | 6, 2, 3 => 0x263861a9518fb321800922217dcfb3203d6001f76a5683ecc8039800921f7705463207b6001f76a546480fb0398007dda9518fb320036002487dda95192c3d5800921e2518fb320256002487dda95fd463218009d5f16a574518fb6002487dda963974121800921463207b0f4256002487dda93ec92175800921f76a5463eccf6002487dde44f8fb3218009222677d463ecc86
  | 6, 2, 4 => 0x2487dda9518fb131800921f774d883ecc86002487ddd5518c8209800921f76a55a4b0c86002487dda9519263ed800921f76a5743ec026002488bda9518fb321800922387e9463ecc86002577dda95d1463ed800921f76a4921745360027598e196a546321800921f76a5905d146600248835a9518fb249800921463ecc8094226002487dda9571463ed800922266a57458cfb6
  | 6, 2, 5 => 0x2487ddd56a58e5d18009220e6a546478fb60024886df76a5463218009222677d393ecc860025a835f76a5463ed8009a9f76a4fb3205f6002487ddb1518c81ed8009220e6a5463ec976002487dd8e538c80f58009aa486a5743ec256002487dd4a3ecc80f5a77921f76a5463ecc87001f76a546448fb039800921f771d8e518b06002487dda9638c8211800922156a546320256
  | 6, 2, 6 => 0x26a921f75d0fb0f5800921f7785a93ec926002487dda9518c81ed800002717dde13ecc8500248861a963946321800921f76a5464b0a36002488e18e518c8095800922157dd463203d6001f76a5463ecc82598009c5f7745a0518c86002488e5f76a5463ed800921f76a54642cfb6001f76a556518fb039800921f76a508320536002487dda96196c519800921f7715463ecc86
  | 6, 2, 7 => 0x2487dda1518fb321800921f76a5741ec726000007dda963974039400921a9620fb3202560025b7dda9518fb321a7598e48865a9518c87002486a5393ecc8049800922366a5463ec926002487dda95d0ab1ed800002487dda9639125002757d5a9518fb321800921f76a57f595466002487dd8e518c803d8009d6316a5463ecc86001f76a5463ecbf01d800921f7705683ecc86
  | 6, 2, 8 => 0x2487e9f73ecc8175800921f7620fb3203d6002486a58e3205d095800921d16a54632025600275921463ecc803d80099e1f6a5463ecc86002487ddc0518fb321800922387dd745187b600248909f7518f1321800921f76a56a518fb600275885a9518fb321800922307dda9639746002487dda96396c519800921f76a5785d0c86002488e21f518fb321a58921f76a5463ecc87
  | 6, 2, 9 => 0x271921f7784fb321800921f76a5463ec4a6002487dda963d8e519800921f76a56f3ecc86002487dda93ecc810d800921f76a5823207b6002617dda9518fb321800921f76a579518c8600256921f771d463ed800922196a5463ac926001f76a5463ecc903980092238525463ecc86002487dda964d6832180095df7705463ecc860024873d463ecc8095800921f7518fb3202d6
  | 6, 2, 10 => 0x2486a5463eccb095800922267dda9639746002677dde4518fb321800002487dda95d1165002487dda963974039800921f7638c81743d6002487ddd1518c80f5a60921f76a5464b0c87002487dda95a0fb321800921f76a58e36cc860027192236518fb321800921ff7dda9518fb6002387dd463207b0398009221f6a4fb3205d60026a92238898fb321800921f76a546480fb6
  | 6, 2, 11 => 0x248839a9639462e1800921f76a587518c86002487dda9519123ed800921f76a5462cc7b6002487dda965d883ed800921f77912f3207b6002487dda95d1461098009223866d74518fb69ae487dda9568fb321c0096a0d6a5463ecc86002487dda9595461ed800922327dd8e518c86002757c5a9518fb321800921f76a58e320486001f76a58e51892039800921f76a5741ec5d6
  | 6, 2, 12 => 0x248899393ecc80f5800921f76a58e5b8c86002488e1f73ec92175800921f76d1463ecc8600275922266a5743ed8007dda93207b1740e6002487dda964146321800985f76a5823ecc86002267dda9638c8039800922387dd4649cc860025a7dda9639462fd80096a487dda9519276001f76a574518fb03980096a097dda9518fb600248899a958cfb321800921f7749a9518c86
  | 6, 2, 13 => 0x2487ddc7518fb2f98009a2266a5463ecc8600248869f76a5463ed800921f76a5464b0bc6002488e1db518fb321800921a9579463ec256002487dda9559463ed800922387dd7f518c86001f76a546320420398009d6488c9463ecc869d648865a95d1463edc00921f76a582480fb60023866d463ecc803980095df76a5463ecc86002486a5743ec25081a54921f76a5463ecc87
  | 6, 2, 14 => 0x2487dd5e518fb0f5800922387dd46498fb6002485d1463ec3d09580093df76a5463ecc86002487dda94d0c81ed800921f76a5273205d6002487dda9518c8119a759a9f76a58e3ecc8700000921f76a58e5d1400921f77896c518fb6002487dda951916249800921f775574518e36002488e1463ecc80498009222c7dda9518c8600248809a9518fb321800921f76a552518926
  | 6, 2, 15 => 0x1f77554638cc8039800921f77c1a96397460026a6a53f3ecc8095800921f76a4fb320736002487dda95d0fb15d800922266a58e5f4c86002487ddc15d1463ed80000275829a9518fb5002487dda95fcc8175800921a9568fb320256001f76a53f3ecc8009800921f76a5463ecba6002487dda9658fb321800921f76a58e5d0e3600248919f7518fb321800921f770da95187b6
  | 6, 3, 0 => 0x261865a9518fb321800922398e1f7518fb6002483ecc817425089800921f76a5463ecc96002487f1f76a58e321800921a9518fb2e0196002486a5463ecc8069800518fb3203d0940e60025a921f7715463ed800921f76a5865189260024877d463ecc8095800921463ecc82c4256001f7681463ecc80058009220d6a54649cc86002487dda953d46321800921f76a5463f8c86
  | 6, 3, 1 => 0x250921f76a5464b1800922196a54632080600248861a9620fb321800922246a5463207b6002487dda93ecc82758009a9f74fcfb3203d6002758e231518fb321800921f76a5263ec5d6002488e1f7518c81ed8007ddc1518fb3200e600268899a94e4fb321800921f7568fb3203d600248899f76a4fb121800922387dd464b0a3600248829f76a58e51980092232885f73ecc86
  | 6, 3, 2 => 0x2487dda94b0a3175a6a921f76a5995d0fb7002487dda95d1463ed800921f76a57857946600271681463ecc8095800921d3518fb320256002488e1f75a9463ed800921f7714fb3205d6002488adf76a58e5d18009d648829a9518fb69aa487dda95d0fb381c0092226518fb3200f69d6487dda9518fb319c00921f76a58e518926002677dda9518c81ed8009c66a7dda9638c86
  | 6, 3, 3 => 0x2487dda9518c8221800921f76a58e378926002488e1f7519203ed80092df76a4fb3205c600248835c5518fb321800921f76a546320426002618e1f7518fb321800921f76a546460fb6002488e19b518fb321800921f76a546404c86002487dda9639744fd80092232855f7518c860026e7dda963946321800921f76a4c81ec5d6002486a5463eccd071800922267dda9638c86
  | 6, 3, 4 => 0x9d648865a9518fb321c00921f76a58e5d5746002488e1463ecc8169800921f76a546320876002756a5463ecc809d800921f76a5743ec426001f76a5743ecab0398009220d6a5463207b60026a7dda9510fb321800921f7518fb3383d6002487dda96395e4bd800921f76a574518536002487dde86a5463ed800922387dd683ecc8600275855a9518fb3218007dda9518fb3200e6
  | 6, 3, 5 => 0x2617dda93ecc817580092221829f76a4fb6002487dda9378c81098009a1f777d463ecc86002486a5464c8fb321800922387dd46448fb6002487dda95d13e3ed800929f7518fb3203c60024887da95d12f3ed800921f76a5825d0fb60026a7dda9639853218009b5f76a56b518fb6002758e1f1518fb321800921f76a564518fb6002487dda9519193ed800921f76a57e518c86
  | 6, 3, 6 => 0x2757c5a93ecc81758009223880d463ecc8600248885f76a4fb2498007dda9608fb3200e6002488e1f7559463ed800921f7725463ecc8600248518fb3203d095a5e921f76a574518fb7002578e1f7518fb321800921f77554638cc86002487dda9480fb175800921a9518921ec256001f76a546320530398008e1f75d1463ec0e6001f76a5464c0fb321800921f7535463ecc86
  | 6, 3, 7 => 0x2487dda95187b13d800921fa7dd8e518c86001f76a5743ec5d039800002488e1f7639745002487dda9639740958009a9f7789463ecc86002487dde2518fb249800921f76a5123ec5d6002487dd462487b0f58007dda9518fb320b96002488d9a9518c81ed800922197d1a9518c86002487dda9639740f5800921f7705463ecc86002487dde45d12f3ed800921f7785a93207b6
  | 6, 3, 8 => 0x2487dda9558fb175800921f7518fb248226001f76a5463ecc819580092246891463ecc86002487dda95192c3098007dda95193a3ecc8600248879a9518fb3218007dde44bcfb3200e6002577dda93ecc81758009aa487dda95b0fb6002487dda9639742e180092215829f76a5466002487ddea6a58e5d18007dda9595463ec0e600248865a95191e321800921f7755a4518c86
  | 6, 3, 9 => 0x2487dda95d0fb26d800921f76a4fb3204e6002487dda95190a249800921f7518fb320236002637dda9620f23218009a9f76a5433ecc8600248855f76a546249800921f76a593518c86002487dda95d14e3ed800921f76c5463ecc86002487dda96958e321800921f7518fb320316002487dda96397428d8009221f7dda95d0fb60024887da9639463218009220e7dda95a0fb6
  | 6, 3, 10 => 0x248899a93ecc8189800921f76a554518fb6002487dda93ecc8299a6a921f76a5993ecc87002487dda93ecba175800921f7790fb320666002487dda9518fb3218009a1a9518fb320256002486a578518c8095800921f76a5743ecbd60026a7dda95b13f3ed800921f76c0fb320576002488e2266a58e321800921a9518fb320136002487dda65d1463ed8009222b7dda9638c86
  | 6, 3, 11 => 0x263851f76a5463218007ddc36a5463ec0e6002488e9f7518fb321800922417dd463ecc86002487dd463ecc8239800922477dd3e3ecc869aa48865f76a5743edc00921f771d463ec996002488e1f763946249800921f76a55d518fb6002487dda95d0fb1c98007dda9518fb320616002487dda9518e724980095e0e7dda9518fb6002487ddcc6a546321800921f76a5743ecab6
  | 6, 3, 12 => 0x24871d463ecb0095800921f769d8e518c8600248891a95d1463ed800922387dcc81ec5d600248865a9519203ad800921f76a4fb320146002488e2267dd8e321800921f76a546320536002488e1f75d1463ed800986196a5463acc86002486a58e4bcc80958009a1f7518fb3203d600248861d3518fb321800921f76a5883ec926002487ddd55d546321800921f75e1463203d6
  | 6, 3, 13 => 0x2487dda95d0fb30d800921f76a5723ecc8600263861f76a546321800921f76a58e2485d6002487ddd16a546249800921f76a5464a0fb6002487dda96395e321800921f76a5823ecc86002677dda95d1463ed800921a963974320256002759aa38518fb321800922387dd463204260027592238518fb249800921f76a5463ec356002487dda9519143218009220e7cda9518fb6
  | 6, 3, 14 => 0x275825a9518fb321800921f76a565518fb6002488e1dd518fb321800921f76a5743ec5d6002487dda9518c81a1a7592238865463ecc8797a487dda9518fb321c009221f6a5743ecc86002487dda9518fb319800921fe6a546320786002487dda95d12f1ed800891a9518fb3200e6002486a546488c8095800921f773d463ec926002487dd8e4bcc80f58008e1f7518fb3200e6
  | 6, 3, 15 => 0x2487ddce518fb321800921f7519023203d6002486a5463eccc321800921f7519223203d6002487dda95187b1218009b1f76a574518fb6002487dda93205d109800921f76a5463ecb36002487dde44bcfb3218009223866cfb3205d6002488e1f75d13e3ed800921463ecc80940f6002487dda95d0fb0498009218e518c8094226002487ddea56d463ed800921f7639743203d6
  | 6, 4, 0 => 0x2488e0fb3205d1698009c6487ddd1518c8600257839a9518fb321800921f7765463ecc8600248861463ecc80f5800921f76a5463206a6002487dda95d05d14d800921f76a5463ecc0600248835a95d1463ed8007dda93ecc81740e6002486a56c518fb095800921f779574518fb6002487dda9665462b5800922266a5393ec926002487dda9639464998009222f6a58e518c86
  | 6, 4, 1 => 0x2487dda94d0fb3218009221f6a58e3ecc86002487ddd538cc8175800969f76a5463ecc569d648821a9518fb321c007dda93205d14c0e6002487dd6c518fb0f5800835a9518fb3200e6002487dda9519093ed800921f76a5744d8fb69d6487dda9630fb321c00926488e1463ecc86002487ddc563946321800002677dda9638c85002487dda9518c80dda75941f76a5463ecc87
  | 6, 4, 2 => 0x2488d9a95d1463ed80092232518fb320256001a9518fb24825039800921f76a5813ecc86002487dde450cfb321800921f76a58e5d07b6002487ddaf6a4fb321800921f76a546444fb60000092238899743ed400921f7785a95d0fb600248899a95d0fb095800921f76a56d518fb6002483ecc81743d095800921f76a5463ec6b6002487ddc36a5463ed800921f7699463ecc86
  | 6, 4, 3 => 0x248899f75d0fb0f58007dde16a4fb3200e6002487dd4b3ecc80f5800969a9518fb2fc2560026a7dda94fcfb2498009223d7dd463ecbe6002487dda91ec5d13d8009d65a8e1463ecc860026a891f76a4fb32180099e487dda9638c86002487dda9639742c1800921f76a55a3ec9269aa487dda95d12c3edc00922297dda9518fb6002637dda951925321800921f7704fb3205d6
  | 6, 4, 4 => 0x2487dda9639683218007dda9518fb13c0e6002487dda96394648180098df774d463c8c86002488e1f75d0fb2ad800922246a5463ecc86002487dda96397456d8007dd463ec920f40e6002487dda9518c82958008d9a9518fb3200e6002487dddf518fb249800921a95b8fb320256002617dda963946321800922387dd463ecc86002487dde8785a93ed800921f7518e33202c6
  | 6, 4, 5 => 0x2196a5463acc8039800921f76a4fb3205d6002487dd463ecc8165800921f76a58e519126002488e226518fb2498009c5f7785463ecc86002487dd6e3ecc80f5800922387dd46320536002487dda95c5463ed8009d5f16a58e518c860025a7dd463ecbf0f5800921f77c175518c8600248839463ecb80f580099df76a5463ecc86002487ddb6518fb231800922196a574518eb6
  | 6, 4, 6 => 0x26c7dda9518fb32180095df76a58e518c86952487dda963946321c007dda9518fb320066002636a5463c8c80958009c5f7681463ec92600248831f76a5463ed800921f7518fb320776002487ddd3518fb249800922387dd823ecc8600248885f76a4c81ed8009a5f76a5463ecc86001f76a5743ec0e02d8007dda9639745180e6002487dd463ecd1321a6a921f76a55a3ecc87
  | 6, 4, 7 => 0x921f76a55a4b1400922387dd65518fb6002487dda95d0fb2b5800921f76a4c8174536002488e1f75d0fb175a50921f76a574518fb700248829a9518fb0958009aa486a58e32025600248835a9518fb321800921f7795463ecc86002487dde2518c81ed800925a9518fb320246002487dda9564fb321800921f76a58e559466002487dda95d1413ed800921f76a58e320026
  | 6, 4, 8 => 0x2487dda95d1464598009aa487dd8e3203d6002487e5f7518fb3218008e1f73ecc81740e6002487dda9518fb291800921a9518fb248256002487dda95d1525198009b6487dda963974600263921f76a58e5d18009221f6a55e518fb6002487dd463207b08980098df7518f23203d6002487dda95d0fb2a18009d65a839a9518fb6002487dda9639123798009e6488e1463ecc86
  | 6, 4, 9 => 0x1f76a552518c8039800921f7785a93ecc86002487dda9594fb175800921f77b9a9518c8600248865f76a5464818009223c7dd463ecc869aa487dda9638c82b5c00921f76a5463201f6002486a5463ecc80ed800921f76a599518e060026a921f76a5741ed800986197dda9518c86002487dda9621263eda75921f76a58e5d0fb7002677dde44bcfb3218009220a7dd463ec3d6
  | 6, 4, 10 => 0x2487dda93ecc0175800922387ddc3518fb6002487dd463ece4321800922266a57f4e4c86002487dda9518f3321800921f76a5463ec4f600000921f76a5785d1400921f76a5865d14669d648839a95192c3edc0099df7791a93ecc86001f76a546458c80398007dda95d12f3ec0e6002487dd463ec920f58009d6217dda93ecc86002488d9a9518fb3218009d6217c5a93ecc86
  | 6, 4, 11 => 0x2487dda95d0fb1998009c6487dda96397460027592238518c81ed800921f76a546320866002487dda95d1563ed80092238518fb320006001f76a586518c803980098df76a585518c8600248839a9519222e1800921f76a584518c86002487dda96395b3218007dda9518fb1200e6002487dd463ecc82358007ddab518fb3200c6002487dda9620c81ed8009223867d463ecc86
  | 6, 4, 12 => 0x921f76a58e12140092238891463ecc8698a487dda9518fb321c009223f7dd463ecc86002759a9f76a5743ed800921f770da93ec5d6002488e19b63946321800921f773d463207b600275855f76a5463218009d6157c5a9518c86002487dda9518fb0c9800921f76a58c3ecc86002487dda95d0fb02d800921f76a54614c4f6002487dda963974519800922196a5463acc86
  | 6, 4, 13 => 0x2487dda963974379800921f76a5955d1466002486a58e320250818009d648899a9638c86002687dda9518fb249800921f76a58e5d0426002487dda95d10e3ed800921f76a578518926002487dda9518fb31d80099e387dd463ecc86002487dd2f3ecc80a1800921464c4fb320256002487ddec6a5463218007dda9639463200e6002487dd46410fb3218000025a835a9518fb5
  | 6, 4, 14 => 0x2487dda9320a5175800921a9521463ecc860024880df76a5464b18009a2267dda93ecc86002488e1f73ecc8175a50921f76a5463ecc87002487dda95d9463218009220f6a5463ecc86002487e9463ecc8095800921f7775a95d0fb600248865a9608eb3218007dda9639743ec0e600248899a94e4c81ed800921f76a58e448fb6002487dda9518fb075a75922196a58e518c87
  | 6, 4, 15 => 0x9d6488c1a9518fb321c007dda93ec5d13c0e6002487ddcf519203ed80098e186a5463c8c86001f76a58e378c8039800921f76a546454c86002487dda955cfb321800921f76a58e4bc926002487dda9639855d1800921f751905320366002487dddf5fd46321800921f76a5464b0ad600248891a93ecc8175800985f773d463ecc86002487dda9639744e58009a6387dd463ecc86
  | 6, 5, 0 => 0x2487ddc163946321800921a9524fb320206002488e1f73205d14d800921f76a58e5d0926002487dda951916321800921f76a5744bcfb6002488e20d518fb321800921f76a55e5187b60025a9220d6a5463ed800921a95d1461ec256002487dda9549463218009b6487dda9638c86002486a5463fcfb3218009218e518c80f4256002487dda95a4fb32180099df76a4fb3205d6
  | 6, 5, 1 => 0x2487dda9518fb1218006a5463207b0940e6966488e1f7518fb321c00921f76a574458fb6002488d9c36a5463ed800921f76a5353ec926002487dda94bcc8109800921f76a54648892600248885f76a5743ed80098e487dda9620c860024887d463ecc80f5800921f7785c36a4fb6002487dda93ecd513d800921f76a574458ab6002487dda9638c815d800921f76a5833ecc86
  | 6, 5, 2 => 0x2487dda9649463eda487dde16a4fb3203d7002487dd463ec9203d800921f76a55a3207b6002487dda9518c8159800921f76a574320426002487dda961946321800969f76a56e3ecbf6002487dde25d1463ed800921f76a55a4b0a36002487dde46a58e5d1800922186a5463ec92600248859f76a546321800921f76a552320426002488e1463ec92095800921f75d1461ec3d6
  | 6, 5, 3 => 0x1f7789463ecc80398009c6317dd463ecc86002488e236518fb3218007dd463207b0f40e6002487dddf518c81ed800921f75d1463ec226002488e1f7784fb321800921f7518fb2c0306002487dda95e8fb321a488d9a9518fb3203d70026a7dda94fcc81ed800885f76a4fb3200e6002488b9f76a546321800921f76a580518c8600248835a93ecc8175800921f76b9463ecc86
  | 6, 5, 4 => 0x2487dda9518f9321800921a95fd46320256002487dda9639742ad800921f76a4fb2905d6002486a4fb2485d095a6a921f76a599638c870024889df76a5463ed800921f76a57b3ecc86002488e1f7518fb13d800921f76a58e518c86002487dda95d1433ed800922157dda95d1466002487dda9514fb321800921a951927320256002487ddd3519263ed800921f76a5913ecc86
  | 6, 5, 5 => 0x2488e219518eb321800855f76a5463200e6002487dd4649cc80f5800922387dd84518c86002487dda9649823ed800921f76a5463ec6f6002487dda9639743ed8009221f6a578518c86002488ca0a7dd463ed800921f76d5a9518fb6002488e226518c81ed80092238845463ecc86002487dda959cfb321800921f76a5463ec506002487dda9518d71ed8007dd463ecc80880e6
  | 6, 5, 6 => 0x2487dda9638de321800922196a57d518c86002486a546498fb095800921f76a595518c86002487dda96616e321800921f75fd463203d60024890df76a4fb3218009c5f7681463207b6002486b5463ecc80898009a9f76a5743ec0e6002487ddd3518c81ed800921f73ec921743d6002488e1f763974519800921f7518fb33c3d6002487dda9558fb225800922366a4fb3205d6
  | 6, 5, 7 => 0x2488e1f7518fb31d800921f7761a9518c86002387dd8e518c80398009a9f7789a93ecc86002487dda96393e3218009221f6a58e4bcc86002487dda9518fb2c9800921f76a58e608c86002488f20d518fb321800921f76a5885d0fb6002487e9463ecc803da75922136a5463ecc87002488c9f7518fb249800921f76a58e5d16b6002487dda93ccc8175800921f76a4fb1744f6
  | 6, 5, 8 => 0x2487dde46392f321800922046a5463ecc8600279921f76a5743ed800921a9518c81ec256002487ddcf5d1463ed800921f76a58e595466002486a5464b0a3095800921f76a45d14c4f6002487dda9639741758007dda9620fb3200e6002487ddd16a574519800922196a4eb3205d6002487dda95b8fb249800921f7519263ec3d600248715463ecc80958009d6488e174518fb6
  | 6, 5, 9 => 0x1f773d463ecc8039a75921f76a55a3ecc87002487dded6a4fb3218007dda9638c81740e6002487ddee785a9321800921f76a58e508c86001f7745a9518c803980094e487dda95d0fb600248885f76a4fb321800969f76a546494fb6002488e206518fb321800921a1518fb32025600275881a9518fb3218009d638518fb3200e6002487dda9548c81c9a50922387dd463ecc87
  | 6, 5, 10 => 0x2637dda9518f22498009221f7dda9638c86002487dda963892225800922387dd46458c86002717ddd0518fb321800921f7789463ecc86002488e1f75d12f3ed800921f76a4fb2ac486002687dda95fd46321800922266a5744e4fb6002487dd463207b0f5800922387dd52518c86002488d9e16a4fb321800921f76a546320476002487dda95192c381800921f75192c28c3d6
  | 6, 5, 11 => 0x248839a958d463ed8007dda9518fd3200a60026a921f76a58e249800922387dd463ec486002266a5393ecc8039800921f76a5463b4c86002486a546480fb095800921f76a58e3c0c860026a7dde06a4fb321800921f7518fb320226002677dda95d12f3ed800985a9518fb320256002487dda96394e321800921f76a58e354c86002487ddeb518fb321800921f76a54a3ecc86
  | 6, 5, 12 => 0x26a921f76a5743ed800922197dda9608c86002487dda95190a321800922246a586518c86002487dda962946321800921f76e9463ecc86002487dda9548c8175a75981f76a5463ecc8700263921f774d46321800922157dda9518c86002487dda9518fb06d800922387dd86518c86002487dda9518d8321800921f76a59f5d0fb6002487ddc36a58e519800921a95a0fb320256
  | 6, 5, 13 => 0x2487dd463ecd0321800921f76a54639cc86002488e1f7514fb321800921f7751463ecc86002487ddc46a5463ed8007dda9579463ec0e6002487dda95192c3bd800921f75a0fb3203d6001a95d1463ec250398009aa487dda9320426002486a546448fb095800921f7519203ec3d69aa48865f76a58e321c00922287dda93ecc86002617dd463ecc80f5800921f76a5163205d6
  | 6, 5, 14 => 0x2487dd46448fb0f5a75959f76a5463ecc87002487dda9620fb321a6a922307dda93ecc87002487ddae3ecc81758009a9f76a5744fcfb6002486a556518fb095800921f76a5863205d600248891a9639463218009d5f1518fb3203d6002487dda95d15a3ed8009a1f76a5463207b6002576a5463ecc8095800921f76a59b639746002488e1f763946321800921f76a4fb174486
  | 6, 5, 15 => 0x2577dd463ecc80f5800002486a58e5d02550027592238518fb321800921f76a4fb3204b6001f76a55a3ecc8039800921f76a551518c86002487dda9639623218009be487dda95d0fb60025a7dda9518fb251800922227dda93ecc86001f75d1463ec3d039800921f777d74518fb6002487dda9638c814d800922387dd8e5d0fb6002677dda963946321800921a9518fb320906
  | 6, 6, 0 => 0x2487ddc7518b01ed8007dddf518fb3200e6002487ddcf518fb321800921f77bd463ecc86001f76a5463f0c8039800922387dcfb1744f6002487dda9638c8175800921f7745a9518c86002488e1f7638de321800921f76a54643485600248861a9519263ed800921f76a4fb3208a6002487dd56518fb0f5800921f76a54643cfb60024890e387dcfb321800002487dda96395e5
  | 6, 6, 1 => 0x2717dda05d1463ed8009220d6a58e518c86002717ddc2518fb321800921f774d74518fb600248865a9518f8321800921f7779463ecc86002487dda95d13c3ed800002487dd8e5d03d5002487dda9639743ad800921a9518fe320256000009221f6a5743ed400922387dd8e4f8c86002487dda95190c3ed8009223889974518fb6002487dda9638c8049800921f7518fb3202b6
  | 6, 6, 2 => 0x2487dda93ecc8085800921f76a58e4d8c8600248871a9518fb321800921f7518c81ec0f600248849a9518fb321800921f77a574518fb600248861a9518c81ed80092229885f76a4fb600248899a94e4fb32180092238518c81ec25600238899463ecc8039800921fa518fb3203a6002487dda9518fb32d800921f76a58e5d0ad6002487dda9518e5321800922266a53e3ecc86
  | 6, 6, 3 => 0x24c7dda9518c81e9800921f76a56c5187b6002487dda95b927321800921fa7dd463ec926002487dd463ecc80a5800921a963946248256002488e2217dcfb321800921f773d823ecc86002487f5f76a5463218007dda9518fb320086001f774d463ecc8039800969f76a54649cbf6002487dda93ecd332180000257839a9518fb5002488e1463ecc8089800921f76a4fb2c85d6
  | 6, 6, 4 => 0x2486a54632042095800921f7639462483d6002488d9a9639463218009d6146a5463ecc8600248891e2518fb321800921a93207b174256002677dda95d0fb321800002488e226638c85002487dde16a58e3218009221f6a5463ec92600248899a9638c8095800921f76a55e518fb6002487dde76a4fb321800921a95d1463ec256002487dda93ecc80a9800921f76a5743ec206
  | 6, 6, 5 => 0x2487dcc81ec5d0f5800921f76a5463e8c86002488e2157dd46321800922267dd8e3203d6002579220e6a5463ed800921f75d1463ec3d6002717dde16a4fb321800921f76a57c5d0fb6001a9518fb3202503980000263861a9518c85002487dd4c518fb321800921f76a594518fb6002487dda9518fb135800921f76a58e5184f60024866d463ecc803d800921f76a568488c86
  | 6, 6, 6 => 0x2487dda9518fc321800921f7518fb32011600260921f775546321800921f76a4fb320746002488c9f7518c81ed8009a9f76a53f3ecc86001f76a5462487b039800921f76a55a5192c6002487dd46320420f5800922266a5654e4fb60026a922387dd743ed800921f7788fb3205d600248899f76a5741ed800921f7519013203d6002487dda9568fb3218009c66a7dde43ecc86
  | 6, 6, 7 => 0x969f7715463ecbf6
  | 7, 0, 0 => 0x92238899463ecc86002487dde16a5463ecc8700248899a9518fb320257002486a5463ecc80940e70024d921f76a5463ecc87002488e1f7791463ecc87002487ddf16a5463207b7002487dda94e4fb3205d7002487dda9518fb3205f7002487ddc76a5463207b7000007dd463ecc80f40e6002487dda9519363ecc87001f76a5463eceb3200e700000921f777d463ecc86002488e1f7518fb3209270025a921f76a5463ec927
  | 7, 0, 1 => 0x2487dde46a4fb3205d7002487dda966d463ecc8700248899f7518fb3203d7002487dd463ecc80f40e7002487dda9518fb3205c7002487dda963946320b07002487dda9681463ec927000009c5f7681463ecc86002487dda95190d3ec9279aa487dda95192c3ecc8800000921f774d463ecc860026a921f76a53f3ecc87002487dda9518fb3206e7002487dda93ecc82485d7002487dda9639463207b7002487dda9518fb248917
  | 7, 0, 2 => 0x1f76a5463ecc80380b700271921f7681463ecc87002486a5463ece3320257002487dda95d1463ecbf7002487dda95193d3ecc8700000921a9518fb320256002757ddf16a5463ecc87002487f9f76a5463207b7002487dda9518fb3205a700260921f76a5463ecc8700248839f76a5463ec927002487dda93ecd53205d7002487dda9519263ecc87002487dda9518fb3c8927002488e1f7518fb320ab7002487dd463ecc80f4347
  | 7, 0, 3 => 0x2487dda9518fb320ad7002488e1f7518fb3205d7002487dd463ece33203d700256921f76a5463ecc870024880df76a5463ecc87002487ddbf6a5463ecc87001f76a5463ecc82fc0e7002486a5463ecc80941e7001f76ada9518fb3200e700000921f7518fb3203d6002487dda9679463ecc87002487dda9519413ecc87002487dda9518fb3acc8700000921f76a5462487b6002487dda95192c320a37002487dda93ecc82ac5d7
  | 7, 0, 4 => 0x2487dda95d1463ece07002487dda9608fb3acc87002487dda9519203ecc87002487dda9518fb3a8c870026a921f76a5463207b79d6487dda9639463ecc88002487dda95d1464bcfb7002487ddf36a5463ecc87002488e1f76a5463207b7002487dda93ecc817453700263921f76a58e518c87002487dda95191a3ecc87002487dda9518fb334c87002487dda9518fb320a8700248865f76a5463207b7002487dda9518fb320287
  | 7, 0, 5 => 0x2487dda9518fb32066700271921f76a58e518c87002487dda9559463ecc87002487ddc76a574518fb7002487dd464fcfb3203d7002487dda9518fb320be7001f76a574518fb3200e7002487dda9519123ecc87002487dda9669463ecc87002488e1a966d463ecc87000009a1f76a5463ecc8600000921f76a578518c86002487dda966574518fb7001f76a5464bcfb3200e7002487dda9568fb320a37002486a5464fcfb320257
  | 7, 0, 6 => 0x2487dda9518fb320bf700000921f76a58e5d0c86002487dda963974518fb7002487ddab6a5463ecc87002759a9f76a5463ecc8700248865a9518fb3acc87002487dda9518fb320af7001f771da9518fb3200e700275921f76a5463ec92700000921f771d463ecb06002488e1f766d463ecc8700276921f76a5463ecc87002487dda9518fb3208f7002487ddf16a574518fb700000921f76a58e4bcc86002487dda9518fb3200b7
  | 7, 0, 7 => 0x2487dddd6a5463ecc87002487ddc16a5463ecc87001f76a58e518fb3200e700000922186a5463ecc860000092238518fb3202569d648865f76a5463ecc88002487dda9518fb1744f7002487dda963946378c87002487dda963946320427002487dda95190e3ecc87002486a5463ecc80f425700000921f76a546488c86001f77c5a9518fb3200e700263922197dda9518c8700268921f76a5463ecc87002487ddd56a54638cc87
  | 7, 0, 8 => 0x2487dd463ecc80f4257002488e1f7518fb3acc870024891df76a5463ecc8700000921f76a56c518fb6002486a5463ecc828c2570025a921f76a5463207b7002487dda963985518c87002487dda95192c3207b7002487dda9639464e4c879d6487dda9518fb3e0c88002487dda966cfb3205d700000921f7518fb3200f6002486a5463ecc82e0257002487ddad6a5463ecc87002487dda9519443ecc87002487dda93ecc81745c7
  | 7, 0, 9 => 0x2487dda9518fb380c87002487dd463ecc828c3d7002487ddb36a5463ecc8700248885f76a5463ecc87002487dda9549463ecc87002487dda951916320ab7002487ddbc6a5463ecc8700249921f76a5463ecc8700000921a93ecc8174256002487dda963946320927002487dda95f5463ecc87002487dd463ecc82e03d7002487dda95192f3ecc87002487dda93ecc81745a7002487ddf56a5463ecc87002488c5f76a5463ecc87
  | 7, 0, 10 => 0x2487ddc76a5463ecc87002487dda9619463ecc8700000922327dd463ecc86000007dda9518fb2480e600248865f76a574518fb7002487dda9681463207b700000922267dda95d0fb600000921f73ecc81743d6002487dda93eceb3205d7002487dde46a58e518c87002487dda9665463ecc87002487dda9519263ecf27002487dda9519163ecc87002487dda9518fb320a17002487dda95d1463ecc87002487ddd56a5463ec927
  | 7, 0, 11 => 0x2487ddca6a5463ecc87002487dda9518fb320857002487dda963946320ab70026a921f76a574518fb700248839f76a5463207b700000921f76a56e3ecc8600271921f7755463ecc87002197dda9518fb3200e7002487ddf16a5463ecc87002487dda9519433ecc8700000969f76a5463ecbf6002487dda9518f23207b700275969f76a5463ecc87000009220e6a5463ecb86002488e1f76a574518fb7002487dda9518fb3a0c87
  | 7, 0, 12 => 0x2487ddd06a5463ecc870025a921f76a5463ecbf7002487dda9621463ecc87002487dde46a52f3ecc879d6487dda95192c3ecc8800248899f76a5463ec9270026a7dda9518fb3200e7002487dda9518fb2480e7002487dda9519173ecc8700263921f76a5464b0c87002487dda9639463ecc87002387dda9518fb3200e7002487dda9518fb3bcc87002487ddb06a5463ecc87002488e1f7518fb320be7002487dda95b1464fcfb7
  | 7, 0, 13 => 0x2486a5463ecc81ec257002487dd463ecc80f4387002487dda93ecc82fc5d7002487dda9518fb320997002487dda9518fb3d8c8700279921f76a5463ecc87002487f9f76a5463ecc87002486a5463ecc8094247000009220a7dda9518fb6000009aa487dda9638c86002487dda9518fb388c87002487dda9639463205d7002487dda951922320b87002487dda9638fb378c870000098df76a5463c8c86002488e1f7518fb320bf7
  | 7, 0, 14 => 0x248865f76a5463ecc870025d921f76a5463ecc8700248835a9518fb320bf7002486a5463ecc82c0257002488e1f75192f3ecc8700263921f76a5463c8c8700248899a9519393ecc87002487dda9518fb38c927002487dda95d0fb320ab7002488e2317dd463ecc87002487dda9675463ecc870024891e387dd463ecc87002487dda9518fb3206770024c921f76a5463207b700000921f76a5463ec92600253921f76a5463ecc87
  | 7, 0, 15 => 0x2487dda9518fb3200070025a7dda9518fb3200e70026a921f76a5463ecc87002487dda94bcfb3205d7001f76a5464b0fb3200e7002487dd463ecc82c03d7002487dda967d463ecc87002487dda9518fb3e0c87002488e1f76a5463ecc87002487dda9519003ecc87002487dda9518fb320897002488e1f75d1463ecc870025a921f76a574518fb7002677dda95192f3ecc87002487dd463ecc81ec3d7002487dda95d1464b0fb7
  | 7, 1, 0 => 0x248891f76a5463ecc87002487dda968174518fb7002487ddc26a5463ecc87002487dda9569463ecc87002487ddda6a5463ecc87002488e1f77c5463ecc87002487dda966d8e518c87002487dda9595463ecc87002487dda9518fb3203c7002487dda9518fb320277002487dda95d0fb3205d700272921f76a5463ecc87002488e1f771d463ecc870025a921f771da9518fb700248855f76a5463ecc8700275921f76a5463207b7
  | 7, 1, 1 => 0x2487dda95d163518fb7002487ddf16a4fb3205d700248839f76a574518fb700000921fa7dd463ecc8600263921a9518fb320257001f76a5a0518fb3200e700000921a963946320256002487ddc76a4fb3205d7002487dda95d1463ecf27002487ddcd6a5463ecc870026f921f76a5463ecc87002488e1f7639463ecc87002487dda9518fb3209f7002487dda9518fb3201c70026a7dda95193f3ecc87002487dda95193f3ec927
  | 7, 1, 2 => 0x1f76a5463ecc80380a700248835f76a5463ecc8700000921f76a5745187b6002487ddd56a5463207b70020e7dda9518fb3200e700263921f7518fb3203d7002487ddc36a5463ecc87002487dda95193c3ecc8700000921f7639463203d6002487dda9518fb320017002487dda9639463acc87002487dda9638fb3205d7002487ddd16a5463ecc87002487ddb06a4fb3205d7001f76a5463ecf23200e7000009221f6a5463ecc86
  | 7, 1, 3 => 0x2487dda9518c81ec7a700271921a9518fb320257002487dda9518fb3c4c87002487dda9518fb320207002487dda9518fb2e0927002487dd463ecc80f43a70025a921f76a5463ecc8700000922387dd463ec926002487dda9518fb248257002487dda95192c3ecc87000007dda9518c81ec0e6002487dda9518fb320aa70026a921f7791a93ecc87002487dda9518fb2483d7002487dddf519393ecc87002487dda963946320ad7
  | 7, 1, 4 => 0x2487dda9681463ecc8700248899f76a5463207b7002486a5463ecde320257002487dda95190d3ecc8700248845f76a5463ecc87002487dda9518c81ec0e700000921f76a57f518c86002487dda95f1463ecc8700271921f7518fb3203d700000921f76a4fb2485d6002487dda9518fb32091700000921f76a54649cc86002488d9f76a5463ecc87002487dda9518fb348c87002488e2197dd463ecc87002487dda9518fb28c927
  | 7, 1, 5 => 0x24b921f76a5463ecc8700248821f76a5463ecc8700263921f7755a9518c87002487dd463ecde3203d7002488e1f76a4fb3205d7002487dda9518fb3c8c879aa487dda9518fb320a3800000921f76a546498fb6002486a5464e4fb320257002487dda9518fb32036700248865f76a5463acc8700248865f76a4fb3205d700000921463ecc8094226002487dda9518fb3dcc870027a921f76a5463ecc870026a922387dd463ecc87
  | 7, 1, 6 => 0x2487dda9518c81ec75700000921f76a5463207b6002487dda9519373ecc8700000921f76a5464b0a36002487ddb66a5463ec927002487e9f7518fb3203d7002487dd464e4fb3203d700000921f7715463ecc8600275921f76a574518fb7002486a5463ecc82482570026a921f76a4fb3205d7002487dda9518fb3200a7002487dda958d463ecc8700248839f76a5463ecc87002487dda963946320bf700248825f76a5463ecc87
  | 7, 1, 7 => 0x2487dda963974518c8700000985f76a5463ecc86002487dda9518fb320847002486a549518fb320257002487dde4518fb3203d700248875f76a5463ecc87002487dda96397d518c87002487dda9639464bcc87002487dda9518fb3204f700248819f76a5463ecc87002487dd463ecc82483d7002757dda9518fb3200e7002487dda9518e33207b7002487dda95d1463ec48700248791a9518fb320257002488f5f76a5463ecc87
  | 7, 1, 8 => 0x9d5f16a5463ecc86002488e1f7518fb3c4c87002487ddcf518fb3acc870024c921f76a5463ecc87002487ddd56a574518fb70025a922387dd463ecc8700000921f76a5683ecc86002487dda96658e518c87002687dda9519393ecc87002488e1f75192c3ecc870025a921f76a5464b0fb700000921f76a546480fb6002487dda9518fb320827002487dd4e518fb3203d7002486a5463ecc82ac257921f7791a9518fb320288
  | 7, 1, 9 => 0x95df76a5463ecc8600261921f76a5463ecc870024a921f76a5463ecc87002487dda9518fb2c0927002487ddf16a58e518c87002487dda94b0fb3205d7002487dda9518fb320a27000007dda95d1463ec0e6001f7755a9518fb3200e7002487dda95193f3207b7002487ddc76a58e518c8700000921f76a546448fb6002487dda9518fb2487b7002487dd463ecc82ac3d7001f76a5463f4fb3200e7002487ddc36a5a0518fb7
  | 7, 1, 10 => 0x2487dda95191d3ecc87002487dda9518fb36cc87002488e1f7518fb3c8c879d6487dda9518fb38cc88002487dda95d12f3ecc8700000002487dda963974500275921f76a5463ecc8700275921f16a5463ecc87002487dda9518fb2488c70027a922387dd463ecc87002488e1f7681463ecc87002486a5463ecc8174257002487dd46414fb3203d700000921f76a556518fb6921f76a5a0518fb3203d80025a921f76a4fb3205d7
  | 7, 1, 11 => 0x2487dda9518fb320b57002487dde26a5463ecc87002487dda9518c81ec3d7002487dda95e1463ecc8700248801f76a5463ec92700257921f76a5463ecc87002487dda9680fb3205d7002487dda9518fb32048700265921f76a5463ecc87002488e20e7dd463ecc8700248899f76a574518fb70025a9220e7dda9518fb7002487dda9518fb384c87002487dda95d1463ec0e7002487dd463ecc81743d700248839f76a5464b0fb7
  | 7, 1, 12 => 0x921f76a58e51892600248885f77c5a93ecc8700248839f76a4fb3205d7921f771da9518fb320308002487dda9518fb3202270024b921f76a4fb3205d7002487dda9518c82e07b7002488f6387dd463ecc87002487dda95b9463ecc87002487dda9518fb320a07002487dda93ecf23205d7002487dda9518fb320b7700000922387dd463207b6002487dda9518c81ec257002267dda9518fb3200e7002487dda9518fb3207d7
  | 7, 1, 13 => 0x2487dda9519223ecc8700000921f76a546320426000009223866d463ecc86002486a59b518fb320257002487dda95d1463ece3700248865f76a58e518c8700000921f76a4c81ec5d6002487dda9639743ecc8700000922267dda9638c8600000921f76a574518fb6002487ddd56a5463ecc87002487dda9518fb320a97002487dda9518fd3ecc87002487dda9518c828c7b7002487dda96392f3ecc8700263921f76a5463ec927
  | 7, 1, 14 => 0x2487dd9b518fb3203d700275922196a5463ecc87001f87dda9518fb3200e70026a921f76a58e518c87002488c1f76a5463ecc87002487dda9518fb320627001f76a5463ece33200e7002487dda95a0fb320b87002487f1f76a5463ecc87002487dde06a5463ecc8700248855f77c5a9518c87002488d9a9681463ecc87000007dda9518fb3200e6002487dda93ecc81744f7002488e1f76a58e518c87002487dde16a5a03ecc87
  | 7, 1, 15 => 0x2487dda9518fb3203f7002487dda9518fb3200e7002577dda9518fb320b8700000921463ecc80f4256002487dda9518fb320077002488adf76a574518fb7002486a5463eceb320257002487ddcf6a5463ecc8700000921f77554638cc86002719a9f76a5463ecc8700271921f76a5463ec92700275922386a5463ecc87001f76a5463ecc8038097002487dda9518fb3207a7002487dda9518fb3209e7921f76a5464b0fb3207b8
  | 7, 2, 0 => 0x2487dda9519393ec927002487dda9519383ecc879d6487dda9518fb320a38001f76a5464fcfb3200e7921f7755a9518fb3202c8002487dda9579464bcfb7002487dda9518fb378927002487dd463eceb3203d700275922387dd463ecc87002486a5463eccd320257002487dda95192e3ecc87002487dda9518fb3203470026f921f76a58e518c87002487dda95d1464fcfb700000921f7705463ecc8600248899f76a5463ecc87
  | 7, 2, 1 => 0x2487ddf66a5463ecc8798e5a921f76a5463ecc880025a921f76a58e518c87002487e1f76a5463ecc87002487dda9518fb320c57002487dda9518fb320417002487dda9639464b0c870024884df76a5463ecc87002487dda9518fb38cc8700000921f76a5743ecab6002487dda9518fb32075700000921f76a5463ecc8600248899f76a5393ecc870026a921f76a5743ecc8700275921f76a4fb3205d7002487dda9518da3207b7
  | 7, 2, 2 => 0x1f76a5463ecc80f40e7002487dddf6a5463ecc87002487dda9518fb374c87002637dda9518fb3c8c87002487dda95d1463ecb87002487ddea6a574518fb7002487dda9518c82c07b700000921f76a54632053600000922387dd74518fb6002488e1f7755463ecc87002487dda9518fb3201e7002487dda95d1463ec257002487dde46a5463ec927002487dda9518fb320097002487ddf06a5463ecc87002487dda95d1463ec3d7
  | 7, 2, 3 => 0x921f76a565518fb6002488e2266a5463ecc8700000921f76a5743ec5d6002487ddd56a4fb3205d7002488adf76a5463ecc87002487dda9518fb2ac927002487dda96818e518c87001f76a5463ecc82e00e7000008e1f7518fb3200e60026a921f76a58e3ecc87001f76a5463ecc80940e7002487dda9695463ecc87002487dda95d1463eca37002486a5463ecc82fc25700000921f76a5823ecc86002487dda9691463ecc87
  | 7, 2, 4 => 0x2486a5464bcfb320257002487dda9518fb3a4c87002487f1f76a4fb3205d700248839f76a58e518c87000007dda93ecc81740e6002487dda9639463c8c87002717dda9681463ecc87002487ddd36a5463ecc87002487dda95193f3ecc879c6487dda95192c3ecc8800000921f77912f3ecc8600271921f7791463ecc87002486b5a9518fb320257001f76a5463ecc828c0e700248909f76a5463ecc87002487dd463ecc82fc3d7
  | 7, 2, 5 => 0x2487dd464bcfb3203d7002487dda9518fb3d4c87002487dda9518fb2485d7002759220e6a5463ecc8700263921f76a5463207b7002487dda9579463ecc87002486a574518fb320257002487ddc1518fb320b87002487dda95d5463ecc8700249921a9518fb320257002488e2267dd463ecc8700248865f76a5464b0c87002487dda9518fb3202c700248881f76a5463ecc87002488e1f7518fb3200e7002487ddcb6a5463ecc87
  | 7, 2, 6 => 0x2488e1f7518fb38cc87002487dda9518fb320b87002487ddea6a5463ecc8700000922246a5463ecc8600000922387dd463ecc86002487dda9518fb320197002487dda9518fb320257002487c5a9518fb320257002487dda9519083ecc879d6487dda9518fb320b08002487dda9518fb3203d70024871da9518fb320257002487dd74518fb3203d700248899f76a4fb3205d7002487dda93ecc81740e700000921f770da9518fb6
  | 7, 2, 7 => 0x2487dda93ece33205d7002487dd8e518fb3203d7002487dda9518fb320b6700000921f76a4fb3205d6002487ddbd6a5463ecc87002487dda95e1464bcc8700271921f76a5463207b70027598df76a5463ecc870024d921f76a5463ec927002487ddf1518fb3203d7921f7791a95192c3ecc88002487dda9518fb320a37002487dda95fd464e4c870000099df76a5463ecc86002487ddc7518fb3203d7002486a58e518fb320257
  | 7, 2, 8 => 0x2487dda95a1463ecc8700000921a9518fb248256002487dda9519393207b7002488e1f75193f3ecc87002487dda95d15b518fb79d663921f76a5463ecc8800275921f76a58e518c870024890a387dd463ecc87001f76a5463ecc81ec0e7002487dda9518de3207b700267921f76a5463ecc8700000921f76a4c8174536002487dda95d1463ecb07000009220d6a5463ecc86002487dda966d463ec927002487dda95d1463ec7b7
  | 7, 2, 9 => 0x2487dda94fcfb3205d7002487dda95fd463ecc8700000921f7518fb2483d6002487dda9518fb3ac92700000922366a5463ecc8600248865a9518fb32025700000921f7785a93ecc86002487dda9518c82487b7002487dda9519273ecc87002487ddb66a5463ecc87002487ddd16a5a0518c87002487ddc76a5463ecb07002487dda9620fb3c8c87002487dda95192d3ecc87001f76a5463ecc82c00e700248891a95193f3ecc87
  | 7, 2, 10 => 0x2487ddd56a58e518c8700000922196a5463acc86002487dda9519123ecde7002487dda95b8fb320bf70026a921a9518fb32025700248865f7518fb3203d700248851f76a5463ecc87002487dda9518fb3200f7002487dde46a5463207b7002487dda9518fb320027002487dda9518fb320bc7002488e1a9518fb32025700000921f76a5463ec4f6002486a546400fb320257002487dda9518fb320ae700270921f76a5463ecc87
  | 7, 2, 11 => 0x7dda9639463200e6002487dda9518c81ec787002487dda9518c82ac7b7002486a5463ecc80941c7002488e1f7518fb320b870026a921f7518fb3203d700248861f76a5463ecc87002487dda9518fb320247002488e1f7518fb320257001f76a5463ecc80380c70026d921f76a574518fb7002487dda9518fb368c87002487dda9518fb32038700263921f76a574518fb7002488e1f7518fb3203d700000921f76a58e5d1466
  | 7, 2, 12 => 0x922387dcfb3205d600250921f76a5463ecc87002487dda93ecc8174257002487dda9518fb320b07002488c9f76a5463ecc87002487dda9420fb3205d7002487dda93ecc81743d7002487dd463ecc80f43c7001f76a5463ecca3200e700273921f76a5463ecc87002488c1f76a58e518c87002488e1f7518fb320a37002487dda9518fb3207b7002487dda95192c3eca37002637dda9518fb3200e7002487dda9518c81ec727
  | 7, 2, 13 => 0x248899f76a58e518c87002487dda9518fb2fc92700000921f76a546458c86002487dda9639463200e7001f76a5463ecc80380d7002487ddc7518fb320b0700000921f76a5744bcfb6002487dda9518fb3208c700271921f76a574518fb7002487dda93ecc828c5d7002487dda9518fb2488f700000921f76a552518c86002487dda956d463ecc87002487dda968d463ecc87002487dda93ecc82e05d7002487dda9559463ec927
  | 7, 2, 14 => 0x2487dd464b0fb3203d7002487dda9518fb3200c7002487dda95d1463ecde7002486a5463ecc8094207002487dda9519253ecc8700275922266a5463ecc8700000921f76a586518c8600248801f76a5463ecc870025a921a9518fb32025700248839f76a5463ecb87002486a5464b0fb32025700000921f76a5463ec486002717dda9518fb3200e7002487dda9518fb320807002488c9f77c5463ecc87002487dda9518c81ec5d7
  | 7, 2, 15 => 0x2487dd463ecd23203d7002486a5a0518fb320257002487dda95d1463ec927002487dda9518fb320167002487dda9518fb328c87002488e1f7518fb3200f7002487dda96394638cc870026d921f76a5463ecc8700263921f76a5463ecc8700000921f76a58e518c86001f76a5463ecde3200e7002487dda95192f3ec927002487ddd3518fb3c8c870025a921f7518fb3203d7002487dda95d1464e4fb7002487dda95b1463ecc87
  | 7, 3, 0 => 0x2487dda966d463207b7002487dda0518fb3203d7002487dde46a574518fb7001f76a5463ecc82480e7002487dda9518fb3203a700248829f77c5a9518fb700000921f76a4fb1744f6002486a5463ecf2320257002487dda9518fb320c2700000921f76a58e378c8600248899f76a5743ecc87002487dda9518c81ec6e7002487ddf06a58e518c87002487dda9518fb32057700000921f76a58e5d0fb6001f76a5464e4fb3200e7
  | 7, 3, 1 => 0x1f7791a9518fb3200e7002487dda9518fb248857002487dd463ecf23203d7002487dda9518fb320977002487dda9518fb320057002487ddf46a5463ecc87002488e1f7518fb3207b7002487ddf16a5463ec9270025a7dda9518fb320bf7002487dd463ecc80f436700248839a9518fb320b87002487dda9619464fcc87002487dda9518fb3200d7002487ddc76a5463ec92700248839a9518fb3202579e275921f76a5463ecc88
  | 7, 3, 2 => 0x2487dda93ecc81ec5d7001f76a547518fb3200e700248899f76a58e3ecc87002487dda9518fb32030700000922217dda93ecc86002487dda9639464fcc87002487dda95d1463ecab7002488e1f7518fb320b07002487dda9639463ec927002487dda9518fb32094700248839f7518fb3203d7002487dda95191e3ecc8700271921f76a5463ecc8700000921a9518c81ec256002487dda95192c3ecb07002487dda96a1463ecc87
  | 7, 3, 3 => 0x2487dda9519393ecc87002487dda95193e3ecc870024887da95192f3ecc8700000921f7518fb320226002487dda9609463ecc87002487dda93ecc82c05d7002487dda95d16b518fb7002487dda963975518c87002487dda9518fb378c87002487dda9518fb320427001f76a5463ecc82ac0e700000921f7789463ecc8600000921f7518c81ec3d6942487dda9518fb320a3800271921f771d463ecc87002487dda9518eb3207b7
  | 7, 3, 4 => 0x922387dd8e518c86002487dda963946320257002487dda9639463203d7002487dde45192f3ecc87002487dda9518fb320927002487ddd5518fb38cc87002487dda9519203eceb7002487dda9518fb370c87002617dda9518fb3acc87000009aa487dda95d0fb6002487dda95d1463ec5d7002487dda951927320bf700000922157dda9518c86002487dda9615463ecc87002487e9f76a5463ecc8700248829f76a5463ecc87
  | 7, 3, 5 => 0x9d6488e1463ecc8600275921a9518fb320257002487dda9539463ecc87002487dda9518fb354c87002488e1f76a5463ec927002487dde25193f3ecc87002487dda963946320a370024887df76a5463ecc87002487dda9518fb24889700000921f76a5883ecc86002487dde46a5463ecc8700248865f76a5463ec927002487dda963946320b8700263922387dd463ecc87001f76a5463ecc81740e7002487dda9519423ecc87
  | 7, 3, 6 => 0x274921f76a5463ecc87002487dda9518c82fc7b7002487dda951d463ecc87002487dda9525463ecc87002487dda9518fb320bd700000921f773d463ecc8600263921f76a4fb3205d700248861a9518fb3c8c8700000921f76a58e3205d6002487dda9518fb3209b700000921f7745a9518c860026a921f76a5463ec927002487ddc5518fb320bf7002487dda9595464e4fb7002487dda9518fb3c0c870024a921f7518fb3203d7
  | 7, 3, 7 => 0x2487dda95ad463ecc87002486a5463ecc8094227002487dda9519053ecc87002487dda95192c38cc87002487dda966d74518fb700271922387dd463ecc8700000922266a5393ecc86002487dda9518fb320c479c6487dda9518fb3203d89aa48865f76a5463ecc88002487dda9518fb320727002487dda9518fb320787002487dda93ecc817457700275921f7518fb3203d70026a922267dda93ecc87002487dda9518fb320ab7
  | 7, 3, 8 => 0x2487dda9549463207b7002487ddc56a5463ecc87002487dda9518fb3205d7002488e1f7518fb378c8700271921f76a4fb3205d7002487dddb6a5463ecc87002487dda95192f3207b700000921f76a55e518fb600000921a95d1463ec25600248755a9518fb320257002487dda9589463ecc87001f76a59b518fb3200e7002487dda9518fb320c37002487dda9518fb32053700278921f76a5463ecc87002487ddb96a5463ecc87
  | 7, 3, 9 => 0x2487dda93ecde3205d7921f76a5464b0fb320678002487dda95192c3ec927000009a9f76a53f3ecc86002487dda9518c817453700000921f76a55a3ecc8600000921f75d1463ec3d6002487ddd5518fb3203d7002487dda95d1463eceb7002488e1f7519393ecc87000006a5463ecc80940e6002487dda95d1463207b7002488e1f75193e3ecc87002487dda9518fb320127002487dd463ecc8094227002487ddb36a5463207b7
  | 8, 0, 0 => 0x96a487dda9518fb321e487dda95192c3ecc879aa487dda9518fb321e488e1f76a5463ecc87922197dda9518fb321c00921f76a5463ec926921f76a58e518fb321e487ddf16a5463ecc87921f771da9518fb321e487dda95d1463ecc87921f76a5464bcfb321e487dda9518fb320bf7002487dd463ecc80f5a487dda9518fb3acc87002486a5463ecc8095a487dda966d463ecc87
  | 8, 0, 1 => 0x2488e1f7518fb321a487dda9518fb320257921f76a5463ecc80f5e487dda95193f3ecc87921f76a5463ece3321c00921f76a5463ecc86922267dda9518fb321e487dda9518fb3200e7001f76a5463ecc8039800921f76a574518fb6921f7755a9518fb321e75921f76a5463ecc87002487dda9518c81eda48839f76a5463ecc87921f76a5463ecf2321e487dda9681463ecc87
  | 8, 0, 2 => 0x921f76a5463ecc8175e487dda9518fb320ab7921f7791a9518fb321e487dda9518fb320927921f76a5464e4fb321e487dda9518fb378c879c6487dda9518fb321e63921f76a5463ecc87002487dda963946321a487dda9518fb320b07921f76a5463ecc81edc00921f76a4fb3205d6921f76a5463ecc828de487dda9518fb320b87
  | 9, 0, 0 => 0x921f76a5463ecc86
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
  | 0, 0 => 0x7ff8638e301fffffffff07f87e07e0c1fffffffff07ffffffffc1ffff8007f007801ffffc001fffffff
  | 0, 1 => 0xf80001ffffc1fffffffff07f800000001e1ff80000000001ffe00001e07e07c000079c71cc1fffffffff
  | 0, 2 => 0xf807fffffffe001f81f83f807ffffffffffff8007ff807fffffffe01ff8007ff87801fffffe01fffffff
  | 0, 3 => 0x781f81f0001e07e07c000079c71cc0001e71c73ffff8638e33e01ffffffff8078638e33ffe1f81f83
  | 0, 4 => 0xfffffffffffffe0000000f807fffffffe0000000000787fe00000001ff80000000001ffe00000007ff80
  | 0, 5 => 0xf87801fffffffe1f81f83f87801fffffe1e0001f83f87801ffffffffff8007ff87801fffffe1e000007f
  | 0, 6 => 0x781f81f0000007e07c000079c71cc0000071c73f87801ffffffffe18e38cf87801fffffe1e000e38c
  | 0, 7 => 0xffffffffffffe1ff80000f87801fffffe00000000007f8000000001e0000000000001ffe00000007ff80
  | 0, 8 => 0xfff87e07e0fffe1f81f83fffffe001ffffe1f81f83fffffe001ffffe1f80003f87fffffffc01fff80000
  | 0, 9 => 0x78001cffffff8000fffff8638e33fffe18e38cfffffe001fffffe18e38cfffffe001fffffe18000c
  | 0, 10 => 0x787fe00000001e07e07c000781f81f0001e07e07c000780001f00001e71c73000079c71cc0001e71c73
  | 0, 11 => 0xfffffffffffe00007ff80fffffe001ffe00000000007f800000001fe00000000787fe000001e1ff80000
  | 0, 12 => 0xfff80600e03fffffffffff80000000001fe00000000787ffffe03fffffffffff80000000001fe007ff80
  | 0, 13 => 0x79c71cc0001e01c03ffff8600e33ffe1f80383ffff8638e33ffe1f81f83ffff8638e33ffe1f81f83
  | 0, 14 => 0x787fe000001e1ff8000007807e00000000007ff80000001ffe000000001f80000078071cc0001e71c73
  | 0, 15 => 0xf80000000001ffe07e07cfffffffffffe01e07e07cfff87e07e0fe00000000007f800000001fe0000000
  | 1, 0 => 0x781f81f0001e07e07c00078038033fffff81fff00078007ff3ffe1ffffff07807ff81f3ffffffffff
  | 1, 1 => 0x7f800000001e1ff800000787fe000001e1e180000000001ffe00000007ff8000000038e00001e00e07c
  | 1, 2 => 0xfffffffffffe00000000007f879c71cffffffffffff80079c71cffffe18e38cf80000000001fe0000000
  | 1, 3 => 0x1c0003fffff8ff8f0000003fe00001fe0fc0ffffffe38ffc0001e0e3f3ffff87ffffc1e1e1f1c73
  | 1, 4 => 0xfff807c0fc3ffffff007f000781c01f00001e70073000001c01c00000000000000000000000000000000
  | 1, 5 => 0x1c71c3fffe1f1c0c000001c70000000000000000000000000000000000
  | 1, 6 => 0x1e71c00000079c01c3e1e1e0e38c0000780700c0001e000730007fe000000001e00000
  | 1, 7 => 0x1e00000000001c70000000070070f8078638e300001e0007307ffffffffc0000000000
  | 1, 8 => 0x78000000000070070000000000000001e00000000001c7000000007007007ff8638e300001e00073
  | 1, 9 => 0x79fffcc0001e7fc7ff807fffffffe01fffffff000079fffcc1fffffffff000079fffcc0001e71c73
  | 1, 10 => 0x79c7fcfffe1ff1f83ffffffc71fffffff8007ffffffe001ffe1e1e7fffff87801fffffe1e007ffff
  | 1, 11 => 0xfff87ff800c000007e00000000000000000000000000000000003ffe1ff1ff3fff87e07e0fffe1f81f83
  | 1, 12 => 0x78038033e1fe001f83000780001f0001ff8000000078000000000000000000000000000000007e070
  | 1, 13 => 0x1c01c3e001f81f83000780001f01fffffffff000000000000000000000000781f8000001e070070
  | 1, 14 => 0x78000000000007e000000001c01c01fe1f81f83000780001f0000000000000078000000000007e000
  | 1, 15 => 0xf807ffffffc001e07fffc07ffffffffc001e07fffc000781f81f0001e000000000001c01c00000000000
  | 2, 0 => 0xfffffe001fffffff8007ff87f81fffffe1e007fffff87801ffffc001e07fffc000781ff1ffe01fffffff
  | 2, 1 => 0x79c71cc000007fc00ffff87f8ff3fffe18e38cffff8638e30001e07e3fcffff87f8e33ffffffe07f
  | 2, 2 => 0x7f800000001e07fc7c000781f81f0001e07e07c000781f81f00001e7fc73000079c71cc0001e71c73
  | 2, 3 => 0x79c71cc00000000000007f9f81f0001e07e07c000781f81f0001fe71c73000079c71cc0001e71c73
  | 2, 4 => 0x781f81f00001e71c7300000000000001e07fc7c000079ff1cc001e07e07c000781f81f00001e71c73
  | 2, 5 => 0x1fe7fc7f000781f81f00001e71c73000781ff1f00001e7fc73
  | 2, 6 => 0x1f80000000071c0000000038e000000001f80f87800001ffe01fffffff0007fe000001fffffffff
  | 2, 7 => 0x1f80000000071c00f807fe001fc1fffffffff000000000000000000000
  | 2, 8 => 0x7ffffffffc000007ff8000000000000000000000000000000000000007e000000001c70001ffff8007f
  | 2, 9 => 0xfff87e07e0fe1e007fffff87801fffffe1e007ffff000001ffff0000007fff3f807fffffffe01fffffff
  | 2, 10 => 0x1ffe03fffe1fff8cffff8638e33fffe18e38cffff8638e33ffe1ffff83fff87e07e0fffe1f81f83
  | 2, 11 => 0x79ff1cc0001e71c73000079c71cc0001e71c7300007800000000007fff0000001ffe00000007ff80
  | 2, 12 => 0x1ffe000001e7fc73000079c71cc0001e71c73000000000000001e7ff80000001ffe00000007ff80
  | 2, 13 => 0x1fffc0000007ff80000079ff1cc0001e71c73000000000000001e71c73000001fffc0000007ff80
  | 2, 14 => 0x781f81f0001e07e07c000780000000001e7fff3000001fffc0000007ff80000079c71cc0001e71c73
  | 2, 15 => 0x781f81f0001e07e07c00000000000001e07ff80000001ffe00000007ff80000781ff1f0001e07e07c
  | 3, 0 => 0x781ff1f0001e07e07c00000000000001e07e07c000001fffc0000007ff80000001ffe00001e07fc7c
  | 3, 1 => 0x79c71cc001e07fffc000001fffc0000007ff80000781f81f0001e07e07c000001fffc0000007ff80
  | 3, 2 => 0x79fffcc000007ff80000781f81f00001e71c73000781ffff00001e7fff3000001ffe00001e07e07c
  | 3, 3 => 0x78000000001e1e00000007807800003fe0007ffff0780000000000000000000007f9ffffc001e07fffc
  | 3, 4 => 0x780000000001e0000000000000000001e0000000000780000001e007ffff0007fe000000000000000
  | 3, 5 => 0xfffffe001fc1ffff80000ff87fffffffe01fffffff07ffffffffc1ffff800000787fe000001e00000000
  | 3, 6 => 0x787fe00003fffff8e38cffff8638e301ffff80000fffffe07e0fffe1f81f8307fffe00003fffff8007f
  | 3, 7 => 0x78079c71cc0001e71c73078000000001e1fff1c000787fe000001e1ff800000787ffc01c01e1ff80000
  | 3, 8 => 0x787ffc71cc1e1ff800000787fe000000001e71c73000079c71cc00000000000787fe000001e1ff80000
  | 3, 9 => 0x787fe000001e1ff80000078781f81f0001e07e07c078000000001e1fffe0000787fe000001e1ff80000
  | 3, 10 => 0x79c71cc1e1ff800000787fff81f01e1ff800000787fe00000001e07e07c000781f81f00000000000
  | 3, 11 => 0x787fe000001e1ff80000078001ffe00000007ff80078000000001e1ffffc7f0787fe00000001e07e07c
  | 3, 12 => 0x1ffe000001e71c730787fe000001e1fffff800787fe000001e1ff80000000001ffe000000000000
  | 3, 13 => 0x787fe00000001e07fffc000001ffe00001e07e07c0787fe000001e1ffffff30787fe000000001e7fff3
  | 3, 14 => 0x7f800000001e0000000000000000000000000000000000000000001fffffff000000000001e1ffffffc
  | 3, 15 => 0xffff8638e33ffe1f81f83fff87e07e0ffffff8007ffffffe001ffffe007fffff87801ffffc1fffffffff
  | 4, 0 => 0x7f800000001fe0071c0007f800000001fe000000007f801c01c01fe000000007f80000003fffe18e38c
  | 4, 1 => 0x7f800000001fe1e71c7307f800000000001e71c73000079c71cc0001e71c73000000000001fe1e00000
  | 4, 2 => 0x781f81f0001e07e07c000781f81f0000000000007ff80000001fe000000007f801f80001fe0000000
  | 4, 3 => 0x7f800000001fe000000007fff9ff1fc1fe0000000000781f81f00001e71c7307ff81f81f01fe0000000
  | 4, 4 => 0x79c71cc1fe007ff8007f800000001fe0000000000001ffe00000007ff80000001ffe000000000000
  | 4, 5 => 0x7f80000000001e07fffc000001ffe00001e07e07c07f879fffcc1fe0000000000079fffcc000007ff80
  | 4, 6 => 0x7f800000001fe00000000787fe000001e1ff800000787fe000001e1ff80000000000000001ffe07fffc
  | 4, 7 => 0x787fe00000001e07e07c07ffffc71cc1ffff8000007f800000001e1ff80000000079c71cc1ffff80000
  | 4, 8 => 0x7ffffffe001ffff8000007f800000001e1ff80000000001ffe001fffffe07c07fffe000001fe0000000
  | 4, 9 => 0xf8000000003e000000000ffff8638e33ffe1f81f83fffffe001ffe1e007fffff807fffffffe000000000
  | 4, 10 => 0xf8000000003e001e00000f8000000003e000071c70f80001c7003e000000000f8000000003e000070070
  | 4, 11 => 0xf8000000003e00007e070f80001f8003e000000000f8000000003e001e71c73f8007800003e000070070
  | 4, 12 => 0xf8000000003e000000000f807f9ff1ffe000000000f80781f81f3e000070070f8000000003e01e000000
  | 4, 13 => 0xf80781ffff3e000000000f80079fffcfe000000000f80001fffc3e00007ff80f8000000003e000000000
  | 4, 14 => 0xffff8000003ffe1e71c73fff80000003fe1fffff80ff87fff81f3fe1fff1c73ff87fe00003fe00000000
  | 4, 15 => 0x3fffff80000fff801ffe03fffe07e07c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x33302186100aa6e92d9102a8320360406eaa24935019bba492d4066aa00035003800924940006692490
  | 0, 1 => 0x380001249280eeeeb6db503ba20924940e0ee92490022112db600044e2360340088b8c30c40cce696594
  | 0, 2 => 0x6801de4da49a0015816827804cd24969667bb0007f5805de49369601330005a383801b6dbce0066db6da
  | 0, 3 => 0x111789f81f0401625a0580888f9c71cc200365145273370638e31c01679a69870050628a21aaa1d81f83
  | 0, 4 => 0x7bbfffffffdeef996db6f7805df6db69e01114924a4387fe492410017792490222113ffe0080044db680
  | 0, 5 => 0xb8680126d2eaba0c81f83a8780096c9ea1a0001b03b85801249be676aa0007f987800925be616000006f
  | 0, 6 => 0x111389f81f0404006c06c0888b9c71cc2020061863b8700134d3acdcc08e38cb07800b2cb6c1c000c30c
  | 0, 7 => 0xbbfbbbffffeef0eedb6dab87801b6dbee10004924a83fa209249601e0024925222113ffe00808006db00
  | 0, 8 => 0xece86406c0fb321d81683dcccec0016f3ba1d80d83cddaec000df3321900003f87ddffffff01f77b6db5
  | 0, 9 => 0x888e8001cf777990000ff5760430c33d55c18a28cdd56cc0017b5ddc18618cd5deac000f7555810000c
  | 0, 10 => 0x4586ec00040445a26c07c111789681f0445e23607c111688001f02223a618730888f9451cc2223e30c73
  | 0, 11 => 0xdffffedb7ff79955b6dcadddeec001ff711110004a87fa209249617688000254587fe492411e1ff92490
  | 0, 12 => 0xe6600600e03f7fbb6db7ffc44452492a17e882492565a6edb6c43f77ffdb6fffc44452492a976ccdb6a5
  | 0, 13 => 0x888f8c70cc2221c01c03f7760600e33bba1980383f6650628e23b981581782e7730618e139ba0d80f81
  | 0, 14 => 0x4685fe492411e0ff924904680760120088844dbf80222112dfe008880481f800888f8071cc2223e51c53
  | 0, 15 => 0xfc44452492a5bb6a5a959effbfedfedfb54f337236eee87607e0fb10110120287fa20924961ba0800901
  | 1, 0 => 0x11178978170445e23e03c11170038033fffbf81fff33369a07ff3fbe1dedfef569077b13b3fbb7fdbfdb
  | 1, 1 => 0x877200104111c1f7924904787be492411c1c1820802221137de0088844bef8022210238e00445e20e07c
  | 1, 2 => 0xff77df7df7bf11114924a8f72d95555bdffefbefbdf4ccbce38e7dddc18e38cf44404208221fe8824925
  | 1, 3 => 0x1c0003fffdd8ff8f2221123fe00667dc0fc0fffffee38ffcaaa7a8e3f3ff7f07befbd3c3c1e38e3
  | 1, 4 => 0xe6608fc0fc3777bb7007f111689c01f02223a70073000089c01c00000040040000000800800002210010
  | 1, 5 => 0x40000000200800000000099c71c35558571c0c000011c70000000041000000000820000000410400
  | 1, 6 => 0x203e71c100080f9c11c2c3c3e1c71c0888f84704c2223e104734085fe492400203e10410
  | 1, 7 => 0x80041041080223e30c31008831c70840222a70871708d26aaaa42223a2087303bbbadb6d40220820821
  | 1, 8 => 0x888f9c71cc2223a718730888618618c2203e51452080051c710820032710720b33431c7182223a41073
  | 1, 9 => 0x28a8f9f7dcc6263e7dc7f788dffefbede0177db6da2889fbefbcc2eefef7df70aa9fbdf7cc2223e71c73
  | 1, 10 => 0x2aa8fbc7fcfbba1df1f83dddefdc71ff777bb4107fdddeec821fee3e3e7df7fb87841b6dbee3e086db6f
  | 1, 11 => 0xccc965f800c000407e00000000120000000002400000010048003bba3ff1ff3eee87707f0fbba1da1fa3
  | 1, 12 => 0x11178878072a5be213b13111788481f1041f79249001078848040001000000001020000000000627e070
  | 1, 13 => 0x11289d01d1a4495a56a6111688901f00eeeeb6db5011200900900000000000010789f8040041e272070
  | 1, 14 => 0x11078968160401407e048100489e01e04ab0cc8dc9111689201f04010048048011788d80d0044c07e024
  | 1, 15 => 0x7805df6db68c45e6ff6fc13bfbbfb7f44cde6fedfc111789f81f0445e27e07c111689f01f0445806c06c
  | 2, 0 => 0xdddeed201ff777bb2407fb97f89fedfee1f006db6fb97a01b6dbcc4de27fb7c191f89fe1fde45f7ff6fe
  | 2, 1 => 0x889f9cf1cc000447fc00f7778ff8ff3dddc1ce3ccf77706b8eb0ccde2fe3fcf77707f8e33777fb7e07f
  | 2, 2 => 0x187f849040445e67fc7c111789fc1f0445e27e87c111799f91f02227e7fc730888f9e71cc2223e75c73
  | 2, 3 => 0x888f9c71cc06688248251197f9f91f0445f27e07c1197a9f81f0263fe73c73088cf9c71cc262be71c73
  | 2, 4 => 0x1917c9fc1f86233e79c7b18044124128467ee7fc7d099bf9ff1dc467ea7e87d111789f81f0266be75c77
  | 2, 5 => 0x2011249200000000000002000000000667fe7fc7f199fe9fe1fc667be7dc7f1917d9ff1f86237e7fc7b
  | 2, 6 => 0x20113f920008044f3c8022211279e008884493f809a5912493bde8177db6da4205de492400eeeeb6db5
  | 2, 7 => 0x2000012480008844b6d80022101fa4000880475d005a24cc925680eeeeb6db5022000924000000000000
  | 2, 8 => 0x23bbbbffed488844fff80222113ffe00888006db002201136da00800407f200200011e7800866aa49235
  | 2, 9 => 0xeee9764fe0ee9e44fffefb87801b6dbee9e006db6f323113fffb0a8a44fffe37a25dffff69e0177db6da
  | 2, 10 => 0x22219bffe43dddc5fff8cf777073ce33dddc1aeb8cf7771679e33bba5dfff83eee87727e0fbba1da5f83
  | 2, 11 => 0xa89fbff3cc2a27ef3cf30888f9c71cc2a23e71c730281fa4924088866ffff0222113fff0088844fffa0
  | 2, 12 => 0x222113ffe002aa7e7fd730aa8f9d75cc2223e71c7302a820924848a87efff90222153ffe008a84cfff80
  | 2, 13 => 0x2a21dbfffc8a8854fffc22889f9ff9cca223e79e73280041249082aa7ef7df322a9bbfffc48aa4cfffa1
  | 2, 14 => 0x111789f81f04c5e27e07c03079a49240aaa7effff32aa9fbfffccaaa5cfffe32aa8f9f7dccaa27efbef3
  | 2, 15 => 0x133789fa5f0445e27e07c033200924908c9e6fff90222513ffe008c8c4fff8013179bff3f04c5e6fe4fc
  | 3, 0 => 0x311799ff9f0c45e27f27c300401249204cde6fedfc23339bfffd08ccc4fffa4222113ffe004cde67fd7c
  | 3, 1 => 0xbbaf9d75dcccde6ffffc33379bffff0ccdc4fffec333789fedf0cc5e6ff6fc32259bfffe0c8944fffc8
  | 3, 2 => 0x3aadfbfffece8954fffca3917c9fc9f8e233e79e7b33bfbbffff4aeefeffff723bb33ffe944efea7e97d
  | 3, 3 => 0x78332492001e1ea120100782f841040fe0884924a0782200000010000000003bbffbffffcecdf6ffffe
  | 3, 4 => 0x4707de492411a17f9249046055649201141f3120104484fc4104110f11249254405de492411011100000
  | 3, 5 => 0xdddeec001ff1f7ff924b57f87ff6db69f0177db6da47bffedb6d51efffb6db54787fe492411e19900000
  | 3, 6 => 0x4787fec92c3dfdff9e79cf7774638e331fdff96594efeffe4fe4fbbb1d81f83c7effe4b6477f7ff924ff
  | 3, 7 => 0xf8af9c71cc3223e71c73078a20820851e1fff3c904787ff4d2411e1ffb2c904787ffc93c11e1ffd24d0
  | 3, 8 => 0x4f8fffcf3cd3e3fff3cf34f87ff4d3493a37ff3cf34c8cfdc71cd3011141042478ffecb2c51e1ff92490
  | 3, 9 => 0x4797fed92d11e1ff924901797a9f81f0545e27e07c079220900911e1fffe4904787ff692411e1ffb6490
  | 3, 10 => 0x5c8cfde71ed1e7ffb6cb55797fff93f15e5fffe4fc5787ff693615c5f7fe4fc5517cdf81f15011148048
  | 3, 11 => 0x47a7fedb6411e1ff9249027a333ffe0098844fff8007a220924017e7ffffcff5f87ff6d369745f37f07e
  | 3, 12 => 0x6e2557fff09b233f79e7347affedb6c59e9fffff9067a7ffffe419e1ffdb690662557ffe019011149200
  | 3, 13 => 0x7787ff6db61dcdf7ffffc762557fff21d45f37f27c47b7fedb6d1bebffffff36f87ff6db49bab7fffff3
  | 3, 14 => 0x87fa20924961f0880000086600092402154802402484c82082086110669249084400000001dedffffffc
  | 3, 15 => 0xf7770638e33bfe9da5fa7eee87607e0f7ffbb2497fdddeec001feffe886db6fbc7801b6dbe1feeeb6db5
  | 4, 0 => 0x87fa60924961fe8c75d2587fa21964961fe8c34d2587faa9d25d61fe886496587faa8d24d7dffc9aebad
  | 4, 1 => 0x87fb20da4963febe75d778ffa619659e3ba3e75d738ddaf9d71de3323e71c738c40410410a1febe34d35
  | 4, 2 => 0x977789fa5f2577ea7e87d955789f81f2511004804887ffa8da4d61ff882492587fb21fa4961fe886c925
  | 4, 3 => 0x87fb32db6961fe88249259ffff9ff5fe7ff986d96f9d57c9fc1fa7333e79c7b97ffa9fa5f65ff886c96d
  | 4, 4 => 0xacc8f9e79ce9feccfffa5a7fb33ffe969fe886db25a77313ffe929ba4cfffa1a66113ffe029100049200
  | 4, 5 => 0xb7fe21b6db6ddde6ffffcb66513fff22d55e27f27caffbfbfffdebfe986db67aee9fbfffceb9854fffc2
  | 4, 6 => 0xc7ff76db6971ff9924925c7e7fedb6431f5ffb64b4c7cffecb2c71f1ff92490c4444400002dffeeffffd
  | 4, 7 => 0xd7c7ff69363555f37e07ccfffffdf7df3fffff7df7cffe659659f3f1ffd34d2ccccfdc71cf1ffffb6db5
  | 4, 8 => 0xe7ffffffed79fffffffb5e7fe65b6c979f1ffdb690e66557ffe035fffffedfdd7fffffb7f75ff996c96d
  | 4, 9 => 0xfc4445a49abf11335925aff77473cf3bfbb1dc9fcbfddeed249fff1f116db6ffc45df6db6bf11114924a
  | 4, 10 => 0xfccc65a69aff313f5965afcc4652492bf113779e7afc4455e792bf111169a4afc44556592bf11337927a
  | 4, 11 => 0xfd46452492bf11737f27afc4545fc92bf11116d24afc45456c92bf333f79e7bfcccfde79eff333b79a7b
  | 4, 12 => 0xfe45576db2bf91114924afddffdff9fff77996da6ffd57cdfc9fbf55b37d27efd5645b49bbf51f35b25a
  | 4, 13 => 0xff77dfffffbfdd916db6efeedfffffeffbb196db6bfe65dffffebf9955fffcafe6557fff2bf99116db4a
  | 4, 14 => 0xffffedfedfffffbf7df7ffffe65b6dbfff9fffffdaffd7fffdbfbff3fffbefbffc7ff6db6bff1994924a
  | 4, 15 => 0x3ffffffffffffff77fffbfffffb7fb7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 635 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 635 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 624 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_635 : ∀ i, 576 ≤ i → i < 635 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_635 : ∀ i, 384 ≤ i → i < 635 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_635
private theorem wjoin_0_635 : ∀ i, 0 ≤ i → i < 635 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_635
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 635 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_635 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 635 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 8 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_b0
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
private theorem z5_c15 : span (Z 5) 10 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 490 → Z 5 i = true := span_ok z5_c15
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 490 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 490 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 490 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 490 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 490 → Z 5 i = true := z5_m3_0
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
private theorem z6_c51 : span (Z 6) 17 1632 = true := by decide +kernel
private theorem z6_b51 : ∀ i, 1632 ≤ i → i < 1649 → Z 6 i = true := span_ok z6_c51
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
private theorem z6_m0_25 : ∀ i, 1600 ≤ i → i < 1649 → Z 6 i = true := range_split z6_b50 z6_b51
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
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1649 → Z 6 i = true := range_split z6_m0_24 z6_m0_25
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1649 → Z 6 i = true := range_split z6_m3_2 z6_m1_12
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1649 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1649 → Z 6 i = true := z6_m5_0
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 928 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 928 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 928 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 928 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069397739520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069397739520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069397739520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112355__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112355__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744069397739520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744069397739520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112355__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112355__k11

theorem PEqualNP.Outside.V_meta_112355__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112355__k11.Seven.upper, PEqualNP.Outside.V_meta_112355__k11.Seven.lower⟩
