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

namespace PEqualNP.Outside.V_meta_113808__k11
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
def goal_63 : Nat := 0xfffffeeefff0c000fffffeeefff0c000fffffeeefff0c000fffffeeefff0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 20), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 34), (32, 48), (36, 37), (36, 38), (36, 44), (36, 52), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 36, 36, 36, 36, 40, 40, 40, 40]
def r2sG : List Nat := [33, 34, 35, 20, 21, 37, 14, 22, 38, 15, 23, 39, 24, 25, 41, 14, 26, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 34, 48, 37, 38, 44, 52, 41, 42, 44, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [7778371898900, 39612704362018, 44036486401580, 44062676626456, 21045458510128, 44027928781090, 20947229480980, 39638573527084, 20947160804376, 44135691064368, 14448388350508, 21045560742960, 14349705155608, 39664142652464, 12249467719202, 7851806368289, 20947162374670, 20946741633556, 44152937128226, 44062290480674, 14341568474126, 14350091886862, 14448388743468, 14324388602382, 39664209762337, 20938570869784, 44010750154786, 14375929524244, 12266647588385, 14448389590572, 7851420487202, 12151136461070, 21062738649378]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 20
  | 5 => 470
  | 6 => 1886
  | 7 => 1017
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9d85fa8f71a7a33d28bc132cec22e15cdd253fcca4f0ef5b2c5f203a773209d9f366e609739d4d1911eb8617d5d5fb37a2c85396c21343c5c0d0405499cdba1417410ab31d031f8208d2c8e07a3dde2
  | 5, 0 => 0x210111c1209b2a771fcacef91f44884e1f36166f1f139f521ea87b601ea1ff331e1b0f021cd20e8e1c4310941c2b873e1bf9464c1beb2e0f1bc41d2a1b97ca681b7aef801b1b13771aaf7bfb1a8a69231a2d7b81185bdf58181e4714178da609157b260113a00de4137abb8d12e45e6012b6d5f21219a6cf11f0e3c011449726105a28f11027a05f0f5214480f24a69d0e72c5050e2edeff0cf90f3d0cdc0a360cad10e70bb96cbc0b5d775e0b595e010b4f8bc00af2b6a30a498ed108ad806d080bf3ac07bfb5710641f6a6057b4cd5052b0b760524cb04051e8a3c04741525041ed5b40352f1cd030086590267984d0208b0e300da57b700d090a0009f89b8
  | 5, 1 => 0x406d94f94041aaf6403c4deb3f7dd1b93f37c04f3e60136d3e400e993dfc4e3a3da3ed8c3d4d62083d3247643beb05fc3b82aa353b2872a13b0adc883ac0fb0b3aab951d38bfc967389811ca386fe0e037a4887d3674ef2d359a496b3562327b34f5ce2434e1035c348e1f0e346b268a337118dc3365aa7633234fe9330f842031eea44330b31fd6307c87b02ee984af2ec936022eb429242e4964322d4171812ce26dbe2c99501e2c3644192bb3e5852b3f87b52a194e1027fcff4527d8e64d27d74021272a00ac26a1ee7d267ef4ae26373447258aab0025764f902535c53a251467f824ab8dd12425393c240c91f922ec2e382225cc0c22227fd521d296a0
  | 5, 2 => 0x61ef5f4761becb4161134939603b633d5fd9e9c25e60aff15e56b7345e1deb845dd1ed2e5d8508695c8a74195c7e9d965bc96f4e5b9528455b13e9b559ba5ad9596204c75900895658f58a185891f574581441c757bccbeb579d262856b8c27b5652c9935624398655fd3b795526ebc85315a1cb52e9f1f251d53a4c515079bc50c16c7350b110a5505c82725032483a4f29cdb14ebdd1934e4fa5914dd499e84d260d7b4d0801414c3240504c0a7d254bba490d4b3d496e4a879aa7498da52e48ea7d82483c2a524828d31f47c0ce9146c025d146982a5a46699a4d45eb0e3b45c4308044612b1a439b30ad4370cf9a41ddcf3141cb377c4096a9aa407b74e5
  | 5, 3 => 0x7e363e567dd1f09a7d6c22747d4e5cca7c8197697c59724a7c2195a57bda0d087bd1ac707b25e1e77affa9e17ac6aec77aaab19c79352c3f78a791307843e628780cde3777231dba76cfb2647659f05b7648b058762a9d0e75f85c1c75c332fa74e5471574897ef37445150872db0e6071fd0d477139ceda70ed999470101ca8700d18096fa1dcb86eeffb206eb5be896e9ce5a26e7a439b6e1751616d865c0c6d5940516d4cf3226d0e64c96cf4c5ad6c90d85b6bdb9eb46b54ee806b14fbe86aabfdc76a96724e69f2b7b869991599697e411968bb288f68209bc067c58e3b65f0385765ca9408655e0b5664f1cc7364ccb37062d4735162bd291262531cc8
  | 5, 4 => 0xaa87f783a98be660a905a175a8d6cd90a8548472a84f44fda84ebb61a84ab352a7ce04eda7071711a4de6135a4c17f07a3f32028a3c982aca38cbafea3355288a2786c58a23b4022a17b578aa14b09dfa1407397a0adb485a07e908ba0328c8e9ef3cb649e536a2e9e504b659dd854229d132ce19d06ae819a5a35679a526c6498e2929497a3035c976ef202976c9ffa974c77d8969387219534132092b94ea0923a573190ae72f8904416dc903116d2902d19d98f61484b8f2182f68ead5c0d8de3a0ef8d77fc978d5fa3d98b9fa597898e72bb88c18c1787d90bee869a8cae85b2fb5585621d6585436d5c83fc862e837e3e927fcc7d947fba8d6d7e4d06a6
  | 5, 5 => 0xc9f8a85ac9453de1c842c456c81ce121c8166731c7e8af97c69c14a7c6364c3bc6327cf1c5a364a2c50eb80fc45106bcc3f828f4c3a228f6c3819160c3158424c23888eac17de911c10e0635bf774b66bf72262fbf5d2126befa2eecbecbc940be72e73fbe2b93a6bcc6d318bc66ab47bc4f8156bb8392bdbb7c1031ba7bf324ba7b8286ba2aaf79b9a0f814b8fc4184b7d063b9b788a426b67db366b5679d2eb552fe78b3a37ecbb35cce2bb34ff0b9b30c1f4fb2f1ac83b17c0a25b0b68054af500badaf47845faeb3bf95aeae6a9dadcc52bdada80679acd449bbac7692a8ac035a76abcce891abc334aaab94a49dab732be0ab5f55afab3f1031ab2bf5a6
  | 5, 6 => 0xf4594b37f3665cabf2f2f485f2f2dc26f29c61d0f277403ef1ea8038f1377f62f08884d7f053c569ef732c08ed433ec3ec40886febe5cc09ebb50a35eb3d12f2ea28c8b7e79a41d7e727e803e5c0a377e25224cbe22fe0ffe1e5a43fe1528627e1312348e0992630df7daeeede53bc1eddfb9bfeda3218ebd9eb4a23d9b34793d972030cd83aa827d7d1066ad7a09b3dd7996a11d78f07aed78ace59d769ce4bd75620f5d6d96decd5d5760ed410e8f3d358447bd3425bb1d2ba29fbd0efad07d0672b3bd01a3840cffaaec0cfc10520cf94641ccf4eb536cf2cc568cf2a7251cebb7106ceb4ce25ce18d121cdfde975cb8b9530cb36af6aca3d1a8bca0d7c29
  | 5, 7 => 0xff047324fec094d7fdcadb2ffda536b4fcbe428afc778228fc5c3e8ffba00547fb7a6d5afb27d5f8fb1e93b2f8f2e134f8b5a698f760ba06f6fc6c4af63b8c60f5ec972cf5a671b1f53e6d23f4bebbc3f4ac6037f46ad52a
  | 6, 0 => 0x7a0428d076544d30742397b073d06f20712e10a06fc084b06ac1f1606aa83e806a0f18c06859ddc066cedf805d132ca04e74cd204d91b3504cccd1b04acf97404a2b7d304828fb1045dd3cc045a31c50425e619041fddb2041ed5b40413870c040f9ee50403ebd103b9e4ca038203d6035219890351e03c0337e1d2032c26c1031c72af0300d05102e750dd029909dc028e06ff0276de4e0270f0a70268e32c0267b9c8025e5084025da04a0243a4f001dbd5b801d1a7a201cfc98501b052b5015e878b01339fc101050fb400e6083400e586bc00d2cec2009da5a00093ebd8008473600083fc0b007f68e700668cc10044de7a003333de001a779b00094a57
  | 6, 1 => 0x108444f1105be58b105a28f110583fa81045747f103642c10f7157fb0f3e842d0f25e6780f1d4f220eecf1720e7a64700e62efad0e38b01a0dff27980ddc65850dd920b80d8980780d73b5410d6a67000d5989820d4d0ee80d3b0df90d024bcf0cfb57fe0ceed2df0ce0e7820cb26ec30ca154640c80e6530c42b8650bf5a1cd0bed97cd0be3ffc30b9658c30b8506bb0b845d9d0b3908650b3716a10b1d022d0b0e6bfb0ad103d70a857b820a642bcd0a1f104709ef464309c0a043095cae8a094735c209447f5109308a8508fec1b208df58de08d010fd08c24c0a08ad806d0892d6c1088fc13e0885999c087600ac08567b680846951a0838a80e07adc877
  | 6, 2 => 0x17a4fc3a178dd1661756038a17442904173201d6172c9edc1720da6816c82cb916b44192169a44a5169999f61696b941167eee72167e16f316764e001642b0ca1631d049160ce56915e7266115c7d8c515c5d28e1589fe211584d33a15745438156585c3150fef9b15056b7a14d9ca7014ba439b14b67c2e147ca2171478c2a5146d490c1456a98c144353ac1440bb00143d2eea1438da831438b5ce13ef796e13c0c3be139bfebd137f9474137b0452135ab4b51357029e133c75d612ef76b612b9696b12a3ef3a12a2e18d128f886a128e153d128c7367125720661252992811912a05117c6c9f11647fb0112cf0ca10c2d2d710b445041094c6c3108d6dfb
  | 6, 3 => 0x21ad4121215bed4a20f75b5a20ee334f20bed2b1209e212c2092e604204229972038b5822012dee12001fb171ffca32d1fddb2491fc1d7dc1fa9db7a1f92d0461f84781b1f64287e1f01a0ae1ef4fbe41eac8e6b1e61c7a21e5f21ae1e19118e1d7f3d131d5b138f1d4417911d2f53de1d25ea6d1d1b904d1d04e7f41cb981321c7200081c67ad571c1b380d1c1389a81b3c56f91b24770d1afc83201ade1e521ab036231a92d3ad1a7543dd1a6b01df1a69057c1a3bbaf119db0d3219acaa811980755219801457195fc4ba1939724f1903006a18f94c8318f7901a18cdf4fa18a570001853cbba184038d5183054c517f3474717c72afb17b577ad17b01df2
  | 6, 4 => 0x2b8acdb12b75363f2b704ac02b2d316e2b0586a02ae09e972abb43152aa7d91c2a5e4fbe2a25a11829e98c4a29b13d062988b0dc29789fa12944d2ec293ab3902938c7a728b2c6c8289db7bc287de69a28752437286fd64527d8e64d27b20afd27966615273d8d5f2710a2c326d994be26b7adad269c4776264d853d262c23dc25826ef325449d5a2535c53a250324b124ca8ed424a018cd247d35e9243361de242390d3241148c523c5ab5523b8b18123b3cb3f23844d1823714564236fe34123657fba235f77532335a38b233463e32332c8b5232a4e3122ff1e5d22e474b722a8c3ab227d7602224712a02226ea7e221dc49d22094a8b21f09a2a21d9f9f7
  | 6, 5 => 0x34c129c834bcb3e0349cce1f3460a2d13459a9a4344a042034477e9434439272343038db33b140363334e2be33292e0733201ef3331d4d4f331a168c32b211fe32931cd83282cf7e321213ce31fe0d0531f93b9e31edca9031e189b73198182a3146f4573144511730fbee6230cf848730cbe07c30beefb93093d183306914e63058c0652f7c77152f3f17542f08af502ef354fa2ed712c62e82d8542e672da42e5ce8c32e30d4252e1e3c662df5eb342dd3b0c72da6a7942d80fbe62d5acd8c2d1d0b902d15b2c82ccb393b2c9338ff2c6fcbe02c4ad57d2c3046c52c224c902c1706cb2c01e1192be61b3c2bce28e12bc607db2bb3e5852ba593ef2b8e800e
  | 6, 6 => 0x3f658c073f4d2ac13f2cff073ecf576d3e5889e93e3495853e2197f13e1787fc3deb88d63da828ff3d9d43143d36f8e03d192f863d0964093ce31c9c3cc863823cb35d1c3c9b23ae3c998df33c56390a3c144d0b3beae5fe3bc7d2223b63a42e3b55d38f3b53c7a33b4ee8fa3b4da7f03ae911df3ae7d0a73ad0183e3a947d8d3a3ec4f93a3e870d3a0e5f753a0d2d5f39f1ce6839efcfc439d94ba63963151438ca7f2e38ca4768388307953882791f381b167137bdf5e537866f11377ad4573751054e37334e0e372ec033372947ae36fb740936f346ac36d66cf936c3ffbe36a75b37369da75035bd60913571c985355a3f8f354c7f0a353ea5f834c87da2
  | 6, 7 => 0x4a3793cc4a1d127b49d4a19249aa6efd490a157348ee458948ee2f9648dc2ce348becf0948aa915d4864be7f48554a58484a9e35481f670d47e41fba47d145eb479bd6974768e364476781d1476695b3475fb523475281cd472f1f1d46e95f6c46c276fb46ade5e5469df156469a7725466710ac4656d159455665ca450ccd3d45071e4344ea626c44d3bb3144bc1bd7447fdc73443bb0dd4428c14844011c5c43f7ab1843eff9e943dce3b743ce69ec4398e7904397fdec42decf6042a671fb4209a8fe41cce2274180a4a4415e26f64158260c4152d3a1411f391140e4399240bcd0e140bba6ab40998d92408e5c543fc95b313fbde8583f8917d63f6dc257
  | 6, 8 => 0x5205b3f851e7ed3f51d9883e51c8501851b4e80b518c985250f3d63550f19bae50ef708950d2440450c3a06450bd7cb650a658f450924c3e502fe964500d02ee4fe6b6ea4fa8ae874fa863c04fa780704fa25b594f9c67dc4f883ca44f845e224f73099e4f6cd6a04f4d4ca74f4337e44f2ad7144f05ade74ef65b8d4ed1996f4e7817e84e42eec64e2f67324def34be4de972574dd43a164d9404604d8f04614d6d785c4d5425494d4ed8184d20dc184d093abf4d0801414ce105324c9ea8014bc75c214bb2f3174b86fea84b6a24814b61e6314b3d496e4b3cfb964b35336e4b31b3d74b1d9a554b0e66dc4aef72714ae52d904ad83fdc4a9d18b04a5bf594
  | 6, 9 => 0x5918e547591381dd590cf8955890fe3358732acb585a52f1581235c857d2d9175799dad357981f095782090f577fa7ce577015745766447b575ee0905722f9d856d28a0656bf066156b8adc2569dbf2156934c7f5672e7af5652c99356243986560edccf560e10b75605320655d024dc55b48776557ba261555596c05545d1d3550abdec54d31b0054ba759954b5fefb54a151715485cacc546fa0ed546e32485451683c5448f617543736905415a57f53da739953d9e84553d94a1b53d3a93853bea83e539b2a71537ed1c1536a6b1b5346aa80532b5a9f5326827b52f0d9d752e5fe1d52e012ef52d83cd952c2bfe9529fba645295d8ff5247eb045229070d
  | 6, 10 => 0x6343286f62d7517862ab791062aab4a06269df1162697a546216db6261e2781061acde476194c294618f631061660ce4615ffae861313ef860fe384b60e511ce60815a0f602970ae6023d3335ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965f9c3d365f83559f5f686caa5f634dc05f5397a85f3efd5b5f13fdbd5ea14a4e5e32b7215e1deb845df0df425de3bd895de3b7625dc0b3195d513a285d06d9565ce914c55c923a985c6940c95c22b63d5c1c8a2d5bf149865be77e025b8cab0a5b419de15b1c856a5b0f21b05b0b15e75ae49c8c5abdb0d15aa638c05a9fccc95a7fbe6f5a57b7e959ddaddf598f40cb5979cd845948ee2a592bda1e592a4fe1
  | 6, 11 => 0x6a2cb86969e439ed69c853e669c6c71a69af61e969ad9a01699eb8cf695fe4d2692d3cc66903275168ffa66568f336c768d60ea468d3848068bc4c5e68bb288f68b08533684f99756814ae6b6814245668134ca468104b056806c50167e10417679aee0e6796aba9674c24b8671e27a766efc2f466d0fe6c664c1a9c6632b3ca662d86e86628f90d65e581fb65c3b99765acf12965a6801c6581a1616564cbee6563edc965489c2465342028652973c36518378f650d81cb64dfbe9564db10e764cf1649648dba396486675a646c648764678459645d5c89645c31c964506ced643bdc2a6403955063c441aa63a95cdc6371a439635c27d36354f8426344cb66
  | 6, 12 => 0x7362fa857358a8ea734368da72e4e7ad726fd7fa7261234f722597be7206a3bd71d8ab0471c4d2a971b691eb715b5fcd71571922713604d370daecb170be493a70b38ba37098afc67094df4c707d2cc370778bd6705b80cb704b9525701b844b701275936ffbabf06fe3e2c56fde726c6fc8760f6fc4e85e6fbb97076fac26086f8047b06f76788f6f433d7d6f089a7e6f0136706f0038e16eab58dc6ea524106e75901b6e67fb316db828076d327b946d2c97716cba84516c6352d66c4d68bd6c138ede6c02a74e6bf6acb06bec80e66bdd55766b748c796b564fc86b324e146b31090a6b00f3086aed17256aa59c146a96e4656a937e0a6a7784b66a77798b
  | 6, 13 => 0x7c499e3b7c2482037c1be95c7c0c76ca7c0231e97beb928d7bd557067bb4f0b37b78f9ed7b77141a7b10ef017ae098ff7ace48c97abafbee7ab508717a9cfeb77a52c6e97a3af9eb7a3223ef7a2ddffc7a0d9b9679fd4a7279dcfad579c8215079baccb27995a4537981b3dc79715e36792eadd8791436eb78eaae9c78c8c111788e6d497875334a7848c61c77d54c2a77caea3e77c9e2ae77c3aa1377c33c6177b8fdbf77b77db777a4ca37775fc391773177ad7730f7cf7713dfa776dffcb676bfe6e57697a14d76921639765f327176178598760d33a87601fb9d75f1962675e3984675d6bc96750a9f4875033b5d74d3254174b5ebe9749da263737be103
  | 6, 14 => 0x84941dc1848e1e57847c4d188474fd3c846abfbb8427d92283d798bb83cd53da83afcc39839bcb6a83441bde833ea17782e5648582c4b65282b5cbb582b1dc9882b13dda828324928256b78f81f8d22381f7e2f181e036f781b0b02f818f83b581831c858115ff0681029ce380d625bd80c5681980bf5fb2809fa5f5809797d7808bda1d8082700e804b21bb802683fb7fd69ac67fb6138e7f960c2f7f86d2dd7f33bddd7f26fb997eff31c87ec0d3d37e8958137e7129a27e5c28fa7dfe098b7de4a6ad7dd1f09a7dce46727dc4c1257d92c6597d9040ca7d36d36a7d24f7ed7d2293997cef36237ce4607a7c882c217c7b64437c6a5f7b7c696c817c52b4d7
  | 6, 15 => 0x8b8670258af03ffe8acaaaa68a90f3578a71e7b58a579df08a2c9e528a0d662289e2b31789bed45189b7e9ab899b077d89867d528921a23c88fb1cb588d04de688a54dd5888d19cd8884cad288659a43884b63138847cad288176d2287bb583487b2772887a82b518799548b878245b787613c028760bb5d875c9fc48759805b8751f4ce87516d7e871a62ca87085e3a86ee53f286bd123586b25e3c8654e000863c4b93862f5c95861b183485f987dc85e4d3c685d58be585c92b7c85b2fb5585add12885a6dfa285a0a7a9859c4fc985972e5d8589e3818587a68e855bc94d853821a185266f5f85201d7d84f622e584eb2ff984d4a58184bd147584a4658f
  | 6, 16 => 0x938889679387f313936636a193566aa392e3794a92d7263192c0c2d992ac676992aa2614926bdd13923b4d439211fbaf91d02bb99193c3f3918b802a916aa19a915b51159142a9d2913376dd912be68e90f4a3c290dff35d90cb81ea90a217fc907c8e5e90583bbe90571a8c9055a24290539ba690057e1c8fb940028f646af98f5b1dec8f5a75df8f561fcd8f124cd18ef934e88eee96fb8ee7445a8ebfe1518e74c8688e24b6c48e03bf888dd142508db529bc8d97146f8d92b46a8d827fa68d67aa9a8d38df1c8cdeea1b8cc170658c7da8028c6e553a8c6bdf208c66b7398c522fb68c4b73028c23fb828c22ca0a8bf26c5a8be34d9f8bcca44d8bbcd122
  | 6, 17 => 0x9c3e1d799bfdc6b89bbafde49b947de49b74acb79b718e509b5960639b349b979b0878569aafbc649a77895a9a6f9d909a5bde129a5088a29a2c86ee9a11fa26999031059979738a996f2f4d9941429c993d5a91992f0a0498636bbf98594b849838bfd69831b2f197eb23e597c9ae6397a3bd98979933ce97972465978fe3ee97707cc7974fb823974f65e9974135d997393e35973574c89728d2d09710d803970ee74596f89760969ade58967d50c89629fe6695f5585f95f2c4f695e9fbce95c4b0339569885d956870619562b9fe9545b3bd95367d1f9533171e952d84f89526b55494e88503949861fc945f04c8945ed843944c28d993e3dbb193957d8f
  | 6, 18 => 0xa2f7c798a2eb1af9a2d337a6a2a14d37a2822732a25fbebfa25f8e54a24a1842a22be5fda2193d38a1d009bca1c8336ca1c2be33a163f164a14033bda138dcc6a137312ea1241ae7a1226c62a116c3ada10fb441a109bfc6a0ebf3a6a0c89a53a0c0e1c5a0b35caaa0a730b5a07ed1f3a06d6ff4a055e729a05598a7a03b1e73a01e3c459fcba0f19f90bdbe9f8abb5c9f5d440c9f550afc9f4c8d889f28829d9f1ada149f15bd259ef3cb649eccec0a9eb5cfe19eaceaa39e7a808a9e687bc49e5296ee9e3795649df50a849de4668c9ddbf9879d96a4529d7d37fe9d704a089d6fc8f59d5ddd8e9d204a039ce8810a9cd814c89ccb56669c64f7779c4fe18a
  | 6, 19 => 0xab40d826ab326613ab31f666ab2d3a89ab0c0567aad92bafaabbbd70aa9e0b5faa1edc76aa0b27dba9f65c2ca9f38682a9c271cda9a1f8a8a93f0c6fa9348e2ea927c778a90b9588a8f5715da8e18891a8c1ce90a8860ce2a84515efa7af5e17a791a954a7876473a76714d6a7402b2ea72b1c00a720c412a71550b8a7071711a6fe2c77a6d91a4fa6cf7934a6b33699a69dbdd1a695aaefa6855d90a67d6d43a659fc6ba645c626a6402e78a61b61cba60e9a5ba5f1f7dda5cab584a5a5f8b9a5a348c3a5894032a54cc840a5413673a52d92a2a51cb025a4d755d0a46cdf88a40b7e37a405b46ea3d3b762a3a2a797a35f9fd5a3501cc8a34e9104a34c049a
  | 6, 20 => 0xb47a33c7b4568036b4124c57b3d2d00eb3ce4233b38e569bb31d9618b2f9fbd7b2e55436b2d771ebb272ff38b272409bb1acf4cfb18b9d34b184f7d2b17d5d6cb1761377b13bb3ffb11cdeb2b1072594b0b208f8b0afbbb6b08cf081b0819fafb07b80feb075012cb0651da6b050c236b04949e8b043c4f8b03a8612b02599dbb01037e0b00776ebaff03073afdeaf70af455a95af35fc04aeffabe2aee7049faeae6a9dae95b96eae5fdf1dae208999ade5756fadd15b64add09876adbea456ad84b975ad5e3b4dad468816ad0896e6acf202e9ac9ed1a0ac7324b9ac4a9aa3ac44923cac3dd80eac27b00eabf5954baba6a522ab78ae7eab759d1dab6263ab
  | 6, 21 => 0xbd336f56bd1e8435bcbad3a3bcb92f7fbc42098bbc0d4457bc094b10bbf3e96cbbb55b86bb9e01f2bb9df1ffbb51b41dbb3aff1fbb1e73e5bb1d02e4bb0ab1c1baf6df54bae1668cbad1e097ba8ecdccba806fdfba731674ba6e333cba5e10acb9f80dc2b9e5d7d3b9cd3d68b9cb3344b9ae9075b9905994b9829e9cb9740067b91a9c7eb8f060e6b8dffdc6b8d98466b8b6a6f7b8a0601eb89da9deb8749894b84ea269b8391510b8381679b81be427b7ed4b8fb7d870d8b7c36885b7bdb280b788a426b74203acb6d8cd6fb6915068b678cda6b6149ba4b6043ba0b601b857b5ac9716b587f407b579ca5cb51561aeb5058be7b4fdb552b4f3c0b6b4d3b8d7
  | 6, 22 => 0xc6c34accc6afe9e5c6936ca8c60715a0c606effbc5de9c79c5de68a4c5cdcdd5c5cbebe2c59c8622c5938cacc54edd83c52444d2c51487c6c4f8b4ddc4cb4fdac4bce472c4600bdec4573584c444b9b7c438e28cc3eeda54c3d57869c39a3c0dc396df4cc396b020c388e16cc386462ec34a5386c341454ac33b7b66c2e24138c2d4eaadc290f99bc25d03a1c215c942c20278d9c1f8d1e5c183ea12c14dc08dc1212a29c107291bc013db1cc009e08fc003e921bfd040cabf291a09bf17dff2bf176e63bf0941aabef7e71bbe934fb4be801c8dbe5058a7be4b8b82be4b7f02be43ef97be3199f3bde7287ebd9f050dbd83bb92bd686013bd522f4bbd50df20
  | 6, 23 => 0xcf79dc92cf412155cf2cc568cf257720cef4e31aceb4ce25cea0ddaece9abd74ce7d85b8ce496112ce2d2e4bce0ad32cce05a239ce0245aecdfd96b0cdbf8c0bcd5739facd380d04cd03c5cbccd6a789cc5fb16fcc3a7a0ecbd6fda2cbd0e412cbcd9f62cb76f57ecb6d6a53cb54035dcb521ba7cb386321cb36af6acb31c3ebcb112c55caf4afa6cac03323cabd5f0aca118b63c9dda500c9d7e03fc9723bc0c90bced1c8ff8727c8ff4eb1c8f9af64c8f46d55c8e55ee7c8d6c0e0c8c0f941c861adecc857506ec83b68bac813e1c4c7fde1eac7f3b449c7f0881dc7af3e81c7a76919c7838ac0c7491233c71c2625c719b06ec709aed7c6feb5c6c6f8458a
  | 6, 24 => 0xd801cf71d7ecf578d7d1066ad7b1e63cd7b0afd5d7a547b1d7867616d7806947d775e161d75d32d1d75cce08d74050a3d6f7dcf9d6e942bbd6c33523d694bbb3d6871de9d62dfe99d61aff2cd61a96fad5ff7197d5c70b38d5b2fa9ed592f6fdd5620d4dd4cd5e99d46c1991d447011ad3fa2926d3ca4879d3988779d308298fd301a9bdd3011eefd2ed4bbbd2eaeb30d2daac42d2ce36d3d2b9bc7bd2a19f05d29ce071d28779c3d2534c70d234dbe3d227e44cd1d895e8d1c2bfe3d1a36cc6d17dc8abd17c0583d179b597d1729d00d1678902d1348cf6d123383dd0fec72ed0ef8261d0747275d069b8bfd046bf35d0169b68cfeff665cfd43243cf85801d
  | 6, 25 => 0xe2732dc8e25fbd7fe257233ae21c3aa4e2044deee1fe0030e1f565bfe1e09a37e1dc4a37e1bf96cce1933521e12d3c39e12b4448e11ef245e1091038e0fbb3c9e017178ce0112639e0015e6edff2b898dfb2d70adf7dd139df580298df5374bddf332520df0a453fdea7ffaede711e67de2b48bdde10776fde0a3a45ddb835e9dd7a362cdd2e1100dcde9eaedcc343c3dc8c2deedc711ea0dc68c8a8dc404a56dc3b3906dc331ca6dc078996dbd7834adbd5f4c0db8b834bdb0cbae0db0ba4e8db087b98dad89d74da5e0d86da45ffc3da447ca2d9cd884ed9b34793d99b76ead9984439d9392a2ed8f6c28dd8af0c8ed8997d34d88dc970d84718c9d8220052
  | 6, 26 => 0xebedbbdfeb735b7feb70c905eb6d7619eb5a66e5eb418217eb15121beaead4afead1dc8ceacc4eb5eaca97baeaa23a4dea87845bea715d8cea58f01aea18acbfea0a409de9ffccc4e9eff5dce98017e0e95de10ae957ad7ee945fffbe942ff9ae908ee1ce907c449e8f85e2ae8ee5800e8e2d05ee8ac5fd4e83b3bdfe7f5d1c8e7d1d014e6f3fbb5e6dc491ce6a3e1f4e689cb6ce6742d63e66d6b0ae66b4418e65b3ebbe632b7aee5ee5c5be5dda909e5d8ff68e5d6fc17e5c296c6e5bf5f27e59f57d4e598f35be546899ce542f610e507d126e45f1a38e4273571e38f44f4e360b4e7e33301d0e32e73f5e3120e08e2f94ad3e2c009dde29091b2e28233c5
  | 6, 27 => 0xf3eaeba1f3e1d4aaf3dafe7ff38dfe05f38566fef347386df32330cff2ef1263f2ecd598f2e9132ef2e0340cf2d60a2cf29c61d0f296c63cf20eb813f208b645f202efb8f1ea8038f1d70920f1ba14d8f1a0e09df1963a35f18fefa8f185ee43f16f0b5cf16c68b5f1385405f123be55f118a607f0fdf4d9f0e30667f0defd91f0c00d1ef07894a5f053c569f02f1c02f01b7901efeea7d8efeca372efd04255efcc3f19efbc91e9ef9cf205ef924ed6ef324156ef0e13f6eeef2fb9eee9dea1eed05fdfee484ac1ee2db70dee12b91aee086729edfae1cded7399e7ed3b2b25ed1ce0b4ecf0a546ece57c22ece3ed54ecbb064bec993de7ec48cb62ec1fc9b0
  | 6, 28 => 0xfceaa3bbfce9afccfcd77fedfccb5bb4fc976024fc606629fc3b0294fc24eccafc23a1b0fc194883fbee2455fb872f22fb7326b3fb3bb51ffb2b683efb0411dcfac1ce00faba0736fab7042cfab00132fa407ab6fa2bfcc5f9c3f837f9ba6bfdf945cee0f9276cabf923d1ecf91ae643f8f2e134f8e0fd1ff8ce71c0f86fda8ff81669e9f813c818f7e8d76ff7b07101f794ffadf786a4aaf719df12f7142d35f6f17fddf6d32e34f69eef82f6849336f680b3c4f6561caff633852ff629cceaf61e1f9cf5d240b5f5d055faf5bdb49af582fd0ff573c287f55a79e4f5392904f5170febf50128d5f4ba99def48d1ed8f486283cf4587fbff43b6ab1f3ff4591
  | 6, 29 => 0xffef6679ffe9bb3bffbed04cff7b92f2ff6cf4caff63f199ff62afe9ff325239ff22a692fee8feb7fed977edfe94fe9dfe5b3d21fe3526a8fe2cbfc3fe26e8d5fe1b79eefe182bdcfe08e54afdff2131fdc28486fdb58106fda536b4fd996371fd63b777fd5ed0d8fd47ac96fd34b6c1fd2716bcfcf7cf8a
  | 7, 0 => 0xec8db060eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bf5a1cd0bbdcae60b8506bb0b657f9e0b1211600ad3837a0ac395b80ab417a50a4423ee0a376628092efea2090f95ba08ad806d08a9cc26089f33cb086460ee084bb7c307fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b9805c16e280580a2f70521868c050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a4503b9e4ca032f5274030a85b50298d1d7027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee009da5a000472e260028900600276699
  | 7, 1 => 0x203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891f2268931e268b4a1dc4750a1d96888e1d2c03951cbeb3591ca63d3d1ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac251a3bbaf118fbccf418723762184038d516be2ba416a993be1660a9ab162b893614d5f4d614ba503714b33fef148099ea145da40e143d2eea13d3d5aa13b45aae139547c4137a88fd1318f67212718a341252c7fe12518a1a12143a1811f189ee11cf33d111bc967a1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0eecf1720ee46b7e
  | 7, 2 => 0x2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e29a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a8672710a2c326e9630d26e78aef269d98d625f1c52f25d677f72597ea1125449d5a2527789824fc49b024de895924ca8ed42484a3232458c7552452cdc4243361de2427675d241d4e53241544ca241148c523c768412388da5b233e2fb22335a38b22e70b582284770822641004224712a021bd913e21929846216e0155216351582151742e20c46e742061d50f2050636b20426ff6
  | 7, 3 => 0x3c87552c3beae5fe3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3a90ed8d3a2c9a133907abd038ed936338a530ae3882791f3800e7bd37f376e33751054e3747a33c3728610b3726a6e3369da7503635668a35ee7aef35a0434c35847f2a3542839334ee3c5033efb1fa33cfe40333c0338b33ab47e9337bd49d33645858332af0ac33201ef3331a168c32f0feb8328c7aad3237c4543221249f31fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c224c90
  | 7, 4 => 0x49f6935349f314bd49d7509b49aa6efd49a63be6496505ac4926913c490ff18948f3301948509f2348476cbe4844a42a47fb653f47cd49bb47b89e9c479702754769b008470a126f46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0453133a945071e43445a49b8443626984421c37643839dd5437ad2c4435117054318d0d44312891f42fdbfc542d74538425fb3334203767241f7bc0441d1bbf641b38e97416bc30e40cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43ef8d7bc3eba49d63e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb341
  | 7, 5 => 0x5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359fe078c598f40cb598009fc58f343c758c48c98584e7c465800af9357eef7d65795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e1475597d1b05547b9d854ebfe0954d31b0054ba75995404d90853d9c15753c9293d53a382e352d4c1bf5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4eaf84f14e81372a4e0075444def34be4dbd02604cf333df4ce293504c7f67984c2c42b44c06b8254bc5b85b4baae61a4b4314be4b0e66dc4a5318cb4a3abaf44a1f669f
  | 7, 6 => 0x6a154a566a108697698ccbd569312ed568d3848067e78b16672bcafc6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab791062a9da60626b4c7a6222d9da61e3275261ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ecc520e5ea5d7675e6e6bde5e32b7215e23e5ff5e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b419de15b1c856a5acdc93c
  | 7, 7 => 0x7ba446cd7b3afd9f7b301d977b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f57838102878247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f99765bb5537634d98b762b060775e3984675a50a60758f9198753e177d751d4ba075033b5d73c9d6b4734110bf7333f1ae732067517306f3a57220167d720dae277202970771c04099717442d67147ddb0709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e69b79a6e67fb316e1475e36dba8b396d7bfd536d508f746d2c97716d12018e6c72d7106c3428a26c1b06786bdd55766bd916aa6b528ff76b51130e6b50e7f46a7a24be
  | 7, 8 => 0x8c2983ba8c283f288bbdd7668bbcd1228b9539878b5ee6068b5e8acf8af4ea418a0d662289b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87d0b47b87a82f6b871cce66871a62ca86e89b8e868fea9e8654e00085a4aeb38583242f856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f5883cd53da83b40fc9831a15d582859975823479d081e036f781c9af7b81a360e581752d298115ff0680a0c4e6804e352d800c08e37fb4639d7f29db1a7f1d799d7ed86a567ec4ae837e584d187e26d7447df19bd27d9c6bf17d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec15
  | 7, 9 => 0x9cc9eb919cb62c479c296cd39c172ec79b13b0519afd85b69acb4d9c9ab8b7ce9a5088a29a2c86ee99eeea2499cf20bc99a208f7997ef51b9979738a9949cbf999330d2b98eb3ddb98c0fff49847b04f983672d69831b2f1978f8c239716e5d696dc2e2596d76d9f96d169f596a2744c95fd810195e9fbce95267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39306df0193002bab9274261d926bdd13922d4f2d9224dfdb91201bea90ec1f3a904ea41b901a8c90900c538b8ffa387b8f8d75078f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8d5e72bd8d13ca228ca504ad8c60d3658c2ce74c
  | 7, 10 => 0xadeb8e97adbee75dad8192d2ad78ba00ad4d1a65acfc9db3acfa5fb3abd1ce00abadfb45ab759d1dab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa427bafaa0b27dba98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a6e9585ba6b33699a659fc6ba5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa34c9010a33d1ad6a33b3f73a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e21acea1e0e7dda1781f09a1537116a13c7f5ea08bd44aa05598a79fa82ea49f58456f9f47bbb29f15bd259e7a808a9e70e56c9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa
  | 7, 11 => 0xbf8b44f0bf70b8b3bf569422bf1e0518be855e35be713df6be5058a7bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7d43899b7760c77b756617ab74b3e38b74203acb6d677fbb6c4d658b665dce9b645ef01b6245d62b6149ba4b5caf07ab5ac9716b5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb32ec8b4b20d9da0b1ce9eb1b17d5d6cb151fdb6b0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaf455a95aec04cbbaeae6a9dae9f33ceae9abaf8ae7dab5f
  | 7, 12 => 0xcfab6502cf14380ccee2f620cec24d60cea4683ace5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cc35c40ccbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6936ca8c60e06e4c5dfd410c5c1d921c5906acac54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec388e16cc34a5386c32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c1d46443c18aba8dc13b59b7c11f18b5c0913df2c0804dacc05c9a54c0162ac8c003e921bfd79ce2bfbcc91c
  | 7, 13 => 0xde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcbc7251dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb4f75d6db44c7a0db399693db0cbae0dab80af6da86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d70322bed69a3c28d62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d2d8c274d2cbfd42d29d4c98d29ce071d1fce127d1f178f1d1729d00d14559c6d04b8feecfcea77f
  | 7, 14 => 0xf101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9efea776eefe7f471efa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21eced04d8ec993de7ec8750edebfb57f7ebedbbdfeb734685eafad8feeae4bbcbeaddbe6feabc4b18ea4becf7ea3a2400ea18acbfe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e758e99fe6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b8f07de334c597e27d7739e26f020fe26bf825e1933521e17d8ef4e16a1d4de15485dbe1470e65e12d3c39e1077c27e0cf511de0655558e0015e6edeee27ecde5f78ec
  | 7, 15 => 0xffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfdb58106fd53b015fcf7cf8afcd77fedfc4243fafc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f9ba6bfdf9b7fa5ff978b0ddf9771726f91bc0fbf8e49492f8d00aecf85d6e15f7d55f41f7b07101f78bea83f76d0a1af6dedd7af6a2d07af672b767f65560c0f62e76c6f5ef3d0af5013eedf50128d5f4b826c9f48b452bf4662174f43dba5df2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000555555550000000033333333000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 2 => 0x33330000ffff000033330000333300002222000022220000111133333333000011110000ffff0000111100003333000011110000111100000f0f0f0f0f0f
  | 0, 3 => 0x555555555555000055550000ffff0000555500005555000055550000000000005500000055000000505000005050000044440000cccc0000333333333333
  | 0, 4 => 0xeeee0000eeee0000eeee0000cccc0000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000000000005555ffffffff
  | 0, 5 => 0xffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f0
  | 0, 6 => 0x55005500ff00ff005500550055005500333333003333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f00ff000f00ff000f000f000f000f
  | 0, 7 => 0xf0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa00555555005555550055005555555555
  | 0, 8 => 0xff55ff00ff55ff00ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000000ff0000
  | 0, 9 => 0x50505050f0f0f0f05050505050505050303333303033333030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff00
  | 0, 10 => 0xc0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a055505550555055505055555050555550505050555555555
  | 0, 11 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f00ff000f00ff000f000f000f000f00
  | 0, 12 => 0x111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0fff0f0f0fff
  | 0, 13 => 0x115511551155115511331133113311331111555511115555111133331111333311111111ffffffff111111115555555511111111333333331111111111113333
  | 0, 14 => 0x2a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa2222222222222222222222220000000015151515151515151313131313131313
  | 0, 15 => 0x3333333300000000333322223333222233330000ffff0000333300003333000033003300ff00ff00330033003300330030303030f0f0f0f03030303030303030
  | 1, 0 => 0x33333333ffffffff33333333cccccccc333333333f3f3f3f3333333333ff33ff3333333333333333333333333333000033333333330033003333333330303030
  | 1, 1 => 0x3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc33773377337733773333ffff3333ffff3333cccc3333cccc3333777733337777
  | 1, 2 => 0x55005500ff00ff00550055005500550050505050f0f0f0f050505050505050504444cccc4444cccc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f
  | 1, 3 => 0x5555555544444444555555550000000055555500555555005555505055555050555544445555444455550000ffff000055550000555500005550555055505550
  | 1, 4 => 0x5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555555555555555000055555555550055005555555550505050
  | 1, 5 => 0x55775577557755775555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa
  | 1, 6 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 7 => 0xa000a000a000a00099999999999999998888cccc8888cccc8888aaaa8888aaaa8888888888888888888888880000000088880000888800008800880088008800
  | 1, 8 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 9 => 0xaaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000
  | 1, 10 => 0xaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0000aaaa0000
  | 1, 11 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aa
  | 1, 12 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000
  | 1, 13 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 14 => 0xaaaaeeeeaaaaeeeeaaaaeeee0000ccccaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbb
  | 1, 15 => 0xafafaaaaafafaaaaaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffff
  | 2, 0 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaabbbb3333bbbb3333afafafafafafafafafafafaf0f0f0f0f
  | 2, 1 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 2, 2 => 0xcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc00cccccc00cccccc00cc00cc00cc00
  | 2, 3 => 0xcccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc3333cccc3333
  | 2, 4 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888
  | 2, 5 => 0xccccddddccccddddccccccccffffffffccccccccffffcccccccccccccfcfcfcfccccccccccffccffcccccccccccccccccccccccccccccc00ccccccccccccc0c0
  | 2, 6 => 0xccffccffccffccffccffccff00ff00ffccffccccccffcccccceecceecceecceeccccffffccccffffccccffff0000ffffcccceeeecccceeeecccceeeecccccccc
  | 2, 7 => 0xdd11dd11dd11dd11d5d5d5d5d5d5d5d5d1d1d1d1d1d1d1d1cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfccccceeeceeeceeeceeecececececececece
  | 2, 8 => 0xddddddddffffffffddddddddddddddddddddddddccccccccdddddddd55555555dddddddd00000000ddddccccddddccccdddd5555dddd5555dd55dd55dd55dd55
  | 2, 9 => 0xeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0
  | 2, 10 => 0xeeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00cc00cc00ececececececececececececccccccccececccccececcccc
  | 2, 11 => 0xeeee0000eeee0000eeee0000cccc0000eeeaeeeaeeeaeeeaeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00
  | 2, 12 => 0xeeeeeeaaeeeeeeaaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000
  | 2, 13 => 0xeeeeeeeee0e0e0e0eeeeeeeececececeeeeeeeeecceecceeeeeeeeeecccccccceeeeeeeecc00cc00eeeeeeeec0c0c0c0eeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 14 => 0xeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeecccccceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeececcccceeeeeeeeeaeaeaea
  | 2, 15 => 0xf000f000f0f0f0f0f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaa
  | 3, 0 => 0xf0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000ff00ff00
  | 3, 1 => 0xf0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0c000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000
  | 3, 2 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000
  | 3, 3 => 0xf3f33333f3f33333f0fff0fff0fff0fff0fff0fff0f0f0f0f0ff00fff0ff00fff0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 3, 4 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3
  | 3, 5 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaa
  | 3, 6 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf0faf0faf0faf0
  | 3, 7 => 0xfafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafafaaaf0f0f000fafafaaa00000000fafaf0f0fafaf0f0
  | 3, 8 => 0xfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00
  | 3, 9 => 0xfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcccccfcfcccccfcfcccccfcfccccccccccccc
  | 3, 10 => 0xfefeeeeefcfcccccfefeeeeeccccccccfefeccccfefeccccfefeaaaafefeaaaafeeefeeefeeefeeefeeefeeeccccccccfeaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 3, 11 => 0xff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefef0f0f0f0fefefeeeccccccccfefeeeeefefeeeee
  | 3, 12 => 0xff00fc00ff00fc00ff00fa00ff00fa00ff00fa00ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff0000ffff0000ff
  | 3, 13 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000
  | 3, 14 => 0xff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00ff0f0f0fff0f0f0fff00ffffff00ffffff00ff0fff00ff0fff00ff00ffffffffff00ff00ff00ff00
  | 3, 15 => 0xffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33
  | 4, 0 => 0xffaafaaaff00f000ffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 4, 1 => 0xffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaa
  | 4, 2 => 0xffccff00ffccff00ffccff00ff00ff00ffcceeccffccccccffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 4, 3 => 0xffeeeeeeffccccccffeeeeeeccccccccffeeccccffeeccccffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000
  | 4, 4 => 0xfff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0f000fff0f000fff00000fff00000ffeeffeeffeeffeeffeeffeeffccffccffeeffeeff00ff00ffeeeeeeffeeeeee
  | 4, 5 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ffa0fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0faf0fff0f0f0
  | 4, 6 => 0xffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcccccfffcccccfffafffafffafffafffaaaaafffaaaaa
  | 4, 7 => 0xffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ff000000ffff0000f0f00000
  | 4, 8 => 0xffff5050ffff5050ffff3333ffff3333ffff333333333333ffff2222ffff2222ffff2222ffff0000ffff1111ffff3333ffff1111ffff1111ffff0f0fffff0f0f
  | 4, 9 => 0xffff8888ffff8888ffff8888ffff0000ffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5500ffff5500
  | 4, 10 => 0xffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000
  | 4, 11 => 0xffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0
  | 4, 12 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffbbbbffff3333ffffaaaaffffffffffffaaaaffffaaaa
  | 4, 13 => 0xffffccccffff0000ffffccccffccccccffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffcccc00000000
  | 4, 14 => 0xffffeeaaffff0000ffffeaeaffffeaeaffffeaeaffff0000ffffddddffffddddffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffffc000
  | 4, 15 => 0xffffeeeeffffccccffffeeeeffffaaaaffffeeeeffff0000ffffeeeeeeeeeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000ffffeeaaffffeeaa
  | 5, 0 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 1 => 0xfffffcfcffff0000fffffcfcf0f0f0f0fffffafafffffafafffffafafffff0f0fffffafaffff0000fffffafaf0f0f0f0fffffaaafffffaaafffffaaaffff0000
  | 5, 2 => 0xffffffaaff00ff00ffffff00ffffff00ffffff00ffffcc00ffffff00ffff0000ffffff00fff0ff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 5, 3 => 0xffffffff00005555ffffffff00000000fffffff0fffffff0ffffffccffffffccffffffccff00ff00ffffffaaffffffaaffffffaaffffff00ffffffaaffff0000
  | 5, 4 => 0xffffffff55555555ffffffff55550000ffffffff33333333ffffffff33330000ffffffff11111111ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 5, 5 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff77777777
  | 5, 6 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000
  | 5, 7 => 0xfffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f0f000fffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 5, 8 => 0xffffffffffff0000fffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff000000
  | 5, 9 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa7a3b7c18b5e9400b16735f8ec4002b68ee21769000b02606312a4002c59817e4a9000aea73790ec4002b29f5f0661000b1e97a292a4002798edf0659000aea607912a4002b49f5f0661000b1e8a9edf04002c5a092a3b1000ada7d8859840029e9ce253b1000ada7d7c1da4
  | 4, 0, 1 => 0xa7a3b7c1d9631400b1e979ed984002c09cd8c3b10009e63b7b9984
  | 5, 0, 0 => 0x29e7c1985b09a50029e8edf073d6c50023b7c1985a00550029e971e56612a50029e971984a83750029e8edf04a8c55b1e9e9822f5f92a6a7a3b7c1985e93e6a7a3b7c1985b0a360029e972287c12a50029e8edf04a8b350029e8ed985b44350023b7a5984a8ec5002c0a5a056612a5b1e9e981f06312a60027f971f06600c5
  | 5, 0, 1 => 0x29e9fe5c7c19850029ea1df06156c50029e971f06312a5002c7951f04a85d50029e8edf01a45d50029e90a3b7c1985a7a7b8edf0660a360029e9fe3b7c05d50029ea2a7b8edf050029e8ee2f6ad2a5002b68ee21661685aca9ea023b7c19860029ea5e5c6612a50029e8edf05b09550029ea21f06612a50029e971f06612a5
  | 5, 0, 2 => 0x29e8edf0660685002c77c1984a8205002c58ed7e4a8ec5002bd8edf06416c5002b68edf05a05d5002c59cdf0660ec5001f06616c0b40c5a7a3b7c18b4a8ec60025c7c12a1740c50029e9722f5f92a50029e941f06f92a50029ea0a738bcec5002c7a4a556612a5b1e9e981e46612a60029e971f06606950029e9f5f06616c5
  | 5, 0, 3 => 0x29e7c1984a8d250029e971e46612a50029e8edf0660b550029e8ed814a8ec5a9e9e8edf06616c60029e8edf0660be50029e8edf05b10050029e8ee076612a5002c7961f06612a50029e9cdf06601e50029e9f5f06608350029e8ee0d6f96c50023b6616c10c0c5002b08edf06617a50029e8ee2a6616c5b1ec0981f06612a6
  | 5, 0, 4 => 0x29e8ed983b08c50029e8ee0d6f88350029e8edff6f92a50029e9ddf06612a50029e9cdde630ec50029e971984a8fc50029e9ce5c8359850029e971f04a85d5b069e8ee086612a60029e8edf0661715a7a5c7c1985b0a360029e971be4a8435002c08ed8c4a8ec5a7a808edf06297e6002c28ede86616c50029e8ee1a6616c5
  | 5, 0, 5 => 0x29e949f06616c50029e9edf06602d50029e982245f92a5ada3b7c1985a08360029e9f5f07692a5b1e798edf06612a6002bda1a607c12a5a7a5c835984a8a360029e9fe5c7c05d5002b69e63b7c19850029e8edee6617a50029e8ed985b0435002b6a7a7d7c1985002c0971f06612a50029e971f06952a50029e7c1985b02d5
  | 5, 0, 6 => 0x29e9f5f0661095a7a8b971f06612a6002b68ee1a73cec5b1e9e9ce5c7c19860029e981e46152a5a7a808edf0661966002b48edf0661685002ba8edf06616c50029e971f0660925002b49bdf0660ec50029e9ee3b660435002c7a7a7f7c19850029e971984a8975002baa1df06d52a5002c79b5f0660ec50029e9722b6612a5
  | 5, 0, 7 => 0x29ea5e8a8ed2a5002c79ce547c1985b1e9e982277c12a6002c7a12607c12a50029e9bdf06616c50029e8edf075d9850029e7c1984a8ad50029e971f06615150029e8edf06bd6c50023b7c1be5b00c5b1e9e9cde4660ec60029e9ce447c19850027d7c1984a80c50029e941f06616c50029e94a0d6612a5a7a3b7c1985e9406
  | 5, 0, 8 => 0x29e8ed2a3b06450029e8ed6c174435002c7a2a607c12a5002c7a2a547c12a50029e8ee0d6bd2a500273971f06600c50023b835be4a80c50029e90df0660835a7a7f8edf0660a360029e7c16c1742d5002c78d1f0661795a7a3b7c1985e93d6002b68edf06606b5af29e8edf06ed2a60029e8edf06616a50029ea023b7b9985
  | 5, 0, 9 => 0x2c0a5a606612a50029e971f0661225002c99e63b7c19850029e972467c19850029e7c1983b08950029e972277c12a50029e8edff6616c50029e971f0741095002c7a6e73660ec50029e8edf06f96c50029e6612a10c1e5002baa1e607c12a50029e971985b04350029e9f5f06612a50029e971f06dd2a50029ea4a3b6616c5
  | 5, 0, 10 => 0x2bda1a737c0ec50023b7c1985e40c50029e9f6216612a50029e8ee22661535002c79adf0660ec50029e6612a3b04850029e8e1e44a8ec50029e9719820c4350029e9ce5c7c19850029e8ee0d6f92a5002b69bdf073cec50029ea125c7c12a5ada3b7c1985a0a360029e9fe7d7c19850029e971f07299850029e781984a8ec5
  | 5, 0, 11 => 0x2af971f06f92a50029e971f073d2a50029e972147c1985002b69f5f06616850023b7c1983b08650029e8edf0661755001f06612a3b02e5a7a5c7c1984a8a360029ea2a5c7c12a50029ea1e738a8ec5adaa58edf06617a60029e8edfc6616c50029e9a65c7c19850029e9ce245f8ec5a7a98971f06612a60029ea65e16612a5
  | 5, 0, 12 => 0x2b28edf0661685002c7a12737c0ec5002b29bdf0660ec50029e8ee0d6615b50029e9fdf06602d50029e8edf06617950029e8ee1f7c19850029e9f5f04a85d50029e8e58c4a8ec5a7a7f971f0660a360029e8edf05b04f50029e971f04a8955a7a868edf06616c60029e9d5f06612a50029e9cde4614ec50029e7c1874a8ec5
  | 5, 0, 13 => 0x2c7a12697c0ec5002c7951984a84350029e8ed981a44350029e8edf06613950029e8edf06e92a50029e8ee0d4a84f50023b835985b00c50029e7c1be4a81e50029e9fe3b6604350029e8ee1b6615850029e971f06f96c5a7a798edf06618a60029e7c1983d82d5a7a3b7c1985e93f6b1e9e9ce277c0ec60029e7c1981a42d5
  | 5, 0, 14 => 0x29e971f06f8835002baa1e737c0ec5002b67c1985a02d50023b7c1984a8a850029e8edf06602650029e9720d6f92a50025c6612a10c0c50029e9722a6612a50029e90df06612a5002bd971f06412a5002c0a5a274a8ec50029e9ce5c7c05d50029e971f0661245002c7969f06612a50029e8ee254a8ec5002b69be1a660ec5
  | 5, 0, 15 => 0x29e8edf06613050029e8ee0d6616c50029e971f06610450029e98df06617a5a7a7d7c1984a8836b1e799ce3b7c1986002c2971e86612a5002c0a5a73660ec50029e9721a6612a5a7a6091df06612a6b1e9e9f6737c19860029e98a5c7c1985002b68ed985a0435a9e9e971f06612a60029e971f04a9005a7a3b8bd814a8ec6
  | 5, 1, 0 => 0x2c7a4a606612a50029e971f06352a50029e9fe5c660435002baa09f04a8ec5002c78d1f06616c50029e971f0661795002c2a52606612a5002c0a5a14660ec50029e971984a84350029e8edf06616d50029e8edf05e45d50029e8ee096616c50029e8edbe4a8375002c08edf0661755002ad971f06612a50029e8edf0660125
  | 5, 1, 1 => 0x29e9f6737c19850029e971f06bd2a50029e7c1980781950029e971f06616550025c7c1be4a80c5002baa1e2a4a8ec50029e7c1985b01e5002af9720d6612a50029e8edf07696c5002c79e5f06612a50029e8edf06f86950029e939f06616c5ae69e8ee2f6b12a6002ba971f06612a50029e8edf07599850029e9fe3b7c1be5
  | 5, 1, 2 => 0xa7a3b7c1be5b0a360029e9712a174435a7a3b7c1985b0b660029e8ee1e7c1985a7a739824c7c1986a7a7d7c1984a8a360029ea5a7389cec50029e7c19820c1e50023b7c1985b00c50029e971f06601250029e835984a81e50029e9720d6616c50029e9ce4b7c19850029ea59de6616c50029e8ee0d5b05d5a7a3b7c1b96312a6
  | 5, 1, 3 => 0x29ea5a046612a5a7a958edf06617a60029e8ed98448ec50029e9720d660835ada3b7c1985a0676a7a888edf06612a60029e971ff6612a50029e8edf042cec50027b8edf06600c50029e971f06f92a50029e6616c10c2d5a7a3b7c1985b00660029e972157c19850029e9ce3b835be50029ea4a5c6612a50029e8edf06616b5
  | 5, 1, 4 => 0x23b7c19847cec50029e8edf07414e50029e9fe5c7c1be50029e8edf06616c50029e9cdf0661775002b6971f06611d50029e9cdf06602750029e971f0660245002ab971f06612a50029e971f0661645a7a73971f0660a36a7a3b835be4a8a36002357c1984a8ec5002ba8edf06617150029ea5a27850ec50029e8ed985b0375
  | 5, 1, 5 => 0x29e7c1985b0f850029ea5e7b8ed9850029e8ee2f5f96c5002c7a4a73660ec5002c7a4a844a8ec50029e9ee3b7c19850029e971fc6612a5a7a808edf06619360029e8edf06316c5a7a829cdf06617a6a7a5c7c1984a86760029e9fdf06611950029e8edf06616e5002c2a5273660ec50029e9fdf06615e50023b6612a3b0445
  | 5, 1, 6 => 0xadaa38edf06617a6002c79ee547c19850029e8ee0d6606950029e9fe3b835985001f06612a0780c50029e971f04a84f50025c7c1985b00c5a7a86971f06612a6002c7a4a69660ec5a7a3b7c1985e4a360029ea1df06d12a50029e8ee216616c50029e8edf06f95150029e9cdf06616250023b7c16c1740c50029e971f06615b5
  | 5, 1, 7 => 0x25c7c19820c0c5ada9e9f63b7c19860029e9f5984a84350029e8edf07499850025c835984a80c5a7a82a02737c19860029e8ede46616c50029e9ce417c19850029e7c1be5b02d5aee9ea023b7c19860029e8edf03b08f5002c7a12557c12a5002c7a3a737c0ec5002c7951f0660835002547c1984a80050023b7c1984a8db5
  | 5, 1, 8 => 0x29e971f0725985002c08edf06616c5b1e9e7c1984a87e60029e911f06601650029e8edf05b85d50029e835be4a82d50029e7c1984a81e50029e9fdf06611750029ea31f06212a50029e971f06616c5a7a94971f06612a60029e8edf06956c50029e8ed985b0fc50029e8edf05b05d5a7a3b7c1984a8db60029e8edbe5b0435
  | 5, 1, 9 => 0x29e8ed985b0975002c0a09984a8ec50029e9720d6612a50029e8edf06597a50029ea1e2a724ec50029e9ee5c7c1985a7a808ede36617e60029e7c12a3b06150029e8edf06601450029e9fdf06601e50029e7c1984a81350029e9ee3b7c05d50029e9ce5c660435a7a3b835985b0a360029ea0a244a8ec50029e971f0660195
  | 5, 1, 10 => 0x29e971f0660165002ba8ede44a8ec50029e7c198460ec50029e8ed985e4435a969e971f06612a60023b7c1981a40c50029e7c1985e42d50029e8ed984a8cc5002b68edf07696850027f8edf06600c50029e9fe5c835985002c79e6737c19850029e972096612a50029e8edf076d4850029e8ee217692a50029e971f0660835
  | 5, 1, 11 => 0x29e9720d4a85d50029e8edf0660f650023b7c12a3b05e50029e8ed984a8b05002c7951f06612a5b1e9e9fe5c7c19860029e8edf0660695002baa1df0724ec50029e8edf06dd6c50029e9fe3b7c19850029e7c1980b4265002c5981f06612a50029e9f5f06611050029ea023b7c19650029e7c12a1741e50029e971f05b05d5
  | 5, 1, 12 => 0xa7a60921f06612a6002c7a7a7b7c1985a7a5c7c1984a8b660029ea123b7c16c50029e981de6312a50025c7c1984a80c50029e8e97e4a8ec50029e7c1984c02d50029e835985b02d50029e971f020c5d5a7a7d7c1984a8676002c7a5e606612a5002c7a5e546612a50029e8ee277c16c50029e9ce5c7c1be5b169e981f06612a6
  | 5, 1, 13 => 0x29e9c1f0660ec5a7a5c7c1984a80660029e9721b661105002b68edf06616850023b7c1914a8ec5a7a5c7c1be4a8a36
  | 6, 0, 0 => 0x29e981f0660d020d800a7a73971f0660ec60029e8ee0d6f92a3b1a9e8ede46612a3b0a370029e8edf0661855b18008ed984a8ec10c0c60029e8ee2a6612a3b1a9e9823b7c1984a81b70029ea1e5c7c1984a9800a79f0661113b02d60029e8edf06617a2dd800a7a3b7c1985a51060029e981f0660830b5800a7a3b661804a8ec60029e971f06612a031800a7a3b7c1984a8e16
  | 6, 0, 1 => 0x29e8edf073d7a4a9800ade3b7c1985a12a60029e8edf06f8ec20d800b02738edf0660ec60029ea12608edf04a9800a7a3b7c1d0628ec60029e8ee147c1985e9800a7a3b7c1984a8de6002c7a7a807c1984a9800af6838edf04a8ec60029e941f06612a359800a7a3b835984a8a96ae69e9ce3b7c1983b1c00abe3b7c1983588360029e86d98440ec0b5800a7a3b7c1b26612a6
  | 6, 0, 2 => 0x29e8edf0661653598008edf06f92a3580c6002b68edf066169475800a7a3b86de3660ec60029e8edf0660a920d800a7a608ed9820c4360029e8edf06616c28d800ada9e9bdf0660ec6a9e9e8edf06612a3b1e9ea0a3b7c1985e92a70029e9ce608edf0661800a7a3b7c12a400ec6002c2a523b6612a3b1800a7a739523b7c1986002b6a79f06617a0b5800a7a698edf03b05d6
  | 6, 0, 3 => 0x2c7a7a737c198359800a7a3b7c1984a8fa60029e8ee2a6312a3b1800a7a3b7c1985992a6002b6a7a3b6617a10d800b0a3b7a1984a8ec60029e8ee1a6612a3b1800a7a3b7c1984a8fe60029e8edf04a8e8175800a7a3b865f06617a60029e9bdf06612a359800a7a3b7c1c9660a360029e9cdf0660a30b5800a7a3b7c1af4a8d66002b6a7a3b7c1985a1800a7a3b8bdac5f92a6
  | 6, 0, 4 => 0x2c7a4a346612a3b1800a7a87891f04a8ec60029e9a6608edf0661a9e971f06612a3b0a370029e8edf06612a361800a7a3b7c1984a8fb60029e9ce3b660a310d8000029e971f06612a50029ea52737c1983b1800a7a3b7c1c2660ec6001f06612a0b422031800a7a3b851f03b05d60029e8edf0769684a9800a7a3b7c198410ec60023b7c1985e80c021800a7a3b8bdf06616c6
  | 6, 0, 5 => 0x29e9563b7c19820d800a7a3b7c1985892a60029e7c12a3585d0b5a9e9823b7c1984a8a370029ea1df06157a4a9800a7a8a9823b7c12a60029e8edf06612a071a9e9523b7c1984a8a370029e8ee0d6616c359800a7a8a9523b7c12a60029e8ee2a6d5984a9ac08edf06612a3b0a370029e971f06612a3a1800a7a5c7c1984a9106b029e9ce3b7c1983b1c00b1e928ed984a8ec6
  | 6, 0, 6 => 0x29e8ed984a8fd0e9800a79f06fd2a3082d6a7a3b7c1ac6612a149e9e9823b7c19864d2a7002c08ee147c1983b1800a7a3b7c1985b0c260029e8ee0d6612a28d800a7a3b7c17f4a8ec60029e8edf06617a471800a7a87791854a8ec60029e8edf0661614a9800a79f06612a3b02d60029e9f5f06617a4a9800a79f06612a19c2d6b1e9e8edf06612a3d5c00a7a809ce3b7c1986
  | 6, 0, 7 => 0xb1e9ea4a3b6612a3b1c00a7a3b6612a19c43600000a7a7f971f06614008ee0e6612a3240c60029e9763b7c1984a9800a7a9b9ce3b660ec60029e8ed2a3585d10d800a7a968e5984a8ec60029e9823b7c1cf4a9800a7a3b7c19828c8360029e8edf06616c4a9800a7a608ee147c19860029e8ee267c12a3b1800a7a966612a3b04a60029e8edf06612a1c5800a7a3b7c1985b15e6
  | 6, 0, 8 => 0x2bda7a3b7912a3b1800a79f06617a4242d60029e8edf06617a519a9e9823b7c1984a8b470029e9963b7c1985e98008edf0661653b00c60029e8edf06612b3b1800a7a4c7c1984a89960029e8ee027c1984a9800a7a3b7c1984a8c460029e8edbf4a8c210da9e8edf06612a3b0a770029ea4a3b6612a359800a7a3b7c19852d2a60029e8edf0661383b1800a7a3b6612a3b0436
  | 6, 0, 9 => 0x29e971f0661904a98009bdf06612a3b00c6002aa8edf06612a3b1a9e8edf06612a3b0a270029e8edf06f92a359800a7a3b7c1985a10960029e9ce3b7c17a175a9e8edf06612a3b09b7a7a808edf06612a28dc00a7a3b7c1985e4ec60029e9bdf0661093b18007c1985e92a0b40c60029e8edf06617a491800a79f06312a3b02d60029e7c198428ec0b5800a7a5c6612a358436
  | 6, 0, 10 => 0xa7a3b7c1984a8ec141c00a7a3b83598358836002bd8edf06417a4a9800b1e558d1f06612a60029e8edf06616c175800b1e737c1983b00c60029e8edff6612a359a9e9cdf0661173b0a370029e8edf06613a3b18008edf0661684a80c60029e8edf06612a055800a7a3b7c1ad6612a60029e8edf26612a3b1800a7a407c12a3b05a60029e8edf06612a1518009323b7c1984a80c6
  | 6, 0, 11 => 0x29e8bd7e4a8ec0b5800a7a87981f06152a60023b6617a4a843031a9e92a3b7c1984a8ec70029e8ed8c4a8ec10d800a7a3b7c1984a8bc60029e8ee2a6617a4a9800a7a527c1984a8ec6002c7a7a607c12a175800a79f06d5984a82d60029e9fe3b7c1985b1800a7a418edf06612a60029e8ed985e90910d800a7a3b835f06616c6a7a3b7c1984a8ec2c9c00a7a3b7c1ac4a85d6
  | 6, 0, 12 => 0x29e981f06612a3a18007c12a3b05d0b40c60029e8edf0490ec175800aae3b7c1984a8d660029e8edf066164359a9e9ce3b7c198358a37002c78d1f06612a28d800a7a3b835984a8e56002a78edf06612a279a9e9ce3b7c1983b09670029e7c1984a82d089800a7a3b7c1985b06960029e8edf06617a021800a7a7b8edf06612a60029e8edf06612a30d800a7a3b6612a3b0416
  | 6, 0, 13 => 0x29e8edf04a85d0758008edf0660831cc0c60029e8ed984a8430898008edf06612a3cc0c6a7a3b7c198508ec28dc00a7a6b8edf0660ec6a7a739823b7c198075c00ada3b7c198474d660029e8edf0660e520daa7a7a3b7c1985e92a70029e8edb56612a10d8008edf06612a3d40c6ae69e8edf06b1984a9c00aea3b7c1984a8ec6b1e9e9ce3b7c1983a1c00a7a3b7c198358246
  | 6, 0, 14 => 0x2607c1984a82d031800a7a608edf06612460029e991f06612a3b1800a7a3b7c198388836002928ed984a8ec031800a7a898edf06612a60029e971f06612a10d8008edf06612a37c0c6002c28ede86617a4a98008ed2a3b05d10c0c6a7a3b8bd7e4a8ec0c1c00a7a3b869985e92a60029e8ee2a4a8ec175ac7a7a879cdf0660ec7b1e9e9563b7c1984a9e9e9ce4c8edf0660ec7
  | 6, 0, 15 => 0x2b5a7a737c1983b1800a7a3b7c1964a8ec60029e971f06612a341800a7a3b7c198568ec60029e8edf06617a241800981f06612a3400c6a7a3b7c1984a8d619dc00a7a739823b7c05d6a7a3b7c1984a8f5019c00a7a3b839984a8c960029e941f06612a3b1800a7a3b7bd984a8ec60029e971f06612a0b58009863b7c1984a80c60029e8edf06612a27d800a7a3b7c19828c166
  | 6, 1, 0 => 0x23b7c1984a8a90318009823b6612a10c0c60029e7c1985e92a0b5800a7a3b8692a3b05d60029e8edf04a8fe175800a7a608ee2a6612a60029e8edf06612a371800a7a5c7c1984a8bb60029e8ed9d4a8ec10d800a7a3b7c1af4a8ec60029e8edf0661653b18008edf06f92a3b00c60029e8edf06617a235800a7a3b839a76612a6002bd9823b7c1904a9800a7a9c8ede3660ec6
  | 6, 1, 1 => 0x29e8edf06612a35d800b1e9e9cdf0660ec600000a7a5c7c12a175400a7a3b7c1984a8ef60029e8edf0661684a9800a79e46612a3b02d60029e8edf06612a40d800a7a4c8edf06612a6002ba8edf06d5984a9800a7a6f7c1984a8ec60029e8edf0779985b1800a7a5c8ed984a84360029e8edfc6612a359800b0a3b7a12a3b05d6002a5a7a3b7c1985e9800a7a3b839f06f92a6
  | 6, 1, 2 => 0x29e9823b869984a9800a7a3b835985b0ec60029e8edf0660f7091800a7a809ce3b7c05d60029e8edf0661051cd800a79f06612a2782d600000a79f06616c0b5400a7a3b7c19856cd660023b7c1983b024031800a7a738ee277c0ec60029e8ed985e92a10da9e8edf06612a3b08e70029e8edf06612a281aa7a7a608edf06612a70023b7c1984a8f501d800a7a3b7c1984a8e76
  | 6, 1, 3 => 0x29e8edf06616c45d800a7a3b7c16c4a85d6b1e9e981f06612a20dc009563b7c1984a80c60029e8edf0751984a9800a7a3b7c1984a8ff6002c7a7a697c1983b1800a79f0661464a82d60029e95e3b7c1984a9800a7a3b7c1984a8f560023b7c1994a8ec025800a7a3b7c1984a8d16002c29823b7a1984a9800a7a3b6617a4dc436a7a3b7c19858d2a1b5c00a79f04a8ec1742d6
  | 6, 1, 4 => 0x29e8edf04e0ec175800a7a3b4a8ec174436a7a3b7c1985652a1bdc00a7a3b7c12a3584f60029ea59de6612a28d800a7a3b6612a2784360023b7c1985b0d6031800a7a3b7c19820c7360029e8edf06612a1a9a9ea1a3b7c1984a8d670029ea09de6612a3b1800a7a3b7c1984a8f360029e8ee0f6612a3b18000029e8ed985b04350029e8edf028c83175800a7a3b7c1985d92a6
  | 6, 1, 5 => 0x29e981f06612a341800a7a618edf06612a60029e981f06612a0b5a9e8ee277c12a3b0a370029e971f06616c4a9800a7a547c1984a82d60029e8ed985192a10d800a7a928ed984a8ec60023b7c1984a8a3031800a7a3b799984a8ec6002c07c1984a8ec0b5800ac63b7c1984a8ec60029e8edf06612a37d800a7a849ce3b7c0ec60029e660ec10c2d091800a7a3b7c1985e9066
  | 6, 1, 6 => 0x29e8edf06617a2e1800a7a3b885985a12a60029e8edf8660ec1e9800a7a3b89e147c0ec6002c08ed984a8ec10d800a7a3b7c13a3b05d60029e8edf06f92a3b1ac7a7a827c1984a8ec70029e8ee047c1984a9800a7a3b7c1d0488ec6a7a3b7c198488ec28dc00a7a3b7c1ae4a8ec6002af8edf06612a359800aea3b7c1985e92a60029e971984a8ec10d800a7a3b7c1985a4836
  | 6, 1, 7 => 0xa969e8edf06612a1cdeb6a7a3b7c1985e86770029e8edf073d223b1800a7a3b7c1985752a60029e8edf06611019d800a7a5a8edf06612a60029e6612a28c430b5800a7a5c7c1be4a8d660029e982017c1984a9800a7a3b835983b08360029e8ee1b6611028d800a7a3b7fd984a8ec60029e8edf06612a2a5800a7a849a63b7c0ec60029e9823b6612a10d800a7a548ed984a8436
  | 6, 1, 8 => 0x29e8edf0660ec091800a7a3b815f06608360023b7c198358830318008f1f06612a3b00b60029e8edf06610c28d8008edf04a8f51740c6b1e9e7c1984a8ec1f1c00aea3b7c12a3b05d60029e8edf0661643b1a9e9ce3b7c1983b0a37002c28ed984a8ec115a9ea123b7c12a3b0a370023b7c1984a8d62798008ee0d6612a3580c60029e8fe3b7c12a3b1800a79f04a85d0b4226
  | 6, 1, 9 => 0x29e8edf06612a1d5800a7a738edf073cec60029e8edf06616c54d800a7a3b7c1d16612a60029e971f06612a20d8008edf06612a3940c60029e8edf06615920d800a7a8e8edf04a8ec6a7a558edf06612a07dc00a7a3b7c1985e9656a7a738edf0661933b1c00ada3b7c198474ec60029e8ed9e4a8ec0f9800a7a738edf0660e860029ea1e387c12a3b1800a7a807c1984a82d6
  | 6, 1, 10 => 0x29e9cdf0660d60b5800a7a3b8392a3245d60029e8edf06617a2d9800a7a5c7c1984a8c96a7a698edf0660ec28dc00a7a3b7c1985b0d66002c7a7a737c1985e9800a7a3b7c1985b0c860029ea023b6612a10d8008edf06617a4400c6a7a948edf06612a359c00a7a7e8edf06612a60029e8ee037c1984a9800a7a558edf06612a6002c89523b7c1984a9800a7a6f7c1985e92a6
  | 6, 1, 11 => 0x2b6a7a3b7c1985a58008d1f06612a3b0006a7a3b7c1a26612a3b1c00a7a3b7c1653b05d60029e8edf0660ec15d8008edf06612a3880c60029e8edf0660ec061800a7a3b7c1984a8a36a7a608edf06612a11de9e9ce3b7c1983b0b470029e8edf072598359800b1ec2981f06612a60029e8ed984a8ec1ed800a7a73661173b04360029e8edf06616320d800aea608edf06612a6
  | 6, 1, 12 => 0xa7a3b7c1cf4a8ec28dc00b1e9e9cdf03b05d6b0abda7a3b5f92a3b1e9e8ee147c1983b0a370029e8edfc6612a3b1800a7a3b7c1684a85d60023b7c198474ec015800a7a3b7c19853c836a7a3b7c1984a8ec209c00a7a4c8edf04a85d60029e9bdf04a8ec175800a7a738ed98358436a7a3b7c19844cec28dc00a79f05e92a1742d6a7a3b7c1984a8e828dc00b1e347c1983b0836
  | 6, 1, 13 => 0x29e8ee0d6612a359800a7a928ed985e92a60029e9823b7c198595800a7a3b7c18c4a8a360029e8ee0d6612a321800a7a3b7c1985b1486a7a3b7c1985e90919dc00b1e9e7c1984a81d6b1e9e981f07b5984a9ebaa7a608edf06612a70029e8edf06617e5b1800a7a3b7c13b4a8ec60029e8ed7a4a85d10d800a7a3b881f06612a60029e8edf066024089800a7a879cdf0614ec6
  | 6, 1, 14 => 0x29e9e23b7c1984a9800a7a3b7c12a3fc5d6002bd8edf0641223b1800a7a6c8edf0660ec60029e9ce3b7c1ac661800a7a3b7c1be4a8c160029e9cdf0660ec091800a7a3b7c1983588360029e8e9f06612a3b1800a7a3b7c12a3d45d60029e9be607c1984a9800a7a3b7c1983b0806002bd8edf07352a3b1800a7a3b7c1bf6616c60029e8edf06615b3b1800a7a5c8edf06f92a6
  | 6, 1, 15 => 0x29e8edf04a8ec13d800a7a3b7c1985e87a60023b7c1985b0ec031800a7a3b7c1984a8e560029e8ee2f5f92a28d800ada9e971f06612a60029e9f2698edf0661800a79f0661333b0246aee9e9ce3b7c1983b1c00a7a3b7c0831cc5d60029e8edf06f97a4a9800b1e739a1f0660ec6b1e9e8ee057c1984a9c00a7a748edf06612a60029e8edf56612a3b1800b1e9e9ce607c1986
  | 6, 2, 0 => 0x29e981f04a85d0b5800b0a9e8ed8c4a8ec60023b7c1c9660ec031800a79f06612a3b07d60023b7c1984a8730318000029e9f5f06612a50029e8ee2a5f92a3b1800a7a678edf06617a60029e8ee096612a359800a7a3b839f06616c60029e8edf06617a441800a7a928ed2a3b05d60023b7c12a28c5d031800b1e9e8edf0661796002737c1983b02d031800a7a3b7c12a37c5d6
  | 6, 2, 1 => 0x2738ed983b043031800a7a738ee2a660ec6a7a3b7c1984f92a3b1c00a7a3b7c1984a8e26a7a3b7c1984a8b61cdc00a7a3b7c1985e82460029e8edf06612a155800a7a738edf06601d60029e8ee0e6612a395800abe3b7c12a3585d60029e8edf0660bb19da9e9ce3b7c1985e8a37002bd9ce3b7c1903b18000029e8edf06f96c50029e981f04a8d0175800a7a3b8d1f06616c6
  | 6, 2, 2 => 0x29e8edf07ad985e98008edf0661694a80c60029e8edf04a8a9175800a79f06612a3b01760029e9823b4a85d10dac7a7a607c1984a8a37a969e8edf06612a359c00981f06612a0300b60029e8ee0d6fd984a9800a7a3b7c1984a8e660029ea163b7c12a3b1800a7a3b819f06612a6a7a3b7c1ac6612a28dc00ada3b7c1985e91d60029e8edf0741985b1800a7a3b7c1985a5096
  | 6, 2, 3 => 0x29e8edf06612a375800a7a5c7c1be4a8ec60029e7c1d0424ec0b5800a7a73849f0660ec6a9e9e9ce3b7c1983b1c00a7a3b7c1984a87760029ea4a608ed984a9800a7a3b86d98490ec6a7a3b7c1984a8ec1b5c00abe5c7c1984a8d66002c78d1f06612a359800a7a608ede66612a60029e8edf0685984a9800a7a7f8edf06612a60029e8edf06612c3b1800b1e9ea02737c1986
  | 6, 2, 4 => 0x29e9e63b7c1984a9800a7a60931f06612a6a7a808edf06617e4a9c00a7a3b7c1984a81160029e8edf063d2a3b1ac7a7a608bdf06612a70029e971f06612a2a58008ee0d6612a3b00c60029ea59de660ec20d800b0a9e971f06612a6002b88edf06612a3b1800a7a277c12a3b02d60029e8edf0661674a9800a7a3b7c1983b03d6a7a3b7c198490ec28dc00a7a3b7c1984a8696
  | 6, 2, 5 => 0x2b68edf0474ec1758008edf0660ec20c0c6a7a3b7c1985e92a19dc00a79f0661223b02d6002c29ce3b7a1983b1800a7a96815de6612a6002ae8edf06612a359800a7a608edf06f92a60029e9ce3b869983b18008edf06617a2ec0c60029e919f0660ec0b5800ada3b7c1983b08760029ea423b7c18a3b1800a79f0661173b01660029e8edf03b05d091ac7a7a739bdf0660ec7
  | 6, 2, 6 => 0x29e8edf0661784a9800af63b7c1bc4a8ec60029e8edf067d983b1800a7a3b89d2a3b04360029e8edf0660ec2158008ee057c1984a80c600000a7a73971f06614000029e8ee0d6f92a5a7a3b7c1985a12a20de9e8ee2a6612a3b0a370029e8ede46612a28d800a7a3b7c1983b03560029e8edd0424ec10d800a7a3b7c1984a83b6a7a6f7c1984a8ec20dc00a7a3b7c1b66612a6
  | 6, 2, 7 => 0x23b7c1985652a031800ace3b7c1984a8ec6a963b7c1984a8ec1fdc00a7a3b661223b04360029e8edf05b0d6175800a7a5c7c1984a90960029e91a3b660ec10da9e8edfb6612a3b0967a7a3b7c1984a8ec275c00a7a3b7c1985e91560029ea4e3b6612a3b1a9e8edf06612a3b06f70029e9563b7c12a175800a7a4e7c1984a8d660029e8edf0660d6059800a7a827c1854a8ec6
  | 6, 2, 8 => 0x29e8edf0725983b1800a7a3b7c1984a8736002b69823b7c198475800a79f0660a30b42460029e971f0661854a9800a79983b08310c2d6a7a738ede36617e3b1c00a7a3b7c12a28c5d60029e8ee2f6312a3b1800a7a737c1983b02d60029e9823b7c198091800a7a3b7c1985b0ec60023b7c1984a8ec009800ab23b7c1984a8ec60029ea11f04a8ec0b5a9e9ce608edf0660a37
  | 6, 2, 9 => 0x29e9ce3b660ec10d800a7a5c7c1984a8a360029e8ee1b66159441800ada3b7c1985a12a60029e8ed984a8a925d800a7a3b7c1a86612a60029e9123b7c19820d800a7a848ed2a3b04360029e8edf0660831f9800a7a738edf06616c60029e7c1984a8d60798008edf0661634a80c6a7a3b869984a8ec28dc00a7a5c7c1985b0d660023b7c1984a8ec011800a7a3b7c1985e9206
  | 6, 2, 10 => 0x2bda7a3b7c1985b1a9ea1a3b7c1985e92a70023b7c19853d2a031800a7a3b7c1d03b09060029e9a5f0660ec0b5800a7a3b7c1984a85160029e8ee1a73d2a3b1800a7a3b86d983b08d60029e8edf06617a4f1800b023b7c1984a8a360029e8edf0660a9249800a7a3b7c1985a52a60029ea023b7c198441800a7a607c1984a80b6a7a608edf06612a2c5c00a7a968edf06616c6
  | 6, 2, 11 => 0x29e7c1984a8e80b5800a7a3b7c13c3b05660029e8ee0d6612a3b1800a7a738edf06601560029e981f06615f4a9800a7a7b8edf0660ec60029ea1e2a6152a3b1800a7a738edf06f8d660029e9722f7c1984a9a9e9ce3b7c1983b09b70029e8ee0d4a8d6175a9ea02738edf0660a37002bd8edf04a8ec17d800a7a607c1984a8ae6002bda7a3b7c1ac4a9a9e8edf97c1984a8ec7
  | 6, 2, 12 => 0x23b7c1984a8d6019800a7a3b7c1983b08360029ea363b7c1894a9800a7a3b7d52a3b05d60029e96e3b7c1984a9a9e8edf06616c4a8a370029e8edf06608319da9e8edf06612a3b08b70029ea59de6612a359800a7a3b7c1985e8bb6b1e9e7c1984a8ec265c00a7a698ed983b04360029e8edf035883175ab2a7a608edf06612a70029e8edf0661414a9800a7a828ee2f4a8ec6
  | 6, 2, 13 => 0x29e8ee057c1984a98008edf06612a3580c60029e9cdf06602d089800a79f073d2a3b02d60029e8edf0660ec205800ac23b7c1984a8ec60029e7c1854a8ec03d800a7a3b7c1bf308836a7a608edf06612a251c008edf0660ec0580c6002c78e1f06612a3b1800a7a3b7c1c96d59860029e851f0660ec0b5800a7a5c835984a8d660029e8edf06612a085800aea3b7c17e4a8ec6
  | 6, 2, 14 => 0xa7a3b7c1984a8d62d9c00b1ec29cdf0660ec60029e8edf0660da20d800a7a3b7c19848cec6a7a3b7c1985e94628dc009ce3b7c1983d40c60029e8edf06ed984a9800aea738edf0660ec60029e8edf0661283b1800a7a3b7c17a4405d60029e971f06612a309800a7a3b6612a3a04360029e971f0660d620d800a7a3b7c1985812a60029e8edf06612a29d800a7a3b7c12a3945d6
  | 6, 2, 15 => 0x29e8edf0661793a1800a7a3b6612a3b03460029e8edf0661454a9ab68edf06611d3b08370029e971f06612a465a9e8edf06f92a358a370029e8edcf4a8ec10d800a7a3b7c1984a8a260029e8edf0661353b1800a7a3b7c1984a86b6a7a808edf06612a19dc00a7a3b851983b04360029e8ee096612a3b1800a7a3b7c1985652a6002c58edf06612a3b18000029e8edf0661795
  | 6, 3, 0 => 0x29e6612a358430b5abaa7a3b7c17e4a8ec7a7a3b7c1984a8d6019e9e8edf06612a3b03870029e8edf0661634a9800a7a3b7c12a3b05b60023b7c1985e883031800a7a3b7c18c3b08360029ea325c7c1984a9800a7a3b86d98440d660029e8edf04a8ec131800a7a807c19857d2a60029e7c1984c52a0b5800a7a737c19845ca360023b7c1984a8f2031800a7a3b7c12a3885d6
  | 6, 3, 1 => 0x29e8ee2f5f8ec20da9ea523b7c1985e92a7b1e9e981f0779984a9ebaa7a738edf0660ec70029e9ce3b7c1963b1800a7a3b7c1985b0c160029e8edf06ed8c4a9800a7a3b871f06612a60029e8edf06d59820d800b1e347c1984a8ec60029e9ce3b83998325800a7a3b7c1984a81e6a969e8edf06612a3b1c00a7a5c8edf06616c60029e92a3b7c1984a9aa8a7a3b7c1984a8ec7
  | 6, 3, 2 => 0xa969e8edf06612a369c00a7a7f971f06612a6002af9523b7c1984a9800a7a5c835f06612a6002b48edf06611d3b1800a7a3b7c198508a36002c28ede8661243b1800a7a3b7c19820c2260029e8edf06617a5b1800a7a3b86998490ec6b169e8edf06612a3b1c00a7a3b7c19853d2a6a7a5c8edf07a1984a9c00a7a5c7c1984a85d60029e8edf0660cb20daba8edf06612a3b0a37
  | 6, 3, 3 => 0x29e8edf06617a34d800ada9e8edf06606760029ea5a246612a3b1800a79f06b1984a82d60029e9ce3b7c1985a1800a7a3b6612a35837600296779984a8ec031800a7a876152a3b04360029e9ce4c8edf0661800a7a3b7c1c96617a60029e9ce6f7c1983b18008edf03b0831740c60029e8edf0755983b1800a7a468edf0660d160029e9cdf06617a0b5800abe9e8edf06616c6
  | 6, 3, 4 => 0x29e8edac6612a10d800a7a3b7798c4a8ec60029e8edf0660ec2f5800a79f06612a0b42760029e8edf05b0ec175800a7a3b7c1983b04d60029e7c198490ec0b5800a7a3b7b9984a8ec60029e8edf06612a359800a7a5c8ee0d6612a60029e939f06612a3b1800a7a3b7c1983b01660029e971f0661884a9800a7a738ed985e84360029e7c1984a8ca0b5800a7a7a8edf06612a6
  | 6, 3, 5 => 0x2bd7c1904a8ec0b5800a7a3b7c12a3b07960029ea023b7c1982eda9e9223b7c1984a8ec70029e9ce3b7c1983d5800a7a3b7c1c93b05d60029e8edf07a1985b1800a7a3b7c1984a8e460029e9723b7c19820da9e8edf0661653b0a370029e8edf04a8731758009823b7c19820c0c6002c7a7a606612a10d8008edf06412a3b00360029e8edf07692a3b1800a7a737c0ec1742d6
  | 6, 3, 6 => 0x2b68edf06617a031a9e8edf0661684a8a370029e8edf06612a3c9800a79f06612a3401d60029e7c1984a8ec0798006612a3b0430b40c60029e8ed98490ec10d800a7a2a6612a3b02d60023b7a1984a8ec005800a7a5c7c1985b0ec6a7a6f7c1984a8ec28dc00a7a3b7c1985612a60029e8ee0d6617a4a9800a79f06612a0b41d60023b86d98440ec031800a7a3b8c1f06612a6
  | 6, 3, 7 => 0xb1e9e8edf06312a3b1c00a7a3b7c17a4f05d60029e9823b7c1985b1800a7a929ce3b660ec6002738edf0660a3031800a7a3b7c1694a85d6002c7a7a737c1983a1800aea877c1854a8ec60029e9ce3b7c19837d800a7a3b7c1a96612a60029e8edf06617a20d800a7a92a123b4a8ec60029e8edf06616c475800a7a738ecec174436b1e9e9cdf0660ec28dc009cdf0660ec0300b6
  | 6, 3, 8 => 0x29e8edf06612a0e58000029e8ee0d6616c50029e9823b7c1c9661800a7a5c7c1de6612a6002a9a7a3b7c1985e9800a7a7f8edf0660d660029e9cdf0660ec229a9e8edf06612a3b0aa70029e9bdf073d2a3b1800a7a3b6612a10c1d60029e9ce607c1980b5800a7a3b7c18c4a8d660029e8ede4660ec20daa6a7a3b7c1984a8ec7002bd8ed904a8ec10da9e8edf06617a440837
  | 6, 3, 9 => 0x29e8edf05e8bb175800a7a3b7ddf0660ec60029e8edf06609e20d800b09e86612a3b02d60029e869984a8ec0b5800a7a3b821f06612a6a7a3b7c1984a8f528dc00a7a738edf06f8ec60029e8ee0d4a8ec175800a7a3b7c198358696002c7a7a557c1984a9800a7a467c1983b01660029e982247c1984a9800abe738edf0660d660029e8edf06611e3b1800a7a73981f0660d06
  | 6, 3, 10 => 0x23b7c12a3585d031800a7a3b7c198518836a7a3b7c1a44a8ec251c00a7a3b7c1985552a60029e8edf06612a299800a7a96779984a8ec60029e7c1984a8f8359800a7a3b7c1984d0ec60029ea4a698ed983b1800a7a3b7c0ec20c5d60029e7c1984a8f9089800a7a3b8bd7e4a8d660029e9ce3b7c1982a5800a7a739823b660436a7a3b7e9f06612a3b1ec7a7a3b8bd7e4a8ec7
  | 6, 3, 11 => 0x29e971f0660ec20d800a7a7b9523b7c1986a7a3b7c1985012a3b1c00af63b7c1954a8ec60029e8ed984a8fa10d800a7a3b89df04a8a36a7a928ed984a8ec28dc008edf06612a3b00c6a969e8edf06617a4a9c008edf06612a19c0c6a7a3b7c1984a8df28dc00a7a3b7c1d0424a36002a28edf04a8ec171800a7a3b7c1984246760029e8ee057c12a175800a7a5c835984a8ec6
  | 6, 3, 12 => 0x23b7c1984a8f4031800a7a3b7c1b36612a60023b7c1df6612a3b1800a7a468edf0660a360029e8edf0661574a9800a7a5c7c1984a91760029e8edf0721983b1800a7a3b7c1594a85d60029e9823b835984a9800a7a3b7c1983b09360029ea02737c1980b5800a7a7b9823b7c1986002c78d1f06617a4a9800a7a3b7c1984a8f76002c77c1984a8ec0bd8008edf06fd2a3080c6
  | 6, 3, 13 => 0xa7a3b7c1be4a8ec28dc00aea3b8a9984a8ec60029e9823b7c19820d800a7a8e9ce3b7c0ec6002a18ed984a8ec109800aea3b7c1984a8e160029e9523b7c19820da9e8edf06612a3b0b67abe3b7c1984a8d628dc00971f06612a3580c60029e8edf06612228d800b023b7c1983b08360029e8ed984a8d810d800a7a3b6612a3ec436a7a607c1984a8d028dc000029e971984a8435
  | 6, 3, 14 => 0x29e8ee1b661103b1800a7a739563b7c19860029ea59de6312a3b1800a7a3b7c1634a85d60029e8edf0661734a9800a79f0660a320c2d60029e7c1985b12a0b5800a7a3b7c1984a8766002c28eded6612a3b1800a7a808edf0660d36002c08ee057c1984a9800a7a3b7c1984a8a160029ea12558edf04a9800a7a7d7c1985a12a60029e8edf0424ec12d800a7a3b7c198444ec6
  | 6, 3, 15 => 0x29e8edf06617a059800b1e347c12a3b05d68edf06612a358a3279c00a7a848edf04a8a360023b7c18c4a8ec031800a7a737c1983b00b6a7a738edf0660ec2c5c00ada9e8edf06617a60029e8ee106612a3b18008edf06617a4240c60029e6612a3b0430b5a9e8edf06612a3b00670029e8edf0661744a9800a7a3b7c1984a8ee60029ea02738ed9810dac7a7a5c8edf06612a7
  | 6, 4, 0 => 0x29e7c1be4a8d60b5800a7a5c7c1984a81e6a7a738edf06617e5e9e9e8edf0660ec28c2470029e7c1984a8a9269800a7a3b7c1985b0ba60029e8edf06610c3b1800a7a3b7c14f4a85d60029e8edf0661474a9800a7a448edf06612a60029e8ee227c1985b1800a7a3b660a320c4360029e8ed985b12a10d800a7a3b7c1984a87e60029e9ce377c1983b1800a7a738edf0660a36
  | 6, 4, 1 => 0x23b7c1984a822031ac7a7a607c1985f92a70029ea023b7c19820d8008edf06612d3b00c60029e8edf06617a37d8008edf0661864a8ec60029ea05f06612a3b18008ee2f5f92a3b00c6aca9e9ce3b7c1983b1c00a7a3b839985512a60029e9a6558edf0661800a7a3b791984a8d660023b7c1b56612a031800a7a3b7c1da5e92a6b1e9e8ede46612a3b1c00a7a737c19857cec6
  | 6, 4, 2 => 0xa7a3b7c1985b0d628dc00a7a3b6f92a3584360029e9a63b7c19828d800a7a3b7c1d8725986002c7982347c1984a9800a79f06612a30c2d6002c7a7a3b7c1985b1800b1e548edf06612a6a7a738edf0660ec251e9e9563b7c1984a8a370029e7c1984a8bc0b5aa4a7a3b7c1984a8ec7a7a3b7c1984a8ec2bdc00a7a3b6612a3b0376a969e9823b7c1984a9c00a7a3b7c12a2a4956
  | 6, 4, 3 => 0x29e8ee2f4a8ec195800a7a3b7c1984a8ec6002ba7c1984a8ec0b5800a7a3b7c1984a86760029e8edf64a8ec161800a79f0660d60b42460029e8ed984a8fc359800a7a738ee0d660d660029e8edf06617a015800a7a3b7c12a3585d60029e8edf06fd2a2d1800a7a498edf06612a60029e8ed984a8ec0ad800ada3b7c1cf474ec60029e8edf03b05d059a9e8edf06612a3b01f7
  | 6, 4, 4 => 0x29e9d2738edf0661800a7a3b839984a8b160029e8edf06612a3d1800a7a5c7c1984a8c860029e6612a10c2d089a9e8edf06614f4a87170029e8edf06952a359800a7a3b7c1aa6612a60023b7c1984a8ec189800a7a3b7c19844ca360029e8ee137c1983b1800a7a3b7c1bf4a8c260029ea1df04a8ec18d800a7a3b7c1a26612a6a7a3b7c1984a8ec1c1c007c1984a8f50b40c6
  | 6, 4, 5 => 0x23b6612a3d443031800a7a738edf0660e56002c08edf06612a359800aea3b6612a3b04360029e8edf06616c33d800a7a6f869984a8ec60029e8edf073d2a28dac7b023b7c1984a8ec70029e8edf06612a3698009723b7c1984a80c6002b69a23b7c1983b1800a7a3b851f0660a360029ea5e3b6612a3b1800a7a3b7c1ab6612a60029e8edf066122389800a7a5c7c1984a8d66
  | 6, 4, 6 => 0xa7e9e9823b7c1984a9c00a7a3b7c1985e90960029e8edf0661503b1800a7a608d9f06612a60029e839984a8c90b5800b023b7c1984a8e460029ea59de6617a4a9800a7a737c19858d1760029e8edf04a8ec041ac7a7a608edf06612a70029e8ee0e789984a9ac7a7a548edf06612a70029e8ee08791984a9800a7a3b7c17a20c5d60029e8edf06f9985b1800a7a608edf0660166
  | 6, 4, 7 => 0x29e919f0660ec1f1800a7a3b882147c19860023b791984a8ec031800a7a738edf0660e260029e8ee1b7c1985b1800a79f0661653b02d60029e8ee1d7c1983b1800a7a7f8edf0660ec60029e8edf06fd2a389800a7a3b8c9f0660ec6a7a3b835984a8d628dc00a7a3b7c1985c12a6b1e9e9cdf0779983b1c008edf06617a4a80c60029e8edf06312a3b1800a7a3b7c198428ec6
  | 6, 4, 8 => 0x2b6a7a808edf0661800a7a7f9ce3b7c19860029e7c1985a12a0b5800a7a768edf06612a60029e971f06617e4a9800a7a7f971f0660d66002c7951f06612a3b1800a7a4c7c1984a81d60029e8edf06d5984a9800a7a4c7c1984a82d60029ea0a737c1983b1800a7a738ee067c1986a7a3b7c1985e92a2d9c00a7a3b7c1983b06960029e8edf06612a3a5a9e8edf0661444a8ec7
  | 6, 4, 9 => 0xa7a3b7c1985e92a019c00a7a808edf06601660029ea1df06152a28d8008edf06612a2780c60029e8ee166612a3b1800a79f06612a3e0ec60029e8ed98594ec10d800a7a3b86d985e9106a7a3b7c1984a8e528dc00a7a3b7c1984a8226000008edf06616c031400a7a3b7c1984b4ec60029e8edf06612a32d800a79f06612a35c2d60029e8ee2f5f92a3b1800a7a967792a3b05d6
  | 6, 4, 10 => 0x29e8edf06612a295a9ea02738edf06617e70029e8edf0661935e9800a7a6f6612a3b04360029e9ce3b7c198045800a7a3b7c1983b06c60029e9ce3b7c18f3b1800a7a3b7c1984a8d96001f0660ec0b424031800a7a3b835be6612a60029e8ed984a8d625da9e8edf06617a440a37b1e9ea023b7c1984a9c00a7a5c7c1bf6612a60023b7c12a3b05d031800a79985e92a10c2d6
  | 6, 4, 11 => 0x29e8edf06fd824a9800a7a738edf06d9986a7a3b7c1985a52a1a9c00a7a468edf0660736002a98edf06612a359a9e9ce3b7c1985e86770029e9cdf066117359800b1e9e9cd983b04360029e8edf0660d6249ab6a7a6f8edf0660ec70029e8ed985a12a10d800a79f0660f70b42460023b7c1985192a031800a7a799ce3b7c19860029e8ee216612a3b1800a7a4c8ed984a8436
  | 6, 4, 12 => 0x29e8edf06752a3b1800aca3b7c198474ec60029e7c19820c730b5a9e9ce3b7c18a5f8ec70029e8ee1b440ec175800a7a5c839f06612a6002c7af6607c1984a9800a7a96981de6612a6002c6a7a3b5f92a3b1800a7a737c1985e95f60025c7c1984a8ec031800a7a608edf020c5d6a7a3b7c1984a8e228dc00a79f06612a3d42d60029e8edf06613e4a9800b0296779984a8ec6
  | 6, 4, 13 => 0x29e7c1984a8df0b5800a7a3b7c1985352a60029e8edf0661213b1800a7a5c8edf06612a60029e972347c1984a9800ada9e8edf05e85d60029ea1e3b7c1985b1abda7a3b7c17e5e92a7002608edf06612a031ab6a963b7c1984a8ec70029e4a8ec174430b5800a7a3b7c1985b00c60029e8edf06612a1b58009523b7c1984a80c60029e8edf06617a46dac7a7a738edf0660d67
  | 6, 4, 14 => 0x29e8ed9820c7310da9e9824c7c1984a8a370029e971f0741984a9a9e9823b7c1984a8b670029e9ce3b7c1981cd800ada3b7c1985a0ec60029e9ce3b7c0a3175800a7a3b86998440ec60029ea49984a8ec0b58007c1984a8a30b40c60029e8edf06612428d800a7a3b7c1cb4a8ec60029e8ed984a8f510d800a7a3b88d985512a60029e8ede76612a3b18000029e971f06f92a5
  | 6, 4, 15 => 0x2c2a7a3b6b1984a9800a7a3b7c198544d660029e9823b86d98441800a7a3b8a9984a8a360029e7c1be4a8ec0b5800a7a3b6612a37c4360029e8ed98440ec0cd800a7a3b89df03b0836b1e9ea5a607c1984a9c00a7a3b7c1985e92a6002af7c1984a8d60b5800af63b7c1904a8a36002bda1a3b7c12a3b1800a7a73891f0660ec60029e8edf06612a291800a7a3b7c1985e8786
  | 6, 5, 0 => 0x29e8edf06d1984a9800a7a606612a3404360029e8edf06f96c4a9800a7a738edf06616960029e8edfb6612a259800a7a3b7c1984a86f60029e8edf06617a4dd800a79f06612a2a42d60029e981984a8430b5800a7a3b89e057c12a6a7a608edf06612a019c00a7a3b8917e4a8ec6002b68ee1a6611d3b1a9e8edf06612a37ca770029e8ede46612a3b18008ed984a8a310c0c6
  | 6, 5, 1 => 0x29e8edf04a8ec175800a7a3b6612a3b05960029e8edf06616c441800a7a3b7c12a19c5d60029e8edf06612a279800a7a3b7c1d36612a6a7a3b7c1985b0ec28dc00a7a3b6f92a3b043600000a7a3b7c1985b1400a023b7c1984a80c60029e9fe5c8edf0661800a829e981f06612a60029ea1e3b8a92a3b1800abe3b6612a358436002c9a7a3b7c1985e9800a7a808edf0661096
  | 6, 5, 2 => 0x2c08ed985f92a3b1800a7a3b869984a8a360029e8edf0660831c9800a7a848edf03b0836a7a3b7c1c9660ec28dc00a7a3b7c18c5e92a6a7a3b7c1984a8a31cde9e8edf06612a3b0ac70029e7c1983b02d091800a7a3b7c18e4a8ec60029e8ed984a8fc3b1800a7a738ee0d660ec6002737c19845cec031800a7a3b7c198498ec60023b7c1984a8f5359800a7a3b6612a2a4436
  | 6, 5, 3 => 0x29e8edf06692a3b1800a7a3b660ec10c2460029e955f06612a0b5800a7a738ee057c1986002738edf0660d6031800a7a5c7c1984a8ec60029e8ede46152a3b1800a7a3b7c198490e56002a07c1984a8ec0b1800a7a3b7c1a54a8ec6a7a5c8edf0661904a9c00a7a5c7c12a3585d6002b67c198474ec0b5800b0a3b7a1984a8a360029e9663b7c1984a9800a7a3b7c1985192a6
  | 6, 5, 4 => 0xa7a7b8edf0661400a79f06612a28c2d60023b7c17a4a85d031800a7a73971f06612a60029e9ce3b7c198565800a7a608edf06612a60029e8edf97c1984a9800a7a3b7c17a4245d60029e9523b7c1984a9800ada3b6611d3b04360029e8edf076d985b1800a79f06616c3582d60029e8edf07414f425800a7a3b8bd7e5e92a6002c08edf06612a3b1a9e8edf0661694a8a37
  | 6, 5, 5 => 0x2c7a79f0660ec059800a7a3b6616c358436a7a3b7c1984a8ec1c5c00a7a3b7c1983b02560029ea5e608ed984a9800a7a96971f06612a6b029e8ed985f92a3b1c00a7a3b7c1cf5a52a60029ea5e548ed984a98008edf06612a3c40c6b1e9e9825c7c1984a9e9e8ee0d6612a3b0a370029e9563b6612a10d800a7a3d8ed984a8ec60029e8ee216617a4a9800a7a3b7c1b74a8d66
  | 6, 5, 6 => 0x2c7a123b7c12a3b1800b1e848d1f04a8ec6a969e9ce3b7c1983b1e9e9823b7c1984a81a7002bda7a5c7c1984a9ac7a7a737c1985f8ec70029e8edf0661905b1800b26688edf0660ec60029e8edf06d52a175800a7a3b8bde44a8ec60029e8edf06614e4a9800af63b7c1904a8e26a7a3b7c1984a8ec221e9e9ce3b7c198658ec70029e9ce3b7c19858da9e8edf06617a2eca37
  | 6, 5, 7 => 0xa7a4c7c1984a8ec265c00b0a3b7a1984a8e560029ea1df0725853b1800a7a608edf06312a60029e8edf06617a1cd800b1e738d1f0660ec60029e7c1980b424089800a7a3b89df04a8d66b1e9e8ee277c12a3b1c00a7a3b7c12a174226a7a3b815f06612a28deb6a7a3b7c1985e88370029e9fe5c7c1983b1800a7a3b7c1983a08360029e8ed984a8a310d800a7a3b7c1d0424d66
  | 6, 5, 8 => 0x29e8edf06616f4a9800ada3b7c1985e9686abea78edf06612a3b1c00a7a3b852057c1986af29e8edf06312a3b1c00a7a808edf06612a60029e8ed984a8ec25d8008edf16612a3b00a6a7a3b7c1985652a28dc00a7a0d6612a3582d60029e8edf066122359800a7a3b7c1cf3b08360029e9ce3b7c19853d800a7a468edf0660d66a7a3b7c1985e94619dc00a7a3b7c12a3645d6
  | 6, 5, 9 => 0x29e7c1984a8e50b5800a7a9b8ed984a8ec60029ea123b7c12a359800b269ea023b7c1986002b4a7a3b7c1985e9800a7a3b791985e92a6002c79a6347c1983b1a9e8edf0661634a8a370029e9ea738edf0661800a7a608ee2f5f92a60029e7c198358830b5800b1e60951f06612a60029e9cdf0661173b1800a7a3b7c1983b0926ae69e8ee2f5f92a3b1c00a7a607c198594d06
  | 6, 5, 10 => 0x29e8edf06fd494a9800a7a3b7c1985b04360029e8edf06612a3ad800a7a3b5f92a3b03060029e7c1985e9100b5800a7a3b660d620c4360029e97e3b7c1984a9a9ea2e3b7c1984a8ec70029e9ce3b7b9983b1800a7a3b661364a8ec60029e9ce3b7c198359aa78edf06612a3b09e7b1e9e9ce3b7c1983b1c00a7a3b7c1986297a60029e9723b7c12a1758009823b7c12a1740c6
  | 6, 5, 11 => 0x29e8edf078d985e9800a7a3b6612a3944360029e8edf05e92a175800a7a3b7c1dc5252a60029ea1df0614ec20d800a7a3b7c1985b02d60029e8edf04a8ec181800a7a3b7c1985a11060029e8edf0661423b1800a7a3b7c1984a8e060029e8edf06612a08da9e8edf06614f4a8a370029e9363b7c1984a9800a7a6f7c198440ec6002c78d1f06612a3a1800aea3b7c1984a8a36
  | 6, 5, 12 => 0x29e8ed984dcec0f1800a7a3b8a9c9660ec60029e8edf06614c4a9800a7a3b6617a4404360029e8ede44a8ec175800a7a3b7c1984a8f160029ea5a277792a3b1800a7a3b7c1984a8ea60029e93e3b7c1985e9800aea878edf04a8ec60029ea665c7c1984a9800a7a3b7c1c1660ec60029e7c1984a8e20b5800a7a637c1984a8ec60029e7c1985e82d091800a7a3b7c1985b0d06
  | 6, 5, 13 => 0x29e981f06612a001800a7a3b6612a3884360029e8edf06b19820d800abe9e971f06612a60029e971f06617a4a98008ee277c12a3b00c60029e7c1984c92a3b1800a7a3b7c1d86612a6002b69bdf06611d3b1800a7a698edf0660d660029e971f06612a305800a7a3b7c1985e52a60023b7c1d0424ec031800a7a3b7c1985b0bb60029e8edf0661513b1ac7a7a698edf0660ec7
  | 6, 5, 14 => 0xa7a608edf06612a075c00a7a9a8ede26612a60029e7c0ec1742d091800a7a3b7c198594a360029e8edf04a90114d800b02968ed984a8ec60029e9fa6f7c1984a98008edf0661223b00c60029e8edf04a89e175800b023b7c1985e92a60029e7c19b4a8ec0a1a9e8edf06612a358a37002468edf0660ec031800a7a568edf06612a600000a7a3b7c16c175400b1e9e981f0660836
  | 6, 5, 15 => 0xa7a3b7c1985a12a19dc00a79f06612a3589a600000a79f06612a079400abe3b7c1be4a8d660029e8edf073d2a3598000029e971f06616c50029e9bdf06612a28d800a7a6a8edf0660ec60029e981f06612a089800a7a3b851f0660d660029ea1a607c1984a9ac7a7a3b851f0660ec70029e8edf05192a175800a7a608ede46612a6001f0660ec20c2d031800a7a3b7d1f04a8ec6
  | 6, 6, 0 => 0xa7a3b7c1984a8ec1b9c00b023b7c12a3b05d60029e8edf06f92a2a58009ce3b7c1983b00c6a7a3b7c1984a8ec261c00a7a6e8edf0660ec60029e8ed984a8c90d9800a7a3b7c1c44a8ec60029e8edf066083075a9e8edf06612a3b09c7002bd8edf0640ec20d800a123b7c12a3b00c60029e971f04a8ec175800b1ebd9cdf0660ec6002c7a7a737c19828d800a7a969cdde660ec6
  | 6, 6, 1 => 0x29e9823b7c18e4a9800a7a3b7c1974a8ec6002c78e5f06612a3b1ab6a7a3b7c1985e8057a8e9e8edf06612a3b1c00ada3b7c198474df60029e7c1985b0ec0b5800a7a3b7c1984a8e360029e9823b7c12a175800a7a3b869985a52a6002c2a463b6612a3b1800a7a548edf04a85d60029e8edf04a8d62558008ed983b08310c0c60029e971f07a1984a9800a7a3b8a9983b0836
  | 6, 6, 2 => 0x29e9cdf06617a45d800a7a3b7c1984a87460029e9825c7c1984a9800a7a3b89d7e4a8ec60029e8ed984a8ec119800a7a929563b6612a60029e972547c1984a9a9ea023b7c1984a81d70029e8edf06dd2a3b1800a7a5c7c1984a91d60029e7c1c9660ec0b5800a79f06612a1cc2d6a7a738edf0660ec2d9c00a79f04a8a31742d60029e8edf07152a3b1800a7a607c1980b4246
  | 6, 6, 3 => 0x2c28ede8660ec20d800a79f36612a3b02a600000a7a5c835984a9400a7a3b869983b08360029e8edf06612a3c1800a7a3b4a8a31744360029ea023b7c198629800b02608edf06612a60029e8edf06912a251800a7a73660ec10c2d60029ea1df06152a359a9e9ce3b7c1983b0067a7a3b7c1984a8ec1a9c009a63b7c1983b00c6ae69e9823b7c1984a9c00a7a3b6616c3b0436
  | 6, 6, 4 => 0x29ea023b7c1e3661800a7a808edf04a85d60023b7c1984a8e8031800a7a96851de660ec60029e8edf06f96c359ac7a7a738edf06617a700000a7a5c7c19820d400a7a3b7c1985012a60029e8ee277c12a3b1800a829e9cdf0660ec60029ea4a3b6612a28d800a7a3b7c1d0424ec60029e9cdf071d983b1800a79f0661694a82d60029e8edc9660ec10d800a7a3b6612a1cc436
  | 6, 6, 5 => 0x29ea52607c1984a9800a79f06617a2ec2d60023b7c1cf4a8ec031800a7a3b7c19850d2a60029e9cdf045cec175800a7a3b7c1be4a8a360029e8ed985a52a10d800a7a3b7c12a3b0326a7a608edf06612a221c008ee147c1983b00c60029e8edf073d093b1ac7a7a3b7c1ac6612a70029e835984a8ec0b5800a7a3b7c198488ec60029e91a3b7c1983b1800a7a728edf0660ec6
  | 6, 6, 6 => 0x29e8edf06612a1c9800a7a738edf03585d60029ea123b7c12a3b1800a7a3b7c1985b0836002af8edf0661684a9ab6a7a3b7c1985e8a370029e815f06612a0b58007c1984a8d60b40c60029e8edf066124359800a7a3b7c1a03b0786b029e9823b7c1984a9c00a7a3b7c1985c92a60029e8edf06612a081800a7a3b835985b12a60029e7c1984a82d085800a79f0660ec20c2d6
  | 6, 6, 7 => 0x29e8edf066170489800b0a3b861984a8ec60029e8edf06616c325800a7a3b7c12a3084e60029e9ce3b7c1bf309800a79f0661594a82d6002ba8edf0725983b1800a7a3b7c19828c246a7a3b7c198430ec28dc00af63b7c1904a8d660029e8ed983b08310d800a7a738edf0660ec60029e9623b7c1984a9800a7a3b7c1985e90d60029e8ed985e8bb10d800a7a738edf0660676
  | 6, 6, 8 => 0x29e8edf06f92a3098008edf06612e3b0086002877c1854a8ec031800a7a3b7c1be3588360029e7c19858d2a0b5800a7a3b7c1984a86660023b7c1985ed2a031800a7a73971f0660d660029e8ee0d6f92a359800a7a3b815984a84360023b6612a35843031800ada3b7c198474a360029e8ee2a6612a359ac78edf06612a3b05c70029e9ce607c19845d800a7a3b7c198310836
  | 6, 6, 9 => 0x29e9ce3b7c18c3b1ab6a7a5c8edf06612a70029e8edfe6612a3b1800a7a698edf0660ec60029e8edf06612a07d800a7a3b7c1985e91460029e971f06612a2e9aa7a7a3b7c1984a8d670029e8edf0661023b1800a7a3b661353b0436a7a988edf06612a3b1c00a7a3b7c12a400d660029e8ed985652a10dac7a7a739823b7c19870029e981f06c5984a9800a7a3b7c1ce6617a6
  | 6, 6, 10 => 0x29e9ce3b7c1983a58008edf06b1984a80c60029e8edf06617a469ac1a7a3b791984a8ec7a8e9e8edf06617a4a9c00b0a3b7a1984a8d660029e7c19820c2d089800a7a7d8edf06612a60029e7c19853d2a0b5800a7a3b869984a8d66a7a3b7c1984a8ec28dc00a7a3b7c198494ec60029e8ed9858d2a10d800a7a8a8edf04a8ec60029e8edf0661564a98009ce3b7c1985e80c6
  | 6, 6, 11 => 0x29e8ee147c1983b1800a7a3b835984a8c960023b7c1983d483031800b1e346612a3b0436a7a5c7c1984a8d628dc00aea3b7c1983b08360029e9ce3b7c1b5661800a7a73919f0660ec60029e8edf06616c5a1800a7a809cdf0661176002c7a7a5c7c1984a9800a7a3b7c198410d66a7a3b7c1a36612a3b1c00b1e607c1984a80c60029e8edf0661133b1800a7a3b7c1984a8e86
  | 6, 6, 12 => 0x29e8ee0d7c1be4a9800a7a5e8edf06612a60029e7c1983b02d059ac7a7a809ce3b7c1987002af8edf06612a2a58009ce3b7c0ec1740c60029e92e3b7c1984a9a9e9823b7c1984a89670023b7c198490ec031800ab63b7c1984a8d660029e7c1984a8ec269800a7a3b6614f4a84360029e9ce3b7c198089800a7a3b7c1cf4a8ec60029e8edf06f92a389800a7a738ee2f5f8ec6
  | 6, 6, 13 => 0xb0a9e8ed985f97a4a9c008ed986012a3b00c600000a7a7f8edf06614008edf06612a0740c60029e8ee277c17a4a9800a7a3b7c1985189160029e9bdf0661694a9800a7a3b7c1983b08460029e8edf04a8ec255800a79f0660ec2f42d6a7a3b7c18c4a8ec28dc00a7a3b7c1985292a60029e8edf07417a425800a79f06612a3582d6002b6a7a3b7c1985b1a9e8edf06617a424a37
  | 6, 6, 14 => 0xb1e9ea1e607c1984a9c000029e8edf06606950029e971f0785984a9a9e8edf06612a3b0ab7a7a609323b7c1984a9c00a7a5c7c1be6612a60029e91a3b7c1985e9800a7a3b89de44a8ec60029e8edf0661444a9800a7a3b7c1984c52a60029e971f06612a33d800a7a3b6612a3b03160029e8ee0e660c920d800a7a718edf0660ec60023b8a9984a8ec031800a7a968ee274a8ec6
  | 6, 6, 15 => 0xa7a3b8bd7e4a8ec28dc00a7a3b7c1985ed2a60029e8edf06616c37d8008edf06612a3b0496002c28ee0b6612a3b1a9ea563b7c1984a8ec70029e9cdf0661273b1800a7a3b8a5984a8ec60029e8edf06fd894a9800a7a3b6612a358436a7a3b7c1b56612a28dc00a7a3b7c1985d124600000b1e547c1984a94008edf06612a2a49e60029e8edf06617a489800a7a3b660ec10c166
  | 6, 7, 0 => 0x29e9f5f06612a3b1800a7a7c8edf06612a60029e8edf06616820da9e8edf06617a4406770029e8edf06610320d800a7a5c86df06612a60029e999f06612a3b1800a7a4c8edf06608360029e9bdf0660ec20d800a7a877c1854a8ec60029e9ce3b79d983b1800a7a3e6612a3b0406a7a3b7c1984a8a3089c00a7a739723b7c19860029e7c1985e8830b58009ce608edf06600c6
  | 6, 7, 1 => 0x29e8ed985e88310d800a7a3b7c1223b05d60029e8edf06f96c3b1800a7a738edf06617a60029e91a3b7c0ec175800a79f06611e3b02d60029e9163b7c1983b1800aca9e8edf06617a60023b869984a8ec031800abe3b7c1985b0d66a7a478edf06612a3b1c00a7a848edf05e92a60029e8edf066016055800a7a3b7c12a3b02960029e9b63b7c1983b1800a7a737c1983b0006
  | 6, 7, 2 => 0x29e8edf06612a3b5800a7a3b7c1984bd2a60029e8edf0660d120d800b1e687c1984a8ec60029e7c0ec20c5d0b5800b1e9e981f06612a6002c7a7a547c1984a9800a7a3b7c1ac6612a60029ea1a737c1983b1800a7a3b7c1985b0a960029e949f06612a359800a7a738ede4660ec600000971f06612a031400b0a9e8edf06616c6002a58edf0660ec1fda9e9ce3b7c1983b01d7
  | 6, 7, 3 => 0x29e9ce3b7c198279800a7a3b671984a8ec60029e8edf0661243b1800a7a3b7c12a3b03f6002ba8edf06612a359800a7a3b7c1984a8526002809ce3b7c198031800a7a608ee277c12a6a7a5c8edf06612a28dc00a79de6612a3b00d60029e8edf06614619da9e8edf0685984a8ec70029e8edf06612a329800a7a608edf07410960029e8edf0660f520d800b023b89df04a8ec6
  | 6, 7, 4 => 0x29e8edf0661774a9a9e9ce3b7c1983b0ac70029e8ecec20c5d10d800a7a608edf06612260029e8edf0661293b1800a79f06612a3dc2d6002aea7a607c1984a9800a7a738edf03b05d600000ada3b7c1985a1400a7a6091a3b7c1986a7a8f8edf06612a3b1e9ea0a737c1984a8ec70023b7c17f4a8ec031800a7a3b7c1984a82760029e9a63b7c1985e98007c1984a8ec0b40c6
  | 6, 7, 5 => 0x2af8ee0d6612a359800a7a3b7c1984a81d60029e8ed984a8ec039a9e8edf06617a4a8a370029ea4a3b660ec20d800af63b7c1904a8ec60023b7c19828c830318008edf06616c4a80c60029e9ce3b7c198519800a7a877c1b56152a60029e8edf0660df20d800a7a3b661343b04360029e8edf06616c425800a7a808edf06611a6
  | 7, 0, 0 => 0xa7a3b7c1984a8ec2eca380029e8ee2f7c1985e92a70029e8edf06612a358c870029e8ee347c1983b08370029e8edf06152a3b05d70029e8edf06612a3b05f7a7a3b7c1984a8ec340a380029e8ee0e7c1983b0837000008ed984a8ec10c0c60029e8edf0661824a8ec70029e8edf06611d440ec70023b7c1984a9173b00c700000a7a3b8a9984a8ec6002c2a7a608edf06612a7a7a3b7c1984a8ec28c2d8002afa7a3b7c1984a8a37
  | 7, 0, 1 => 0x29e8edf0661464a8a3700000a7a3b869984a8ec6002bda7a3b7c1904a8ec70029e8edf06612a3b07370029e9823b7c1984a90970029e8edf04a8ec28c5d70029e8edde6617e4a8ec7ada9e8edf06612a3b08380029e8edf0741983b08370029e8edf06612a28c9e70029e8ee2d7c1984a8ec70029ea1df06612a3b02d70029e7c1984a8ec0b40c7002a7a7a3b7c1984a8ec70029ea5a3b8bd984a8ec700000a7a739823b7c1986
  | 7, 0, 2 => 0xb1e9e8edf06617e4a8ec80029e9ce3b7c1983b0d370029e8edf04a9013b05d70029e8edf0661694a8ec70029e8edf06612a474a370029e8ed984a8ec10c3a70029e8ee2f7c12a3b05d7000000029e971f06612a50029e8edf06617a4a8c270029e8edf0779984a8ec70029ea1e3b6612a3b04370029e9823b7c1986152a70029e8ed984a8ec10c0c70029e8edf06612a3b05c70029e8edf07a1984a8a3700000b0a3b7a1984a8ec6
  | 7, 0, 3 => 0xa7a3b7edf06612a3b0a380029e8edf04a8ec3085d70023b7c1984a8ec030097002c2a7a3b7a1984a8ec70029e7c1984a9103b02d70029e8edf06fd984a8d670029e8edf06618a4a8ec700000a79f06612a3b02d6002c78ee347c1984a8ec70029e91a3b7c1983b08370029e8edf06612a3b05a700000a7a809ce3b7c1986002b4a7a3b7c1984a8ec70029e9823b7c1984a8a370029e9ce688edf0660ec70029e8edf06617e4a8d67
  | 7, 0, 4 => 0x29e8ed984a9103b0437002ada7a3b7c1984a8ec70029e93e3b7c1984a8ec70029e8edf06617a4a85d70029e8ee057c1984a8ec70023b7c1984a8ec3580c70029e7c1984a8ec0b42470023b7c5f06612a3b00c700000a7a3b6612a3b04360029e8edf078d984a8ec70029e8edf0661924a8ec70029e8edf06612a45cec700000a7a3b7c19828c8360029e9823b8bdf06612a700000a7a3b7c1985b12a60029e8edf06617a3b0bb7
  | 7, 0, 5 => 0x29e9ce3b7c1983b0c970029e8ee367c1984a8ec70029e9823b7c1984a8c270029ea5a3b7c1983b08370029e8edf04a8ec17456700000a7a3b7c1be4a8d660029e8ee347c1984a8d670029e8edf0661594a8ec7b1e9e8ee347c1984a8ec80029e8edf06612a3e4ec70029e8edf06612a3b0bf70029e9ce3b7c1983b08370029e8ee0e7c1984a8d670029e8edf06612a3b0307b1e9e8ee0e7c1984a8ec80029e8edf06612a3b0c67
  | 7, 0, 6 => 0x29e8ed986412a3b04370029e8edf06612a3b0d570023b7c1bf6612a3b00c70029e8edf06614f4a8ec70029e8edf0775984a8ec70029ea59f0779984a8ec7000008edf06612a3d40c6a7a3b7c1984a8ec28c83800000aea3b7c1984a8ec60023b7c1985f92a3b00c70029e7c1986412a3b02d700000a79f06612a0b42260029e8edf0661634a8ec70029e8edf06612a458ec7002bda7a3b7c1983b08370029e8edf0741984a8d67
  | 7, 0, 7 => 0x29e8edf06612a3b0c870023b839f06612a3b00c7002c7a7a3b7c1984a8a37a7a3b7c1984a8ec28c96800000a7a3b839984a8c960029ea5a3b779984a8ec7002c8a7a3b7c1984a8ec70029e8edf06612a3b09970029e8edf0779985e92a70029e8edf06612a3b00970029e8edf06612a3b06570029e8edf0691984a8ec70029e9823b7c1984a85d70029e8ee0e7c1bf6612a7ada9e8edf06612a3b0058a7a3b7c1984a8ec324a38
  | 7, 0, 8 => 0xb1e9e9ce3b7c1984a8ec80029e8edf074198424ec700000a79f06617a4a82d60029e9ce3b7c1983b01670029e8edf0661494a8ec70029e7c1984a8ec10c2d700000a7a3b7c198594ec60023b8d1f06612a3b00c70029e8edf06612a3d40c7002b6a7a738edf0660ec7002baa7a3b7c1984a8ec70029e8ee1b7c198440ec70029e8edf06612a3b0d670029e8edf17c1984a8ec7002c7af63b7c1984a8ec70029e9cdf06612a45cec7
  | 7, 0, 9 => 0x29ea5a3b7c1984a8d67b1e9ea5a3b7c1984a8ec800000b1e9e9cdf0660ec60029e8edf07792a3b05d70029e7c1984a8ec3402d70029e8edf37c1984a8ec700000a7a3b7c1985a12a6a7a4c8edf06612a3b0a380029e8edf0661954a8ec70029e8edf04a8ec1745c700000a7a4c8edf06612a60029e8ee277c1984a8ec70029e8ee0a7c1984a8ec70023b7c1d06612a3b00c700000a7a6f7c1984a8ec60029e9ce3b7c1984a8d67
  | 7, 0, 10 => 0xa79f04a8ec1742d6ada9e8edf06612a3b0a380029e8edf071d984a8ec70029e8ed984a8ec3404370029e8edf06617e4a8ec70029e8edf04a8ec1745a70029e8ee387c1984a8ec70029ea463b7c1984a8ec70029e8ed984a8ec10c2d7002bda7a3b7c1984a8d670029ea763b7c1984a8ec700000a7a3b6617a4a84360029e7c1984a8ec2ec2d70029e8edf06617a4a9177002afa7a3b7c1983b08370029e8edf06617a3b0837
  | 7, 0, 11 => 0x29e8edf0661694a91d70029e8edf0661524a8ec7002c2a7a738edf0660ec70029e8edf06612a3b0b970029e8edf06fd984a8ec70029e9823b7c1de6612a70029e8ee1b7c1984a8a370029e8edf06612a434ec70029e8ed984a8ec2ec4370029e8edf87c1984a8ec70029ea123b7c1984a8ec70029e8edf0681984a8ec700000a7a3b7c1984a8f56002c08edf0779984a8ec70029e8ee007c1984a8ec7002a0a7a3b7c1984a8ec7
  | 7, 0, 12 => 0xabe3b7c1984a8d660029e8edf06611d3b08370029e8edf06157e4a8ec700000a7a607c1984a8d060029e8edf06612a450ec70029e8ee0e7c1984a8ec70029e8edf0739984a8ec700000a7a607c1984a82d600000a7a928ed984a8ec6000008edf06612a28c0c600000a7a3b7c1984a8df60029e8edf07a1983b083700000a7a3b4a8ec1744360029e8edf04a9173b05d70029e8edf0771984a8ec700000a7a3b7c19820c736
  | 7, 0, 13 => 0x29e8edf67c1984a8ec70029e9ce3b7c198614ec7b0a9e8edf06612a3b0a3800000a7a3b7c1984a8a9600000a7a608ed984a84360029e9823b7c1984a91770029e8ee117c1984a8ec70029e8edf06612a3b0917af69e8ee1b7c1984a8ec80029e9823b7c1983b083700000a7a3b7c1be4a8ec6002c2a7a3b86d984a8ec7002738edf06612a3b00c70029e8ee347c1984a8ec70029e8edf0661944a8ec70029e9ce3b7c198424ec7
  | 7, 0, 14 => 0x2afa7a3b7c1984a8d6700000a7a3b7c1983b02460029e8edf06617a4a8d670029e8edf073d984a8ec70029e8ee2f7c17e4a8ec70029e9ce3b7c1983b0a370029e8edf06612a358c170029ea1e3b7c1984a8a37002bd8edf06612a3b00c70029e8edf06612a28c0c70029e8edf0661544a8ec7002b6a7a3b7c1985e8ec70029e9723b7c1984a8d670029e8edf0741984a8ec7002968edf06612a3b00c70029e8edf06612a468ec7
  | 7, 0, 15 => 0x29e8edf06612a3b0b1700000a7a3b7c1985b0d660029e8edf06612a488ec7002caa7a3b7c1984a8ec70029e91a3b7c1984a8ec7a7a3b7c1986152a3b0a380029e7c1984a8ec0b42c700000a7a558edf06612a60029e8edf06612a43cec70029e8edf0661653b0d070029e9ce3b8bdf0660ec70029e8edf06617a5252a70029e8edf07412a424ec7a7a3b7c1984a9093b0a3800000ada3b7c198474ec60029e8ee187c1984a8ec7
  | 7, 1, 0 => 0x29e9ce3b7c1983b0c27002b6a7a3b7c198474ec70029ea1df0661854a8ec70029e8edf06612a440a370029e8edf06fd2a3b0c270029e8edf06617e5e92a70029e8edf0789984a8ec70029e8edf07a1984a8d67b1e9e8edf07a1984a8ec80029e8edf06612a3b0677002a5a7a3b7c1983b083700000a7a3b7c1984a8a36002aba7a3b7c1984a8ec70029e7c1984a8ec20c2d70029e8ed984a8ec10c3e70029e8edf04a8ec3585d7
  | 7, 1, 1 => 0x29e8edf06612a49cec70029ea5a3b7c1984a8ec70029e9823b7c1984a8d670029e8edf0661334a8ec7b1e9e9823b7c1984a8ec80029e8edf0771985e92a70029e8edf06612a3b0947002c8a7a608edf06612a70029e8edf06612a474d67a7a3b8bdf06612a3b0a380029e8ed984a8ec20c4370029e8edf06fd985e92a70029e9ce3b7c1984a8ec7002b2a7a3b7c1984a8ec70029e971f06612a3b0d670029e7c1984a8ec3242d7
  | 7, 1, 2 => 0x2c3a7a3b7c1984a8ec7002c2a7a3b7c198490ec700000a7a3b7c1983588360029e9a63b7c1984a8ec7002c7a7a3b7c1983b08370029e8edf06612a3b00070029e8ee0e7c1985e92a7002af8edf06612a3b00c7002bda7a3b7c1984a8ec70029e8edf05f92a3b05d70023b7c1985e92a3b00c7002c9a7a738edf0660ec700000a7a3b835984a8d660029e8edf06617a424ec70029e8ed984a8ec3244370029e8edf0791984a8ec7
  | 7, 1, 3 => 0x29e8edf06612a3b0227002bd8edf0661904a8ec70029e8edf0661904a8a3700000a7a3b7c1984a8e560029ea1a3b7c1984a8ec7ae69e8edf06617e4a8ec80029e8ee0b7c1984a8ec70029e8edf0699984a8ec70029e8ee237c1984a8ec70029e8edf06d5984a8ec70029e8edf06612a3b04270029e9ce3b7c1983b05d70029e8ee347c1985e92a70029e8edf06612a3b02f70029e8edf06fd2a3b05d7a7a3b7c1984a8ec308a38
  | 7, 1, 4 => 0x29e8edf0660ec0b42470029e8ee347c12a3b05d700000a7a3b7c1984a8e260029e9823b7c1bf6612a7002b6a79f06612a3b02d70023b7c1e86612a3b00c70029e8ee0e7c12a3b05d70029e8ee147c1984a8ec7002bfa7a3b7c1984a8ec70029e8edf06617a5512a7abe9e8edf06612a3b00680029e9823b7c1985f92a700000a7a3b7c1985e91060029e8edf0741985e92a70029e8edf06612a3b0b770029ea5a3b7c18c4a8ec7
  | 7, 1, 5 => 0x29e9823b839f06612a70023b7c1984a8ec0300870029e9723b7c1984a8ec70029e8ee1b7c1983b0837002608edf06612a3b00c7002b6a7a3b6612a3b04370029e8ee0c7c1984a8ec70029e8edf0661894a8ec70029e8edf06612a3b00170029e8edf07412a3b05d70029e8ee197c1984a8ec7a7a3b7c1984a8ec28c5d80029e8edf67c12a3b05d70023b7c1984a91d3b00c70029e8edf06611d424ec70029e8ee277c1de4a8ec7
  | 7, 1, 6 => 0x29e8edf06612a3b02870029e8edf06612a340a370029e9823b7c1d06612a70029e9ce3b7c1de660ec70029e9823b7c1984a91a70029e8ed984a8ec10c407002afa7a3b7c1984a8ec70029e8edf06612a28c2d70029e8edf06617a4a8ec7000008edf0660ec20c0c60029e8edf06617a4a86770029e9823b8d1f06612a70029e8edf06612a3b0c170029e8edf06612a28c4370029e8edf06612a358ba70029e8ee2a661854a8ec7
  | 7, 1, 7 => 0x2c2a7a3b6612a3b04370029e9ce3b7c198628ec700000a7a3b7c12a28c5d600000a7a737c1983b02d60029e8edf06612a3b09e70029ea5a3b7c1985e92a700000a7a3b7c1985b0ec6a9e9e8edf06612a3b0a380029ea523b7c1984a8ec70029e8edf06612a3f4ec70029e8edf06612a2eca37002c7a7a3b7c1984a8d670029e9ce3b7c1985e92a70029e8edf0660ec20c7f7002c2a79f06612a3b02d70029e8edf06612a470ec7
  | 7, 1, 8 => 0x29e9ce3b7c1e3660ec7a7a3b7c1de6612a3b0a380029e9ce3b7c19845cec70029e9ce3b7c12a3b05d70029e8edf06612a490ec7002cba7a3b7c1984a8ec70029e8edf07a1984a8ec70029ea1e3b7c1983b08370029e7c1984a9093b02d70029e8edf0661464a8ec70029e9963b7c1984a8ec70029e8edf0660ec20c0c7002bda7a3b7c1985e92a700000a7a3b7c1c9660ec600000a7a3b7c1984a87360029e8edf0719984a8ec7
  | 7, 1, 9 => 0x29e8edf06c5984a8ec70029e8ee147c1de660ec70029e9823b7c1984a8ec70029e9523b7c1984a8ec7002a2a7a3b7c1984a8ec70029e94e3b7c1984a8ec70029e8ed984a9093b04370029ea5a3b7c12a3b05d70029e8edf06612a474ec70029e8ee237c1985e92a700000a7a3b7c1985a52a60029e7c1986152a3b02d70029e8edf06f9984a8d670029e8edf06612a3b03c70029e8edf06612a358cf700000a7a738ed983b0436
  | 7, 1, 10 => 0x29ea6a3b7c1984a8ec70029e8edf0660ec20c7a700000a7a3b7c1983b08360029e8edf0661834a8ec700000a7a3b7c1985e8bb60029e9ce608edf06612a70029e8edfb7c1984a8a370029e8fa3b6612a3b04370029e8ed986152a3b043700000a7a3b835984a8ec60029e8ee1b7c1984a8d67b1e9e8ee1b7c1984a8ec80029e7c1984a8ec28c2d7002bda7a3b7c12a3b05d70029e8edf06612a3b00870029e9823b7c1e26612a7
  | 7, 1, 11 => 0x29e8edf0661594a91070029e7c19b6612a3b02d70029e8ee2f6612a3b04370029ea023b7c1984a8ec700000a7a3b7c1985652a6002bda7a608edf06612a70029e8edf06612a3b05370029e9463b7c1984a8ec700000a7a3b815f06612a6000008edf06612a3580c60029ea5a608edf06612a70029e8ed984a8ec28c437002c78edf06612a3b00c7a7a3b7c1984a9173b0a380029e8edf0661103b08370029e8bdf06612a3b02d7
  | 7, 1, 12 => 0xb1e347c1984a8ec6002b6a7a3b7c1984a8df70029ea1e3b7c1984a8d67b1e9ea1e3b7c1984a8ec80029e8edf06612a3580c7002a5a7a3b7c1984a8ec7b1e9e8edf06612a3b00c8002ba8edf0661854a8ec70029ea02738edf06612a7002afa7a3b7c1985e92a700000a7a3b7c19858d2a60029e8edf06612a3b08d70029e8ed9e6612a3b04370029e7c1984a8ec3082d7a7a3b8bdf06612a3b03080029e8edf06612a3b0907
  | 7, 1, 13 => 0x29e8ed984dd2a3b04370029e8edf07a1985e92a7a7a3b7c1a46612a3b0a38002afa7a3b7c12a3b05d7002b5a7a3b7c1984a8ec7002a1a7a3b7c1984a8ec70029e8edf06612a324a370029e8edf05e92a3b05d70029e8edf06612a3b0ba70023b86df06612a3b00c70029e8edf0661903b083700000a7a3b7c19853d2a60029e8edf06612a28c8370029e8ed984a8ec3084370023b7c1984b92a3b00c70029e9ce3b7c1983b0d67
  | 7, 1, 14 => 0x29e8ed984a8ec1744370029e9823b7c1985e92a70029e8edf06615c4a8ec70029e8edf06612a440d670029e8edf06612a418ec70029e9ce3b7c1985f8ec7a7a3b7c1984a8ec358a380029e8edf06617a4a91d700000a7a3b7c1984a8d66002c7a7a3b7c1984a8ec7002c7a7a347c1984a8ec70029e8edf06612a28c967a7a3b7c1984a8ec28c99800000a7a3b7c1983b01660029e7c1984a8ec1742d70029e9823b7c1986252a7
  | 7, 1, 15 => 0x2878edf06612a3b00c70029e8edf06612a3b08770029e8edf06612a3b0cd700000a7a3b7c1985e88360029e8ee2e7c1984a8ec70029e8edf0660ec20c4370029e8edf070d984a8ec70029e9323b7c1984a8a37002aea7a3b7c1984a8ec70029e8edf07a12a3b05d70029e8edf06612a3b04e7002b7a7a3b7c1984a8ec70029e9ce3b7c1bf660ec7a7a608edf06612a3b01d8002afa7a608edf06612a70029e8edf06612a438ec7
  | 7, 2, 0 => 0x29e9ce3b8d1f0660ec70029e8edf06612e4a8ec70029e8edf0660ec2ec837002b6a7a3b7c1984a8a37a7a3b7c1985f92a3b0a380029ea123b8d1f04a8ec70029e9ce3b839f0660ec70029e9823b7c12a3b05d70029e8edf06612a3b02a7002a2a7a3b7c12a3b05d70029e8edf0660ec3408370029e8edf06f9984a8ec70029e8edf06612a3b0b870029e8edf04a91d3b05d70029e8edf06612a3b0cf70029e8edf0660ec20c2d7
  | 7, 2, 1 => 0x29e9a63b8d1f0660ec7000008edf06612a3b00c60029e8edf04a8ec1745370029e982548edf06612a70029e8edf0661654a8ec70029e9823b7c1984a91d700000a7a96779984a8ec60029e7c1de6612a3b02d70029e8edf0661904a8d670029e9ce3b7c1d0660ec700000a7a3b7c0ec20c5d6a7a3b7c1bf6612a3b0a380029e8ee1b7c1984a8ec70029e8edf06612a3b0c070029ea023b7c1985e92a70029e9823b7c1e86612a7
  | 7, 2, 2 => 0x29ea6a608edf06612a7a7a3b7c1984a8ec28c9180023b7c1984a8ec03007700000a7a608edf0660836a7a3b8d1f06612a3b0a380029e8edf06612a3b07f70029e8edf06612a3b0b670029e8edde6612a3b0437002c7a7a737c1984a8ec70023c8edf06612a3b00c7a7a3b839f06612a3b0a380029ea423b7c1984a8ec70029e8edf06612a3b06370023b7c1984a9103b00c70029e9023b7c1984a8ec70029e8ee2c7c1984a8ec7
  | 7, 2, 3 => 0x29e8edf06612a3b03a7002c7a7a3b7c1985e92a70029ea02608edf06612a700000a7a738edf0660a360029e8edf06612a3584370029ea1e3b7c1984a8ec70029e8edf06612a3b04570029e8edf06612a3b00c700000ada9e8edf06617a600000a79984a8ec10c2d60029e8edf06612a3b00670029e7c1984a9173b02d70029e8ee177c1984a8ec7a7a3b7c1d06612a3b0a3800000a7a3b86d98440ec6002c2a7a3b7c1984a8a37
  | 7, 2, 4 => 0x29e8edf0661854a8a370029e8edf06612a358bb70029e8edf0661844a8ec7002bda7a3b7c17e4a8ec7b0abda7a3b7c1984a8ec80023b7c1986412a3b00c7002b7a7a3b7c1985e92a70029e8edf06b1985f92a70029e8edf06612a358d070029e8edf06612a424a370029e8ed984a9173b0437002bda7a3b7c198488ec70029e8edf06612a3582d70029e7c1984a8f93b02d70029e8edf06612a20c7370029e8edf06617d4a8ec7
  | 7, 2, 5 => 0x29e8edf06612a3b04a70029e99e3b7c1984a8ec70029e8edf06612a440ec700000a7a3b7c1bf4a8c26002c2a7a3b7c1984a8e570029e8edf06612a3b07a700000a7a3b7c1984a8ec600000a7a3b7c1984a86760029ea1e3b7c1854a8ec7002bda7a738edf0660ec7002bda7a3b7c1bf4a8ec700000a7a3b7c12a3585d6002c7a7a3b7c12a3b05d70029e8edf0661053b08370029ea5a738edf0660ec7a7a3b7c1984a91d3b0838
  | 7, 2, 6 => 0x29e8edf06612a420ec7a7a968edf06612a3b0a38002b68edf06612a474ec7a7a3b7c1984a8ec28c9480029e8edf0660ec324837002c7a7a608edf06612a70029e8edf06612a3b02470029e8ee2f7c1984a8a37a7a738edf06612a3b0a380029e8edf06612a3b00770029e8ee1b7c1985e92a70029e8ee337c1984a8ec70029e8ee397c1984a8ec700000a7a5c7c1984a8d660029e8f23b7c1984a8ec70029e8edf06612a3b0e87
  | 7, 2, 7 => 0x29ea363b7c1984a8ec70029e8edf06612a308a370029e8edf06616c4a8d670023b7c1984a8ec3400c7002bda7a3b7c1d04a8ec70023b7c1984a8ec0b40c7af69e8edf06612a3b0a380029e8edf07b1984a8ec7000008edf06617a4a80c600000a7a3b7c18c4a8ec60029e7c1984a8ec3582d70029ea1e3b8bdf04a8ec70029e8edf07ad984a8ec70023b7c1984a8ec10c0c700000a7a3b7c1985e90960029e8ee2a7c1984a8ec7
  | 7, 2, 8 => 0x29e8edf06612a454ec70029e9023b7c12a3b05d7a7a3b7c1984a8ec2ecb68000008edf04a8ec1740c6002c28edf07a1984a8ec70029e8ee1a7c1984a8ec70029e8edf0661904a8ec700000a7a3b7c1984a822600000a7a3b8bd7e4a8ec6a969e8edf06612a3b08380029e7cdf06612a3b02d70023b7c1984a8ec2ec0c70029ea723b7c1984a8ec70029e8ed984a8ec35843700000a7a3b7c1b56612a60029e8ee1b7c12a3b05d7
  | 7, 2, 9 => 0x2c7a7a607c1984a8ec7002b6a7a3b7c1983b08370029e8edf06b1984a8ec70029e7c1bf6612a3b02d70029ea1e3b791984a8ec7002afa7a738edf0660ec70029e8edf0701984a8ec70029e9823b86df06612a7002a0a79f06612a3b02d70029e9ce3b7c1985e8ec70029e8edf06612a3b03370029ea0e3b7c1984a8ec70029e8ee127c1984a8ec70029ea1e3b7c1985e92a70029e7c1985f92a3b02d70029e8edf06617a4a80c7
  | 7, 2, 10 => 0x29e9ce3b7c1e8660ec700000a7a3b7c1985e92a60029e8edf06612a358c970029e8edf06613c4a8ec70029e8edf06612a3b04370029e839f06612a3b02d70029e8edbf6612a3b04370029ea1e3b7c12a3b05d70029e8edf04a8ec1740c70029e8edf06612a358837b1e9e8edf06612a3b083800000a7a5c8edf06612a6000009823b7c1984a80c60029e8ed985f92a3b04370029e8edf06612a480ec70029e8edf06612a28c5d7
  | 7, 2, 11 => 0x29ea1e608edf06612a70029e8edf06612a3b0bb70029e9823b7c1984a80c70029e8edf072598614ec70029e9ce3b7c198474ec70029e8ee0e6612a3b04370029e7c1d06612a3b02d70029e8edf06612a3b0d070029e8ee317c1984a8ec700000a7a3b791984a8ec60029e8edf06617a4a9107abe9e8edf06612a3b0a380029e8edf06612a3b01d70029e8edf06612a3b02d70029e8d1f06612a3b02d7a7a3b7c1985e92a3b0a38
  | 7, 2, 12 => 0xa7a3b7c1e86612a3b0a38a7a3b7c1985192a3b0a3800000a7a3b7c1985192a60029e8edf04a9103b05d70029e8edd06612a3b043700000a79f0660ec0b42460029e8edf06612a3b0ce700000a7a3b7c12a3b05d60029e8ee017c1984a8ec7a7a3b7c1984a8ec28c9e800000a7a3b7c1984a89e6002c2a7a3b7c1983b0837000000029e8edf06616c5002a7a7a3b7c1984a8a370029e9ce608edf0660ec70029e8ee346612a3b0437
  | 7, 2, 13 => 0xa79f06612a28c2d60029ea02738edf0660ec70029e8edf0661853b0837a7a608edf06612a3b0a380029e8edf06612a0b4227002b6a7a3b7c1984a8d6700000a7a608edf06612a60029e8edf0661905e92a700000a7a548edf06612a6a7a3b7c1984a91d3b0a380023b7c1984a8ec20c0c700000b023b7c1984a8ec60029e8edf0661093b0837002b9a7a3b7c1984a8ec700000a7a5c7c1984a8ec60029e8edf0779984a8a37
  | 7, 2, 14 => 0x29e8edf06412a3b05d70029e8edf0725984a8ec700000a7a3b6612a28c4360029e8edf06612a45ca370029e9cdf06612a3b02d70029e8edf0660ec28c8370029e8edf06616c4a8ec70029e8edfb7c1984a8ec70029e8ee0e7c1984a8c970029e8edf073d2a474ec7002c7b0a3b7c1984a8ec70029e8edf06617c4a8ec7a7a3b7c1984a8ec20c7f80023b7c1984a8ec3240c70029e9823b7c1984a91070029e8edf06e1984a8ec7
  | 7, 2, 15 => 0x29e8edf06614f4a9097b1e9e8edf07b5984a8ec80029ea36608edf06612a70029e8edf06f92a3b0d67002bda79f06612a3b02d70029e9ce3b6612a3b043700000a7a808edf06612a60029e9a23b7c1984a8ec70029e8edf06612a3b00d70029e8ee2f7c1983b08370029e8edf06612a3b00370029e8edf06612a3b0d370029ea59f06612a3b02d70029e7c1984cd2a3b02d70029e8edf06612a3b0c77002c0a7a3b7c1984a8ec7
  | 7, 3, 0 => 0x29e7c1984a8ec0b4227002bda7a3b6612a3b04370029e8edf06617a4a8d070029e9be3b7c1984a8ec70029e8edf06612a3b02c70029e9823b7c1986412a70023b7c1984a8ec0300a70029e8edf06617a4a82d70029e8edf06612a414ec70029e8edf06612a3b03e70029ea5a3b6612a3b04370029e8edf06612a358a97002c2a7a3b7c1984a8d6700000a7a737c19845cec6b1ec2a7a3b7c1984a8ec80029e8edf06617a4a8437
  | 7, 3, 1 => 0xa7a3b7c17a4a85d6a7a3b7c1984a9103b08380029e8edf04f12a3b05d70029e8edf04a8ec1744370029e8edf06612a424d670029e8ed984a8ec10c4270023b7c1984a8f53b00c7002c4a7a3b7c1984a8ec70029e8edf06612a3b08370029e8edf06617a4a8bb7002b68edf06612a3b00c70029e8edf0660ec20c7870029e8edf0660ec20c7c700000a7a738edf0660d66002c7a7a738edf0660ec70029e8edf0660ec308837
  | 7, 3, 2 => 0x29e8edf06612a358a37b1e9e8edf06612a3b0a380023b7c1984a8ec0300b70029e8ee0e6612a3b0c970029e8edf06612a3b09670029e8edf04a8ec2ec5d70029e8edf06612a28c9970029e8edf069d984a8ec70029e8edf07a9984a8ec70029e8edf04a8ec3405d70029e8edf0691984a8a370029e8edf0661854a8d67002a9a7a3b7c1984a8ec70029e8edf04a8ec1742d70029e8edf06612a3b0c970029ea4a3b7c1984a8ec7
  | 7, 3, 3 => 0x29e8edf0661684a8ec70029e9323b7c1984a8ec70029e8ee2f7c1984a8d67002afa79f06612a3b02d7b1e9e8ee2f7c1984a8ec80029e9823b7c1984a8d070029e7c1985e92a3b02d7002c28edf06612a3b00c70029e9ce3b86df0660ec70029e8edf06612a3b08a70029e9823b7c1984a81d70029e9823b7c1984a82d70029ea4a3b8d1984a8ec7002c7a7a3b7c1984a8e870029e9823b7c1984a84370029e8edf0660ec20c5d7
  | 7, 3, 4 => 0x29e8edf06612a3d4ec7002bea7a3b7c1984a8ec70029e8edf06612a358c27002b6a7a3b7c1984a8ec70023b7c1984a9093b00c70029e8edf06617e4a8a370029ea42738edf0660ec70029e8ee1a6612a474ec7002afa7a3b6612a3b043700000a7a608edf04a85d60029e8edf06f5984a8ec70029e8ed985e92a3b0437000009ce3b7c1983b00c60029e8edf06612a3b00a70029e9823b7c1984a8bb70029e7c1984a8ec0b4287
  | 7, 3, 5 => 0x29ea1e738edf0660ec70029e8edf06612a3b04070029e9563b8d1f06612a70029e7c1984a91d3b02d70029e8edf06612a3b0df700000a7a3b7c1d0424ec60029e9ce3b7c1983b00c70029e8edf0660ec20c737a7a738edf06617e4a8ec80029e8edf06612a3b05870023b7c1986152a3b00c70029e8ed984a8fd3b04370029e7c1e86612a3b02d70029e8edf06fd984a8a37a7a3b86df06612a3b0a380029e8edf06612a3b0167
  | 7, 3, 6 => 0x29e8ee347c1984a8a37002af8edf06612a3b0d670029e8ed984a8ec10c3c700000a7a3b7c198488ec60029e8edf06617a4a88370029e8ee057c1de6612a70029e981f06612a3b0d0700000a7a468edf0660ec60029e8edf06612a3b00b70029e8ee0e7c1984a8a37002c2a7a3b6617e4a8ec70029e981f06612a3b02d70029e8edf0779983b08370029e8ede86612a3b043700000a7a3b89df04a8ec60023b7c1984a8ec28c0c7
  | 7, 3, 7 => 0x29e8edf06612a3b0a970029e9823b6612a3b04370029e8edf06615f4a8ec7002c2a7a3b7c1984a8ec700000a79f0660ec20c2d60029e8edf06617a4a8c970029e8ee0d7c1984a8d670029e8edf07b5984a8ec70029e8edf06612a3585d70023b8bdf06612a3b00c70029e8edf06612a28c917b1e9e8edf06612a3b05d80029e8ed984a91d3b04370029e8edf06612a3b0ae70029e8edf06612a3b00570029e8ee377c1984a8ec7
  | 7, 3, 8 => 0x29e8edf06612a424ec70029e8edf06612a3b04b70029e9ce3b7c198440ec70023b7c1984a8ec3080c700000a7a3b660ec20c436002c2a7a3b839984a8ec70029e8edf0661173b08370029e8edf04a8ec20c5d70023b7c1996612a3b00c700000a7a738edf0660ec60029e8edf06612a3b0367a7a878edf06612a3b0a38a7a3b7c1984a8ec28c0c800000a7a848edf04a8ec60029e8edf06fd984a8c270029e8edf0741984a8a37
  | 7, 3, 9 => 0x29e8ee2f6617e4a8ec70029e8edf06612a3b0a370029e8ee1b6612a440ec70029e8edf0661634a91770029e8edf06612a41cec70029e9823b7c1984a88370029e8edf06616c3b0d6700000a7a698edf0660ec60029e8edf0735984a8ec70029e8edf06617a5a12a70029e8fa3b7c1984a8ec70029e9563b7c1984a8ec70029e8edf0661854a8ec70029e8edf06618c4a8ec70029e8edf0731984a8ec70029e8edf04a8ec3245d7
  | 7, 3, 10 => 0x29ea0a3b7c1984a8ec70029e8edf06612a28c9470029e9ce3b7c198640ec700000a7a3b7c1cf4a8ec60029e8ee2f7c1984a8ec70029e9ce3b7c1984a8a3700000a7a3b851f0660ec60029ea72738edf0660ec70029e8edf0779984a8d670023b7c1984a8ec1740c70029e8edf0661934a8ec7b1e9e8edf0779984a8ec8002b6a7a3b7c1985e92a7a7a3b7c1984a9103b0a3800000a7a3b7c1984a8e860029e9823b7c1984a8c97
  | 7, 3, 11 => 0x29e8edf0665984a8ec70029e8edf066d984a8ec70029e8edf06612a3b0d47002b6a7a3b7c12a3b05d70029e9bdf06612a474ec70029e8edf06612a3b0b47002bda7a3b7c1984a8a370029e8ee0d6612a3b0d670029e8edf06d5986152a70029e8edf06612a46cec700000a79f06612a3582d6002a1a7a3b6612a3b0437002c7a79f06612a3b02d70029e8edf0679984a8ec70029e8edf06612a404ec70029ea5a3b7c1984a8a37
  | 7, 3, 12 => 0x2c2a7a968ed984a8ec700000a7a877c1854a8ec6a7a3b7c1986412a3b0a380029e8edf06612a3b0e570029e8edf06617a57d2a7002c2a7a3b7c1985e92a70029e8edf06612a3b078700000a7a3b6612a3584360029e8edf06612a45cd670029e8edf06612a3b07c70029e8edf04a8ec174587002c7a7a3b6612a3b0437002bda7a878edf04a8ec70029e8edf06612a3b0c27002c6a7a3b7c1984a8ec70029e8edf0660ec358837
  | 7, 3, 13 => 0x29e86df06612a3b02d70029e9ce3b7c1983b0d070029e8edf06c1984a8ec70023b7c1de6612a3b00c70029e8edf06612a3b0e270029e9ce3b7c1983b02d70029e8edf06612a3b056700000a7a738edf06617a6002c9a7a3b7c1984a8ec70029e8edfd7c1984a8ec70029e9ce3b7c1983b04370029e8edf06f1984a8ec70029e7c1984a8ec0b42a7002b6a7a608edf06612a70029e8edf0661374a8ec70029e8edf06617a440ec7
  | 7, 3, 14 => 0x7c1984a8ec0b40c600000a7a3b7c198490ec60029e8edf0661855e92a70029e8edf06fd983b08370029e8edf06612a3b00f70029e8edf87c1983b08370029e8edf0681983b08370029e9ce3b7c1983b0bb70029e8ee0d7c1984a8ec70029e8edf06612a3b05d7002c2a7a3b7c12a3b05d700000b1e9e981f06612a60029e8ee247c1984a8ec70029e8edf06617e3b083700000a7a3b7c1ac6612a60029e8edf06617a4a9097
  | 7, 3, 15 => 0xa7a3b7c1984a81d6002bda7a3b7c1984a8e270029e8edf04a9093b05d7a7a3b7c1985e92a3b06780029e8edf06617a4a8a3700000af63b7c1904a8ec6a7a3b7c1984a8ec28c43800000a7a738edf03b05d60029e8ee1b6612a3b0437
  | 8, 0, 0 => 0xabe9e8edf06612a3b1e9e8edf06617a4a8ec7af69e8edf06612a3b1e9ea5a3b7c1984a8ec7a7a738edf06612a3b1c00a7a3b7c1984a8a36a7a3b7c1d06612a3b1e9e8ee347c1984a8ec7a7a3b839f06612a3b1e9e8edf06fd984a8ec7a7a3b7c1985f92a3b1e9e8edf06612a3b0d670029e8ed984a8ec10da9e8edf06612a45cec70029e7c1984a8ec0b5a9e8edf0779984a8ec7
  | 8, 0, 1 => 0xa7a3b7c1984a8ec0b5c00a7a3b7c1985e92a6a7a3b7c1984a8ec10de9e8edf0661904a8ec7a7a3b7c1984a9103b1c00a7a3b7c1984a8ec6a7a878edf06612a3b1e9e8edf06612a3b00c70023b7c1984a8ec031a9e8ee1b7c1984a8ec70029e8edf06612a359ac7a7a3b7c1984a8ec70029e8edf0660ec20da9e9823b7c1984a8ec7a7a3b7c1984a91d3b1e9e8edf07a1984a8ec7
  | 8, 0, 2 => 0x29e8edf06612a3b05d7a7a3b7c1984a8ec309e9e8ee2f7c1984a8ec7a7a3b7c1984a8ec28de9e8edf0661854a8ec7a7a3b7c1984a9093b1c00a7a738edf0660ec6b0a9e8edf06612a3b1eb6a7a3b7c1984a8ec7a7a3b7c1984a8ec325e9e8edf06612a3b08370029e9823b7c1984a9800a7a3b7c12a3b05d6a7a3b7c1984a8ec2ede9e8edf06612a3b0d07
  | 9, 0, 0 => 0xa7a3b7c1984a8ec6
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
  | 0, 0 => 0x1c71c71b8d4000e38e391ca00007ff81c0e4007fffffffff001ffe07fc01c007fffffffff001ffe0003ffc000007ffffff
  | 0, 1 => 0xf0e00007fc01c3ffff8000fff0fe0000003ffc007fffffffff001ffe0000000000007fff000000001f803fe0007e001f8fc6
  | 0, 2 => 0xffe001fffffffff8007e07039000001c0180c7ff81ffe07039ffe001fffffffff8007e07039ffe0003804023c3fff81ff007
  | 0, 3 => 0xffe38e38e472bff8007ffffffffe00038e472bff8000000000f0000038e40003c0000e001c800000007e3f1bff81ffe07039
  | 0, 4 => 0x1c7fbfdc0000001f8fc6001f8007e3f180000001f8fc6001c71c71b8d40000071c6e350000000000003ffffffffffff
  | 0, 5 => 0xffffffffffffffffff8000000ffe001fffffffff8000000000f00001fffc003c00007fff0000f0001f803fe03c0007e00ff8
  | 0, 6 => 0xffffe0003ffc3f8e380001caffe07ff81c0e43ffff8000fff0fe07e00000e7c3fff81ff0070ffffe0003ffc03fff8000007
  | 0, 7 => 0xf0001f803fe03c0000000ff8001f8007e3f18007e00000fc6001c71c71b8d40071c0000e35ffe38e38e47283f8e38e391ca
  | 0, 8 => 0xfffffe38e7ffffffff81fffff0fffffffffffc3f8007fff0000ffffe0003ffc3f80000000000f1ffe0003fe0007ff8000000
  | 0, 9 => 0xf0fffe07fc01fc38e38039002ffe07ff81c0e7c3fff81ff007f0e07e001c007ffffffffffffffe0000000003c07ffffff000
  | 0, 10 => 0x1f8007e3f18007e001f8006001c70071b8d40071c71c6e35001c700718017ff8e380391caffe38e38e472bc38e38e391ca
  | 0, 11 => 0xf0fffffffffffc38007e00ff8f0fffe07fc01fc38000000000f01ffe07fc000007ff8000000f00001fffc003c000001ff000
  | 0, 12 => 0xffe00e3804023ff8000000000fffffe07ffffffc00001ffff8fffffffffffffff80000000000f1ffff803fe3fffff81fffff
  | 0, 13 => 0xffe38e380472bff81f8e01039ffe00e38e472bff803fe07039fffffffffffffff8e38e391caffe07ff81c0e7ff803fe07039
  | 0, 14 => 0x1c71c7180d40071c7006e35000071c71b8d40071c71c6e35000071c0180c4000000000000ffe38e38e402bff81f8e07009
  | 0, 15 => 0xffe00000000000001ff006031001ffe00000000001f8000000f00001fffc003c00007e070000f0001f803fe03c0007e00038
  | 1, 0 => 0xffffffffffffffffe001f8fc6fffffffffc0ffffffffe07fffffe07ff81c0e7ff81f8000000ffe001f81c003ff8007e00038
  | 1, 1 => 0xf1f81ffe00fbff8fffe3f03bfffffff81ffffc07e07e07fc6ffe3fff81c7efff81ffffffff00007e07e3f1bff81ffe3f1fb
  | 1, 2 => 0xf00001fffc003c00000e390000f0001f803fe03c0000e001c800038007e3f18007e001f8fc600038000e070bfffffffff03f
  | 1, 3 => 0xffe38000e070bff8000000000f0038e38e40003c0e38e001c800038e00e0708007ff800000000038e0000003fc0000e391c8
  | 1, 4 => 0xffe3fff8fc7effffff8fff1cffffffe38e7fffff8e3fffffffffe38e38e472bff8e38000000ffe00038e4003ff8000e001c8
  | 1, 5 => 0xffe3fe38e47efff8e3fffffff00038fc71b8d7ff8e3fe3f1fbffe38e3ffc73fff8e38e39fffffffffffffffffff1c71c6e35
  | 1, 6 => 0x3803ff8fffe3f1fb0003f1c0f87cffffff8fff1cf0f1c703f18737ff8ff8e3f1cbfffffe38e7fffc071c0e39e35
  | 1, 7 => 0x1c000003fff038fc1e0c001c0007e3f180070071c6e35001c000703810000000000000001c0000000000000001c0000
  | 1, 8 => 0x70071c0e34f0e38fc0e78c80001c7006e31000001c71b8d4000007000e300000000000000000000000000
  | 1, 9 => 0x71c6e30001c01c71b8103f8e3f1c61ca000071c7180c40000071c6e35000001c718000000000000000
  | 1, 10 => 0x1c71b8d4000000000000001c71c7180000071c7000e30001c700703813fff1c0e391ca001c71c0180c40071c0000000
  | 1, 11 => 0x1c0007038100070000000000000000700000000000000e0000038e38e47280001c7006031001c7007180140071c0000e35
  | 1, 12 => 0x1c71b8c00070071c6e04000001c718000000000000000001c01c7038d0000007000e300000000000000000007000000
  | 1, 13 => 0x1fffc7ff8dc007fff1c6fff001c71ffffffc0071c71c6e35001c71c7180000071c7000e30001c7007038100071c0000000
  | 1, 14 => 0x1c71c7fbfdc0000001f8fc6001fffffffffc007fff1c6e35001c71ffff8d40071c7fc6ffd001ff1c7fbfdc0071fffc7e3d
  | 1, 15 => 0x1fffc71b8d4007fc71fee370fffffc71bffc3ffff8000fff001fffc71b8d4007fc71c6ff7fffc71fffffffff8007ffffff
  | 2, 0 => 0xfffc7fff1f8f7ff81ffe07039001c7fc71b8d7fff1ffe07039f0ffffc7ff8dfc3fff81ff007
  | 2, 1 => 0x1c000703f10000e00038fc2f0e07e001ff040000001f8fc60000000003f00000000000000
  | 2, 2 => 0x1f80000000000000000000000000007e3f000070001f8e0400038007e07083f81f81f803900000007e3f180000001f8000
  | 2, 3 => 0x7ff81c0e40000001f8fc60000000000000007e001f8000001f800003f00007e001c0e04001f800000003fffe07e07039
  | 2, 4 => 0x1f8000000000000001f8fc0001c0007e38100000001f8000001c000703f10000000000fc000000000000000070001c0e04
  | 2, 5 => 0xffff803fe7f38007fffffffff001ffe07e3f18007ff81fffc7001ffe07e3ffc007e001f8fc6001f8007e0000007e00000fc0
  | 2, 6 => 0xffffe07e3ffc3ffff8000fff001ffe07e3f18007fc01f8ff7ffff81fffffffff8007ffffff001f81c7fbfdc007e001f8fc6
  | 2, 7 => 0xffe00e3fe4023ff8e38e39fcaffe00e3807f23c3fff81fffc7f0fffe07fc01c007ff81f8fc6001ff007fbfdc007fc01fefc7
  | 2, 8 => 0xffffffffffffffffe38ff9fceffff8007e3f1bff8e38e391caffe0000000000007e381f8fc6ffff8e38e472bff8e38ff91ca
  | 2, 9 => 0x1c71c71bfd4000000000fc0001c71c71b8d4000000000000001c71c71b8d40071c71c6e35000001c003fc0000000000fc0
  | 2, 10 => 0x1c71c71b8d4000000000000001c71c71b8d40000071fe00000000007e0000007e071f8ff6001f8007e3f18007e001f8fc6
  | 2, 11 => 0x1ff00000000007e00000000001c71c7fbfd4007e071fefc6001f8007e3f18007e001f8fc6001c71c7fb8d40000001f8000
  | 2, 12 => 0x1ff1c7fb8d4007fc71c6ff5001ff007e3f18007e001f8fc6001ff1c71b8d4007e00000000001c71c71b8d4000000000000
  | 2, 13 => 0x1c003fc0007fc01fefc7001ff007e3fdc007e001f8fc600000007e0000000000000fc0001c71c71b8d4000000000000
  | 2, 14 => 0x1ff00000000007e071fefc6001f8007e3f180071c71fee35000001c7f8000007e071f8ff6001f8007e3f180071c71c6ff5
  | 2, 15 => 0x1f803fe0000007e000000000000000000000000000000001fffffffffc007fc71feff7001ff007e3f18007fc71c6e35
  | 3, 0 => 0xf0e00007fc01c007fffffffff0000000000000000000000000000001f803f00000007e00e3000fffff80001c000007fff000
  | 3, 1 => 0x1f803f00000007e00e30000001f800000000007e000000000000000000000000000fc0000001c0038c0000000000000
  | 3, 2 => 0xf0001f8000003c0000000fc00f000000000003c0007e000000f00000003f003c0007000e300f1ffe07fc01c3c0000000000
  | 3, 3 => 0xffe07ff81c0e43fffffe00fff0fe001f803fe03ffff8000fffffe001ffffffc3f8007e00fff0f1fffffffffc3c0007e00ff8
  | 3, 4 => 0x1ff180003c7007fc0ffc0f0001f803fe3ff8e3fe39ffaffe38e38e472bff8e38e391caffe38ff8e472bff81ffe07ff9
  | 3, 5 => 0xf0001f803fe03c0007e00ff8001c71ff1bfd40071c7fc6e35000001f8000000071c71c6e3500000000000000071c71c6e35
  | 3, 6 => 0xf0001f803fe00071c71c6ff5001c71c71b8d4000000000000001c71c71b8d4000000000000001c7000000003c0007fc6ff8
  | 3, 7 => 0xf1c71ff1bff43c0007e00ff80f1c71c71b8d43c0000000000001c71ff1b8d4000007e0000000000000000003c71c7e00ff8
  | 3, 8 => 0x1f8000000003c0007ff8ff80f0001f803fe03c0007e00ff8001f81ffe3f18007e001f8fc6001f8007e3f18000007ff8000
  | 3, 9 => 0xf0001f803fe03c7e001f8fc60f000000000003c7e07e00ff80f0001f803fe0007e001f8fc6001f8007e3f18007e001f8fc6
  | 3, 10 => 0x1f8007e3f18007e001f8fc6001ff007e3f18007fc71c6e35001ff1fffbfdc007e001f8fc6001c71fffb8d43c7e07ff8ffe
  | 3, 11 => 0x1fffffffffc00000000000000000000000003c7fc7ffefff0f1f81ffe3ff83c0007e00ff8001f8007e3f18007fc71feff7
  | 3, 12 => 0x1ffe0000000007fc6000000001f800000000007e0000000000007e00000000071c600000000000000003f8000000fff
  | 3, 13 => 0xf00001f800003c000001f8000f000000000003c00007e00000f0000007e0003c000071c6000f01ffe0003fffc00000000000
  | 3, 14 => 0xffe07ff81c0e7c3fffffff007f0e001fffc003c3fff81ff007ffe001fffffffc38007fff007f01ffffffffffc00007fff000
  | 3, 15 => 0xf00001fffc003c00007fff000f01c01ffff813c00007fff000ffe38ffffc72bff8e38e391caffe38e38e472bff81fffff039
  | 4, 0 => 0x1f8000000071c71fee35001c71c71b8d4000000000000001c71c71b8d4000000000000001c700000003c00007fffe30
  | 4, 1 => 0xf00001fffc003c071c7fffe35f00001fffc003c071c71c6e35f000000000003c071c7fff000f00001fffc0000071c7fc6e35
  | 4, 2 => 0xf01f81fffc003c00007fff000001f8007e3f18007e001f8fc6001f8007e3f18007e00000000f00001fffff03c00007fff000
  | 4, 3 => 0x1f8007e3f18007e001f8fc6001ff007e3f18007fc71c6e35f01f81fffff1bc00007fff000f01f8007e3f1bc00000000000
  | 4, 4 => 0xf0001f803fe03c0007e00ff8000001f800000000000000000f01ff1fffffdfc07e07ffffc6f00001fffc000007fc71feff7
  | 4, 5 => 0xff0001fffffe3fc0007fff000ff0001f803fe3fc0000000000f00001fffc003c00007fff000f00001fffc0003c0007e00ff8
  | 4, 6 => 0x1f8000000000071c0000000000001ffffffc000000000000ff1f81ffffff8007e001f8fc6ff1c71ffffff40071c71c6e35
  | 4, 7 => 0xf0fffe07fc01c3ffff8000fff0ffffe0003ffc007fffffffff001ffe00000000000000000000000000000000000000000000
  | 4, 8 => 0xf1ffe3800723ffffffe07039ffe07ff81c0e4007fff006031001ffe0000003ffffffe07039fffffe3804023c3fff81ff007
  | 4, 9 => 0x1ffe0703810007ff8000000ffffffffffffffffff8e391cafffffe0000003ff8e38e391caffe0000000003c07ff8e39000
  | 4, 10 => 0x1ff1c71b8d4007e001c0e04001c71c71b8d4000000000000001fffc718000007ff8000000001fffc0038c0007ff8000000
  | 4, 11 => 0x1fffc718000007fff000e30001ffe0703810007ff8000000001c71c71b8d40000071c6000001c71c71b8d4000007000e30
  | 4, 12 => 0x1ffe07e0000007ff8000000001ffe0003f00007ff8000000001ffe0000003ffffffe07039001fffffffffc007fff1c6e35
  | 4, 13 => 0x1ffe0000000007e001f8fc600000007e0000007e001f8fc60000000003f00007fc01f8fc6001f8007e3f18000000000000
  | 4, 14 => 0x1ffe0000000007fff1c6ff5001ffe0000003fffff8ff9fce001ffe07e3f18007ff81f8000001ffe0003f00007ff8000000
  | 4, 15 => 0x1ffe07e3f18007fff1c6e35001ffe0000000007fc71feff7001f8007e3f180071c71c6e350000000000000007fff1fee35
  | 5, 0 => 0xf1ffff803fe03c7ff80000000f0001f803fe03c0007e00ff80f00000000000007fffe00000001ffe0000000007fff1feff7
  | 5, 1 => 0xf1ffe00000003c0007e00ff80f1fffff1bff43c7fffe00ff80f1ffe00000003c0007e00ff8001fffff1b8d4007ff8000000
  | 5, 2 => 0xf00001fffc003c07ffffff000f01ffe07e0003c07ff8000000f00001fffc003c00007fff000f0000000000003c7fffff8ffe
  | 5, 3 => 0xffe00038e472bff8000000000ff1ffffffffe3c07fffffffc6f00001fffc003c07ffffffe35f01ffffffc003c07ff8000000
  | 5, 4 => 0xffe38e38e472bff8e38000000ffe07ff81c0e7ff81f8000000ffe00e3804023fffff81ff007fffffe0003fffff8007ffffff
  | 5, 5 => 0xfffc71c71b8d7fff1c0000000ffe001c718003ff8000000000ffe001c0038c3ff8000000000fffc000703813ff8fffe3f1fb
  | 5, 6 => 0xfffff1c7fbfdffffe001f8fc6ffff800000003ff80001f8000ffe0000000003ff8000000fc0ffe0000000003ff8000000000
  | 5, 7 => 0xffff81ffe3ffbfff1c7fc6ffdffe001f803fe3ff8007e00000ffe0000003f03ff8000000000ffe001f800003ff8000000000
  | 5, 8 => 0xfffffe0000003ff8007fffff8ffe0000000003fffe07ffffc6fffc71ffff8d7ff8007fff000ffe001f800003ff8000000000
  | 5, 9 => 0xfffffffffc003ffffffe00ff8fffffe07e3f1bffffff1c6e35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc30c3098400006186190c8000036900c0600024912db240000924024c0000012492486d80004920001260000001248240
  | 0, 1 => 0x306000049001c0d9248000dbf036000000249c0036db6db6d8000db6924d2600024936db240000492d921b600036012d86c0
  | 0, 2 => 0x552001693098554800480402111200100100851000dac0301844000069209011000008000004400002000000c1a4901b7007
  | 0, 3 => 0x66418638e4729990001a6834266400028a050999000082010264000028a0101180000a0814022400049a0d095480dec07039
  | 0, 4 => 0x3360014db2d9ccd800536cb67224d804fe3f18890001368b46112c31c71b8d4448005144a2511200104120959936dbefb7da
  | 0, 5 => 0x776db7ffffffdddb6dedb7dbf7760016db2d9ddd8004924927740925fffc901d00005b6c240470493f923fe11c0005a48b60
  | 0, 6 => 0xac69a00016682b0a2800018a5da05b20100e42693680004b909a05a00000e4c3c92012400703f248000249c03c920000007
  | 0, 7 => 0x4f04936923fe02c1248000db82256804da3f18095a00000d8611345145138d404d140000c356ec28a28a07282b0e386191ca
  | 0, 8 => 0x6ff6da28a37fcefdb68124dbf0bfffedb6fffc2fedb36dbb670bf6da00036fc2fc9200009270b96da00036e0225b68000498
  | 0, 9 => 0xa0cb2c02cc00a830c30031002d5a06d201c08642a5b009700190a06c001c005ffdb6db6cfff7ff249249249df25b6db6c6d8
  | 0, 10 => 0x225b004fe2d18816c001b0006113c70061b0d444e1851c6a251038600618016ab0e3803118ae6c30c28e450a830e386390ca
  | 0, 11 => 0xb0fffedffdb7ec3db6b76c6dfb0fb6c06dc01ec3c920124007b09b6c06dc002026db0093000f409256ffc902c024901b7000
  | 0, 12 => 0xcc800e3004023320020800000bbfffe06df6feec36d81b7db8f7fb6d6ffed9fdfc924924927c79b6d6b6ed82cfedb01b7927
  | 0, 13 => 0xcec28e300462b368178c01039eec00e38a452b76803cc05029cc8dbefb6db63320638e190c8cc803eb00c063320038c01008
  | 0, 14 => 0x11387186180d444d1c6006c35112071c51a8d444b1c70c663111207180180c4448104004021ecc30e30c402b7281b8c07009
  | 0, 15 => 0xdda04920100866681fe407039888dfe924d2622201fa403018d40925fb7c903500096c070004d0493f921be134004ec00038
  | 1, 0 => 0xddadfffb7dbe776b725adc6e1dda97fb25c0e77693fec074b9dda07fb01c0e77681fec07039dda06db01c08776816ec04039
  | 1, 1 => 0x6d5b13b6c00fbf78dfec3703bdff6ffb01f6ff595a96c07d86dfe2ffb01c6efff81fff6fb7faac07eddaed7bff81fee2f17b
  | 1, 2 => 0xe40924fbec903900410e390404e0492f921f61380208e081c82243804de2f18893e012f87c222438008e070bf7edfedb703f
  | 1, 3 => 0xeec38828e070bbb0820820102ec838e38e43233a0e38e191c8aac38e18e472a223efa49349888838e1044223b80618e391c8
  | 1, 4 => 0xeec3beb8ec76bbb2eb8ebb1caeec79e38e576bbb0e39e793caeec38e38e472bbb0e38c3118aeec30c38e450bbb0a28e281ca
  | 1, 5 => 0xefe3de38e47efff8e3df7dbef99a38f5556ab7ff8e3ce3d1ebfee38e3cf473fbf8e38e399efeecfbefbedf6bbb38e38e2712
  | 1, 6 => 0x4004103803ff8ffee3f1fb3363f188f87cffbefb8fbf1cf5e38e23e38737fb8fb8e3f1cbeff7de38e77ff94d550e39c75
  | 1, 7 => 0x1c100803327039dc1e0c225c004fa3d1844f0051c4e25001c004703810004000100804001c0002010000020011c0200
  | 1, 8 => 0x82082080000470471c0e34a1c71dc1c78c84491c7046e31112411c5138d4041047040e300100010002080001042000410
  | 1, 9 => 0x104000000004430c71c6e30101c21c71b8106b2aaf1c638a112871c7188c444a0871c6a25100821c718800400004104000
  | 1, 10 => 0x113041451289444c104104825101c71c7198400471c70c2e30001c70c70b8519971c2aaa552113c7182190c40071c2082410
  | 1, 11 => 0x113c41471389444f104184c25113841471289444d105144e251131c71c763b444c1c6106835113861061a09444d144104c35
  | 1, 12 => 0x113c71c71b8d444f1871c6e25113861c71a89444e186186825113c51c7138d444d147144e3511345184130d444c107144a25
  | 1, 13 => 0x113d75c75f8d444f3cf1c6ebd113c71cf3b9d444f1c71c6e35113c71c71b8d444f1c71c6e35113c71c71b8d444f1c6186c35
  | 1, 14 => 0x337c71cfbbddccdc10536cb67113df7df7fbf444f7df5d7ebd113d75df7f9d444f3cf7ceefd113df1cf7bbd444f1df5c7e3d
  | 1, 15 => 0x91bf7dc75f8d4c5fdc71f6e371bfefbc71befc6fdb6c104dbf19befbc71baf44dfbc71c6fb7777c71efbbdddddc105b6cb67
  | 2, 0 => 0x4800001200000001248240ddbc7ff71f8f776c1fed0783d99bc7fd71f8f776f1fec87439b1ff7dc7df8dec7edb41b7827
  | 2, 1 => 0x2000000480000002400090000021c804f23f10891e01278fc292a4ec493ff04891201368fc60204804923f00080000000900
  | 2, 2 => 0x1f800241200004800000000220d804fe3f008074013f8e44224b804fe0f08a6a5693f82792249004fe2d188024013f8240
  | 2, 3 => 0x225236948e478894801368b462252000482418807e013f86c0021f804b63f00007e011d0e84001f80064321154fe048944a1
  | 2, 4 => 0x225f8006c3618897e013f8fc6225f004fe3d18896c013f8b46225e804fa3f18895a01368fc62252004da2d188978011e0f06
  | 2, 5 => 0x665f806fe3f18897edb7fbfde225fb6dfeff78897e913fbfc6225f924fe3f78897e013f8fc6225f804fe3f18897e013f8fc6
  | 2, 6 => 0x2bffda4fe3ffcafdb68120dbf2adfda4fe3f788dff413f8ff7777f816ff3f9dddc805b6cb67337f814ff3f9ccdfe053fcfe7
  | 2, 7 => 0xec890e7fe4923bb1e39e79fcace848e7927f22cbffb13fffc7b2fb6c06de41e8b7fb13fbfc6337ff04ffbfdcc9ff813fefc7
  | 2, 8 => 0xeedfbeffeff7bbb7e39ff9fceeedf886fe3f1bbb4e38f399ceeed208248241aab7e397f9fceeedf8e3ae572bbb2e39ff93ca
  | 2, 9 => 0x133cf1cf3bfd44cd30534cfe5133c71c71bcd44cc104104925113cf1c71bad444f1c73cee75030491c923fc00c1205248fe0
  | 2, 10 => 0x313c71c79b8d4c4c104124825113d71c75b8d4c024873fe2403009014ff09008d7e473f8ff6235f814fe3f98897e433f8fd6
  | 2, 11 => 0x1ff08249240007f00090480333df1cffbfd4c97e873fefc6325f814ff3f18897e833fafc6313d71cffb9d4c4e5053fca65
  | 2, 12 => 0x313ff1cffbbd44cffc73deff5225ff0cfebf58897f013f8fc6113ff1c75bad444ff04194ca5113e71c71b8d444c904104825
  | 2, 13 => 0x3376d1cdb3fdccdff853fefe7337fd14ff3fdccdff053fcfe7337b414ff2d9ccddb0536cfe7337e71c79bcdccdc904124927
  | 2, 14 => 0x337ff186db6dccdff873fefe7337fe1cffbf9ccdfdc73fef77337b61cffad9ccdff473fcff7337fd1cff3fdccdfbc73eeff7
  | 2, 15 => 0x440493f921b61100007e482404400012000000000002400000337ff7dfffffccdffc73feff7337ff1cffbfdccdffc71f6fb7
  | 3, 0 => 0x386492949127c2036db6db6d80804929001260200000000000460481f923f01141047e48e7044f249f92091d102497edb240
  | 3, 1 => 0x4e0493f923f6134124fe48ef84d0493f923be130124fe486d84c0493f921b6028124b648fd8090493d103ae024124e400cb8
  | 3, 2 => 0x4f0493f923fe13c124fe48ff84f0493b0036e13c0007e48b604f04816923f813c1047840f304f0925224e4813c0004800920
  | 3, 3 => 0xdda4ffb01d2e53fdb6fe48fff4ff6dbf923ffc2fdb6a400dbf7f6493fdb3ffd3d924fe48fff4f0db7fb6ffe13c124fe48ff8
  | 3, 4 => 0x540821ff389013c724ffc8ffc4f1493fd23ff3bf1e7fe79ffaefc38f38e67abbb1e7ae395daeec38ff9e4f2b7e93ffe4fff9
  | 3, 5 => 0x5f0493fd33fe13c32cfecaff8573cf1ff3bfd554f1c7fcee75553041fd3299554f1c79c6e35553041241209444f1c75c6e35
  | 3, 6 => 0x4f14d3f923fe06cf3cf7ceffd193cf3d71baf464d34e504cbd193c71c71b8d464c104104825081cf292092617c32cffceff8
  | 3, 7 => 0x5f3cf3ff3bff57cd34ff4cffd5f3c71e71bcd57cc1049049255d3cf3ff3bbf574d34ff4cefd5d304124120953c73cfecaff8
  | 3, 8 => 0x81f929241261bc364fff8ff86f0493fda3fe13c364fed8ff8665f81ffe3f19997e05bf8fc6225f80dfe3f19902407ff8240
  | 3, 9 => 0x6f5693fda3ff9bd7e05bf8fe66f520124824993c7e4fed8ff84f1693f923fe0ad7e4f7f8ffe2a5f92dfe3f78a97e013f8fc6
  | 3, 10 => 0x3b7fd3dff3ffcedff053fcfe72a5ff2dfebf7864ffcf5d6ebd777ff1fffbfddddff05bfcfe7753d71fffb9d5bd7e4fff8ffe
  | 3, 11 => 0x800db6db6db620024924930008000000000001fdffcfffefff7f7fd3fff3ffdfddb4ff6cfff7f7fc16ff3f9cedffcf7fefff
  | 3, 12 => 0xe40925ffec903502497fdf240d40925ff7c903102497edb240a00924dfec9024024975d7200900925965c0020da492493927
  | 3, 13 => 0xf40925fffc903d02497fff240f40925b6dc003d00007f6c240f409016ff0903d020879e6200f404932491263d00004924000
  | 3, 14 => 0xdda97fb25c0e7d3edb7fff247f4fb6dfffc91ec3edb25b7007f76925fffed9fd1a497fff247f40db7fffdb63d02497fff240
  | 3, 15 => 0xf50925fffe983d034d7fff650f41d25ffff913d06497fffa44fecbaffffcf2bfb0e3cf3d1caeecbaebaec72bf6a5fffff279
  | 4, 0 => 0xd53965ff7e996c4f5d77ffe75913d75d75f8d644e596597825913c71c71b8d644c104104825801d74924d043d434d7fffe70
  | 4, 1 => 0xf40da5fffdb03d4f5d7fffe75f53965fffe997d4f1c79e6e35f530412492097d075d7fff650f41965fffc90354f5d7fdfe75
  | 4, 2 => 0xf41fa5fffdb03d06c97fff240b25fa5dffff1a897e937fbfc6a25f804fe3f1a007e92493480f60da5fffff03d82497fffb40
  | 4, 3 => 0xb37fe5dffff9ecdff053fcfe7a25ff4dfeff5a44ffd75d7eb5f65fa5fffff1bd96c97fffb46f65f816ff3f1bd94804924906
  | 4, 4 => 0xcf0db7fb6ffe33c124fe48ff8cc0db7fb6db622036da493498f77ff5fffffdfddff97ffffe7f77b65fffed9ecdffd77ffff7
  | 4, 5 => 0xff0db7fffffe3fc2497fffb60ff0493fdb3fe3fc0004924920fd0db7ffffbe3f036dffff6d8fc0925fffc9037c36dffdfff8
  | 4, 6 => 0x889fc802412022279e20824108892484920902224920000000ff5fb7ffffffaa97edb7fbfdeff3df7ffffff664f7df5d7ebd
  | 4, 7 => 0xb8fb6c06dc01e2ffffa493dbf8bf6da00036fe227ffb6db6d8889ffe924d262227ffa493498889b6c924c002225b6a400498
  | 4, 8 => 0xce9ffeba6d76376fffec974b9ddb27fb01c0e666fffe4974b999bfff925d2e7327ffac93498cc9ffeb24d262e3fffa5b749f
  | 4, 9 => 0x889ffed74fa72227ffa593c9ceedffefbedf6bbb7ffaebb5daeedffeb2cd66bbb4f38e391caeed248208040bb27ffaebb4d8
  | 4, 10 => 0x99bff9c75bad666ff251d4ea599be79c71b8d666c924104825989fffd75da62627ffe597498899fffd34fae2267ffe493cb8
  | 4, 11 => 0x99bfffd75faf666ffff5d7ebd99bfffd75faf666fffe597cbd99bf7dd75f8d666edb75d7a2599befbd71baf666db6f544ebd
  | 4, 12 => 0xa89ffedfedb62a27ffa5b34988a9ffedb6ff622a7ffa493d98889ffedb6db6376fffed97cbd99bfffdf7fbf666ffff5d7ebd
  | 4, 13 => 0xaadffe96cf67aab7fb37fbfc6aadb6cdfeed1aab7f6b7f8fdeaad6dadda3f7aab7fe33fafd6aadfc84fe3f1aab4920120906
  | 4, 14 => 0xb9bfff96df2f66effff7dfffd9bbfff965f6f7bb7ffbffbfdeaadffedfeff7aab7ffb7fbfdeaadffedfeff7aab7ffb7fbfde
  | 4, 15 => 0xbbffffdfffffeefffff5f7fbfbbffff96df6feefffe73feff7bbffc94ff3f9eeff9e71e6f37bbf249049249ee6ffff7ffefd
  | 5, 0 => 0xcf9ffffb6ffe33e7ffec93db8cf9ffffb6ffe33e5b6fe48ff8cf92492002483327fffedb6d8cc9fffb24d262efffff7fffff
  | 5, 1 => 0xefdfffb6cf6fbbf5b6ff68ffedfbfffff7fff77efffffdfffddfbfffb65f6f77edb6ff4cffdddbfffff7fbf776fffed97cbd
  | 5, 2 => 0xfdbb6dfffe997f27ffffff6d8fc9ffffffdb63f27ffedb7498fc9ffffffdb63f26db7fff240fc92492490003bf7fffffbffe
  | 5, 3 => 0xfff2492cb259fffc924924927ff9ffffffffe3fb7fffffffdefedb6dfffed1bf6fffffffefdfdbfffffffbf7f6fffedb7cbd
  | 5, 4 => 0xfff3cf3cf67bfffcf3cd359affff27fb49e4ffffc9fed2793ffff24f34964bfffedb49b7927fff6db24936ffffc925b6cb67
  | 5, 5 => 0xfffe79e79bcdffff9e69a6d37fffa69e79ac9fffe9a69a6927fff659e593cdfffd966924d37fffe496793c9fffcffef3f9ff
  | 5, 6 => 0xfffff9effbfdfffff25bfcfe7ffffc926d369fffed25bfcb67fffb4926d249fffdb25b6cfe7fff6c9249369fffc925b6cb67
  | 5, 7 => 0xffffdbfff3ffffffbeffeeffffff6dbfdb3fffffdb6ff6cffffff6dbfdb3fffffdb6ed24dbffff249fdb2d9fffc926d24927
  | 5, 8 => 0xffffffb6df6ffffffffffffffffffffb6df6ffffffb7ffffe7ffff7dffffddfffedb7fffb67fffb6dfffed9fffedb6db7927
  | 5, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffdf7fbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 716 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 716 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 20 696 = true)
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
private theorem wjoin_672_716 : ∀ i, 672 ≤ i → i < 716 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_716 : ∀ i, 576 ≤ i → i < 716 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_716
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_716 : ∀ i, 384 ≤ i → i < 716 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_716
private theorem wjoin_0_716 : ∀ i, 0 ≤ i → i < 716 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_716
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 716 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_716 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 716 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 20 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := z4_b0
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
private theorem z5_c14 : span (Z 5) 22 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 470 → Z 5 i = true := span_ok z5_c14
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 470 → Z 5 i = true := range_split z5_m0_6 z5_b14
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 470 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 470 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 470 → Z 5 i = true := z5_m3_0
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
private theorem z6_c58 : span (Z 6) 30 1856 = true := by decide +kernel
private theorem z6_b58 : ∀ i, 1856 ≤ i → i < 1886 → Z 6 i = true := span_ok z6_c58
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
private theorem z6_m1_14 : ∀ i, 1792 ≤ i → i < 1886 → Z 6 i = true := range_split z6_m0_28 z6_b58
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1886 → Z 6 i = true := range_split z6_m2_6 z6_m1_14
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1886 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1886 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1886 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 25 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1017 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1017 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1017 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1017 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1017 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1017 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1017 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 15 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742901182480384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742901182480384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742901182480384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113808__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113808__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742901182480384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742901182480384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113808__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113808__k11

theorem PEqualNP.Outside.V_meta_113808__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345291631660950461321299355500544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113808__k11.Seven.upper, PEqualNP.Outside.V_meta_113808__k11.Seven.lower⟩
