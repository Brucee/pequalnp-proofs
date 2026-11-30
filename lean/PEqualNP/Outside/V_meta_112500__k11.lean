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

namespace PEqualNP.Outside.V_meta_112500__k11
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
def goal_63 : Nat := 0xfffca000c0000000fffca000c0000000fffca000c0000000fffca000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (15, 31), (15, 47), (18, 50), (19, 51), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (34, 50), (35, 51), (36, 52), (37, 45), (37, 53), (38, 54), (39, 47), (39, 55), (40, 56), (41, 45), (41, 57), (42, 58), (43, 47), (43, 59), (44, 45), (44, 60), (46, 47), (46, 62), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [13, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 48, 48, 48, 49, 49, 49]
def r2sG : List Nat := [45, 30, 31, 47, 50, 51, 52, 53, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 50, 51, 52, 45, 53, 54, 47, 55, 56, 45, 57, 58, 47, 59, 45, 60, 47, 62, 50, 52, 56, 51, 53, 57]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [29897656507960, 32096745566772, 42979991366964, 47490110665272, 53975344225842, 29786423964702, 29885107547422, 32070975762989, 53975343963698, 16660565996589, 25353849221662, 32083659337016, 25413978762541, 32002626826782, 25474276799533, 50762993642797, 29897924621368, 25354017451294, 54061528526136, 25457045872180, 25486993208350, 29885157488690, 47395218726445, 25353581243693, 54044348919092, 16592233378334, 32096678457912, 29898042514994, 47395218726456, 29885207819294, 16609413967134, 53975308974132, 54061411085618]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 57
  | 5 => 715
  | 6 => 2229
  | 7 => 1075
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffe1f400fc6d5852f877b427f4468627f36d4279eff1fe6aea57658ee8f5c954d745e038d48a2e54d406568cd20e92cec7ff3108c54c4d4dc2ee1142b6aa3f37b07e1cd0ac3baf70a823fae3a774a2e6a06a21379ef2950c9ea0e3709d45e840809eff4a80060a4e7b671e186f32dddd6cb0c81f6797925f673afe0b5baef20c5a3cfa9956388fa553ce330a537df1c04e854c4f4e6fb4dd4af9b62049b6f13e483c89543a80961c3351165832aacab731e770102f001bfd26eec0431f9e6ba51e4ae1701bff7d461955a8aa10e4626610cecaf40526e7a703c3ea0d03008f6602ed3736
  | 5, 0 => 0x16e8805716ca430e166a1b5815ee4e401577fdec154d757c154c810d1453b88d13a7b7b612f4d87112f01297119c7941117530d210d76d95107ab0e310651971104f0ba20ffe36710f788ebd0f7775da0ee164790ea49ce70e7033040d97b3e90d18d2580c63f6d60bf6c5410be9cbe60b518d0b0b4ce3840b00f93c0aff76b00af2137d0a66644f0a4c09560a3d9e950a2a46650a2825cd09c1d9630923eacb085f31330849e03e084999c108429c6505e3d6f00524cb0404bcc70504a6f094041930c103f56bc60394f2be030e8550030db0ee03008f660300865902affd880239595f022088080208b0e301c3b234018b068c013ea5f8007c54ae003ef4e8
  | 5, 1 => 0x2ba622f52b8a7b972a8dbb5e2a09e52829c68cf32984259d296fc96f2969e006291d4eae2902eb9828d8bdff28d599d827f7ea3b27ef3ec427d7402127af7c5f27496f962726855e26db7ad426a353892507204624968b0924953f5723c141782249b8ef2206b0dc21e42e76215aa3442144ccd321394d8b212c8569212252a6210111c1209348051fcacef91fc611111f44884e1f139f521e94f4ec1e092f3e1db776b21d099f111caa710f1c8f96c91c7ba2521c6103031bf2f03a1bbe17101aa2a0e81a36c6fe19706bf518a4224c186902461845e86d182eb7c51819d06c180457a4180438fa17d48d8917d32b7217c9b03c17b6b1bf178c6b57170a0ac6
  | 5, 2 => 0x433d5c3f4264493e41bda54b41a4fc85418de9ad40a30da84016f3243f1f0d4a3e81b8143e799e123e7115d43e400e993dfececd3dd729ca3dd260173dc192583dc02ee53d6a6bde3d2cd9cb3cb47fc93c82eefa3c753dcd3b9dfcb83b821b443b60c22e3b203a4e3ad6bccb3ab56d593aa9ee253a8e25873a8453a739e7d9e639a09b7e39247f3f390f067738a02953383a252738070ac637986dd637302b7936f83f8536c7de68362953a7362476fa35c6986c355a3f8f3515356434a215393400a15b33f729ee337253fd32e69cdc32bbd4b532a283ae3298c17d31e7701031d7d84f31b5bc2b30380ba030202cf62ff224112f0b9da42ca09de62c4a3602
  | 5, 3 => 0x57bccbeb5703fc8556eb9e7855c25b7e55acc40c55650bf254092d3e53f4c54853bf85225389608e53403afc533a929252214c8751fb1b0b51f81bce51746574515079bc50fc5f6e50ec5f445061c99e502e2e064ffaa5d14fab509d4f920fea4f29cdb14ebaa5b24e8535de4e115bc94dde15a74d8fb28a4d61b4cd4bad9d0f4b89cfa34b4677904b39181a4af9b6204ace4b194a8a61a64a6f35b549a1044d499cb2c0494d3fbb492de1c148ea7d824880ec0348774f9f485270ea482857d64812c064479de19f476b1a5f470625e445ac3703457fa444456701af449e4dad445d3856444d589e4447ae564437c12c4403568c43da39c743c5f61c437f8465
  | 5, 4 => 0x6f69e3be6f0007fd6e8685166e706c116e1946246d8a3b836b6f49986ae7eb8569b894e768ecbd0068adf3716827abe267944a606757f2b366d456e766d14c8866cbeda56609c85265f56c6565d6d85564ebd0a464cb81076448919963a4022363016bab630009a962fada3562ec013b62d6ffff627cf5e062531cc86244b315610720a760e58a95608d30d96059642b5ff7146f5febcbef5fd9e9c25fae09ac5fa488a95f6be91f5f32447a5ee0840d5e6c24505e5ea6eb5e5cee395e56b7345d8b86d65cf529ef5b5477715b446edc5ada441c5abb00ef5a81ef015a3d00cc5a08481d59f2b0ab59b8a66c594bce73592468c357f66a2e57e906fb57e2d284
  | 5, 5 => 0x88835a018855c73788172dcc87c064ea87a0e1a38743197d86e6e91a864a631f853cc14a84cb250883ac1cfc83681a4582a42d4781c241ed81beed0b81820d0c817eaa098149cded80beecf880354dc77ffbe5a27f98b6747f8ac7d57db3c38c7d1c29eb7cc91de47c437d6b7c31cb7c7bd020b97bba89477b3a32957b32ef227aed95b07a778b5d79ec729679df8e147957b42877e24b1b77ccd25377bd848477761ee97701d34b76b772b876a9b8a27692bdbd7659f05b76329607762338df75e47ab475cfb17d754742af75233e5f74a66fdd7477ff10746d173c7365c1b9733db187733218e672e4b74972764bc6723795197218b89d71440fec707bee90
  | 5, 6 => 0xa466c85ca41a7673a3cd772aa3abe47aa3a25b71a3925c28a347ff14a2dfa836a2ca6a7ba20c9b2ea1997e9aa17a1a09a151ed9ca1064592a0767a39a03982119f76276a9f275c559ebb4f7a9e4218c19e27cd8e9dafc7889d9d26009cfb7b689cdd44939cdc36bd9c6cf9f79c4b69a99c130ca29b6677679b34535c9b293cdd9a8d5d039a4cce5699b8196d96f8a6289588d9449524145593fb258a936fef92927d78d4925f9f1d924c3c53918d6bff91444c1c912eb4aa90d12d45903d0ac78ed571588ebfd9e68e94ea568e2ffcb38d84a9748d278fcb8cf2ac808c7bdfd88c4b3e8e8b6e9da48b4465568ad6c88f8abd23868ab722638a88da6588c0e161
  | 5, 7 => 0xb9778e26b87a9522b7bee4ddb7b38ad6b721c3dfb6af8865b60c51b3b5e121f4b5cb40aeb5982c76b584b81eb529948ab5272485b4e83a35b4d69529b48b3ddeb351db3db2cc4cb8b25d3a77b24efaefb1648057b0b68054b0b4d9f3b0926f36b0146b4dafa7c44faf500badaf4c5beeaf485b56ae97987aae8500afae15b0ccadfe1425adfc5e88ade16594ad7d929fad5057a9ab732be0ab0192c9aa96c5c8aa448e58aa012ffaa9a9b6c1a9985a6ba963d4f5a95b701ca94fb0eaa905a175a8d7aae4a8cd1018a84ab352a809797ca7d19724a7ccaa23a6c021c2a647aa46a643b7a5a61b5c41a5ddf29fa574b1b2a53bd770a53bacdea4deb38ea4b4f747
  | 5, 8 => 0xcd655d50cd52b632cd0f90c5ccf1bb95cc81bb53cbc8e274cb720ec8cb22dceecb0d6426cb0d457cca939669c9c90d3ec97327dac8b5f93cc8b537afc8b25e67c8a3cc70c88f4a8bc8174485c7a80030c747c526c672aab9c6324e4dc53f5757c50eb80fc4e29bcac4b5f2ebc4b44b53c493fbb6c464cfb4c4379ff6c3f8c6c9c389b13bc3158424c2611cbfc25bf577c23e362dc222749dc20a6fe6c17c8fcdc1640abac159d7f7c14d293ec117694bc116d9b3c10ca91abfb4469ebf3463cebf23eb71be8d7509be63ad04be59b839be349effbd5515d8bcc71c1abc506f0ebc1403a9bbfe6c37bbe0a32dbbb396e8bba0d2a6bb4ba8e7bb02e401baca3eaa
  | 5, 9 => 0xe8ff6c4ce8e1ae46e8895c10e7fa26e9e7fa00c7e7ab21bbe7695c52e743c1d4e727e803e7186c38e4d4e710e4ca4972e4478808e422356be1577351e1528627e0b4d06de000551ddeb856d4dea89b25de82ef67de32fbd1ddf7b436dde21cc4dd6172b9dd5b3cc9dcdf9b23dcc8463edc45c4c5dc2555e5db4365bbdb00f6bdda6da410da649f4bd96724b3d849e9c4d83bdbb5d80bb6dbd7d1e3bed7cff327d79e4bd9d769ce4bd7681ae9d75bc975d703b256d685fb20d65bfc4bd5c28e2bd5bd6764d54cbab5d4f71ba8d46eea8cd35a99e0d338c9fed2dda0e5d28c9502d27efe33d26966c1d01b825fcfed263ccfd2f13acf92d55bceb88414ceb281df
  | 5, 10 => 0xfc9042bdfc81f14dfb7bf42dfb6e1c8efae42506faaa51a8fa82ff5cfa74861dfa4f1ea5f959002bf8b54385f82f1e16f8057c73f7a75a2ff73b81d6f70c630ef709db77f68890e7f60ce76cf5ed4feef5da8c4ef52fc760f5193d93f4e7c603f4c6b1cdf46fbffdf45a288bf4468627f3dcd4a4f3ac1a2af3a18e95f38bf723f2f2f485f2f2dc26f252d1dff23f14b1f232a05cf22819ccf218ded1f18f5e80f182aa94f12839fbf10cc6cbf09ab7caf099a7f4eff389c4ef8bfb7cef2a7141eed7433fee69ceb0ee48e11aed889921ed7e3653ec52ad14ebc154f4eb8abd9deb6210c9eb24b60bea59f9f7ea3937fbea2bf03bea05ebb4e9d8899ee90a0020
  | 5, 11 => 0xff7979cfff026309fefa1c0ffeaef001fe42249cfdf54f90fddfb81efddd14b0fdd7579bfd6ea8f9fcbe428a
  | 6, 0 => 0x7845e89076544d307441a2a073bbccc070ad37b06fc084b06c56c7d06b688fe06aa83e806a973f706a0f18c06945a98067c6af70625450a05d1bf9105963a690580c1a10580ac9d0578b8300573d7ef0566f290053de0eb051bd68f050c0dc404eeec7d04e2fb7d04cda60004bdecab04bcc705048465f50431f85c0425e619041fddb20404033803f56bc6036480d7035421810328857a02e8b7040268e32c024772a9020c9175020885bc01d1a7a201cfc98501b0da2c01b052b501a5ad6501915bcb01765b48015e878b0148469b012a192c011524d300f9d08600f8bbe600f5e29e00e6083400d2cec200c5b47100bc1cce009a58ef0044de7a00094a57
  | 6, 1 => 0xf1d4f220f1cc26f0ec97f570eabf9e60e62efad0e54d2d70e38b01a0e2757550e26dcfd0e2208050de3fee00de3c6b80ddef9b40ddbb0630dd920b80dbc8ad60d8980780d5296360d23a4fa0d175e4e0ceed2df0ce0e7820cb26ec30cac3f430c9536490c8aade10c4cfba40c2ff2a20c24fd730bed97cd0be45d6c0be3ffc30babf0350bab00b30b9658c30b8506bb0b7c4e350b374e8d0b3716a10b1d022d0ae7db880ae3bb720ad0faae0aa819660a5e22ef0a3d9e9509ed0cb709e33d1b09dde17509d3a31009534d2909283ed7090fb46408df58de08d010fd08cea77508ce40ed0890e91d088fc13e0885999c0880dcf70871fc6c084b23b007e8fdfb
  | 6, 2 => 0x1501900414fbe9f214fa456f14d4e9af14ba439b14b67c2e1495a7141493698714800fa2147ca2171478c2a51450c3d01444ffe61440bb00143ff55414390a69140f8b8113ef796e13d1216f13c5cf1a13bea2711388ab8e1357029e133622cf1333d4701326db15130681b11300680312be928312ac2609128f11a51281ae72127fcc1a1262e9ec1257206612529928119f051411912a05117c6c9f116d304411647fb01137825d112d956e112cf0ca1120eaba10db8f9d10d5488e10b4450410b0d6d4108d6dfb10583fa81050560c1045747f103aa9c110306e6210130d2d100d1aec0fc293cc0f86ef6d0f85ffeb0f7157fb0f4cb4460f2d224d0f25242b
  | 6, 3 => 0x1c4fd5821c3e218e1c1b380d1c1389a81c01cdd81b722db31b4867721b35e8b91b2e92191ae4c6e51ade1e521ab036231a8473661a7543dd1a6b01df1a502ac51a2642291a04909619db805519c2bfe61995abc919801457197916fb195fc4ba195d11de1943efde1939724f190f85b21904cbc718fa1c5218f7901a18f74e6218a57000184b8856184038d5181fff1e1819d06c180f632b180438fa17e84e8417dfca3d17b577ad17b01df217a4fc3a178dd1661766b2a617442904173201d6172fbdb5172c9edc16f2b713169a44a516764e001631d049162950251627d0d115c7d8c515b2e87715ad4233159c68a01558cc20154334ae152f7b4815231f5a
  | 6, 4 => 0x235f77532332c8b52301588722ff1e5d22f4695d22d90ce822c321492253b8b02225c94e222366d921f09a2a21dbbd2a21c625b8215bed4a2151211d21394d8b212252a6211687b820f75b5a20f4f61620cce04720ad7b24209e212c2083005a2079e93120274f5020232cb22012dee11ffca32d1ff381511fddb2491fcdac661fc1d7dc1face0891fa9db7a1f87832b1f87460b1f84781b1f82f79c1f64287e1f4400ec1f06bf6b1efe0db01ef4fbe41eaa6db41e94d6421e5bb88f1e59de031e19118e1e080dae1d9b67cf1d9998ed1d93bedd1d7e276b1d70ab011d5b138f1d544d791d5416331d2b5d6f1d1bb8261d186b471ca879d21c87977a1c720008
  | 6, 5 => 0x29504b02294a1b82293ab3902934841029331288291d7b1629167dba28e4717228dd2c2b28b1ed9b2881dc0228752437286fd645286be8552860e3f2285ba7252849e90d282edca62822e2fa27f4bb4c27b20afd27af7c5f27858d412771742227644d082761067a274262f9272ac92d270e321a2703204026b7adad26acd48f2686b2d4264d853d262f3b9c262c23dc25fe661125d5c2eb25bfb28025939c472583c12225826ef3254d644325072046250324b124ac957624a018cd24993a06247d35e92459ae52243361de23e266a523c3623923b8b18123b7c92e239c41672399e48a239759de2385647723844d1823828b2f2377e3f22375c7d923657fba
  | 6, 6 => 0x30cbe07c30acd89e3098a7a1306858f4305a5ddd3059663c3058c0653048ec603020e8262fbb95322f7c77152f7745ae2f3f17542f3a0f482f24acca2ed712c62ea1ec212e8a1c342e7db9ab2e6cbbee2e6976b92e63948d2e5ce8c32e4278472e30d4252e022f6e2dd3b0c72dc80cf12d5221432d40990a2d2b4a3a2d15d1722d15b2c82d06d4eb2d0087b32cd656902cd4fb9f2cc042282cb2a2cb2c6fcbe02c4ad57d2c4a36022be61b3c2bdc6d1a2bce28e12ba593ef2b8a7b972b6163c32b2d316e2b0586a02ae931522ae09e972aceb5e62aaf9c222a6b9e032a5e4fbe2a5da1ce2a3e78f42a25a1182a24ac5929e98c4a2988b0dc2986c81e297ec3c1
  | 6, 7 => 0x39d5d0ac39582051393de76a39247f3f38edb1c138d838f938d81a4f38b582173882791f386a585f384ab516381b167138167ae63812bc1737afc7eb378b21f737334e0e3731aaf6372ec033372947ae3708de1e3700066336f346ac369cb653363250b436253b8435bd609135a90238359e051435676a72355a3f8f34ff4d9c34ecdbd434de151434d3cd2334ce342b34c87da2348f5927344a042034477e94343d7f8c343038db33905d713387ccc5335938993334e2be332e550833266d1933201ef3331a168c32b211fe328f0b85328e244e327ceb5932631be53237c454321213ce31fa492331cb3db9315627e83146f45730fbee6230edaa9e30d9089d
  | 6, 8 => 0x411f391140ff4cb940d13e1d40bba6ab40af2504409922bb4058006540174a3b3ff6179c3fce893c3fc192263f8917d63f7734563f6dc2573f4d2ac13f331af23f28d2963e606ae23e34a48a3e3495853e275b273e1787fc3e13f52c3dfc6d5f3ddade863d7bdd963d75b7c83d6abc863d6a6bde3d6186293d5525143d1019ec3d0964093d03a79b3ce31c9c3cb0bb203c9b23ae3c998df33c88317d3c81d5f63c6b88a53c6abdee3c631bf23c585c8b3c55f1333c4abcc83c370faf3c0eb80e3bc17c103bbcb9493b86c4e33b60c22e3b3b6e603b1828e53ae911df3ae7d0a73ad0183e3a9a58ff3a8ed1a33a7849183a3ec4f93a12ae1d39efcfc439d715a5
  | 6, 9 => 0x48d0040748cbcb904895a3e94866a60f480ab0f647c02e22479c822047870d914771761f4768e364476781d1475281cd4745c1304718e50946e95f6c46e501f346d93eaa46c37d5746c276fb46ade5e5469a77254677a63246621d9c463e5320462d676b460a130b45ecefed45d88fcf45ae86af45ae1bfe45aa191f45a6b8fc4572d42b455c568f455665ca454fc9da45492157453ecfa4452209ab44f555ab44bc1bd744b4c39744a77b0d44a5e0ed44a33aa344920245447fdc734447ae5643f18ef843c3cf6443b379c9435988d8434afcaa432d97ad43054ed942d6fa7b42afd54342692cb74239891a42219d614213ee9c41d0b38c41ac7d9641676f02
  | 6, 10 => 0x4eccf19f4ebb874b4ea855854ea3d3374e4335134e3890944e2b5af84e24dc4f4def34be4dea550b4ddd40bb4db3104c4d94e8e84d7f81104d69bcbb4d6835ec4d54c2514d5425494d4ed8184d4e38404d3606c54d0522bd4cf846944cf69ca44ce105324cca02a64cc978274c973cc44c90df3d4c753e134c4ec5324c4a26764c41a5474be88e4d4bdcf3934bc75c214bbe19544bae9f444b89cfa34b6f44bd4b69d4bc4b3cfb964b367c5a4b28c6b14afac5024af430674aee035f4ae52d904ade30344adb10304a718d064a5bf5944a56fd984a5051be4a3a347d4a1021ad49d3325b49b38f0749aa6efd4979c31949363034490a157348e048ae48dc2ce3
  | 6, 11 => 0x55b48776557ba2615575f68e550abdec54da633554d45cb054d31b0054ccc1b954c46ce554b5fefb549ec3fc549a0f15548d40e65485cacc547b5207546fa0ed5448f6175428fe36541fe29d5415a57f541366c4540c696853d9e84553b3228f539b2a71537665035346aa80531b61cf52f41fe152e5fe1d52b1660a5247eb0452384ea75205b3f851d9883e51c770d551bb5dda51b63498515e6cf951042cd050ec5f4450c3a06450bd7cb650723bfc5058477a502fe9645018a23e501631724fbf89bc4fbdfb324fbb12c84fb7f2cb4fb45ece4fa863c04fa25b594f9097724f6cd6a04f5a5bb44f4bea294f3e422f4eedba2b4ed852534ed841634ed5a093
  | 6, 12 => 0x5e76d28a5e047cd25dda99f75dc0b3195d9e1a625d70589f5c8634b25c8091a95c6f92b05c6c73625c68d0aa5c34a3835c22b63d5c04c5af5b9e40915b95b0215b80a65b5b446edc5b4466685b0f21b05b04ea935ac537665abdb0d15ab5643b5ab1d16b5aaf9ff45aae4c025a9feb735a9fccc95a82c9205a67f1405a4a35135a3ab9d05a2630c35a1a98785a14b5e05a05fe50597009a05965d6dd5951222e59261f8158c3bd3f589808915890fe33587d810b58040cce57d2d9175799dad357936a2d5785ace6577fa7ce577cfc8c5770341e57701574575a7dd157561487572541515722f9d856dca13856cf1f1956934c7f5672e7af56664db556053206
  | 6, 13 => 0x64dfbe9564cf1649648dba396486675a64678459645365ba644cb143644229cf643bdc2a6403955063f4179363e39d6f63ce24a763ce05fd63cc1f8063c9a0c363767e4c6371a4396354f8426343286f6315827162fada3562d7517862ac462462935c1e629186a0628acc2c627534ba6269df11624a6bf4621caa5a61e345fc61bfe5ea61aa4e7861878c316176eefd615ffae8614757af61466fcf6145574c61313ef8612fbfda61104d2d60c1f82260b403b86093b9946057f021604a91e85ff46bb55ff120485fe8d8e95fdfc4e75fd341775fc9a70c5fb4ab965f7521775f7115fb5f642c385f4090245f336b3a5f32447a5f23304a5ee1a3815e77e060
  | 6, 14 => 0x6c204b5c6c138ede6c0cf96f6c08eb346bfa6d0d6bec80e66be2a0816bdd55766bb175ca6ba22c6e6b9577d26b8b966a6b748c796b6be00d6b3b45946b324e146b00f3086afd88186af1b4856ae111526ad09ef86a937e0a6a8d10fd6a7b1cfa6a7784b66a77798b6a5b304c6a5b1790695fe4d2692ce4c468fc363068b085336896bb9c683820446814ae6b6814245667e8ff20679aee0e67928fc1674d107e6734239e671e27a76710b3c06704377b66d0fe6c66801858667ef5c86659dae1664c1a9c66484b3c6632b3ca662d86e86628f90d65ccf43a65acf12965ab14d865ab0aa865a1b73d6581a16165722f026564cbee6552e9ed65514d53652de1ac
  | 6, 15 => 0x732aadbb72fee48d72870d327274a0b872379519722597be7206a3bd71fdff9971e56b9171c0409971af071a71a325ef716c39a8715b5fcd715731eb7154627171482fdc70f6101d70e8ab1970caec66709f75877094df4c709334e570924b2e707e0a1770778bd6704b9525703d8e66701b844b6fe90ba56fe0193f6fdbf20d6fbd4e816fbb97076fa29ee66f99c3356f96436a6f8e87076f8047b06f23e5556ea524106e9c42ba6e75901b6e73eedb6e7178d96e67fb316e3f9ba66e1d4d866e1946246e11995d6de88ffb6dc5ca206d58b99b6d46d7816d4340d36d327b946d2c67c36d07e3fc6cd739f56c9a44756c911a636c9066906c6352d66c3aae25
  | 6, 16 => 0x7b370d257aa4dedb7aa259117a8400097a3223ef7a2ddffc7a205e4e79feb24f79fd4a7279dcfad579cbbf4879baccb2797bc0af794aeecc79283445791436eb79025e3078ef740f78eaae9c78ca4b8378c8c11178c0927c789a8bc1788e6d49788d0a7c7858574177e24b1b77c33c6177b8fdbf779a4025776f804177629181775fc391773da9087730f7cf76e3448f76d9592676c40d0276a6f2ed7697a14d76603bd6763d4b5e763d172c762b42507603b31c7601fb9d75f1962675ee1baa75e39846758349f8757b6326757b05b3755c5676754db8f9750bec8c74fd45bd74fb71a574dc2a3674c3104074a66fdd749da26373c1b73e738e49c9737d9e1e
  | 6, 17 => 0x82b5cbb582b2b9ec82b1758082b13dda82aa407e8256b78f82435bd381f8d22381f7e2f181ebdfc581e4888481e036f781759f608115ff0681029ce380e153bc80d625bd80bfad44809fa5f5808bda1d806be23c804b21bb80411986802683fb8011cfdf7ff2d4817fd3419d7f960c2f7f8d50a47f8ce1837f8ac7d57f4fc0ba7f4005a57f199e6d7ee97d907eada4507e916e407e6c50b17e685c9b7e509ae17e3a3fee7e30c5427e2258b27dfc55fd7df821b07de4a6ad7dc90b447dc42c327d7629697d36d36a7d24f7ed7d1381c27cef36237cd8f4837cd6dda47cb2d9547c948efd7c882c217c7b64437c711db67c696c817c0ef23a7bfcb2317bf27f6e
  | 6, 18 => 0x8921a23c88b86f8e88a54dd58884cad2887b31b58865b8ed88659a438847cad2883bcfd1882bd40887cd5cdf87c70bbc878245b7876e7b37875f26c0875c9fc4872a8f31871a62ca870e083b86ee53f286b25e3c867d37978654e000864adbad863c4b93861b183485e4d3c685d6baf385d58be585d23bc385c92b7c85bfb1f985add12885a6dfa2859f625c8587a68e8513690484f91ec584d5fc8384c0651184bd147584a4658f8478f1b3846d7b4d846abfbb8459391a842e3c7183d3186083cd53da83bd106a83ae8fff83a5c4918398f88d836edaab8352e15f83441bde833ea177833ccb08832abff282f9f87c82e5648582cb632782c6d54c82c5e5ca
  | 6, 19 => 0x9183b672917604069156398190f4a3c290dff35d90df4fc790aa6d4790a217fc9093fc129075970e90681ab090583bbe90571a8c90539ba68ffae1398fe5622c8fc3eaba8f7a8c0f8f7401858f5b1dec8f4951688f4780bc8f444d668eed27798ed6d17a8ec756b68ebfe1518eaf431b8e5e1cd88e24c11f8dd4abe98dd142508dc931968db529bc8d87724e8d7d9de38d69dee88d68c8a58d5331338cd781548c88fafd8c88bcd78c6e553a8c6cdaab8c6aa49d8c38497f8c22ca0a8bce3e3c8b4465568b2a03508b05d7708af03ffe8ae92c2b8ad473e48acaaaa68a71e7b58a3e9f4289e0fe6889bdc50d89b7e9ab89b1ba2b89affc2a899ab1318950959a
  | 6, 20 => 0x98f8281698f4454498bb67c198b14ff398905bad987ac43b98594b8498465a7d982a006097f66f0a97eb23e5977a19f697707cc79758a7fa972b49bc970ee7459702e51d96f8976096da11df96a22b229698181c961a90139618f2c79601fc7395f2c4f6957a51329569885d956870619557d9409551033e9545b3bd949861fc94783cb294649efa945f04c8945ed8439450cd3a944c28d9944b4dba9432c46194281a86940a0bbf93b3fbd89397c63e93957d8f938889679387f3139352764a93245ae9930eec5892e3794a9281748592808503926bfbbd926bdd1392689a9e923b4d43921916fa9211fbaf91fa32b591e49b4391e28ad091c45f6691a67efe
  | 6, 21 => 0x9fb2a57e9f99ae619f90bdbe9f8abb5c9f76276a9f5d440c9f5933989f1ada149f15bd259ebdaad29eb5cfe19eaceaa39e96ae629e7e13369e7a808a9e687bc49e306dd19e2917319e14409d9dd25b2f9d704a089d6fc8f59d5ddd8e9d07c8ca9ce920829cd698a49cd3274e9cbc28c69cb62c479c79a0d59c64f7779c4fe18a9c3e1d799bc3e51d9bbafde49b9f49039b8533f89b5d5b049b4b42c99b41a0529b3834b99b293cdd9b1a84369b0c8a479ad845e29ad0eb389acf7e069ac0ecaf9aad46d89a9475c89a91fdfd9a8472b59a6137be9a2c86ee9a17e62499f75bf799f1054a99ef3a12996c31919955506a994aa4de9941429c993e4bf0993d5a91
  | 6, 22 => 0xa655c5eaa6402e78a638e3bca63840f7a60e9a5ba5f5aa35a5f1f7dda5f068aaa5d39200a5bcd138a5b76883a5894032a5860be7a577015ea55a74b0a53f627da52d92a2a5037682a4deb38ea4713115a46cdf88a45e2542a41f11b2a41c0271a413ad02a4092c87a3c0adf6a3c03731a3a2a797a3711472a35f9fd5a3501cc8a33050cca2f6125ca2f2bc3fa2c27d31a28d75bea2875fbea2845312a2822732a25f8e54a258083ca252df2ba2134456a210f606a1dc694ba1ba51faa1550e8fa14762f5a138dcc6a137312ea107b81fa0c89a53a07a0ca7a074ef02a06b3019a0570c04a055b751a05598a7a04e9b4ba03036479ffcfb109ffcced99fc5028c
  | 6, 23 => 0xac9c265eac94b702ac4a9aa3ac44923cac37cd3bac16dbadac05f031abf5954babcfc589abc22377abb598f2abaa3e3eab954ab2ab857787ab78ae7eab759d1dab6ed3deab68a6f1ab6263abab326613ab31f666aaf14160aad92bafaacf6b57aabbbd70aab09c49aa67e611aa35f153aa0c4fd3aa08b27ea9f65c2ca9f38682a9e238aca994c2b6a95fc428a93f0c6fa90b9588a8f8eb29a8e18891a8bef6f2a8b72938a874c2f8a83ba401a7af5e17a7876473a780d10ba7769140a76714d6a76625afa74832bda7413c57a7402b2ea7352ac6a72b1c00a71550b8a6fe2c77a6dc7b81a6cf7934a6c6e40fa6b33699a69dbdd1a65cca5ba65bf3a2a659fc6b
  | 6, 24 => 0xb443ccb6b41533e3b4124c57b3487eb5b321bfb6b31d9618b3082e40b2f9fbd7b2e55436b23e9c82b22aedb1b2182d71b20295ffb1d4294db1be1eb7b1acf4cfb197cf92b18b9d34b184f7d2b17f4a1cb179608bb1110a61b0fce107b0c5f6c5b0c28d96b0b59da7b0b4d9f3b0b05f53b0a0e424b0954e0ab094842fb0819fafb075012cb04949e8b043c4f8b03a8612b025cf52b02599dbb010568ab01037e0aff18c23afc6c685af455a95af18d220af09b952af08c9d0aed641f4ae8500afae761a3eae445b3dae2ec3cbae1a46bfadfd30f1ade3b66aadd15b64ad89fd59ad84b975ad7b8afbad5e3b4dad4ee39fad0a27c7acf202e9accb47d3acb904a5
  | 6, 25 => 0xbbd01f29bbb39964bb9e01f2bb9df1ffbb77577ebb64dd77bb2cd60fbb1e73e5bb1d4f73bb1d02e4bb185cc9bb0ab1c1baffa6c3baca3eaabab9d668ba7213bfba44c94eba0da534b9f80dc2b9e573e4b9e31327b9cb3344b9540886b92ed3b3b8dffdc6b8a86948b840e948b8391510b7ed4b8fb7ec07ffb7cc6bbeb7c6f92db7b86075b7b29f24b7a2c903b78887c6b74203acb709cdf7b7055a36b6ca632db68a4ec4b6149ba4b6043ba0b5f32ca9b5ec19c2b5e121f4b5dd9537b5ca5f92b5c86647b5ac9716b5a724e5b587f407b5777071b53933beb51e74c3b50d2d94b4de47eeb4b3b0bbb4a9ac4fb4a888c2b4944b49b4909cdfb47eb3d7b47a33c7
  | 6, 26 => 0xc2f26ad5c2e50f28c2e24138c2db43dcc2d4eaadc2ac769ac2716e3fc25bd6cdc2278493c21fe8aec1b0f6e7c159d7f7c14dc08dc14a5b8ec107291bc0fcb5a1c0dda536c0c6fdd0c0a4473ec094a830c07d2ccfc0703ce0c05e8a35c05c9a54c0507792c013db1cc003e921bfd55884bfb89599bf8cf89ebf818b26bf3f03b7bf3a1c52bf2582a5bf176b9dbf05f1c6be4c855bbe4b7f02be251f1ebde87088bde7287ebdd1f6bdbda88b5bbda72cc7bd8bd2cabd50df20bd336f56bd1e8435bd17e8e6bd0ea93fbd08b85bbcf785dabcf374e6bcec778abcdfff23bcb92f7fbca2df68bc82cd3abc811ed7bc75785abc73d320bc254964bbfb204bbbd74d6f
  | 6, 27 => 0xc8f46d55c8e972ecc8e55ee7c8d75c1bc8d6c0e0c8bbf4f9c8aeb713c8816e5ec861adecc84c47b9c849b849c81835dbc813795cc7fde1eac7f3b449c7af48afc7af3e81c79bd259c719b06ec6ef3d96c6e5a80bc6cedb9cc6afe9e5c6656fcec660faa0c63b577dc606effbc5e4f8b0c5de68a4c5d17f93c5c79f05c5b5328bc5a0bc33c59c8622c596c768c5938cacc5812ff6c57a8edcc56ca22bc54f379bc535ef32c52444d2c4f8b4ddc4e4b0cdc4b30d0ac49133a3c462f2bcc4573584c44b3c18c444b9b7c436a1f0c4300942c3eeda54c3de076dc3d57869c3b221dbc386462ec364b02dc35112d8c33d36f0c33b7b66c30cd672c2faa69ac2f7d8aa
  | 6, 28 => 0xd162ea85d15bca1bd1252fefd123383dd1132a8ad102c2cfd0ef8261d0d63964d0d468d1d0747275d069b8bfd05baf94d04f4769cfe7f674cf3c2a5fcec98ebace989f5cce7d85b8ce64c7f7ce1e4839ce0245aecdfd96b0cda837f7cd6f5d7ccd380d04cd1aeffcccf475fcccefe047ccae141fcc989b57cc81bb53cc5fb16fcc5a1f5acc0328d4cbf33513cbe336d4cbd0e412cbcd9f62cb9f27a7cb8316cbcb6d6a53cb674dedcb5c7530cb54035dcb50eaf2cb386321cb22dceecb0d457ccb078697caf4afa6caccc18dcaaf166ccaae8294caa5f5ceca8ab1a8ca8192a9ca6bfb37ca6a4f5aca0f04f8c9e8c5f0c9c0b707c92249cbc8fd91fbc8fc2275
  | 6, 29 => 0xd7ecf578d7d1e3bed7badf23d7b0afd5d7a547b1d7a3211ed794942dd7884408d775e161d75cce08d72b0c30d70c055fd703b256d6f7dcf9d6f41cafd6e9ac51d6c76f17d6859cf8d66b51c5d643a811d62b9a69d61a96fad6169237d5ff7197d4fdb7d2d49a26f2d48eede0d48aae64d46eea8cd459d9bfd42d2643d40ce887d3dfdfebd3ca4879d3bb1c89d38a77c7d36e230ad36cc114d36aaea6d33f3190d31faac6d312589bd301a9bdd3011eefd2ce36d3d2b277e3d2a19f05d29cff1bd29ce071d290528dd28c9502d25e0e47d24a7355d24421bfd2422f7ad234dbe3d2154cb0d1ffb53ed1fba9c4d1d895e8d1d6cc77d1d0a598d19883dbd1678902
  | 6, 30 => 0xe0d380e5e07e4a0ce0580566e047c9dbe03b2f70e03b15bddfc94eaadfaf0a59dfa97178df9b51d0df771945df580298df5374bddf332520df0a453fde59eb53de47b8f6de2e8b88de2b48bdde0a3a45ddfb9ed0ddeb9cccddb835e9ddb20669dda50ec5dd9afd6fdd990b7add780f48dd5061ecdd2e1100dd0e191fdcfa7693dcf881addcd8bc5fdcaa4c93dc8c2deedc3dba35dc0f5572dc078996dc02d297db8b834bdb70220adb6c606cdae18d5dda5e0d86da537008da499a3bd9fc28ebd9c9a431d9b42b69d92de8d4d90a4097d8fdbd27d8e398f2d8d3c869d8af0c8ed88ea7e8d8876c2bd87318dbd849e9c4d820d1f0d802b9b6d801cf71d7ed2244
  | 6, 31 => 0xe87f09b8e8423647e83d2b9ce83816a5e833c792e7f1df9ce78f866be788c630e74c5ed3e6c6a498e6bd83fde689cb6ce683354be641985ce63eca6ce5f59271e5c296c6e5b86001e5b06b86e59f57d4e598f35be597b23ee5874f2be572c578e571b7b9e55cd9d3e546899ce53d9b2ce50a45ebe50916fee507d126e4e2f30fe4d0671ae4cca81ee4b7ebd3e4ad2275e49990a6e46836a8e4162ea8e405556de3bdc9cfe35187d1e3451700e33301d0e32f9e38e32e73f5e321e133e3120e08e2ee1332e2da49ffe2cd9d63e29091b2e28233c5e24d6482e22db94ce21c3aa4e1ed13dae1bf96cce1933521e1629bf4e1577351e12b4448e1091038e0e91857
  | 6, 32 => 0xf054d6b3f02f1c02f0026914eff505e1efeea7d8efee5f03efd04255ef9cf205ef6dd6b2ef3abcb0ef370ff6ef0e13f6eec5c5cbeec1b166ee8fd165ee86d226ee69ceb0ee681411ee4b6999ee484ac1ee086729edd0674eedc88810ed7399e7ed559ca8ed3b2b25ed214f0ded1ce0b4ecf0a546eced23a8ecd78c36ec84bbd5ec696376ec469e9cec40473cec3031c9ebe840c3ebc46f2cebc154f4eb955f74eb82ec2beb735b7feb70c905eb6d7619eb60b92eea87845bea5e3483ea18acbfe9ff0eade9f56816e9eff5dce9cf6fdfe998859de989da91e957ad7ee945fffbe90050a8e8f85e2ae8ee5800e8e2d05ee8d06baee8b6f010e8b1101ce880ea3d
  | 6, 33 => 0xf8b79331f8abbd26f8a57719f88d4e8ff865492af8182449f813c818f7f7cad5f7de6ad3f7b39e94f777e805f73098f3f72fdda0f71b9671f70d7b72f6cbef38f6846db8f6782336f66aa5d1f6678070f636a42ff6209c0af61a9dc8f5f969a5f5bf0662f5916517f58341b2f582fd0ff5392904f51cfb1ef50128d5f48d1ed8f486283cf4289207f4170662f3eaeba1f3dcd4a4f371ed37f352e720f3521ca4f2ef1263f2ecd598f2e9132ef2e8eb5bf2e0340cf296c63cf26d34e9f261d15ef251f23cf219efbff20e2435f1e52944f1d2a76df1c8d2f0f1ba14d8f19d343af13b4365f1385405f118a607f0d3738cf0c3dec8f0c0b67ef08aef4df072e7f6
  | 6, 34 => 0xffe9bb3bffcd5bcdffbd290eff7150baff63f199ff62afe9ff628eccff36f524fee8feb7fed977edfe9bfe03fe695640fe46eaa6fe3526a8fe31d333fe22bd51fe1b79eefe182bdcfe0fd99afe08e54afdfb2e21fda55866fd37faa6fd1cb711fcf7cf8afcd77fedfcbdba03fc93b9f8fc564cc2fc23a1b0fc194883fbeef878fbcd3572fb8c5fccfb7ffb8ffb7bf42dfb7326b3fb67c3b2fb43fd17fb3bb51ffb2b683efad88e56fac1ce00fa407ab6f9ecece6f9b7b4c1f94828d2f934ac40f9124589f8f7fa56f8ce71c0f8c33da4f8baefe1
  | 7, 0 => 0xcfc97570cb26ec30cac3f430c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a37662809559fcd092efea209252d2c0916179c090f95ba08a9cc26089f33cb0889bb03086460ee084bb7c307fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b88000625450a05fd5b9805c16e2805963a690580a2f7053de0eb05314f570521868c0516515404d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f52740298d1d7027df79d025ceb71024753ff020c91750143c50101423917010f494e00fce9f100f5e29e00d2cec200bf5a2e00ab104000a9b6ee00472e260028900600276699
  | 7, 1 => 0x1e268b4a1dc4750a1d96888e1d919b581d2c03951ca116c71c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a3cac251a0381c218fbccf418723762184b8856184038d5173d374316be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea145da40e1426c87513d3d5aa13d2224a13bcccb013b45aae137a88fd13659f5c1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627105b00a6104edd5f0f1d4f220f13f97e0ee46b7e0ec8db060ec4739d0eaedc2b0e6bec110e239eb20df434990d8bff02
  | 7, 2 => 0x2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d0299997342962d87d29504b02293ab3902939234628f9ea3a28d748e828b66c2d28b1ed9b28a752cd2844556e280f9e2127f476ae27bd9fd727b687b82783a86726e9630d26d3559c26c4925a269d98d625f1c52f25d677f7253d100a2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c76841233e2fb2228477082264100421bd913e21929846216351582151742e20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fcdac661face0891e3e7291
  | 7, 3 => 0x39084ce838edb1c138ed936338d81a4f38a530ae3882791f3800e7bd37f376e3378b21f73747a33c3728610b3726a6e33686c9cc3635668a361062af35ee7aef35a0434c35847f2a354283933499b06f340c034a33efb1fa33cfe40333c9d70033c0338b33ab47e93380075e337bd49d335c07e333476ffd332af0ac33201ef3331a168c32f0feb832b9f64d328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342f3f17542e5ce8c32dfc90ef2dd3b0c72da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2b2bdc5c2ae93152
  | 7, 4 => 0x47b89e9c479702754769b0084745c130470a126f46e95f6c46e268c946aad186468a39f045ecefed45dd3277455ae2854554486c453eb0fa45315ed0452209ab44f5657844a77b0d443626984421c37643839dd5437ad2c443511705434afcaa4318d0d442d74538425fb333422a5d574203767241f7bc0441d1bbf6416bc30e4136a7ba40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43ef8d7bc3eb2b85e3e7195ec3e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b
  | 7, 5 => 0x5800af935795b1c456e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d53a382e3530589cf5283cb5c51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe9500fc61b5004196a4fed32064f161cee4eedba2b4ea184244e160cb64e0075444def34be4dbd02604d94237d4cf333df4ce293504c94ff0a4c7f67984c2c42b44c06b8254b4314be4a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194887870648509f2348476cbe47f8152347ce360e47cd49bb
  | 7, 6 => 0x65b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d863e39d6f63ce05fd62ec02f962c48a1a62a9da606222d9da61f8bec461e3275261ae995461959945617cb57a613ba46160f571d2608d6d446059882c6058469f60507374603a407f6018af03600317915fd341775fa7d13f5f8f9c1d5ee98ae25ecc520e5ea5d7675e75f30c5e6e6bde5e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675b446edc5acdc93c5ac0007d5ab5643b5a9fccc95a2630c3598009fc5965d6dd591f854a58f343c758c48c98584e7c46584c064f
  | 7, 7 => 0x7733446677255e1c77161f997634d98b75e3984675a50a60758f9198755c5676754f335c753e177d751d4ba073ca491a73c9d6b4734110bf7333f1ae7306f3a57235adef7220167d720dae277202970771c040997189da48717442d67147ddb070caec66709395f4704d82d870300dc96fbc80dc6f5bd5f76f2c12466f1dcb1d6e86f1a16e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716d1adc806bfca8066bdd55766bd916aa6b528ff76b51130e6b3d70826a7a24be6a108697698ccbd569312ed5685cfb286838204467e78b16672bcafc6710b3c0668268046645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f
  | 7, 8 => 0x868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b683cd53da83b40fc983af4c9683673d73831a15d582859975823479d081e3a36a81e036f781c9af7b81a360e5812502fb8115ff0680a0c4e6804e352d800c08e37f29db1a7ed86a567ec4ae837e6f39f97e6820437e584d187e26d7447d934e117d7db69f7d483bb77ce1ccf97cd795267cd087ee7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bf27f6e7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b9221793b0ec87925775678ed8fab78e5caf7788a0f2b78247a4177c869c377a4d5ec7778a69a
  | 7, 9 => 0x96f293b496dc2e2596d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c894281a8693dd017f93d864889387f3139306df0192f177299281748592808503926bdd139242e69f922d4f2d9224dfdb91a67efe917853b29167163a904ea41b901a8c90900c538b8f8d1c798f4780bc8eab8a668e2d73338dc45a808d69d10f8d5e72bd8d13ca228ca504ad8c2ce74c8c2983ba8bbdd7668b9539878b5ee6068b5e8acf8af4ea418a778e518a3e9f4289b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5887b31b5884a1a7e87d0b47b87a82f6b8786864c871e73af871cce66871a62ca86e89b8e
  | 7, 10 => 0xa592cf41a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3c0adf6a39bc60fa34c9010a33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea0da3fd3a08bd44aa06b3019a05598a7a04e9b4ba0451f0a9fa82ea49f58456f9f47bbb29f15bd259e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cec116c9cd679fa9cc9eb919cb62c479c296cd39c172ec79be0d8e19b1a84369afd85b69acb4d9c9ab8b7ce9a8478e99a2c86ee99eeea2499a208f7997ef51b997cdd4f9955506a9949cbf999330d2b992c389698eb3ddb98c0fff49847b04f983672d69831b2f197f66f0a978f8c239716e5d6
  | 7, 11 => 0xb5ac9716b5777071b5183c56b511a1d5b4b8b3c8b43a8cbdb4368c92b3f83c3eb3df80e7b32ec8b4b20d9da0b1ce9eb1b17e4e9cb1679528b151fdb6b0d55eebb025cf52b01eb719b010568ab01037e0afa94676af969bdaaf455a95aec04cbbae9f33ceae8500afae7dab5fae5d2921adeb8e97ade3b66aadbee75dad8192d2acfc9db3acfa5fb3ac4a050dabd1ce00abadfb45ab759d1dab083cc7aaca9169aab824efaaa2ac27aa62649baa5c6920a98c50e3a9578f43a9399454a9219e7ba9050f13a8f8eb29a835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea727e641a6efb4ada6b33699a66b02e7a65cca5ba659fc6ba60b22fda5d39200a5bbe715
  | 7, 12 => 0xc532d206c4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec39557abc32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc0703ce0c05c9a54c0162ac8c003e921bf569422be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc5d01e8bc434c84bc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10ba963ebeba4012e6ba26f742b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab7f033fdb78d1571b7760c77b756617ab74b3e38b74203acb6c4d658b665dce9b645ef01b6245d62b6149ba4
  | 7, 13 => 0xd37a265ed36cc114d3460116d2b277e3d29d4c98d29ce071d1fce127d1f178f1d1c02167d14559c6d0bfbff8d04f4769d04b8feecfcea77fcfab6502cf3c2a5fcf14380ccee2f620cec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccd974070cd5739facd44cd80ccae141fcc42b533cc35c40ccbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca5cc39cca472c2aca3c7572ca33a57dc927175ac9202378c8e972ecc880bef6c86faa3fc85a12cdc8261d77c81ab465c756012ec74e1866c74069bcc730abb0c71353fdc6d6c48fc6a6a991c5dfd410c5d77093c5c1d921c5906acac5622e4dc54f379bc54ce7a6c54bd80dc5475b0f
  | 7, 14 => 0xe27d7739e26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de08f6067e0655558df1e7feedeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd64d1eddd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd392c3c9
  | 7, 15 => 0xf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf066946ef050fcfcf002dfd9f0026914efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8ec8750edebfb57f7eafad8feeae4bbcbeaddbe6fea3a2400ea351cafea18acbfe9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee78db220e758e99fe6c6a498e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae56514f8e535fe94e4bbaa12e4716d0fe3ce87efe3b8f07de3b4f0e8e34b1fe9e3451700e334c597e2da49ff
  | 7, 16 => 0xfffb26d5ffe9bb3bffd2a1d6ffc22430ffbd0a64ff7b92f2ff63f199fea9ff6bfe6ceccffdf88911fd66995efd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb7bf42dfb75c936fb579f69fa9f5b04fa5861d4fa42ca62fa0a7bdbfa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf8baefe1f7f7cad5f7d55f41f78bea83f76d0a1af738a0e1f6a2d07af6782336f672b767f65560c0f62e76c6f5f969a5f529912bf50128d5f4f42780f4b826c9f48b452bf365d986f2efe03b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffffaaaa00000000ffff000000000000ff00ff00
  | 0, 2 => 0x55550000ffff0000555500005555000055550000000000005500000055000000505000005050000033330000333300000f0fffffffff00000f0f00000f0f
  | 0, 3 => 0xaa000000aa000000a0a00000a0a000005f5fffffffff00005f5f00005f5f000055ffffffffff000055ff000055ff00005555ffffffff0000555555555555
  | 0, 4 => 0xffff0000cccc0000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa00000000
  | 0, 5 => 0xffffffffffff0000ffffffff00000000ffff3333ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f0
  | 0, 6 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00555555005555550055005555555555005500550055005500330033333333330033003300330033000f000f000f000f
  | 0, 7 => 0xff00ff00cc00cc00ff00ff0000000000ff00f000ff00f000ff00aa00ff00aa00ff000000ff000000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc
  | 0, 8 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f0
  | 0, 9 => 0x303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff5fff00ff5fff00ff55ff00ffffff00ff55ff00ff55ff00ff0fff00ff0fff
  | 0, 10 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0555055505550555050555550505555505050505555555550505050505050505
  | 0, 11 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f00
  | 0, 12 => 0xf0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f
  | 0, 13 => 0x111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5fff0f0f5fff0f0f5f5f0f0fffff
  | 0, 14 => 0x330033003300330030303030303030302222aaaa2222aaaa22222222222222221515151515151515115511551155115511115555111155551111333311113333
  | 0, 15 => 0x33333333333300003333333333003300333333333030303033333333000000003333330033333300333330303333303033332222333322223333000033330000
  | 1, 0 => 0x33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc333333333f3f3f3f3333333333ff33ff333333333333ffff3333333333333333
  | 1, 1 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc3333aaaa3333aaaa3333777733337777
  | 1, 2 => 0x545454545454545450f050f050f050f050505050f0f0f0f050505050505050505050505000000000500050005000500044444444444444444444000044440000
  | 1, 3 => 0x555500005555000055550000000000005550555055505550554455445544554455005500ff00ff00550055005500550055005500000000005500000055000000
  | 1, 4 => 0x555555555500550055555555505050505555555544444444555555550000000055555500555555005555505055555050555544445555444455550000ffff0000
  | 1, 5 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 6 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 7 => 0x5f5f00005f5f00005f005f005f005f005a5a5a5a5a5a5a5a575757575757575755ff55ffffffffff55ff55ff55ff55ff55ff55ff0000000055ff000055ff0000
  | 1, 8 => 0x7777ffff7777ffff7777777777777777777700007777000066666666666666665fff5fff5fff5fff5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f00000000
  | 1, 9 => 0xa000a0000000000099999999999999998888aaaa8888aaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 10 => 0xa0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000a0a00000a0a00000a080a080a080a080a000a000a000a000
  | 1, 11 => 0xa0f0a0f0f0f0f0f0a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0ffffffffa0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 12 => 0xa8a8a8a800000000a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a888a888a888a888a800a800a800a800a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0ffa0ffa0ffa0ff
  | 1, 13 => 0xaa00aa00a000a000aa00aa0088008800aa00aa0000000000aa00a000aa00a000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888
  | 1, 14 => 0xaa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00ffffffffaa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000
  | 1, 15 => 0xaaa0a0a0aaa0a0a0aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55
  | 2, 0 => 0xaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0aa00aaa0aa00
  | 2, 1 => 0xaaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaaa000aaaaa000aaaa8888aaaa8888aaaa5555aaaa5555
  | 2, 2 => 0xaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000
  | 2, 3 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aa
  | 2, 4 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000
  | 2, 5 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 2, 6 => 0xaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbb
  | 2, 7 => 0xaaffaaff00ff00ffaaffaaff00000000aaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffff
  | 2, 8 => 0xaf0faf0faf0faf0faf00af00ff00ff00af00af00af00af00aeaeaeaeaeaeaeaeababababababababaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaaaaaaa
  | 2, 9 => 0xafffafffafffafffafafafafffffffffafafafafafafafafafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf00000000afafaaaaafafaaaaafaaafaaafaaafaa
  | 2, 10 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c08080c0c08080c0c00000c0c00000c000c000c000c000c0000000c0000000bbbbbbbbbbbbbbbbbbbbaaaabbbbaaaa
  | 2, 11 => 0xcc0ccc0ccc0ccc0ccc00cc00cc00cc00cc00cc0000000000cc008800cc008800cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0cc
  | 2, 12 => 0xcccc0000cccc0000cccc0000cc000000cccc0000c0c00000cccc0000c0000000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33
  | 2, 13 => 0xcccc8800cccc8800cccc8080cccc8080cccc5555cccc5555cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cccccc0000cccccccc
  | 2, 14 => 0xccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0c0c0c0c0ccccc000ccccc000ccccaaaaccccaaaacccc8888cccc8888cccc8888cccc0000cccc888800000000
  | 2, 15 => 0xccccccc0ccccccc0cccccc88cccccc88cccccc88cc00cc00cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc8c8ccccc8c8ccccc8c8c0c0c0c0
  | 3, 0 => 0xccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c08080ccccccccc0c00000ccccccccc000c000cccccccc88888888cccccccc33333333cccccccc00000000
  | 3, 1 => 0xccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc008800cccccccccc000000
  | 3, 2 => 0xcccccfcfcccccfcfccccccffccccccffccccccccffffffffcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00
  | 3, 3 => 0xccffccffccffccffccfcccfcccfcccfcccccffffccccffffccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccdddd
  | 3, 4 => 0xeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0dddddddddddddddddddddddd55555555dddd5555dddd5555cfcfcfcfcfcfcfcfcfcccfcccfcccfcc
  | 3, 5 => 0xeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00aa00ee00aa00ececececececececececececccccccccececa0a0ececa0a0ececa0a0cccc0000eaeaeaeaeaeaeaea
  | 3, 6 => 0xeeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eecceecceecceecceecceecccccccccceeccaa00eeccaa00eeccaa00cccc0000eeaaeeaaeeaaeeaa
  | 3, 7 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeeaaaaeeeeaaaaeeeeaaaacccc0000
  | 3, 8 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0f030f030f030f030f00ff00ff00ff00ff000f000f000f000f000f00000000000f000a000f000a000
  | 3, 9 => 0xf0f0a0a000000000f0f0a080f0f0a080f0f0a000f0f0a000f0f0a000f0f00000f0f05050f0f05050f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000
  | 3, 10 => 0xf0f0a0a0f0f0a000f0f0a0a0f0f08080f0f0a0a0f0f00000f0f0a0a0f0a0a0a0f0f0a0a0f000a000f0f0a0a0e0e0a0a0f0f0a0a0c0c08080f0f0a0a0a0a0a0a0
  | 3, 11 => 0xf0f0f000f0f00000f0f0f000f000f000f0f0e0e0f0f0e0e0f0f0e0e0c0c0c0c0f0f0c0c0f0f0c0c0f0f0a0f0f0f0a0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0a0a0
  | 3, 12 => 0xf0f0f0f0c0000000f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f0a0f000f000f0f0f000f0f0f000
  | 3, 13 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f000a000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0c000c000
  | 3, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 3, 15 => 0xf300f300f300f300f0fff0fff0fff0fff0fcf0fcf0fcf0fcf0f0fffff0f0fffff0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f3f3f3f3
  | 4, 0 => 0xfa00fa00fa00fa00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f3f3f3f3f3f3f3f3f3f3f3f333333333
  | 4, 1 => 0xfafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf0faf0faf0faf0faf0aa00faf0aa00faaafaaafaaafaaafaaaaaaafaaaaaaa
  | 4, 2 => 0xfcccfcccccccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaaaaafafaaaaa
  | 4, 3 => 0xfcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8fcfca8a8cccc8888fcfc0000fcfc0000fcfc0000cccc0000fcf0fcf0fcf0fcf0fcccfcccfcccfccc
  | 4, 4 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0cccc0000fcfcf0f000000000fcfcececfcfcececfcfcececcccccccc
  | 4, 5 => 0xff005500ff005500ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 4, 6 => 0xff00aa00f000a000ff00aa00ee00aa00ff00aa00cc008800ff00aa00aa00aa00ff00aa0000000000ff00a800ff00a800ff00a000ff00a000ff00a000ff000000
  | 4, 7 => 0xff00cc00ff00cc00ff00af00ff00af00ff00aa00ff00ff00ff00aa00ff00aa00ff00aa00ff00a000ff00aa00ff008800ff00aa00ff000000ff00aa00fa00aa00
  | 4, 8 => 0xff00fc00ff00fc00ff00fa00ff00fa00ff00fa00f000f000ff00f000ff00f000ff00f000ff000000ff00f000f000f000ff00ee00ff00ee00ff00ee00cc00cc00
  | 4, 9 => 0xff00ff00cc00cc00ff00ff00cc000000ff00ff00c000c000ff00ff00c0000000ff00ff00aa00aa00ff00ff0055005500ff00ff0000ff00ffff00ff0000000000
  | 4, 10 => 0xff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000a000ff00ff00f0000000ff00ff00ee00ee00
  | 4, 11 => 0xff00ff0fff00ff0fff00ff00ffffffffff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00
  | 4, 12 => 0xff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0fff0cff0cff0cff0cff00ffffff00ffffff00ff55ff00ff55
  | 4, 13 => 0xffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff55ff55ff55ff55
  | 4, 14 => 0xffcc0000cccc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaaaaaffaaaaaa
  | 4, 15 => 0xffccff0000000000ffcceeccffcceeccffcceeccccccccccffccccccffccccccffccccccccccccccffccaa88ffccaa88ffccaa88cccc8888ffcc0000ffcc0000
  | 5, 0 => 0xffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccff00cccc0000
  | 5, 1 => 0xfff0ff00fff0ff00fff0ff00ff00ff00fff0faf0fff0faf0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffee
  | 5, 2 => 0xfffc0000cccc0000fffafffafffafffafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ffa0fff0ffa0
  | 5, 3 => 0xffff0000aaaa0000ffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffcfffc00000000fffc0000fffc0000
  | 5, 4 => 0xffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000f0000000ffff0000eeee0000ffff0000cccc0000ffff0000cc000000ffff0000c0c00000
  | 5, 5 => 0xffff0000ffff3333ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000
  | 5, 6 => 0xffff555555555555ffff555500000000ffff5500ffff5500ffff5050ffff5050ffff3333ffff3333ffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffff
  | 5, 7 => 0xffffa000ffff0000ffffa00000000000ffff8888ffff8888ffff5f5fffff5f5fffff55ffffff55ffffff5555ffffffffffff5555ffff5555ffff5555ffff0000
  | 5, 8 => 0xffffaa0000000000ffffa8a8ffffa8a8ffffa8a800000000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0a0a0a0a0ffffa0a000000000ffffa000ffffa000
  | 5, 9 => 0xffffaaaa00000000ffffaaa0ffffaaa0ffffaaa000000000ffffaa88ffffaa88ffffaa8800000000ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00
  | 5, 10 => 0xffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaa
  | 5, 11 => 0xffffafaf00000000ffffaaffffffaaffffffaaff00000000ffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888
  | 5, 12 => 0xffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffafafffffafaf
  | 5, 13 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff00000000000ffffeeeeffffeeeeffffeeeecccccccc
  | 5, 14 => 0xffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffffafaf0f0f0f0fffffafa00000000
  | 5, 15 => 0xfffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaaff00ff00ffffffaa00000000ffffff00ffffff00
  | 6, 0 => 0xffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00005555ffffffff00000f0fffffffff000000ffffffffff00000000
  | 6, 1 => 0xffffffffc0000000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55ff55ffffffffff55555555
  | 6, 2 => 0xfffffffff000f000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000
  | 6, 3 => 0xffffffffff00ff00ffffffffff00aa00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f0a0a0fffffffff0f00000
  | 6, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x29c8f1f1645000a725a7d5b140029c8e5f55c5000a72397d5914002be8b5f5645000bd62d7619140029c969d559d000a965a73d914002c1969c9201000969d56442f4002c78b5f559d000b1e2d6446040029c959d8645000a725a7557140029c969d5645000a72397d4804
  | 4, 0, 1 => 0x29c75591109000a725a731914002be969f559d000bb23c725914002c1969c959d000b1e2d7d56f40029c969911a1000afa5a725914003008b5cd5bd000c02317256e40029c8e5d5645000a72397d56740029c8e591181000b065a725914b1e2d7d5912a54008e5f56442f4
  | 4, 0, 2 => 0x2c18c5c9645000a725a754804002a8921d4645000b05c9644424002c78b5f5201000b065a7256e4002a88cdf5645000b1e2d735914002a58f1e4645000969c96441d4b065a725913056c1969c9644a950022d7d59106d000a71f56444a4b1e2d7d5912e9400b1df56444d4
  | 4, 0, 3 => 0xc022d735674002a58e1e4645000c0231725674002c78b5f5645000a725a7d5a9400300a5dc24b1000b065a6446b4002a8921d8645000a72307d5914
  | 5, 0, 0 => 0x2ac94de46192c5b3eac969f5644a96002a8921f5645165002ecab23c7d5915002a8921f5644ed500000a725a75591400300ab25a644bd5002c9a725a7d591500300ab25a7d489500300ab23c781915002ac925f56452c5002cfab25a7b991500300a8a367d5915002cfab23c7d5725002ec969c95dd2c500315ab25a761805
  | 5, 0, 1 => 0x2cfab25a5c8605c02a4969f559d2c600300ab23c7c991500300ab25a75591500300ab2397d480500300a725a755915002f58b5f5644a95002f9ab25a761915002ac8f1f559c0d50029c7d567458425002ac8f1911800d500300ab23c7a991500300a8a5a76191500300ab25a644e25002ec969c96452c50029c969f56e1915
  | 5, 0, 2 => 0x2a293df56012c5002efb3e5a72591500300b022d7d5915c029ca39f559d2c6002cfab25a881f55002ec96a107259150029c959f54b080500300ab25a76591500300ab25a76198500300ab2567619150029c945f56452c5002c3a725a7d5915b1eac969f5644a96c02aca45c2644d0600300ab25a755715002cfab284969f55
  | 5, 0, 3 => 0x2ac969f55c8195b3eac8f1f5644a9600300ab23c7d57950029c969f1644d75002ddab25a7d5915002a5969e44b0805002c4969c96440d500300969d85c82a50029c939f559d2c5002cfaa25a7d5915002f58b5f5644d850025a791914b02c5002cfab25a7d57c500300911c95dd2c500300b2a2d7d567500300b2a2d644605
  | 5, 0, 4 => 0x300ab1da6444250025a725914b0115c229c969f559d2c6c02ac969f55912c600300ab23c789915a727f969f559d2c600300ab1d85c842500300ab23c7d567500300a723c7d567500300ab23c644605002cfab25a7d58a500300ab25a7356f50029c969f559d1e500300ab1f55c8495002e3969f559d165002a4921f56452c5
  | 5, 0, 5 => 0x300969f5645085b3eac969f559ca9600300ab25a7d4c450029c959f564516500300ab1c36452c500300ab25a7d4ce5c029c94df559d2c600300969cd6442a5002c4b065a725915002cfab2537d5915002ec911c96452c5002ac969d82000d5002d7a71f5644425002ea8b5f56452c5002cfab24f7d591500300ab25a871f55
  | 5, 0, 6 => 0x2ecb6e5a7259150029c7d5914b043500300ab25a755675002a5969e464516500300b125a72591500300ab25a73991500300ab27d8f1f5500300969d86742a50029c969f16352c500300ab25a7617e500300ab1cd644425002ec969c959d2c50029c969f56e1675002a8921f56452c500300ab25a760885002cfab25a761915
  | 5, 0, 7 => 0x2ac8f1f55c80d5002cfab1f564442500300a25c259d2c50029c9be5a7d5915002cfab2417d5915002a296a267d52c50029c959f5644f05002ac8e5f56440d50029c969f164528500300ab260761915002cfab25a644675002c7ab25a7d56f500300b9a3c7d5675002c78b5f5644f1500300ab1f54b08c5002cf969f56442a5
  | 5, 0, 8 => 0x300ab25a200675002cfab23c761915c029c969f55952c6002c7ab1f564442500300ab25a749915c02ac8f1f56449a60029c969f563528500000a72397d5914002f59c22d7d591500300911c959d2c5002f58b5f54b0805002cfab2577d5915002d1ab25a7d5805002c7969f56442a5002cf9b25a7d591500300ab25a760805
  | 5, 0, 9 => 0x300ab25a7d56d500300ab2397d591500300a72397d591500300ab2377d59150029c96a237d52c500300b0a5a72591500303ab25a76191500300ab23c89df5500300ab25a875575b06ac969f5644a9600300ab2327d591500323a725a7619150029c969df6452c5ab25a7d591458a4600300ab25a7608b500300ab23c59c605
  | 5, 0, 10 => 0x2cfab25a7616750029c959f56452c5002a2969f56011f50029c969ec6452c500300ab23c7d58e5002f58b5f5645135002cf8f1f5645075003008b5e05f12c500300ab23c7d5725002cfab25a77591500300ab1f564546500300b025a725915b3eac969f56449f600300ab25a7d5b15002cf8f1f56442a500300ab2397d5715
  | 5, 0, 11 => 0x300ab2317d480500300a96387d591500300ab23c7c591500300b125a725675002f58b5f564516500300ab23c8a557500300ab25a644df500300ab23c760805002ac969f56441d500300ab23c7d479500300a7e5a76191500300969f5644b3500300a5e5a7d52c5002a8921f559d2c5b06ac969f5644c16002a8921914b0605
  | 5, 0, 12 => 0x2cfab191180425002ea969c96452c5c02ac8f1f56449860029c969e96452c5003008f1f52002a5002a1921f56452c5002cf969f559d075c02ac8f1f5644b4600300ab25a751915002cf969f559c2a5002a5969e46452c5002cf969911802a500300ab23c6445a5b3eac969f55c8a96002dbaa2487d591500300ab23c7d5865
  | 5, 0, 13 => 0x2ac969d86440d500300ab28d70191500300ab23c7d58d500000b065a72591400300ab23c7d59d50029c8b5f5644ed500300ab1d8644495002ac969d864419500300be22d761915c02ca8b5f5644a96002cfab2467d591500300ab1914b06c50029c969f559caf50029c969f54588b500300b262d7d5915002cfab1f559c425
  | 5, 0, 14 => 0x3008b9f56452c5003007d5911242a5c02ac8f1f5644a9600300ab2867615e50025a7d5910a8195002a87d5914b047500300b025a7d56750029c7c5914b042500300969f54b08a500300ab23c7b9915002ec969c96450b5c02ac969d8644c66c02ac969cd644ba60029c969f5755915a7283969f559d2c600300ab2387d5915
  | 5, 0, 15 => 0x3007d5914b04c500300ab25a76177500300ab2367d591500300ab2397d567500300ab23964460500300ab23a7d5915002ac7d591108195002c1ab25a761915002567d5914b02f5002f0ab23c7d5915002ac9699119c0d5c02aca45c259d2c600300b065a72591500300a965a761915ab25a7d567458a4600300761911082a5
  | 5, 1, 0 => 0x2d5ab2487d591500300bbe3c7259150029c969f1644f1500300ab25a761915002cf969f56d591500300ab239755915002c1969f56442a500300ab25a7607850029c959f559d2c50029c959914b0605002a5969e4644d45002c1ab25a7d56e5002cfa8a5a7d591500300ab2848f1f5500300ab23c5c860500300969f55cc2a5
  | 5, 1, 1 => 0x2cfab25a761725002a5969e459d2c5002ac969f56441b5002cfab25a7d5985002dba72567d591500300aa23c7d5915002ac969f54b0845c02ac969d5644a96002cfab2567d5915002e7ab23c7d5915002f58b5f56452c5b1eac969f5644ba600300ab23c7d57c5002ac8f1d86440d5002c1ab1f56444250025a7d5914b02e5
  | 5, 1, 2 => 0xc025a7d5674b0c56a725a7d591458a060029c969f5644175002f58b5e06452c50023c7d5910a80d500300ab23c7d58a5c029c909f559d2c60029c969e959d2c5ab25a7d5914589e6c029c969f569567600300ab25a64467500300ab25a644685002ecab25a761915002ac8c5f56440d500300969ca6452c5002d4a965a791915
  | 5, 1, 3 => 0x29c969f55c51650029c90df56452c50029f969f559d16500300ab23c7d56f500300ab23c761915c02ac8f1f559ca96002cfab1f55c8425002c1ab2317d5915002cfab25a7ed915002ac8f1f56440a5002cf969f55c9075002ac969d859c0d5002cf969f55c82a50031aab23c791915002dba965a79191500300b2a2d7d56f5
  | 5, 1, 4 => 0x300ab25a73480500300ab23c644675002cfab25a7d57e5b3eac969f5644a46003008f1f56442a5002a8921ee6452c5002cfab25a7d488500300ab279969f5500300ab25a74d91500300ab244761915c02a4969f55912c6002ac93dea6012c500300ab2317d5915002c7ab25a73591500300ab294701915002d7a725a7d4805
  | 5, 1, 5 => 0x22d7d5914b00f5c02c4969c9644a96002d0a725a7c591500300ab231725915002ac921ee6292c500300ab25a76167500300a725a76167500300b222d7d591500300ab25a745915002cf969f56742a500300ab23c7b5915aa2487d5914b0a96b3eac969d8644a96002ac969f5644ae500300ab25a76179500300ab29a7092c5
  | 5, 1, 6 => 0x2cbab25a7d591500300ab22d73591500300ab2357d591500300b29f56444d5002a596a277912c500300ab25a59c675002cfab25a7d4805002a8a12487d52c50029c969f1644a9500300b0e5a725915002cfab2607d59150029c969f56d9675002f58b5f559d2c5002f58b5914b0605002a2a0e5a7d52c500300ab23b7d5915
  | 5, 1, 7 => 0x300ab290701915002cfab25a7d48b500300ab23c77591500300b9a5a761675c02ac8f1f56449f600300ab1d5644425002c7ab25a7d48050029c969f1644d85002a2969f560116500300ab1d86443c50029c959f16452c500300969d56442a500300ab25a731915002ec725914b0425002f5b6e2d7d5915c02c4969c9644c16
  | 5, 1, 8 => 0x300ab2317d567500300ab231644605c02ac8e5f5644a96c02ac929f5644f16002ec969c9644f150029c959f56352c5002c796a2d7d5915002e7ab25a7d5725002a5969e46192c5002ac969d85c80d50029c969f559d16500300ab28a7099150029c969f559ced500300ab23c761675002a8921f56292c5002f5ab23c7d5915
  | 5, 1, 9 => 0x2e8ab25a7d5705002cf969d86442a5a965a791914b0a9600300ab25a89dd85002c1969f5725915002ac969cd6440d50029c959f564528500300afe5a7d5915002ddab1f5644425002cfab23c7d4805002c7ab22d7d591500300ab23e7d5915003008f1f559c2a5003008f1911802a5c02ac8f1f55c8a960029c969d5645165
  | 5, 1, 10 => 0x2d7a725a7d5915002c78b5f56452c5002cfab25a77191500300ab25a760795002cfab1d8644425002cfab1f564449500300ab25a76991500300b125a7256e5002f8b3e2d7d5915c02ca8b5f5644ba60031fab2337d591500300ab25a7618e5002cfab25a200605002cf969d8645075002d3ab25a79191500300ab25a761725
  | 5, 1, 11 => 0xc02ac969d8644b46002ec969914b06b500300ab2417d5725c02ac969e859d2c6002cfab2867d55e50029c969f14b080500300ab25a76186500300ab25a5c8675b3eac969f56449e600300b11c96444250025a7d5674582f50029c969914b0615b3eac969f5644c66002aca725a75591500315ab23c7d5805002d7a725a7d5715
  | 5, 1, 12 => 0x300ab1f520049500300aa25a75191500300ab25a5652c5002ac969f5200195002a4969e46452c50029c969674586050029ca025a7d52c50029c96a0f7d5915002a5969914b065500300a8a3c7d591500300ab1f56444a500300969d82002a5c3eac969f559d2c6002cfa965a7d591500300ab25a735915002cf7d5911082a5
  | 5, 1, 13 => 0x300ab23c76172500300ab25a7618550029c969d56452c5002cfab25a7d478500300ab23c7d59850029d969f56452c500300ab25a7618d500300ab25a7619d5002cfab25a7d5775002a8921f5644f1500300ab25a644695002c1969c9644d850029c969c9644d45002f9ab23c7d591500300ab1d820042500300ab1f55812c5
  | 5, 1, 14 => 0x2f0ab25a761915002a594de46452c5002c1ab25a7d4805003008e5f56442a500300a61c26452c5002ac7d5914b0465c02ac969d8644a96c029c969f574167600300b2a2d735915002a2969ea6012c5002ac969f56052c5002ec969c9644a95002cfab25a7d571500300b1231725915002cfab25a7d591500300ab23e644605
  | 5, 1, 15 => 0x2cfab294709915002ec969c9644d8500300ab284969d8500300ab23c735915002ec969c96450e500300ab23c7ed915002cdab25a7d5915002c7ab25a7d5915002d7969f56442f5c029e969f559d2c6002ac8f5f56440d5002cfab25a78191500300ab25a7757250029c969f164516500300ab27e7d55c5003008f1f55c82a5
  | 5, 2, 0 => 0x29c8e5f5645165002a0969e46452c50029c969f56351650029c969f559cd4500300ab25a7617c5002cfab25a7c9915002ac8f1f52000d5002487d5914b02b5002d7a725a7d5675002d7a725a644605002cfab2407d5915002dfab25a7d591500300ab25a881d85002cfab25a7a9915c029ca51c259d2c6c02ac7d5913c49a6
  | 5, 2, 1 => 0xc02ac8f1d8644a96002ac969f56451b500300ab25a75d915c029c969f576167600300ab23c7d57e5002f58b5f55f12c5c029c96a1a7d52c600300ab25a73567500300ab23c7d4885002cfab23c7d5915002a5791914b042500300ab252761915002cab1e2d7d5915002d7a725a75591500300aa25a761915002e7ab25a761915
  | 5, 2, 2 => 0xc02ac96967360946002ac761911080d5002ac7d5911240d5c02ac8c5f5644a96002f1ab25a73d915002cfab2447d59150029c959f5644f1500300ab23d7d591500300ab25a4b08e500300b2a2d7d480500300ab25a7599150025a761910a80d500300ab25a7618a500300b125a6446b5002f58b5f5645105003008f1f56742a5
  | 5, 2, 3 => 0xab29ca45c26452c6c02ac969d859ca96002a5969e4644f15c02ac931f559d2c600300ab23c7d4805002a8921f5644a95002cfab25a789915002cfab25a7d5675002cfa725a7d5675002cfab25a6446050029c96a397d591500300ab253761915002cfab25a7d5795002c7ab23c7d5915002ac969d86440a500300ab24f761915
  | 5, 2, 4 => 0xa725a7d567458af600300ab23c7d48b5002a8921f5644d8500300969d86442a500319ab25a73d91500300ab25a7616e5c022d7d5913c4b860029c969f16452c5002c7ab25a7d5675002c7ab25a644605002cfab25a755915002aca72397d5915c02ac969e759d2c6c02ac7d5913c49860031fab248761915c02ac8c5f5644c16
  | 5, 2, 5 => 0x300ab25a885555002cfab25a7d57850031aab25a73d91500300ab1d8644425002dfab25a644605002cfab1f56443c500300ab1f564449500303ab23c7d5915002cfab27d969f5500300969914b06a5c02ac7d5673c49a6002a8921f5645255002ac969f564419500300ab24176191500323a723c7d5915002ec969c94b0805
  | 5, 2, 6 => 0xa725a7d567458a9600300ab19119c42500300ab25a7d573500300a7e3c7d591500300ab2307d5915002cf96a0c7d5915002cfab23c7d5675002cfab23c644605002aca0e5a7a92c500300a8a5a74991500300ab2577619150029c8e5f56452c5c02ac969f5644b36003009699119c2a500300ab25a754805002e6b3e5a7d5675
  | 5, 2, 7 => 0x2c1ab25a7259150025a7c5914b02f5002f5ab25a761915002f58b5f5644f150029c959f5644a95002cfab25a59c605c02ac969d86449f6003008f1d86442a500300969f55ad2c5002ec969c964516500300ab231761915002d0a72567d5915002a5969e45952c5002ca8b5f56440d5002c1ab25a7d591500300ab1f5644f85
  | 5, 2, 8 => 0x2a5969e4644a95002cfab25a7d5725c02ac8f1f5644c66002faab2337d5915003008b5f56441a5002ac93e267d52c5002ac8f1f56440d5002f57d5914b04d5003008c5f56442a500300ab27a7d55e5002cfab2457d5915002cfab25a89df5500300ab2317d56e5002aca65c26452c5002ac8f1f564419500300ab23c200605
  | 5, 2, 9 => 0x2ac969914b064500300ab1f5644b75002cfab25a785915002a8921f54b080500300a963c7d5915002cfab25a760805002d6aa2487d59150031eab2337d5915002cfab25a7d47950029c959f5644d8500300969d859c2a5002beab25a7d5915c02ac969d85c8a96002d7a72397d5915002cfab25a7d58e50029c969f159d2c5
  | 5, 2, 10 => 0x29c939f56452c5002cfab25a7d586500300b125a72480500300ab246761915002c1969c96452c5003008b5e059d2c5002dba725a7c591500300ab1d859c425002cfab25a7c591500300ab1f559c49500300ab19118049500000b1e2d7d591400300b2a2d7d5915002cfab25a8a5575002ac969f559c195002ac96991180195
  | 5, 2, 11 => 0x2cfab1f5200425002cfab25a7d57d500300ab23c7d591500300b1e2d7d5915002c5ab25a7d591500300ab25a7d5a95002ac969d56440d500300ab23c7d4785c02ac969cd644a9600300ab1f56444b5002cf969f52002a500300ab23c7d5895002a5969e4644d85b3eac969f5644b4600300ab23c7d5775002cfab25a6445a5
  | 5, 2, 12 => 0x29c969f559d285002cfab2397d591500300969c96441c5002a5969e4645225002cfab25a7d58d5002c1ab25a7d5675002c1ab25a644605002ac969d96440d5002cfab25a7d59d5002a8921f55992c5002ac969e56452c5
  | 6, 0, 0 => 0x300ab25a5a92c181b00ab25a644d82a494700300b6e5a7d507201b00ab25a7d5914b070700300ab2707d5913c5800c02ac969f5644ef6c029c96a257d5674b1c00ab25a7d5914b00a600300ab24f7d5914b1b00ab2447d5914b0a97002ac7d5914b042035800b42cfab25a7d5916002cfab25a7d5c9645800c02ac8fdf5644f1600300b6e5a7d4800a9800c02ac969f5645216
  | 6, 0, 1 => 0x300b6eac7d480109800ac25a7d5674b00d6002cfab25a7d5912a5800c02ac969ee59d2c6c02ac969f5645412a5c00bd6ac969f5645166c02ac96a267d5674b1c00c02ac969f56451e6c029c969f5725674b1c00c02ac94df56452c6c02ac969f56451627dc00c3aac969f545880600300a19f55792c0a9800c02ac969f564503600300ab25a835f5645800c025a7d5b959c2a6
  | 6, 0, 2 => 0xc029c969f559d2c2a5c00c02ac7d5b959c42600300bda2d7d5914b1b00ab25a7d591350c1700300b6eac969f5675800c02ac969f5645046c029c969f559d544b1f00a722d7d5c26452c700300ab25a7d5912f9800c02ac8f2337d591600304ab25a7d591459800c02f2ab23c7d591600000bb25a725914b1400c02a0969f56452c6c02ac969f56452c271c00c02ac969f52bc806
  | 6, 0, 3 => 0x2cfab294969f5645800c02ac969f56453b600300a95f56452c109800c02ac8f1f579191600319c02ac969d8645800c7eac921f56452c600300ab25a8f1d8645800c02ac969f559d28600300ab25a7d591511800c02ac969f54b057600300ab25a64528181800c025a7d59d2a42a600300ab25a7d56f4b1800c02ac969d86452c600300b6eac969f5635b00ab25a7d5674b0a97
  | 6, 0, 4 => 0x300ab25a3c480181800c02b9ab25a7d56c600300b6eac969ee645800c02e6ab25a761916c029ca525a7d5674b1c00c02ac969f564518600300ab25a7d5914f5800c025a7d5914b029600300b6eac8f1f55c9800ab25a7d4d82000d600300ab25a85df54b1800969f56442a0840d6c02ac96991360c1251c00c025a7d5774b02a600300ab25a7d59c4b1800c02ac96991520606
  | 6, 0, 5 => 0x300969f559d160a9800c025a7d52c1e02a60030096991458600a9b00b6eac969f5644a9700300ab25a7d56e4b1800c02f8ab25a76191600300ab25a7d591055b00b3eac969f5644a97c02caab25a7d5912a5c00c02ac96a317d591600300969f5644ba0a9800c02f88b5f5644f1600300ab25a7d59153d80000300ab25a75591500300b26ac969f5645800c02c4969f5644d26
  | 6, 0, 6 => 0x30096a15644d80a9800c025a8f1f56442a6002cfab25a7d591361800c6b00ab25a76191600300bbe44725914b1800c02ac969f56dd91600300969f56452c0a9800ab29c969f5645166002ac969f5644f1035800c02aca125a4b060600300ab1f55dd2c109800c02ac969ea6012c6002aca725a7d5913b5800c02d0ab25a7d480600300bb25a725914b1800c02ac969f56e1916
  | 6, 0, 7 => 0x300ab25a7d4a9201b00ab25a7d5913c4c6700300ab2417d5914b1800c02ac7d5912e842600300ab28b969914b1800c02ac8f1f570191600300be1f56452c135800c02ac969f5645456c02ac96a227d5674b1c00bc2dbab25a7d5916c02ac969f5644d8291c00c02ac969eb6452c6002ac969f55a12c035800c02ac969914b067600300ab1f5645410d9800c02ac93dea6452c6
  | 6, 0, 8 => 0x300ab25a57d2c181800c02ac7d5914b0426002ac9d5f5644f1035800c02ac969f5644bb600300b62ac969f5645b00ab1f5644f12a49a700300ab29470991411800ab25a7d5912680d600300ab25a841d8645800c025a7d59d3602a600300ab1f559d16109800c02ac7d52c1e042600300ab19145860109800c02ac969f56453a600300a8a5a7d52c201800be2f58b5f56452c6
  | 6, 0, 9 => 0x3007d5913c4420a9b00ab25a7d5913c404700300ab25a7d5934b1800c02b9969f56449f600300bbe5a725674b1800c02ac9b65a7d591600300ab25a7d591385800c02aca19f5578f1600300ab215644d8109b00ab25a7d591340ba700300ab23c7d591109b00ab25a7d5914b0ad700300969f5644940a9800c56aca0e5a7d52c6c02c4ab25a7d5912a5c00c02ac969f569d916
  | 6, 0, 10 => 0x300ab25a7d48b1d5b00ab25a7d5914b0a1700300ab2627d5914b1800c02ac8f1f564507600300ac25a7d5674b1800c02e2969f559d2c600300969e06452c0a9800c02ccab25a7d591600300ab2517d5914b1800c02c3ab25a7d591600300a965a7d5913c5800c02ac9697c4b060600300ab23c7d591059800c02ac8f1f56442a600300b6eaca125a7d5800c02dbab25a5c8606
  | 6, 0, 11 => 0x300ab264969f54b1800c02ac7d59125042600300ab2617d5913c5800c6aac969e4644d4600300ab25f7d5914b1800c02b2969914b059600300aa25a7d5674b1b00ab25a7d59145891700300aa25a6452c181800c02ac969f5644556002b9ab25a7d591035800c02ac969f5534806002ec969f56452c0a9b00ab25a7d5914b0a87c02ac969f559d2c31dc00c02ac9c5f5644f16
  | 6, 0, 12 => 0x300ab2487b9914b1800c02ac969f5644cd600300ab25a7d50e201800c025a841f56442a6c02ac969f56452c2f1f00ab25a7d5914b051700300ab25a7d591249800c02ac969f530480600323b429c969f5645800c02ac8f1f5644cc600300ab2567d52c201800b3eac969f564460600300ab22d7d5673c5800c02ac8b5913c460600300ab1f5644de109800c02ac95df56452c6
  | 6, 0, 13 => 0x308ab25a7d591291800c02ac969f536080600300969f56442a085800bb2ac7d5914b042600000c02ac8f1f559d400c02ac969f55dcf1600000c02ac8f191181400c02ac969f52a48b6c02c4ab25a7d591305c00c02ac969f5644dc600300ab1f56452c0f5800c0294709914b02a600300bbedb969c9645800c02ac7d591374426c02b7ab25a7d5914b1c00c02ac781914b0426
  | 6, 0, 14 => 0x318a725a7d5914b1800b9edbab25a7d591600300ab25a89dc24b1800c02ac9adf5644f160025a7d5674b02a035800969914b0600a80d600300969ea6452c0a9800c02ac9698a4b060600300ab25a7d59143d800c02ac969f5644d160030bab25a7d591459800c02ac969f55ed2c600300b6eac969f55f1800c02ac8f1d86452c600323a725a7d5912a5800b6eac969d86440d6
  | 6, 0, 15 => 0x300ab25a7d5913c5800c02a1969f56452c600300ab1f564442085800ab25a7d5914cc0d60031aab25a791674b1aaca7291969f56452c700300ab25a7d4f11e1800c02ac7d5914fc426002ac7d59150442035800c02ac939f559d2c600315ab25a7d580459800c02ac969f549480600300b6ea8969f5645800c02ac841f5644426002ac969f564535035b00ab248791c26452c7
  | 6, 1, 0 => 0x2ac969f56451f035800c02ac969f5644d5600300ab25a7d5914dd800c02ac969f55a12c600300ab24f7d5674b1800c02ac93d914b0606002ac7d5674b042035800ab1914b0601080d60030ec02ac969d8645800c02ac7a9914b042600300ab25a7c59135d800a725a7d5f16452c600300ab2317d5914b1800c02ac969d86f991600300ab25a7d567059800c02ac96991180166
  | 6, 1, 1 => 0x2dcab25a7d591035b00ab25a7d5914b09f700300ab25a7d591295800c8e9c959f56452c6003008f1f56452c0a9800b6e5a7d5910a80d6c02ac9fe5a7d5674b1c00c02dbab25a7d58a600300ab25a7d5913b1800c02ac969f559d1e600300969f5761910a9800c02ac969f548880600300ab2537d5674b1800c02ac94d914b0606c02ac969f5644ed2e9f00b6eac8f1f5644a97
  | 6, 1, 2 => 0xb3eac969d8645400c02ac969f53608b600300b5e5a7d59141d800c02a6969f56452c6002f5ab25a7d5914b1b08c02ac969f559d2c7002db969f564507035800c02a2969f564516600300ab25a84591361800c02ac969d864467600300ab25a775914b1800c02ac9d5f5644f1600300ab2597d5914b1800c02ac969c936080600300b5e5a7d5910a9800c02ac969f56449a6
  | 6, 1, 3 => 0x2dbab1f564442035800c02ac96991510606002ac969f5645160bd800c02ac969f56451c600300ab25a781913c5800c02ac7d5d864442600300ab25a761674b1800c02ac969f56792c600323a725a7d591361800c025a7d5913502a60031ab6eac969e4645800c02ac969f559d04600300ab25a64504181800c02ac969f36452c600300ab23c7d591571800002a8921f56452c5
  | 6, 1, 4 => 0x300ab25a7d591541800c02ac96a4876191600300ae6ac969f5645800bb2ac969f5644f1600300ab25a7d52c0c9800c02d7ab1f564442600300ab25a7d56c2a5800b3eac96a2d7d59160031fab2487d5674b1800c02ac969f5644fc6002dbab25a7d591029800c7eac921914b060600300b6eac93df5645b00ab29c96a1e7d52c700300ab25a7d5501e1800ab25a7d5912bc0d6
  | 6, 1, 5 => 0x300ab25a7d591275800ab25a7d5914d405600300ab25a829f5645800c02ac969f564527600300ab1f5644d4109800c02ac969f56e4cc6c02ac969f5644fe2a5c00c02ac969f5644a2600300ab25a7d5b2645800c02ac969f564517600300ab25a7d59150180000300b125a72591500300ab25a7d5914bdb00ab25a89df54b0a9700300911f56452c0a9800c02dbab2537d5916
  | 6, 1, 6 => 0x300b3eac969d8645b00a969c969f56452c7c02dbab25a7d5672a5c00c02ac969f55d52c600300ab25a7d5b3459800002cf969f56442a500300b2a2d7d5913c5800bd6ac969e06452c600300ab25a76191601800c02ac96a347d591600300ab294709913c5800c02ac969f56cced600300969f5645410a9800c02ac959f564516600300ab25a7d591299800c02ac969ee644d66
  | 6, 1, 7 => 0x300969f559d2c0a9800ab29c969f559d16600300969914b0600a9800ab29c96991458606002ac969f559cf1035800ab25a644f11800d600300ab25a7a9913c5b00a725a86df56452c7c02ac969f55c92c2a5c00c02dbab25a76191600300ab25a7d5b859d800c02ac969f554474600300969f5644a40a9800c02caab25a7d56f600300aa2487d5914b1b13c02ac969f559d2c7
  | 6, 1, 8 => 0x2d0ab25a7d591035800c02ac96a2a7d591600300ab1f564541109800c02ac969f564549600300ab25a7a991355800c02ac96991514606002cfab25a7d52c201800c02d2ab25a7d591600300ab25a7d52c13d800c02a5969f55952c600300ab25a7d5914d5800c02ac971f56452c6002ac969f96452c01d800c7edbab2487d591600300ab25a7c58d4b1800c02ac969f56dd676
  | 6, 1, 9 => 0x300ab1914b060109800c02ac969fd6452c600300beeac969d8645800c02aca1a5a7a92c600300ab293709914b1800c02ac8f1f5644806002d7a725a7d591459800c02f88b5f5644a9600300ab1f5644a410980000300ab25a76080500300bae2d7d5914b1800c02ac969ef6452c600300ab25a7d5914cd800c02ac968a920060600000b3eac7d591109400b3eac969f5645676
  | 6, 1, 10 => 0x300b2a5a7d5910a9800c025a7d52c22c78600300ab28d8f1f5645800a8a5a7d5914b00d600300ab25a7d52c1e9800c02ac7d5914b0436002ac969f5644a9035800c02ceab25a7d591600300ab2467d5914b1800c02c4ab25a76191600300ab25a7d59147d800c02e0ab25a7d591600300ab25a7d5a759d800c02ac921f56292c600300ab1f559d2c109800c029c7d5674b0426
  | 6, 1, 11 => 0x30eab25a7d591459800c02ac959f5644f0600300ab25a779914b1800c02dbab25a64467600300ab25a7c5914a1800c02ac989914b060600300b6e5a7d59141db00a725a725c26452c700300ab1f5644ba269800c02ca969f564507600300b72ac969f5645800c02ac975f56452c600300b6e5a7d5910a9b00ab25a7c5914b0a9700300ab23c7d5913c5800c02cf969f56442a6
  | 6, 1, 12 => 0x300ab25a7d5912bd800c02dbab1f564442600300b3eac7d591109800c02ac969f5644ee600300ab25a7d59133d800c02caab1f5644426c02ac969f56452c29df00ab25a7d5914b091700300ab2657d52c1ddb00ab29c969f57419170029c9222d7d5914b1800c02dbab2417d591600300ab26f969f5645b00ab25a7d5864b0a9700300ba6ac969d8645800c02ac9694d200606
  | 6, 1, 13 => 0x2ac959f56452c035800c025a7d5670a821600300ab25a36080181800c02a5969f5644a9600300969911802a085800c02c4969f56442a600300b56ac969f5645800c01f5644a91082a600300ab2447d5913c5800c02db9b25a7d5916002ac969f56454d035800c02ac969f55952c600300b12ac969f55b9800c02aca19f5578a9600300ab25a7d52c205800c02ac969f5644146
  | 6, 1, 14 => 0x300ab270969f5201800c02ac911f5644ec6002ac969f545880035800ac25a7d5914b0096002ac969f559d35035b00ab29e969f56452c7002ac969914d460035800c02aca45c26452c6002ac969f56450e035800a725a7d5674b11660031fab1f56452c11d800c02c4969f564507600300be22d7d591361800ab25a7d5913040d6002ac969f564516291800c4eac921f56452c6
  | 6, 1, 15 => 0x300ab25a7d58d4a1800c02c8ab25a7d591600300ab25a7d4d020180000300ab2397d591500300ab25a7d5673c5800c029c969f559cf1600300ab25a644f1181b00ab25a7d58d4b0a9700315ab25a7d5804b1800c02c4ab1f5644426c02ac969f56752c2a5c00c02ac7f9914b03a600300ab25a7d4ea201800ab299969f56452c600300b6eac95df5645800ab25a7d5913600d6
  | 6, 2, 0 => 0x2cfab25a7d591459800c5700ab23c7d591600300b6eac8f1d864580000300ab23c7d572500300ab25a7d591381800c6aac96a277912c600300ab26e969f5645800c02d0ab25a7d591600324b3eac969f5645800c02ac969ea6451f600300ab25a8bdf5645800c02ac969f56b0cc600300ab25a7d5911d5b00ab25a7d591360c67002ac969f564525035800c02ac969f55dca96
  | 6, 2, 1 => 0x300b99f559d2c109800c02ac969df6452c600300ab25a7d5b9201800c02ac9d5f559cf1600300ab275644f1181800c02ac969f56f8c66002ac969f56452c03db00ab25a7d591458a4700300ab25a7d567269b00ab29ca51c26452c700300ab2867d55e361800c02e3969f559d2c600300ab25a6449a181b00ab25a7d5674b09f7c02ac969ee6452c2a5c00c02ac969f56652c6
  | 6, 2, 2 => 0x2cfab25a7d5cf645800c025a7d59d4582a600301ab25a7d5914b1800ab25a7d5914880d600300a8a5a7d5914b1800c02ac969f5644a9600300ab25a7d5913e9800c02a5969f5644d8600300ab25a7d59b4b1800b5eaca725a7d5916003007d591360420a9800bd6ac969f559d2c600000a72567d5914b1400c8f00ab25a761916002f5ab25a6452c181800c02ac969f52a4786
  | 6, 2, 3 => 0x2ac969f56012c00d800c02ac93e297d52c600300ae6ac969f559d800c02b9ab25a64460600300b965a7d5674b1800c025a7d5674b026600300ab2837d55e4b1800c02ca969f5644eb6002c1ab25a7d591361800c02ac969f55c8166002aca725a7d591351b00ab25a7d5914a0a9700300ab25a88df54b1800c8e9c969f54b08060029c969f56452c001800ab25a725913600d6
  | 6, 2, 4 => 0x300ab25a7b1914b1b00ab29c969f5761917002cfab25a7d5c2645800bd6dbab25a7d591600300ab25a7d591535800c02db8f1f564507600300ab25a7d577361800c02ac7d5914f842600300b6eac969dd645800bba9c969f56452c6c02dbab25a7d59127dc00c02ac969f56c967600300b6e3c7d5910a9800c02ac969f544c80600300ab25a7d577439800be6ac969f56452c6
  | 6, 2, 5 => 0xc02aca125a7d52c2a5c00c02ac969f56612c600300ab25a7d5b34b1800c02dbab25a76167600315ab25a7a9804b1b00a725a7d5c259d2c700300ab25a7d591305800c02c4ab2317d591600300ab25a781912a5800c02deab1f564442600300ab2567d5914b1800c02a5969f564522600300ab22d7d591341800c029c959f56452c600300ab2747d5913b5800002a5969e46452c5
  | 6, 2, 6 => 0x300ab25a7d5912c5800c02ac969f559d35600300aae5a7d5914b1800c02ac969914d460600300ab25a7d52c1f5800c02ac969f569591600300ab25a7d4ed201800c02ac969f5360786002cfab25a855f5645800c02ac969d85c92c600300ab25a7d591439800c025a59d2c1802a60031fc02ac8f1f5645800c02ac969f56e48b6002ecab25a7d5912a5800c02bbab25a7d5916
  | 6, 2, 7 => 0x300ab25a7d59124d800c02e6969f559cf1600300ab29b709914b1800c025a89df54b02a600300ab286969d8645800c02ac909f56452c600300ab25a7d599085800c02ac7d56750442600300ab19150460109800c02ac969915246060031aab25a791864b1800c02ac96a14644d4600300ab25a7d591361b00bb69c969f559d2c700300ab25a7d516201800c02ac969f55d92c6
  | 6, 2, 8 => 0x300ab25a7a9912a5b00b3eac969f570991700300ab25a7d56747d800c02ac9699147c606002d7a725a7d5914b1800c02e0ab25a64460600300ab25a7d591079800c02ac94df56192c6002fab3eac969f5645800c02ac59d2c18042600300ab25a7d591495800c025a7d5913f82a600300ab25a7d5912d5800c02aca51c2644a9600300ab1f5645413c5800c025a7d59d4b0236
  | 6, 2, 9 => 0x300ab2277d52c109b00ab25a7d57c4b0a9700300b6e5a7d5670a9800c02db969911802a600300ad2ac969f5645b00ab25a895c259d2c700000ab25a76191035400c02a5969e46452c6c02dbab25a7d5722a5c00c02aca3dc26452c600300aa25a7b9914b1800c02ac8f1f5645576002ac969f559ca9035800b3eac9d65a7d591600300a8a5a7a9914b1800ab25a644a91800d6
  | 6, 2, 10 => 0x300ab1f5644fe109800c3aac9699145860600300ab25a7d4cc1b9800c02ac969f564512600300ab22d7d59144d800c02ac969f76452c6002dbb3eac969f5201800c02db969f559d07600300b6e5a64507181800c02ac969c9644c16002fcab25a7d5914b1800c025a7d5724b02a600300ab25a7d5924b1800b3eaca725a7d59160030bab25a7d591351800969f56752c0a80d6
  | 6, 2, 11 => 0x2cfab25a8a5f5645800c02ac969fb6452c6002cfab25a7d5915c9800c02ac969f5644f9600300ab25a7a5914b1800bc6cfab25a7d5916c02ac8b5f5644f12a5c00c02ac969f56212c600300ab25a7d591489800c02ac969e0644d8600300ab25a7d5ad645800c02ac8f1f572591600300ab25a72591439800bb2ac969f56450e60030eab25a7d567459b00aa25a7d5914b0a97
  | 6, 2, 12 => 0x300ab25a735914b1800c02ac969f559caf600300ab25a7d5914e5800c02dbab1f559c42600300ab25a7d51622d800c02ac969912bc60600300b6eac64460109800c02ac969f54b087600300ab25a7d591499800c02ac969f56812c6002ec969f5725914b1b00ab25a7d591360bf700300ab25a72591361800bb2ac969f5644d8600300a725a72591361b00ab25a7d5674b0917
  | 6, 2, 13 => 0x300ab29470991361800c02ac969f56451d60030096a2955d2c0a9800c02ac8b5f5644ed6c4300ab25a7d5674b1c00bde9c969f56452c600300ab25a7d5913a5800c02aa969f56452c600300ab23c7d5912a5800c8e9c969f564516600300b6eac919f5645800c02ac7d5724b0426c029c96a297d5674b1c00c02ac969f56512c6002ac9699153460035800c02ac969ee6292c6
  | 6, 2, 14 => 0x2ac969f56f8cc035800ab25a7d5673600d6c02ac969f56452c2a9c00c56ac969f54b0856002ac9699136060035800c02ac969ea644d8600300969f559d2c049800c02ac7d5914b040600300b6eb9969f5645b00ab25a7d5913c49a700300ab25a78d914b1800c02efab25a76191600300969f16452c0a9800c02f88b5f54b080600300ab25a76191035b00ab25a7d58a4b0a97
  | 6, 2, 15 => 0x300ab22955d2c109800c02ac969f564437600300ab25a59cf1181800c56ac969804b060600300ab25a7d5b4325b1aab25a791914b0a97002ac969f54b080035800c02ac969f5755916c02dbab25a7d591245c00c025a7d5864b02a6c02aca0e5a7d5674b1c00c02ac7d5584b042600300a8e5a7d5914b1800c02f89c22d7d591600300ab2948f1f5645800c36ac969f5645166
  | 6, 3, 0 => 0x300969f56452c0b1800c02d0ab25a7d5676c02ac969f56452c1c9f00ab2537d5914b0a9700300b429c969f559d800c02d0ab25a64460600300ab25a6454d361800ab25a7d5913a80d6ab29c969f5645162bdc00c02eb969c96452c600300ab25a7d5671d5800c02ac7c5914b042600300ab25a7d52c20d800ab270969f56440d6c02ac93df56452c2a5c00c02ac911f5644a96
  | 6, 3, 1 => 0x31fab2487b9914b1b00ab25a7d5914b0a4700300ab23c7d591361800c02ac969fc644d86002cfab25a8f1f5645800c02ac969f54b0886002cfab25a7d5914b1800c02ac969f56449c600300ab25a7d5694b1800c02ac955f56452c600300ab2847d55e4b1800c02ac7d5864b0426002ac969f5644d0035800c02ac96a277d4f16c02ac9a1f56452c269f00ab25a7d5914b0a37
  | 6, 3, 2 => 0x2ac969f5644db03580000300ab25a76191500300a965a7d52c201800c56dbab25a7d580600300ab25a76191555800c02a2969f559d2c6003007d52c200420a9800c02ac969f559ca9600300ab25a7d5673e9800c02a2969914b0606c02ac969f5645042a5c00c029c969f559ca9600300ab25a644a9181800c02ac969f56453c6c02ac969f5645132c1c00c02ac969f55f92c6
  | 6, 3, 3 => 0xc02caab25a7d5912e9c00c02ac969f56a991600300ab2447d591439800c02ac96a087d5916002ac969f54b08b035800c02aca124f7d52c600300ab25a76191579800c02ac969f56450a600300969f56352c0a9b1fab2487d5914b0a97002e6b3eac969f5645800c02ac969f55c8f16002ac969f56e591035800c025a7d59d4b02a600300ab25a7d591265b00ab25a761914b0a97
  | 6, 3, 4 => 0x300ab25a8a52c23d800c025a7b9914b02a600300ab25a7d567535800c02ac7d59d4b042600300ab25a6454d181800c02ac969f564452600300ab2867d52c235b00ab25a7d5674b0947c02ac969f56452c241c00c02ac969f56441f600300ab24d7d5914b1800c02ac911f5644d8600000bd62d7d5914b1400c02f88b5f5645136002ac969f5644d9035800be2cfab25a7d5916
  | 6, 3, 5 => 0x300ab25a7d567305800c02ac9699130460600300ab25a7d5913ed800c02ac96a2955cf160031aab25a6452c195800c02a8969f56292c600300ab2607d5914b1800c02ac959f559d2c600300b6e5a7d5912d1800c02ac959914b0606002ac969f564513035800b1eac969f56452c600300b6ea2969f5645800c025a7d5914b02760031ab3eac969f5645800c02ac7d58d4b0426
  | 6, 3, 6 => 0x31fab284921f54b1800c02ac9691620060600300ab25a7d5a2645800c025a7d5914a02a600300ab25a7d5a559d80000300ab25a64467500300ab25a6852c159800c02ac969f52e880600300ab23c7d591181800c02ac969f1644f1600300ab25a7d567439800c02ac9699143860600300b6e5a7d5b5645800c02ac96a0b644d86ab29c969f5645162a5f1ac029c969f559d2c7
  | 6, 3, 7 => 0x300ab25a7d591081800ab25a7d59145804600300ab25a7d52c201800c02f2ab25a76191600300b5aac969f5645800c02ac969f5618f1600300ab25a7d591435800c02ac969f5644c2600300be22d7d591459800c02ac969f56f8cc6002f9b6eac969f5645800c02ac969f559cd8600300a725a7d567361800c02ac9699136060600300ab1ee6452c109b00ab1f5644f12e89a7
  | 6, 3, 8 => 0x300ab25a7d5912b5800c02ac969f559d25600300ab25a64525181800c02ac9c25a7d5916002ac969f564516035b00ab25a7d591410b5700300ab25a7d52c1f9b00ab1f56452c3c49a700300ab26b7d591341800ab25a7d5913b40d600300969c96452c041b00ab25a7d5913c4b4700300ab25a854d8201b00ab25a7d5914b0977002ac969f5644f3035800c02ac96a3c7d4806
  | 6, 3, 9 => 0x300b6eac969d85c9800c02ac969f5644d0600300ab25a7d51a201800c02ac969f561d2c600300b6eac969f5661800c02ac969f563d2c600300969f56742a085b09c02ac969f5644f1700300b6eac959f5645800c02ac7d5914a042600300ab25a7d5913a9800c02ac969e476191600300ab25a7d5b6645800c025a7d4f12002a600300ab25a7d59d335800c02f58b5f56452c6
  | 6, 3, 10 => 0x300ab2867d55e459800c02aca4df5644f1600300ab2867d5534b1800c02ac969e959d2c600314a725a7d5914b1800c02e6969f559ca9600300ab25a7d567489800c02ac969f56b5676002ac969f564532035800c02ac9699148860600300ab25a7c1914b1800c02ac7d4f120042600300ab25a7d5912a1800c0284969f54b02a600300ab25a7d494201b00ab25a7d591458c67
  | 6, 3, 11 => 0x2ecab25a7d52c201800c01f5645161082a600300ab25a7d58d3c5800c02ac7d5914b041600300af2ac969f5645b00ab25a7d5914b034700300ab25a6812c181800c02ac969f56e5916002cfab25a7d5d8645800c02ac969f5674f1600300ab25a7d5912f1800c02ac969c959cd8600300ab25a6452c16d800c7ea8921f56452c600300ab25a7d59136d800c02ac969e04b0806
  | 6, 3, 12 => 0xc02ac8f1d8645400c02ac8b5f5644ba60031aab253791914b1800c02aca4a5a644d8600300ab25a7d52c22db00ab25a7d591458a0700300a725a7d52c22d800c02ac969f5644176c02aca725a89df54b1c00c02aca11f54b042600300ab24f7d5804b1800c02a5969f5645166002d7b3eac969f5645800c02ac96a2954d2c600300adeac969f5645800b3eac8f1f56452c6
  | 6, 3, 13 => 0x300ab25a7d5664b1800c02ac969f53dc80600300969f55f12c0a9800c02ac94df5644ef600300b125a7d5c9645800c02ac969ee644f1600300ab2947092c201800c02db969f55c82a600300ab287969f5645800c02ac969f5644d9600300ab25a841f5201800c02ac969f5644b96c029c969f5725913c5c00c8e9c969f56452c600317ab25a791914b1800c02ac969d8701916
  | 6, 3, 14 => 0x300b6eac969fb645800c02ac969d864442600300ab25a7d591415800c02ac969f564513600300ab1ff7d52c201800c3acfab25a7d591600300ab23c8b5f5645800ab29c969f16452c600300ab25a7d591125800c4eac969f56012c60031fab2487d58a4b1800c02db969f55c907600300ab25a7d480085800b3eac969f56f991600300ab25a72591341800c0eac969f56452c6
  | 6, 3, 15 => 0x300ab29470991341800c02dbab1f55c842600300ab25a76191059800c02ac969d86442a600000c02ac8c5f5645400be22d7d5914b00d600300bbdc96452c109800a725a921f559d2c6003008b5f5644f10a9b00ab25a7d5913c4a9700300b2aac969cd645800c02ac969f55dd16600300ab25a7d591509800ab25a4b0801800d600300969f559d2c1e1800c02ac969ea4b0806
  | 6, 4, 0 => 0x300ab25a7d591459b00ab2757d5913c4a9700300ab25a76191331800c025a7d5914b028600300ab25a7d5913b5800c02ac9699136059600300ab25a7d5913cd800c02a87d5914b042600300ab25a7d591531800c02ac969f545878600300ab2827d55b4b1800003008f1f56442a500300969f5644f50a9800c02e6969f559cd8600300ab25a7619141d800c02ac7d57c4b0426
  | 6, 4, 1 => 0x2dbab25a7d480035800c02ac969672a4606002ac969e46452c009800c02a9969f56452c600300ab25a7d5d8201b00ab25a7d5674b0a4700300ab25a7d571459800c02ac8b5e06452c600300ab25a7112c201af5ab25a7d5914b0a9700300ab2437d5914b1800c02ac969db644d86002cfab25a7d5674b1800c025a7d58a4b02a600300ab2587d5914b1800b3eac969914b0606
  | 6, 4, 2 => 0x300ab2708f1f5645800c02ac969f56692c6002aca19f55792c035800c02aca125a7d4f1600300ab295969f5645800ab25a7d5b959c0d600300a265a7d5674b1800c6a5a791914b02a6003009699d4b0600a9800c02ac8f1f564567600000c02ac969d859d400c02ac969f564524600300b5eac969f5201800b3eac96a487d591600300ab25a7819144d800c02ac8f1f54b0806
  | 6, 4, 3 => 0x30094df56452c0a9800b3eac969f564580600300ab25a7d5aa59d800a965a7d5914b00d600300ab25a7d5914c9800c025a7d59141c1660030093df56452c0a9800c02ac969f5350806001f56452c1082a035800c02ac7d58a4b042600300ab25a89df52a5800ab2487d5914b0016c02aca725a7d5864b1c00c02ac969f573d91600300ab25a7d56c4b1800c025a7d5910a8166
  | 6, 4, 4 => 0x2ecab25a7d591459800c02e6969f54b08b6c02ac969f56452c2c1eaca725a899f56452c700300ab1f564442059b12c02ac969f559d2c700300b6eac969f55f9b00b6eac969f5644a4700300ab25a7d5ab361800c02ac969e064516600300ab2447d52c201800c02ac969675346060031aab1e46452c109b00ab25a7d5674b090700300b6eac969f5221800b6ecfab25a7d5916
  | 6, 4, 5 => 0x300ab25a7d57c3c5800c02ac969f5644c0600300ab25a7d541201800c025a7d5914b02d600300b6e5a7d59d0a9b00ab25a7d5913609a700300969f5645040a9800c02ac969f572d916c02aca0a5a7d5544b1c00c02a296a297d52c6c02dbab25a761912a5c00c02ac969f55c8a9600304969f5645160a9800c02ac969f564435600300bbe5a725913c5800c02ac969f565d2c6
  | 6, 4, 6 => 0x300ab29470991459800c02a8969f5644f16c02ac99e5a7d5914b1c00c02ac969be33060600300ab25a59cd8181800c02ac969f5290806002fbb3eac969f5645800c7e487d5914b02a600300ab284969f53f1800c02ac969f5689676ab25a7d591458af291f00ab25a7d5914d4a9700300ab25a7d5913c1800ab25a7d5774b00d600000b3eac969f5201400c025a761914b02a6
  | 6, 4, 7 => 0x300ab27096991181800c02ac7d5914b0496002cab1eac969f5645800ab25a645161800d600300ab25a7a991459b00ab25a811914b094700300ab1f564504109800c02ac969f56bd91600300ab25a7d5912b1800ab25a7d5912e80d6002ac969f56452c065800c02f88b5f56452c600300969f56712c0a9800c02ac9692c20060600300969f564538085800ab29c969f5645286
  | 6, 4, 8 => 0x2ac969f56452c035800bd6ac969f55f12c600300ab25a7d5673a9800c02c4969c9644d8600300ab25a644ea181800c02ac969f56d967600300ab23c7d591125b00ab25a7d59147ca9700300ab25a8a5572a5800c02ac96a0b644d0600300ab1d86452c109800c02ac96a277d4d8600306ab25a6452c171800c02ac9c25a7d5676002ac969f559d16035800ab25a7d52c1e00d6
  | 6, 4, 9 => 0x2ac969f564534035800c02ac96a0e7d591600300ab25a7d58a3c5800c02ac96a1e7d52c600300ab1f5644f1135800c02ac969f54b07b600300ab25a7d567341800c02ac9699134060600323969f56452c0bd800ab25a855913600d600300ab2507d5914b1800ab25a8f1f56440d600300ab1f56453b109800c02ac969f1644a96002e9b3eac969f5645800c02dbab2607d5916
  | 6, 4, 10 => 0x300ab25a7d572361800c02dbab25a7d480600300ab25a7a1914b1800c16ac7d5914b03e600300b3eac969f5201800c02caab25a7d4806c02ac969f56452c319c00c02ac969f56d0cc6c3aac969f5645162a5c00c02ac969f5618a9600300ab1f564518109800a725a7d5914582a600300ab1f56453d109800bd6ac969f5645106c02db969f5645072a5c00969f5644f10a80d6
  | 6, 4, 11 => 0x300ab25a7d5914b9800c02ac8f1f564516600300ab2867d55e4b1800c02f88b5e06452c600300ab25a7d5b959d800c029c969f56e567600300ab25a6e591181800c025a7d4a92002a6002ac969f564494035800c6aac969e4644f16c02ac969f56452c279c00c9300ab23c7d591600300ab25a7d59129d800c529c969f559d2c600300ab25a6452c17d800c02ac969574b04e6
  | 6, 4, 12 => 0xa725a7d567459400c02ac96a2655d2c600323a725a7d5674b1800c8e9c969914b060600300ab2567c5914b1800c02ac94df5644f16ab25a7d591458a9291c00ab25a781914b00d600300a965a7d5914b1800c02ac9692c22c60600300ab24f7d5913c5800c01f56452c1082a6002aca71f564516109800c02ac969f56454a6002ac7d5913c442035800c02ac96a2555d2c6
  | 6, 4, 13 => 0x314ab25a7d5634b1800ab25a841f56440d600300ab25a7c591361800c02aca1a4f7d52c600300ab25a7d59d2a5800c02ac969f559d13600300ab25a64513181b08c02ac969f5644f1700300b2a5a8b5f5645800c02ac969d864480600300ab25a7d5bd32d800c02ac96a2955cd8600300b12ac969f5201800b06ac969f56452c600300ab1f52a480109b00ab2a4969f56452c7
  | 6, 4, 14 => 0x31fab2487d5913c5800c02ac969f564495600300ab2857d5913c5800ab25a7d5910840d600300ab25a7d586361800c02ac969f55dd2c600300ab25a7d56f3c5800c02ac969d8644f16002a5969f5791914b1800b6ecfab23c7d5916002aca51c26452c035800c02ac96a255512c6c02ac969f559cf12a5c00c02617d5913c42a600300ab25a7d58d2a5800c02ac911f5645166
  | 6, 4, 15 => 0x300ab25a6454c181800c025a7d4d82002a600300ab25a7b9912a5800c8edba725a7d591600300969f5644dc0a9b00ab29ca39f56452c700300ab23c7d5c2645800c8ecfab25a7d5916002ac969ea6452c035800ab25a7d5913680d6c02ac969f5644d82d1f00b42ac969f5644a9700300969f5644cd0a9b00ab25a7d5914b0b6700300af65a7d5674b1800c02dbab25a7d48b6
  | 6, 5, 0 => 0x300ab23c855f5645800c025a7d5914b02b600300ab2636452c161800c02ac969f559d16600300ab25a7d52c1e1800c029c969f559d16600300ab25a64516181800c0edbab25a7d591600300ab25a85591305800c02ac96a1d7d591600300adaac969f5645800c02ac969f559ced600300ab25a644ed181800c02caab22d7d591600300ab2827d55e4b1800c02ac969f5644ba6
  | 6, 5, 1 => 0xc02ac969f5644f12e1c00c02ac959f56352c600300ab25a85591361800c02ef969914b06b6c029c969f559d5b4b1c00c02ac96a027d591600300ab25a7d5714b1800c02ed969c96452c600300ab25a8f1f5645800c02ac969f5741916c02ac969f559d534b1f00a8a5a7d5914b0a970025a7d5914d42a035800c02aca51914b06d600300ab25a7d5914b1800c029f969f559d2c6
  | 6, 5, 2 => 0x300ab25a7d58d361800b5eac969f56440d6002ecab25a7d5774b1800ab23c7d5914b00d600300ab25a7d59d361800c02ae969f56452c6002ac969f576191035800c02ac969f56592c600300ab25a7d586489800c025a7d5913c42a600300ab2757d5912e9800c02ac969f564534600300ab25a7d591071800c02ac7d4d8200426003007d5911082a085800c02ac9ee5a7d52c6
  | 6, 5, 3 => 0x300969f56449a0a9800b8eac969f5645166c02ac969f56454d2a5c00b3eac969f5645706002dbb3eac969f559d800b6ecfab25a64460600300b9a5a7d5b959d800bceac969f56452c600300ab25a7d591379800c02ac969f564494600300ab2758f1f5645800c02ac969d5645166002ac7d5914d442035800c02f78b5f56452c600300ab65a7d5914b1800c02ac969f56451a6
  | 6, 5, 4 => 0x2ac969f5644f4035800c02ac969f54b086600300ab284969f52a5800c02ac969ee644d8600300ab25a7d591375800c02ac969e06452c6c02ac959f56452c2a5c00bd65a7d5914b02a6c025a7d5914b10727dc00c02dbab23c7d480600300ab29c8f1f5645800c02ac7d5913c4426002cfab25a7d5724b1800c02dba7e5a7d5916002ac969f5644d4035800c02757d5913c42a6
  | 6, 5, 5 => 0x300ace5a7d52c1e1800c02ac8f2297d5916002ac911f56452c035800c02ac8f1f564572600315c02ac969d8645b00ab25a7d591438a97002cfab286969f5645800c02ac93df56451f600300ab2567d5914a180000300ab25a761725002ecab25a7d5914b1800c02ac9aa5a7d5916c22aca725a7d5914b1c00c7b00ab23c7d5916c02ac969f56912c245c00c02ac9fa3c7d5916
  | 6, 5, 6 => 0x300ab25a7d5914fd800ab25a7d5915040d6c02ac96a4a7d5914b1c00bd6ac7d5914b042600300ae65a7d591059800c02ac96a107d591600300ae65a7d5910a9800c02ac969f564500600300ab25a7b991495b00a7286969f559d2c700300ab1f56449a109800c02ac969e46192c6c02ac969f5644d82a5c00c02ac969f564511600300ab25a7d5914a5b00ab25a7d5a36452c7
  | 6, 5, 7 => 0x29c969e4725914b1800c02ac7fdf56452c600300bbe5a725912a5800ab25a7d5912900d600000b5e9c969f5645400c02aca05f56452c600300ab1f56792c109b00ab25a7d591494a9700300ab25a7d591085800c02ca8b5f56452c600300ab25a7d5913dd800c025a7d59145c2a600300ab25a7d5af59d800c02f88b5f559d2c600300ab294709914b1800c02f88b5914b0606
  | 6, 5, 8 => 0xc02aca465a7d5674b1c00c02b9ab1f564442600300ab25a7d5912ad800c02ac969f55f0a9600300ab25a7d591465800c02ac969f5644e6600300ab25a7d57a4b1800ab25a7d5674b00d600300ab25a8a191361800a725a7d5674b00d6002ac969914b060035800c02ac969ea6452c600300ab25a7d591369800c02ac93df5644ee6c02aca72537d5914b1c00c02ac9b1f5644f16
  | 6, 5, 9 => 0x300ab25a7d59152d800c02db969d8645076c02ac969f559d2c319c00bb2ac969c96452c6c02aca09f5709674b1c00c02a8969f5644a9600300ab25a7d52c0e5800c2aac969f564516600300b9a5a7d567459800c02ac969f26452c600300ab1f564540109b00a7278969f56452c700300ab25b7d5914b1800c02db969d86442a6c02ac8b5f5644f12e9c00c02ac969f53f8806
  | 6, 5, 10 => 0x300ab2865792c181800c02ac969b959c60600000c02ac969cd645400b6eac969f564419600300be2db8b5f5645b00ab25a72591360a97c02ac969f56450e2c5c00c02ac969f5645476003007d591504420a9800b3eac969f5644196c02ac969f5644d8305c00c02aca125a7d4d8600300b6eac96880181800c02ac969f56e4ca6c02ac969f5645222a5c00c025a7d5914d42a6
  | 6, 5, 11 => 0x3007d5674b0420a9800c01914b0601082a6c02ac969f559d2c011c00c02ac9699152860600300ab25a7d5911c5b00a7282969f559d2c7002cfab25a7d591035800c56ac93df56012c600300ab25a7d5d8645800b2aac969f56440d600300b6eac76191109800c46ac969f56012c600300ab2547d5914b1800c7f00ab25a76191600300ab25a711914b1800c02dbab1f5644496
  | 6, 5, 12 => 0x300bbe5a72591439800c02a7969f56452c6c02ac969f56452c14dc00c02ac96a246452c600300ab2447d5774b1800c02ac7d5914d442600300ab2477d5914b1800c025a7d59147c2a600300a965a7d5674b1800c02ac969f560d2c600300a965a6452c181800c02d7ab25a7d591600300b5e9c969f5645800c02ac8f1f56452c6002efb3eac969f5645800b6eac969f56440d6
  | 6, 5, 13 => 0x300ab25a644c1251800bd6ac969f5644f1600300b9aac8f1f5645800c02ac969f5644aa6c02dbae65a7d5912a5c00c02ac969f5644d46c02dbab25a7d591319c00c02ef969c9644d8600300ab25a6452c185b00ab25a7d5913c49f700300b52a5969f5645800c02aca15f55792c60025a7d5912a42a035800c02ac7d5914b045600300b5eac969f55c5800c02ac969f5628a96
  | 6, 5, 14 => 0x300be2ac8f1f5645b00ab25a72591360c17002ac7d5912a442035800c02ac969f56ad16600300b6eaca19f5579800c02ac969d864557600300ab1f56451f109800c02ac969f14b080600300ab1f55792c0c5b00ab25a7d5914a0aa700300ab25a7d5913d1800c02ac969f55f0d8600300ab1fd6452c109800c02a2969f56012c60030e969f5645160a9800c6aac969e4644a96
  | 6, 5, 15 => 0x300ab2537d5912a5b00a725a7d5c859d2c700300969f5644af0a9800c02db7d5911082a600300ab25a8a5573a9800c02ac969f56449b600300ab25a644d8251800c02aca25c26452c600300ab25a5dd2c181800c02ac969f56e572600300aa25a7d591361800b12ac969f56440d600300a8a4f7d5914b1800c02ac93df5644a96c02ac969f56451f2b5c00c02ac911f56452c6
  | 6, 6, 0 => 0x300ab25a7d5794b1800c02ac969f559cba600300ab25a644ba181800c02a8969f564525600300ab280969f54b1800c02ac969f56454160030eab1f564516109800c02ac969f564467600300ab25a83df5645800c02ac969d872591600300b6df564507109800c6b00ab23c7d5916c02ac969f564516269c00c02ac9a1f56449a600300b6ea5969f5645800c02ac969f5644a36
  | 6, 6, 1 => 0x300ab25a789914b1800b9a5a7d5674b00d600300ab25a7d58c4b1800ab25a7d5914d516600300ab25a7d5674b1800c02ac7d5912bc42600300a725a7d5674b1800c02ac969914b060600300ab25a7d59150d800b3eac969f56455e600300ab25a7d591291800c02ac969f56441a600300ab25a59d16181800c02ac9692c1e0606b3eac969f56452c2a5c00002cfab25a7d5915
  | 6, 6, 2 => 0x300ab25a89df5459800c7eac921f5644a9600300b52ac969f5645800c02ac96a10644d8600302ab25a7d5914b1800c02ac969f564496600300ab25a85567361800c02ac96a3c7d5676002ac969f5644f2035800969f5644d80a80d600300ab25a761912a5800c02ac96a3c64460600300ab25a72591351800c02ac969f5628d86002ac969f56452c045b00ab25a7d5914b0b27
  | 6, 6, 3 => 0x300ab294969d8645800b12c1ab25a7d591600300b425a7d5910a9800c02ee969c96452c60031aab25a79191361800c02ac911c96452c6002ecab2447d5914b1800c02ac969f562925600304969f56452c099800c02ac96a05644d8600300ab25a819f5645800c025a7d5673c42a600300969913c4600a9800c02dbab25a7d577600300ab25a7d598059800c565a7d5804b02a6
  | 6, 6, 4 => 0x300ab25a7d572459800c02cfab25a7d5916002feab25a7d5914b1800c56ac7d5804b042600300b2aac969f5645800c025a7d5994b02a600300ab25a755914b1800c02dbab25a7d47860031da725a7d5914b1800c02ac93df5644d8600323a725a7c5914b1800a725a7d5e459d2c600300ab25a7d567251800ab1f5644d81080d600300ab25a64494181800c02ac969fa6452c6
  | 6, 6, 5 => 0x2ecab25a7d5674b1800c02ac969f5645026002ecab25a6452c181800c02ac969914b063600300969f5644a90a9800c02ac969914b062600300969f566d2c0a9800c02ac969e059d2c600300ab292709914b1800c02dbab25a7d591600300ab266969f5645800c02ac7d5673c4426002ac969f564516025800002c7ab25a7d591500300ab1913c460109800c02ac94df5644d86
  | 6, 6, 6 => 0x2cfab25a7d5e4645800c02ac96a107d567600300ab25a84191181800aa25a921f56452c600300ab25a76191361800c6aac969e4645226c02ac969f559cd82a5c00b6eac8f1f56440d6c02ac969f56452c1cdc00c02ac8f1f576191600300ab1f5644e0109800ab25a7d5914c40d600300b42ac7d591109800b3eac96a337d591600300ab25a7b92c201800bcacfab25a7d5916
  | 6, 6, 7 => 0xc029c969f5791674b1c00c02ac969f559c21600300ab25a64460085b00ab270969f5644a97002ac969f56452c031800c02c4ab25a7d591600300a89f56452c109800c02ac969f54a080600300ab25a7ed91059800c02ac7d5912a442600300ab294709674b1800c02ac96a2955d166c02ac969f5644f1245c00c02ac7d5913c49a60031fab2487d591361800c02ac969f5644976
  | 6, 6, 8 => 0x300ab25a7d567399800c02ac7d5914b03c600300b1eac969f5645800c02ac969f5644e86002ac969674b060035800c02ac969ea59d2c600300ab23c7d5be645800c02dbab25a78191600300ab25a7d591455800c02ac969f5644ff6c02ac969f5644ea2a5c00c025a7d5915342a600300ab2537d591489800c02ac969f164516600300ab2817d5674b1800b6ecfab25a7d5726
  | 6, 6, 9 => 0x300ab25a7d56e361800c56ac96a267d52c600300969f56450e0a9b00ab25a7d591458b4700300969f5644c10a9800ab25e7d5914b008600323a725a7d58d4b1800c02ac969f5644fd600300ab25a7d586459800c02567d5914b02a6c02ac969f5644d02a5c00bb2dbab25a7d59160030ec02ac8f1f5645800c02ac96991464606c02b9969f56452c27dc00c7eac921f5645256
  | 6, 6, 10 => 0x29c969f572591459800c025a7d5990a821600300ab25a64547181800ab25a7d5913f80d600300ab25a7d5913c9800c025a7d5913602a6c02ac969f559cd8305f00ab25a7d591458af700300ab1f56454d109800c025a7d5162002a600300b9a5a7d5674b1b00ab25a7d5913b4af700300ab25a6454b181800c02af969f56452c6002ac96a277d52c035800ab2a8921f56452c6
  | 6, 6, 11 => 0x300ab1f56450e109800c02ac8f1914b0606002dbab25a64460035800c02dbab25a7a991600300969f5645250a9800c02ac969f559c71600300ab25a7d5d859d800c02ac969d864460600300ab1f5644c1109800c02ac96a1a7d52c600300969f5675674b1800002cfab23c7d5915c02ac969f56e5912a5c00c56ac969f5600f1600300b6eaca51c2645800b42ac969f5645166
  | 6, 6, 12 => 0x300ab1f5644d8109800c02ac709914b0306002cfab25a7d591109800c02aca6a5a7d52c600300ab1f545880109800c02ac96a2459d2c600300b6aac969f5645800ab25a7d5724b00d6c22ac969f56452c291c00c025a7d5910a81e600300b5eac969f559d800c02ac94de46452c600300b5eac96991181800c02c4ab25a72591600300ab23c7d5674b1800b6eac969f559c0d6
  | 6, 6, 13 => 0x300ab25a7d58d459800c02ac969f564520600300ab25a7d567351800c02ac969f564422600300ab25a644d4181800c02e4969f559d2c600300ab2867d55e3f9b00ab25a7d5913c4ba700300ab25a7d59d459800c02baab25a7d591600323a725a7d5914a1800c02dbab25a7c9916c02ac969f5644d0305c00c02ac9223c7d591600300ab25a7d59134d800c02ac969f56452b6
  | 6, 6, 14 => 0x300ab25a7d5914a9800c02ac8f1f564580600300969f5645220a9800c02a2969f5644f1600300ab1f56452c111800b3eac969f564507600300ab1f564525109800c025a7d5674b02f600300ab2397d591459b00ab25a7d59144ca9700300bbe5a7252c201b00ab29c969f55d52c700300ab25a6452c199800c02ac969f56453e6002cfab25a7d591059800b3eac969f56442a6
  | 6, 6, 15 => 0x2ac96a2955d2c035800c02dbab23c7d591600300ab25a7d5bd331800c02d6aa25a7d591600300ab25a7d5ab4b1800b3eac969f5644cc600300ab25a7d59138d800c02cfab23c7d591600300ab1f567d2c0e1800c02caab23c7d591600300b5eac969d5645800c025a725913602a600300ab2447d5674b1800c02ac911914b060600300ab25a7d5914c5800c02deab25a7d5916
  | 6, 7, 0 => 0x300ab25a7819134d800c02ac7d591488426c02ac969f5644ed2a5c00c02a2a1a5a7d52c6c02ac969f56452c269c00c02ac969f56454e6c02ac969f56452c295c00c02ac969f559d41600300ab25a64541181800c02ac96a0c644d86002ac969f16452c035800ab29c969f5644af600300ab22d7d4f1201800c02ac969ee64516600300aa25a7d52c201800c02ac7d5913c43b6
  | 6, 7, 1 => 0x300ab25a6452c179800b3eac969d86452c600300ab1c9644d8109800c02ac969f559ca46002ac969f56192c035800c02ac96991290606c02ac969f5644f1251c00c02aca425a76191600300969fc6452c091800ab25a7d5914b00b6002f5ab25a7d5912a5b00ab25a7d591458a9700300ab277969f54b1800c02d1ab25a7d591600000b3eac969f559d400002cfab25a644605
  | 6, 7, 2 => 0xc02ac969f55b12c2a5c00c02db969f564421600300b0aac969f5645800c02ac969f56ccf1600300b6eac911f5645800969f54b0800a80d600300ab2607d591059800c02ac959f5644f1600300beeac8f1f5645b00ab25a7d5913f8b6700300ad6ac969f5645800c02ac969f5644e4600300ab25a59d2c181800c029c969674b060600000c02ac8f1f5201400c02ac96991534546
  | 6, 7, 3 => 0xb6ecfab25a7d5912a5c00c02ac969f564514600300ba6ac8f1f5645800c02ac7d5913c433600300b02ac969f5645800c02dbab25a7d579600300ab25a7d480059800c02ac8c5f5644d86c5f00ab25a7d5674b1f00ab25a7d5914b0a270031aab25a7912c201800c02ac96a2d76191600300ab25a7d5913f9800c02c4969c96452c600300ab25a89df54b1aaca7283969f56452c7
  | 6, 7, 4 => 0x300b6eac96991181800b3e5a7d5914b02a600000a725a7c5914b1400c02aca125a7d516600300b3eac969f559d800c02ac969f5644b0600300a965a7d5864b1800c02cfab25a64460600300b2aac969f559d800c02caab25a64460600300ab24f7d52c201800ab1f54b0801080d600300ab284969f53b5800c02ac96a397d5916c02ac969f56452c299f00ab25a7d5914b09d7
  | 6, 7, 5 => 0x300969f559ca90a9800c025a644a91802a600300ab25a7d57c44d800ab25a7d58d4b00d600300ab25a7d591359800c02ac969f55c92c6c02ac969f5644d827dc00c025a7f1913602a6002ac969f56752c035800c02ac94df54b080600300b6eac969e2645800c02ac969f46452c600315ab25a7d58047d800c02dbab25a7d567600300ab25a7d59148d800c02dba725a7d5676
  | 6, 7, 6 => 0x314ab25a7d5804b1800c02ac969f54b0796002cfab1f56452c109800c02ac969f541080600300ab1f55a52c109800c02aca31c26452c60029c96a567d5914b1800c02ac7d5914b048600300b4aa2969f5645800c02ac969f5644e5600300ab25a7d58e4b1800bd6ac969f5644d8600000c025a761910a9400c02ac96a2755d2c600300aa25a7d5664b1800c02ac96a3c7d5726
  | 6, 7, 7 => 0x300985f56452c09580000300ab1f564449500300ab1f559ca9109800c02ac969f564530600300ab1912a460109800c02ac969f5644e7600300ab25a7d5584b1800c02ac7d5914f042600300ab25a81191251800c02ef969c964516600300ab25a7612c201800ab25a7b9914b00d600000ab25a7d591065700ab25a7d5914b06f700300ab25a7d5ac321800c02ac969f5644d76
  | 6, 7, 8 => 0x300ab25a7c5914b1800c029c969f16452c600300b1aac969f5645800c01f56752c1082a60030096991534600a9800c02aca2a5a7d591600300ab25a7d57c459800c02ac96a2955d2c600300969f56442a07d800c02ac969cd644f1600300a8a5a7d59147d80000300ab1d864442500300ab25a7619159d800c02c4ab25a7d56760031fab2487d52c201800c02c4ab25a644606
  | 6, 7, 9 => 0x30096991360600a9800c02ac6454d180426c02ac969f56452c2d1c00c02e6969674b060600303ab25a7d591059800c02ac969914b05a600300ab25a8a1574b1800c02ac96a277a92c600300ab25a7d5864b1800ab29c959f56452c600318ab25a791914b1800c02e1969f559d2c6002ac969f564528035800c02a8969f564516600300ab25a7d591431800c02ac969f5644f66
  | 6, 7, 10 => 0x300ab25a7d5ab351b00ab25a7d5675492c700300ab25a7d591065800c025a7d5910a8206002eaab25a7d5914b1b00ab25a7d5b959ca9700300969f54b0800a9800ab29c969f5458806002e8b3eac969f5645800ab25a7d4f12000d600323c02ac8f1f5645800c5eac921f56452c600300ab25a7d59142d800c025a7d5be3302a600300969f559cd80a9b00ab25a7d567458af7
  | 6, 7, 11 => 0x300ab19136060109800c02ac969f54b07f600300ab25a8a5ea4b1800ab284969f54b00d600300969f5644ea0a9aac969f56452c458a47002cfab25a7d591201b00a965a7d5914b0a9700300969f5674cd0a9800c02dbab1f56443c6c02ac969f56452c261c00c0270969f56442a60025a7d5914582a035800c02ac969f562916600300ab25a8052c1d9800c02ac969f5644c36
  | 6, 7, 12 => 0xc02ac969f5644f1291c00c02ac969f56752c600300ab27a969f5645800c02e6b6e5a7d567600300ab25a7d4e1201800ab2a5969e46452c6002cfab25a7d5913c5800c02ac96991360506c02ac969f559cf12e9c00c6aac969e464516600300ab1f54b080109800c025a7d5913402a600000b06ac969f5645400c02d3ab25a7d591600300ab1f56f8cc109800c02ac7d567360426
  | 6, 7, 13 => 0x300be22d7d57c4b1800c025a7d59d3c42a6c02ac969f55dd2c2a5c00c02ac96a277d4d46002edab25a791914b1800c02ac94df564516600300ab1f5644ea109800c02ac8e5f56452c60029c96a2d7d591459800c02ac93df564516600300ab25a7d58d4b1800c02ac9c1f564442600300a725a7d58d4b1800ab1f5645161080d600315a8a5a7d5804b1800c56ac969f5600a96
  | 6, 7, 14 => 0x300b6e5a831f5645800c02ac969f5761726c02aca72427d5914b1c00c02ac96a14644d86002ac969f56552c019800c02ac969f86452c600300b6eac8f1f559d800c02ac969f5644b6600300b6eac8f191181800c76ac921f56452c6002ef969c96452c035800c02ac7d591340426c02ac969f564541269c00c02ac969f55a92c600300969f56e5910a9800bb2ac969f56450b6
  | 6, 7, 15 => 0x300b06ac969f5645800c02aca1a3c7d5916002a8969f56452c035b00ab25a7d5912d0217c02ac969f56452c315f00ab25a7d567458a9700324c02ac969d8645800c02ac9a5f5644f16c02ac969f559d2c269c00c02ac969ee6452c6002ac969f55f12c035800c02ac969f564418600300969f54b08b0a9800c02ac8f1f55c92c6002dbab25a7d572035b00ab25a7d591360917
  | 6, 8, 0 => 0xc02ac969f5644ea2f1c00c025a7d59144c2a600300ab25a7d5be5c9b00ab25a85591360a97c02ac96a3c7d5912a5c00b1eac969f5644f160031fab2487d591459800c025a7d4800a8216002ac8b5f5644f1035b00ab25a7d5914b0a9700300ab25a7d58b4b1800c02ac7d5b96444260031fab2487d5913b5800c02a2969f5644a9600300ab25a7d5744b1800c02ac969d8645166
  | 6, 8, 1 => 0x30cab25a7d5913b5800c02ac7d5914b03f600315ab25a7d580361b00ab25a7d52c33091700300ab25a761cf645800c02ac96a274b060600000ab23c7d591035400bc2ac969f56452c60029c969f564567459800c02ac9d1f5644f16002ac969f54d480035800c8e9c7d5914b042600300ab25a7d591521b00ab25a80df56452c700300ab1f54b08b109800c02ac969f5645286
  | 6, 8, 2 => 0xb3eac969f55c9400c02ac969f567421600300ab25a644d81ad800c02d9ab25a7d59160030eab25a7d5912bd800c02ac7d59144c42600300a925a7d5914b1800c02b8ab25a7d591600300ab25a7d4f1201b00b6eac969f56449a700300ab25a7d59104d800ab25a7d58a4b00d60030cab25a7d591459800c02ac969f559cfe600300ab25a644fe181800c02aca11f57092c6
  | 6, 8, 3 => 0x2f6ab2487d5914b1800ab25a7d5910580d600300ab284969f54b1800c02ac969724b060600300ab25a7d5a4245800ab29f969f564516600300ab25a7d52c209b00ab25a781914b0a9700300ab25a7d5cd645800c02dbab25a59c60600300ab2567d5912a5800c025a7d5914582a600315b3eac969f5645800c02ac96a007d52c6002dbb3eac969d8645800c025a7d5913b42a6
  | 6, 8, 4 => 0x2ac94df56452c035800c025a7d59a4b02a600300ab25a8cdf5645800c02a2969f5644d86002f5ab25a7d52c201800c02dbab25a89df56c02ac969f56452c2c5c00c02ac969f5645366002ac93df56452c035800c02d7969f564506600300ab2757d4f1201800c02ac969f5268806c02ac969f564535291c00c02ef969c95dd2c6bb2ac969f56452c2a5c00c02ac969d8709916
  | 6, 8, 5 => 0xc02ac969f5644a9085c00c02ac969f557d2c6c02ac969f56452c2d5f00ab294709914b0a9700000c02ca8b5f5645700ab25a7d591350af700300bbeac8f1f5645800c02ac969f55fd2c600300ab28e7d5914b1800c02ac96a1576191600300ab1f564516109800c02ac8f1f56440d6c02ac96a107d5912a5c00ab25a7d5912bca4600300ab25a7d5844b1800c02ac7d5913b4426
  | 6, 8, 6 => 0x300ab25a644f6181800c02ac969f55f12c6002ac969d86452c035800c02ac969f159d2c6002dbb3e5a7d59141d800c02ac969f53c48b60031aa965a791914b1800c02dbab25a7d5726c02ac969ea6452c2a5c00c02cfab25a7d5726002ac969f564504035800c02ac969f554080600300ae6ac969f5201800b6ecf969f56442a600300bbe5a725914b1800c02b17d5914b03b6
  | 6, 8, 7 => 0x31fb3eac969f5645800c02ac96a277d4e8600300a722d7d5913c5800c02ac969f564510600300ab2567d591361800c02ac96a2176191600300ab25a6192c181800c02a8969f56452c6002f596a2d7d5914b1800c02ac9d65a761916002e7ab25a7d5914b1800c02d7ab2397d591600323a725a7d5913c5800c02dbab25a7d58e600300ab25a6452c175800c02ac969f66452c6
  | 6, 8, 8 => 0x300ab25a761915c9b00ab25a7d5d8644a9700300b6eac96a2955d800c02ac969f54d480600311ab25a791914b1800c02ac969f56452d6003009692c200600a9b00a7289969f56452c700300b6eac969d8201b00ab25a7d5674b0b4700300ab29c969d8645800c02dbab25a7d4796002dbb3eac7d591109800c1eac969f54b07c600300a96537d5914b1800c02ac8b5f5644f16
  | 6, 8, 9 => 0xc02ac969f559d2c0cdc00bd6ac8b5f56452c600300ab25a7817c4b1800969f56452c0a80d600300ab25a7d58a4b1800c02ac8f1f56455e6002efbb25a725914b1800c02dbab25a7c5916c02d7ab25a7d5912a5c00c022d7d5914b00e600300ab1f550480109b00ab23c7d5914b0a9700300ab25a8a5d8645800c02ac969f570191600000c02ac8f1f5645400c02ac969f5644f56
  | 6, 8, 10 => 0x2ac969f52a480035800c02ac9699d4b0606c02dbab25a7d5912d1c00c02ef96a1072591600300ab25a7d51f201800c02dbab25a6445a6c02ac969f5644d42a5c00c02ac939f56452c600300ba6ac969f55c9800b3eac969f564557600300ab25a7d591405800c02ac4b08018042600300b6eac969f5619800bd6ac969f564513600300ab25a7d5904b1800c02ac969f5715916
  | 6, 8, 11 => 0xc02ac969f564416600300ab25a6352c181b00a725a7d56755d2c700300a625a7d5914b1800c6aac969e46452c6
  | 7, 0, 0 => 0x300ab29c969f54b080700300ab25a7d5c959d2c700300ab25a725914b060700000c02ac94df56452c600300ab25a7d5914b0657c02ac969f56452c41ca9800300ab25a895f559d2c700300ab275969f54b080700000c02ac93df56452c600000ab1f56452c1080d600300ab25a7d5c66452c700300ab25a7d5805792c7002ac969f5645674b00d70031fc02dbab25a7d5917c02ac969f56452c2a42a80030ec02ac969f5644a97
  | 7, 0, 1 => 0x300ab25a7d5914b074700300b6eac969f564557700300ab25a7d5674b0a9700300ab25a6452c2a460700000c02ac969f564504600300ab25a7d5675512c700300ab22d7d5c26452c700300ab25a7d5913c4c9700300ab25a8a5f54b080700300ab25a7d5912a4a4700300ab292969f56452c700300bbe5a7d5914b02a700300969f56452c0a80d700308c02ac969f56452c7c02ac969f56452c330a9800300ab25a7d591458ed7
  | 7, 0, 2 => 0x300ab286969f5644f1700300ab294969914b060700300ab25a7d5be644d8700300ab25a8b5f56452c700300a725a8b5f56452c700300bbeac7d5914b042700300b6eac969f572591700300ab1f56452c1080d700300ab25a7d5914b05c700300ab25a7d591360d4700300ab25a8a5f5644ea700300ab25a921f5644a9700000c7eac921f56452c600300ab25a7d5a4644a970031ac02ac969e46452c700000c02ac969d86452c6
  | 7, 0, 3 => 0x300ab25a7d5db6452c700000c025a7d5914b02a600000ab29c969f564516600000ab25a7d5913c40d600323ab29c969f56452c700300aceac969f54b080700300ab25a7d5914b059700313c02ac969f56452c700300b6eac969f5644a9700300ab25a7d5c264516700300ab25a6454d4b060700300ab25a7d5bc6452c700300ab25a7d591600a970030ec02ac969f5644d8700300ab1f56452c10836700300ab294969f559d2c7
  | 7, 0, 4 => 0xc02ac7d5914b042600300ab25a8fdf56452c700300ab25a7d5e66452c700300ab25a7d59159d2c700300ab25a921f5644d8700300a725a7d59159d2c700000c02ac969f52a480600300b6eaca525a7d591700300ab25a7d5be4b0cc7c02ac9a25a7d5914b0a9800300ab25a7d5674b0d8700300ab25a6452c360607002ac969f56452c0340770031fc02ac921f56452c700300969f56455e4b02a700300ab25a855f5645167
  | 7, 0, 5 => 0x300ab25a7d5913c40d700300ab25a7d5b06452c700300ab25a7d5914e12c700300ab25a7d591600d8700300ab25a7d5914b0d0700300b9aac969f54b080700300ab275969f564516700300ab25a7d5914b030700300ab25a7d5914b0ea700300ab1f56455e4b04270030cc02ac969f56452c700300af6ac969f56452c700300ab270969f56452c7002ac969f56452c4580d700300969f56452c0a8237002ac97a5a7d5914b00d7
  | 7, 0, 6 => 0x2ac969f5709914b00d700300969f5791914b02a700000c02ac969f536080600000c025a7d5910a821600300ab25a7d5674b060700300ab25a7d5b96452c700300ab25a7d59158d2c70031ac02ac969f54b080700300ab25a8a5f564516700300ab29f969f56452c700300b6eac969f5644d8700300be2ac969f54b080700300ab25a6452c18056700300bbeac969f5644f1700300ab29c969f564516700315c02ac96a297d52c7
  | 7, 0, 7 => 0x300ab25a7d5914b007700300ab25a7d5914b06d700300ab25a811f56452c700300ab25a7d591578f1700300b6eac969f5644607c02ac969f56452c3c4a9800000c02ac969f5644f1600300ab1f5791914b042700300ab25a7d5914b1137002ac96a157d5914b00d700300ab25a7d5a86452c700300ab25a8b1f56452c700300be25a8b5f56452c700000ab25a7d5914d40d6c02ac969f56452c2a480800300b12ac969f5644d87
  | 7, 0, 8 => 0x300ab286969f55792c700000bd6ac969f56452c600300ab25a7d5914b116700300be2ac969f564513700300ab25e969f56452c700300b9a5a7d59159d2c700300ab25a7d5914b0ed7002ac9d65a7d5914b00d700323c02ac969f5644a97c02ac969f56452c2a49a800000c02ac9d5f5644f1600300be2ac8b5f56452c700324c02ac969f56452c700000c02ac969f56449a600300ab25a7d5914b09f7c02aca7286969f56452c8
  | 7, 0, 9 => 0x300969f56452c41c2a700300ab261969f56452c7c02b9ab25a7d5914b0a9800300ab25a7d5f16452c700300ab25a6452c1805c700000c02b9ab25a7d591600300ab28c969f56452c700300ab271969f56452c7002ac96a297d5914b00d700300b9aac969f564516700300ab25a8a5f555d2c700300ab25a7d5a66452c700300969f56452c1082a7002aca725a7d5914b00d700300ab25a7d5914d40d700318c02ac969f56452c7
  | 7, 0, 10 => 0xc02dbab25a76191600300ab25a6452c18059700300ab2a5969f56452c700300ab25a7d5e4644f1700300bd6ac969f56452c700300ab1f56452c1082a70031ac02ac969f564516700300bfeac969f56452c700300969f56452c3302a7002dbb3eac969f56452c700323c02ac959f56452c70030ec02ac969f54b080700300ab25a7d5be4b080700300be2ac969f564516700300ab25a8b5f559d2c700300ab25a8b5914b0607
  | 7, 0, 11 => 0x300ab286969f5644a9700300ab25a7d5915692c700300ab1f56452c33042700300ab265969f56452c700300bb6ac969f56452c700300ab25a805f56452c700000c02ac969f564535600300ab26b969f56452c700304c02ac969f56452c700323c02ac969f5644d8700000c025a7d5674b02a600000c025a6452c1802a6c5700ab25a7d5914b0a9800300ab25a86df56452c700300ab1f56452c41c42700300ab25a7d5c26452c7
  | 7, 0, 12 => 0x300ab275969f56452c700300ab25a89df56452c700000c02db969f56442a600000ab25a7d5912a40d6c02aca725a7d5c86452c800000c02ac969f56451f600300ab25a921f54b080700000c02ac7d5674b042600000c02ac6452c18042600300ab25a645674b060700300ab25a8adf56452c700300ab25a7d5ac6452c700300ab25a7d5914b0ca700300ab25a855f56452c700300b6eac96a2d7d591700000c02ac7d591504426
  | 7, 0, 13 => 0xc02dbab1f564442600300b6eac969f5645677c02aca725a7d5915792c800300ab276969f56452c700300ab25a7d5914b091700300ab25a7d5913c442700300b6eac969f54b0807002e6ab25a7d5914b00d700300ab29c969f56452c700300ab25a7d5ee6452c70031fc02ac969ee6452c700000c3aac969f564516600300ab25a7d5804b080700300ab25a725c26452c700000c02db969f564507600300ab25a7d5915852c7
  | 7, 0, 14 => 0x31aab25a7d5914b00d700300ab25a7d5912a40d700300ab25a7d5ae6452c700300ab25a7d59141cf1700300ab286969f5644d8700300b5eac969f564516700300ab25a8a5f56452c700300ab25a7d591360d27002f8ab25a7d5914b00d700300ab25a7d5915c92c700300ab25a7d5913c42a700300ab263969f56452c700300ab25a7d5b959d2c700300ab25a7d56758d2c7c7f00ab25a7d5914b0a9800000c02ac969f5644af6
  | 7, 0, 15 => 0x300ab2488b5f56452c700000c02ac969f559cf1600300ab25a8a59155d2c700000c02ac969913c4606c02ac969f5645574b0a9800000c56ac969f56012c600300ab283969f56452c70030ec02ac969f564516700000ab25a7d5913600d600300ab25a7d5be64516700300ab25a8a1f56452c700300ab294969c26452c700300ab25a7d5913c4cc700300ab25a7d591458d47002aca725a7d5e46452c700300bbeac969f5644a97
  | 7, 1, 0 => 0x30bc02ac969f56452c700300969f56452c2002a700300bbeac969f56450e700300ab1f56452c1083a700300ab25a7d5674b116700300ab25a6452c458607c02aca725a7d5e46452c800300ab25a7d5914b0ba70031ac02a5969f56452c700300ab25a7d5916192c700326c02ac969f56452c700300aceac969f56452c7c02ac969f5725914b0a9800300969f56452c0a826700000c02d0ab25a7d591600300ab25a7d5915752c7
  | 7, 1, 1 => 0x315c02ac93df56452c700311c02ac969f56452c700300969f56452c3c42a700315c02ac969f56012c700300bbe5a7d5c96452c700300ab25a7d591578a9700300ab25a855914b0d8700300bbeac969f5644d8700300ab25a8f1f56452c700300ab25a921f564516700300ab25a7d5913600d700300ab25a921f5644ed700300ab25a7d5914b06e700307c02ac969f54b080700000c02a2969f56452c600000c02ac969f5644a96
  | 7, 1, 2 => 0x300ab25a7d5913c4eb700000c02ac959f56452c600300ab1f56452c3c442700300ab25a911f56452c700300ab25a7d5916352c700300be2ac969f56452c700300b6eac969f564516700000c02ac969f56454d600300ab25a7d59d6452c700300ab25a7d5914b094700324c02dbab25a7d59170031fc02a8969f56452c700300ab25a7d591601167c02aca525a7d5914b0a9800300ab1f56452c20042700300b9aac969f56452c7
  | 7, 1, 3 => 0x300ab25a855914b0607c02ac969f56452c360a9800320c02ac969f56452c700000c02ac969f5644d860031fc02ac969f56292c700000c02ac969f545880600300b92ac969f56452c700323c02ac969f54b080700300ab25a7d5914b000700000c02ac969f56450e60030eab25a7d5914b00d70031ac02ac969f56452c700300ab25a7d5c259d2c700300ab25a709914b0607002ac969f56f9914b00d700000c02ac969f5644c16
  | 7, 1, 4 => 0x300ab25a7d5914b0c8700300be2ac969e06452c700300ab25a7d5914b02170031aab25a7d5e46452c700300ab25a7d5e4644a9700000c02ac969f564525600300bbaac969f56452c700300ab272969f56452c700300ab25a815f56452c700300ab288969f56452c700300ab25a7d591578d8700300ab25a841f56452c700300ab25a7d5914b03e700300ab25a7d5674b0ca700300ab25a855f559d2c700300ab25a7d5914b02f7
  | 7, 1, 5 => 0x2ac969f5645804b00d700300ab25a7d58055d2c700000c02ac969c9644d86c02ac969f56452c360c1800300ab29c969f559d2c700300ab29c969914b060700000c02ac969f564522600300b6eac96a157d591700300ab25a7d5913c480700315c025a7d5914b02a7002ac96a487d5914b00d700300ab275969f559d2c700300ab275969914b060700300ab27c969f56452c70031cc02ac969f56452c700300b6eac969f5709917
  | 7, 1, 6 => 0x300ab25a7d591458cb700300ab25a7d5e4644d8700300b6eac9d65a7d5917002ac969f56452c03406700300b5eac969f56452c700300ab286969f54b0807002dbab25a7d5914b00d700315c02ac7d5914b042700300ab273969f56452c700300ab25a7d5d86452c700300ab25a7d5914b001700300ab25a8a5f559d2c700300ab25a8a5914b060700300ab284969f56452c7c02ac969f56452c2a460800300ab263969914b0607
  | 7, 1, 7 => 0x323c02ac969f564516700300ab25a7d52c2007c70031fc025a7d5914b02a700300ab25a7d5915f12c700300ab25a7d5914b024700300ab25a7d59141ca9700300b6eac96a297d591700300b6eac969f564572700300ab1f56452c1083b70030ec02ac969f56452c700300ab25a7d5912a42a700300ab25a7d5be6452c700000ab25a7d52c2000d600300b6eaca725a7d591700300ab25a7d5914b0d4700300ab25a7d5912a4427
  | 7, 1, 8 => 0x300b86ac969f56452c700000c025a7d59d4b02a600300ab25a7d52c2000d70000000300ab25a76191500300ab25a865f56452c70031fc02ac7d5914b042700000c02ac969f559ca9600000c02ac969912a460600300ab25a7d5914b0a47c2300ab25a7d5914b0a9800000b3eac969f56452c600300ab2487d5c26452c700300bdeac969f56452c700300ab25a7d5915052c700300ab25a7d591330a97c02ac96a2d7d59155d2c8
  | 7, 1, 9 => 0x300ab25a851f564516700300ab25a7d5914b038700300ab25a7d5913602a700300ab25a7d59145906700300ab294969f5645047c02ac96a2d7d5914b0a9800300b9aac969f559d2c700300b9aac969914b060700300ab25a7d5916292c700327c02ac969f56452c700300ab25a7d59136042700300ab25a921f56452c700315c02ac969f5644f1700300bbeac969f54b080700300969f5645574b02a700300ab25a7d5a46452c7
  | 7, 1, 10 => 0x300ab25a7d5914b006700300b6eac96a3c7d591700300ab25a7d591360cc700300ab25a831f56452c700300b6eac969f56452c700300b3eac969f56452c700306c02ac969f56452c700300b2aac969f56452c700315c02aca1a5a7d52c700300ab1f5645574b042700300be2ac969f559d2c700300be2ac969914b060700000c02ac9699153460600300ab25a7d5916012c700300ab25a7d59141cd8700300969f5725914b02a7
  | 7, 1, 11 => 0x300a525a7d5914b02a700300beeac969f56452c700300ab25a7d52c20077700000c02ac969f54b080600300ab25a7d5c76452c700000c02ac969f56f8cc600300b9adbab25a7d591700300ab268969f5644a9700000c02ac969f559cd8600000c02ac9699136060600300ac6ac7d5914b042700300ab1f5725914b042700300ab286969f564516700300969f56452c2a42a70031ac02ac969f559d2c70031ac02ac969914b0607
  | 7, 1, 12 => 0x300ab2947d5914b042700300ba6ac969f56452c7c02ac96a487d5e46452c800000c02ac969f5644d060031ac02dbab25a7d591700300ab25a7d5914b054700000c02ac969f5644ea60031fc02ac969f5644f1700300b12ac969f56452c700000c02ac9c25a7d591600000ab25a7d5914580d600300be2dbab25a7d591700300ab1f56452c2a442700323ab25a7d5914b00d7c02ac969f5645674b0a9800300ab25a7d55e4b0807
  | 7, 1, 13 => 0x300ab25a7d5c9644f1700000c8e9c969f56452c600315c02ac969f56451f700300bbeac969f564516700000c02ac969f54b08b600300ab25a7d5914580d700307c02ac969f56452c7c02ac969f56455e4b08d800300ab25a7d59155cf1700000c02ac969f56e591600300ab25a7d5914b08d700300ab1fe7d5914b042700300969f56452c3602a7c02ac969f56452c458af800300ab25a7d5914b08f700300969fc7d5914b02a7
  | 7, 1, 14 => 0x30ec02ac969f559d2c70030ec02ac969914b060700314c02ac969f56452c700305c02ac969f56452c700300ab25a7d5913c4a9700300ab25a7d5be59d2c700300ab25a6f9914b060700300ab25a7d5914b0cb700000c02ac969f5645136002aca1a5a7d5914b00d700300ab25a7d5e44b0807c02ac969f56452c3c4ba800300ab286969f555d2c700300ab25a7d5912a480700300ab1f56452c360427002ac969f5655914b00d7
  | 7, 1, 15 => 0x300ab25a7d5b46452c700300ab25a7d59157916700300ab25a7d59154d2c7c02ac969f56452c458a9800000c02ac969f564516600323c02ac969f56452c700323c029c969f56452c700000c02ac969f5644ed600300ab294969f5644f1700300ab25a7d5912a49a7c02ac969f56452c2a49f800300b6eac8f1f56452c700300969f56452c1802a700300b6eac969f576191700300ab1f567d914b0427c02ac96a047d5914b0a98
  | 7, 2, 0 => 0x300ab25a7d5914b0fe700300ab25a7d5913c4d8700300ab293969f56452c700300ab25a7d52c20042700300ab25a861f56452c700300ae6ac969f5644a970030dc02ac969f56452c700300ab25a921f559d2c700300ab25a921914b060700300ab25a7d5914b050700316c02ac969f56452c700300ab25a7d5913608070030ec02dbab25a7d591700300ab25a7d59156d2c700300ab1f56452c18042700300b6eac969f56f9917
  | 7, 2, 1 => 0xc02ac969f5709914b0a9800300b6eac969f559d2c700300b6eac969914b060700300ab25a7d5914b025700306c02ac969914b060700300ab25a7d52c41c80700300ab2867d5c26452c700300ab25a851f56452c700300ab25a7d5914b0c9700300ab25a7d58059d2c700300ab25a645804b060700300ab25a7d5914b106700000b6ecfab25a7d591600300ab25a7d52c2002a7002efab25a7d5914b00d700300ab25a7d5914b0857
  | 7, 2, 2 => 0x300b6eac969f564580700300ab25a82df5644f1700000c02f88b5f56452c60030096a2d7d5914b02a700300ab25a7d5e4645167c02aca725a7d59155d2c800000c02ac9692c200606c02ac96a157d5914b0a9800300ab286969f56452c700300ab25a7d5914b0d2700300b6eac96a487d591700300ab25a7d5956452c700300ab25a7d52c33080700300ab25a8a5c26452c700315c02a2969f56452c700315c02ac969f5644a97
  | 7, 2, 3 => 0x300ab25a7d5914b07c700300ab25a7d5914b0c6700300ab22d7d5914b0427002b0ab25a7d5914b00d7c02ac9d65a7d5914b0a9800300bd2ac969f56452c700300ab25a7d5914b06b7002ac969f56455e4b00d700300acaac969f56452c700300ab291969f56452c700000ab25a7d5914b00d600300ab25a6452c180547c02aca725a7d5c96452c800300ab25a7d5913c460700300b6ecfab25a7d591700300ab25a7d5ba6452c7
  | 7, 2, 4 => 0xc02a5969f56452c600000c01f56452c1082a600300ab25a7d5914b004700300969f5645674b02a700300ab282969f56452c7c02ac96a297d5914b0a9800000c02aca19f55792c600000c02ac969f56e56760031fc02ac969f5644a9700300beedbab25a7d5917c02ac969f56452c2a491800315c02ac969f5644d8700300bbeac969f55dd2c7002ac969f56452c03405700000c02dbab25a7d4806c02aca725a7d5914b0a98
  | 7, 2, 5 => 0xc02ac969f55dd2c600314c02ac969f559d2c700300ab25a7d59145907700300ab25a7d59155ca9700300ab1f5645674b04270031ac02ac969f56192c700300ab25a7d5914582a700300969f5645384b02a700300ab25a7d5c16452c700300ab25a7d5914b036700300ba6dbab25a7d591700300ab25a7d59145842700300bbeac969f56452c700300ab25a7d5914b047700300ab25a7d5914b00d7c02aca7294969f56452c8
  | 7, 2, 6 => 0xc02ac969f56452c600300bbeac969c96452c7002efbb2ac969f56452c700000c02ac969f559d16600000c02ac969f54b078600000c02ac9699145860600323c02ac969f559d2c700323c02ac969914b060700300ab25a7d5514b080700000c02ac969f5644ba60031fc02ac969f5644d8700300ab25a8b5f5644f1700300ab25a7d5c9644a9700300ab25a7d591458cc700300ab25a7d5c86452c7002ac969f5791914b00d7
  | 7, 2, 7 => 0x300ab25a7d59155cd87c02e6ab25a7d5914b0a9800300ab25a7d5914b005700300ab29b969f56452c700300ab2a8969f56452c700000c025a7d5913c42a600300ac2ac969f56452c700300ab25a7d5914b128700300ab25a7d5914b04d700300b8aac969f56452c700300ab25a7d5915792c700300ab25a7d56756d2c700000c02ac96a15644d8600000c02ac96a3c7d59160031fc02ac969f564525700300ab25a7d5914b0777
  | 7, 2, 8 => 0x300969f56452c4582a700300ab25a93df56452c7002ac969f56452c1080d700300ab25a7d5c9644d8700000c02ac7d5913c442600300ab28f969f56452c700300ab25a7d5915592c700300ab25a7d59159cf17c02f8ab25a7d5914b0a9800315ab25a7d5916012c7c02ac969f56452c2a494800300ab25a7d52c3c480700323c02dbab25a7d591700000c02ac969f564494600300ab25a7d5914b023700300ab294969f5644a97
  | 7, 2, 9 => 0x300bf6ac969f56452c700300ab1f56452c45842700000c02ac96a107d591600300ab286969f559d2c700300ab286969914b060700300bcaac969f56452c700300ab25a7d591360a9700300ab25a7d5bd645167002ac969f56452c41c0d700300ab25a7d5913c4d0700000bb2ac969f56452c6002ac969f56452c0a80d7c6b00ab25a7d5914b0a9800300ab25a94df56452c70030cc02ac969f5644f1700000c02ac969e06452c6
  | 7, 2, 10 => 0x300969f5709914b02a700300ab25a7d5915892c700300acaac969914b060700300b6eac969f55c92c7c02ac969f56452c330c6800000ab25a7d5674b00d600000ab25a6452c1800d600000c02ac969ea6452c600300ab294969f5644d870031fab25a921f56452c700300ab285969f56452c700300ab25a7d5e46452c700000c02ac969f564421600000c02aca51c26452c6003009865a7d5914b02a7002ac969f56452c3300d7
  | 7, 2, 11 => 0xc02ac969f57099159d2c800300ab25a7d5916092c700300ab25a7d5912a460700315c02ac969f54b080700300ab25a825f56452c700300ab25a7919155d2c70030096a157d5914b02a700300ab25a7d591360c1700300ab22d7d5914b0f1700300bbeac911f56452c700300ab25a859f56452c700300b6eaca1a5a7d591700304c025a7d5914b02a700300ab25a7d5914b031700300bb2ac969f56452c700300ab278969f56452c7
  | 7, 2, 12 => 0x300ab25a7d5913c4ed700000c02ac969f5644d4600300ab2157d5914b042700300bbeac969f559d2c700300bbeac969914b060700300ab25a7d5674b00d700300ab25a6452c1800d700300ab25a7d59145880700300ab25a791c96452c700000c02d7ab25a7d591600300be2ac969f55f12c700000c02ac8f1f56452c600000b6eac969f56440d600300ab282969f559d2c700000c02ac969f576191600300ab1f5709914b0427
  | 7, 2, 13 => 0x300ab2757d5914b04270030096a297d5914b02a7c02ac96a487d59155d2c800300ab25a7d5914b107700300ab296969f56452c700000c02ac911f56452c6c3b00ab25a7d5914b0a9800300ab25a7d5914b016700300ab25a7d5914b02a700300a725a7d5914b02a700300ab25a7d591534607c02ac969f56f9914b0a9800300ab25a7d591458f1700300ab25a7d5a16452c700300ab25a7d5914b0427003009d65a7d5914b02a7
  | 7, 2, 14 => 0xc02ac969f559d2c600300ab25a7d5914b104700000c029c969f559d2c600000c02ac969914b060600300ab26c969f56452c7c02ac969f56452c2a4a4800000c02ac969f5644a460031fc02ac969f54b080700308c02ac969f5644a9700000002cfab25a7d591500300ab29c7d5914b042700300ab25a7d59136060700300bbedbab25a7d591700000c02ac969f564541600300ab25a7d5914b0cc700300b6eac969f56440d7
  | 7, 2, 15 => 0xc02cfab25a7d591600000c02caab25a7d5916c02ac969f5645804b0a98002ac969f56452c2000d700300ab25a7d5e4644d4700300ab25a7d5574b080700317c02ac969f56452c700300ab25a855f5644f170031ac02ac94df56452c700300ab25a8b5f5644a97c02ac96a487d5914b0a98c02ac969f5691914b0a9800300ab25a7d5c2644f1700300ab25a7d5675792c700300ab25a6455e4b060700300ab2297d5914b0427
  | 7, 3, 0 => 0x300ab25a7d52c2a480700300ab25a7d5bd6452c700300ab268969f56452c700300ab28496a487d52c700300ab275969f5644f1700300ab25a7d5bf6452c7002aca725a7d5914b1167002ac969f56452c3c40d700300b6eac969f56455e700300ab25a845f56452c700000c025a7d5912a42a600300ab25a7d5c94b0807c02dbab25a7d5914b0a9800300ab25a7d5910a821700315c02ac969f564516700000c02dbab25a7d5916
  | 7, 3, 1 => 0x300be25a7d5914b02a700300ab25a8a5f5644f1700300ab25a8b5f5644d8700300969f5675914b02a700300ab25a7d5914b0eb70031dc02ac969f56452c700323c02ac969f16452c700300ab25a7d5e459d2c700300ab25a791914b060700300ab25a87df56452c700000c02c4ab25a7d591600000c02ac7d5912a442600300ab25a7d59159ca9700300b9a5a7d5914b02a700300ab29c969f5644f17c02ac969f5645574b08f8
  | 7, 3, 2 => 0x300ab25a7d5915452c700300ab25a7d5914b03a700300be2ac7d5914b042700000c025a7d5913602a600300ab25a7d591458af70031fc02ac969f564516700000c02e6969f559d2c600300bcadbab25a7d59170031ac025a7d5914b02a700300b9aac7d5914b042700300b8eac969f56452c700300ab25a7d5914b00e700300ab294969f54b080700300ab25a7d5914b002700300ab25a7d5914b109700300ab286969f5644fe7
  | 7, 3, 3 => 0x300ab2487d5915792c700300ab25a7d5914b080700000c02ac7d59136042600300ab25a7d5be644cc700300ab25a7d59159cd8700315ab25a7d5914b00d700300ab25a7d52c20076700300ab25a7d52c20078700300ab25a7d59150442700300ab25a7d52c36080700300969f56452c0a82170031ac02ac7d5914b042700300b96ac969f56452c700300ab25a7d5914b026700300b6eac969f5791917002ac969f56452c034087
  | 7, 3, 4 => 0x300ab25a7d5674b02a70030ac02ac969f56452c700300ab25a6452c1802a700300ab25a7d5914b0f1700300bdaac969f56452c700300ab25a7d591360d07c02aca725a7d5c26452c800300ab25a685914b060700300ab25a7d5674b042700300ab25a6452c18042700300ab25a7d59155d16700323c02ac969f56352c700300ab25a7d5913c4ba700300ab1f56452c1083e7002ac969f5645354b00d700321c02ac969f56452c7
  | 7, 3, 5 => 0xc8f00ab25a7d5914b0a98002ac969f56452c03409700300ab2757d5914b0f1700300ab25a7d5914b09a700300ab25a7d5674b0cc700300ab25a6452c33060700300ab25a7d5912a49f700300b9aac969f5644f1700300ab25a81df56452c700300ab25a92df56452c700000c02dbab23c7d5916c02edab29c969f56452c800300ab25a7d5674b107700300ab25a6452c41c60700300ab25a811f5644a9700300ab25a7d5c9645167
  | 7, 3, 6 => 0x300ae6ac969f56452c700300ab294969f56451670030ec025a7d5914b02a700300b6eac969f56450770031ac02ac969f5644f1700300969f56f9914b02a70031fab25a7d5914b00d700300ab25a7d5914b08b700300b6eac969f564416700300b6eac969f56442a700000c02ac969674b060600300be2ac969f5644f1700323c02ac969f564528700300b6eac969f564442700300ab25a7d52c20060700300ab25a7d591458a97
  | 7, 3, 7 => 0x2ac969f5645574b00d700000c02ac969f55c92c600300ab25a7d5c2644a9700000c02dbab25a7d56760030ec02ac7d5914b042700000c02dbab25a64460600300ab25a84df56452c700300ab1f56f9914b0427c02aca725a8a5f56452c800300ab25a7d5914b0087002f8bd6ac969f56452c700000c02ac969f5644fe600300b6eac969f5644cc700300969f56452c0a824700300ab25a7d5bb6452c700000c02ac96a277d52c6
  | 7, 3, 8 => 0x300ab25a7d5914b11f700000c02ac96a2955d2c600300ab25a7d52c20074700300ab25a7d5914b0587002ac969f5725914b00d700300ab1f5645414b04270030096a487d5914b02a700300ab25a855f5644a97c02aca1a5a7d5914b0a9800300ab25a7d5914b012700300ab25a7d5914d52c700300ab25a8a5f55792c70031bc02ac969f56452c700300ab25a7d591458d8700315c02ac969f56452c700300b6eac969d86452c7
  | 7, 3, 9 => 0x30eab25a7d5914b116700300ab1f56452c10838700000c02ac969f56192c600300ab27096a2d7d591700300b6e5a7d5914b107700300ab25a89df57912c700300ab25a7d5914b009700300ab275969f5644a9700300b6e5a7d5914b02a700000c02ac969f16452c600300ab25a8b5f54b080700300ab2487d5914b0427002ac969f56452c2a40d700300ab25a7d5914b03b700300b42aca725a7d591700300969f5645804b02a7
  | 7, 3, 10 => 0x300ab25a7d5b56452c70031fc02ac969f56452c700000c025a7d52c2002a600300ab25a7d5be644f1700300ab274969f564516700300ab26b969f5644d8700300ab25a959f56452c700300ab25a7d591458607002aca525a7d5914b00d700300ab25a7d5912a491700300ab1f5645804b042700300ab25a7d5914b0b4700300ab25a7d5c2644d8700300ab25a7d5914b003700300ab2a2969f56452c700300ab29c969f5644a97
  | 7, 3, 11 => 0x300ab25a7d5914b04e7002ac969f56452c3600d700000c02ac7d52c20042600300ab25a7d5674b080700300ab25a6452c200607002ac969f97d5914b00d700300ab25a7d5914b0337c02efab25a7d5914b0a9800315c02ac969ea6452c7c02ac969f56452c2a40d800300ab25a7d5ac644d8700300ab25a855f5644d870030ec02ac969f5644f1700300ab25a8a5f5644a9700300ab25a7d5914b0af700300b6eac7d5914b0427
  | 7, 3, 12 => 0x300ab25a899f56452c700300ac6ac969f56452c700300b42ac969f56452c700300ab25a7d5c96452c700300a725a7d5c96452c700300ab25a921f5644f1700300ab29c969f5644d8700300ab25a7d5e06452c700300ab25a895f56452c700300ab25a7d5674b0f1700300ab25a6452c3c460700300ab275969f5644d87c6b00ab29c969f56452c800000c02ac969f56352c600300ab25a7d59155d2c700000c02ac969f56752c6
  | 7, 3, 13 => 0x300ab25a7d5ea6452c7c02ac969f56455e4b0a9800300ab25a7d5674b08b700000c02ac969f564528600300ab25a791c26452c700300b6eac969f5644f1700300b2aac969f5644f1700300ab2947d5c26452c700300ab25a7d5914b0a9700300ab2867d5915792c700300ab25a7d5b964567700300ab25a7d5915512c700300ab25a7d591600f1700300ab25a8a5f5644d8700300b6eac969f564480700000c02ac969ee6452c6
  | 7, 3, 14 => 0x31ac02ac969f5644a9700300ab25a841f572591700300ab25a7d5915dd2c700000c025a7d5914582a600305c02ac7d5914b042700323c025a7d5914b02a700300ab25a7f9f56452c700300ab25a7d5915352c700300be2ac969f5644a9700300baeac969f56452c700300ab25a7d5912a494700000c02ac969f53c480600300ab294969f56452c700300b9aac969f5644a9700300ab25a8b5f5645167002ac969f56452c1800d7
  | 7, 3, 15 => 0xc02ac7d59145842600300ab25a7d59159d16700300ab25a7d5914b078700300ab25a6452c18058700323c02ac7d5914b042700300ab25a7d5914b0d8700322c02ac969f56452c700300ab25a7d52c4588070030bc02ac969f5644d8700300ab25a7e5f56452c700300ab25a7f1f56452c700300ab25a7d5914b10e700315c02ac969f559d2c700315c02ac969914b060700300ab25a7d5914b0c1700000c02aca125a7d52c6
  | 7, 4, 0 => 0x325c02ac969f56452c700300ab269969f56452c700300be2ac969f5644d8700300ab25a849f56452c700000c02ac969f55f12c600300969f56452c0a825700315c02dbab25a7d591700300ab25a7d59f6452c700000c02dbab25a7d572600300b9aac969f5644d8700000c02ef969c96452c6c02ac969f56452c41cb48c02ac969f5791914b0a9800300ab25a7d5914b1257002aca725a921f56452c700300ab25a7d5914b0767
  | 7, 4, 1 => 0x300ab274969f56452c700300ab25a7d5914b06070031fc02ac969f559d2c70031fc02ac969914b060700300ab25a7d59d4b02a700300ab289969f56452c700300ab25a725914b0d8700300ab25a7d5c24b080700300a1a5a7d5914b02a700300ab25a82df56452c70031ac02ac969f5644d87002ac96a2d7d5914b00d700300ab25a7d5914b122700000c02ac8b5f5644f1600000c02a8969f56452c600300ab25a7d5914b0567
  | 7, 4, 2 => 0x31ac02ac969f564522700300ab25a645574b060700300ab25a7d5be644a9700000c6aac969e46452c6c02ac969f56452c2a442800323c02ac969f5644f1700300ab25a7d591360c8700300ab25a7d5c2644d0700300ab2867d5914b042700000969f56452c0a80d600000c02ac969f56292c600300ab25a855f54b080700300ab25a7d5914b010700300ab265969f54b08070000000300ab23c7d591500300ab25a805f54b0807
  | 7, 4, 3 => 0x300ab25a7d5b4644f1700000c02ac969f564416600300ab25a7d56755d2c7
  | 8, 0, 0 => 0x300ab25a7d591361b1ac02ac969f56452c7c02f8ab25a7d5914b1f00b9aac969f56452c700300ab25a7d5912a5b00ab25a8a5f56452c7c02aca725a7d5914b1f00ab275969f56452c7c02ac96a157d5914b1f00ab25a7d5c26452c7c02ac969f56452c459c00c02ac969f5644f1600300ab1f56452c109b00ab25a7d59159d2c700300969f56452c0a9b00ab25a8b5f56452c7
  | 8, 0, 1 => 0xc02ac969f56452c109f00ab25a7d5e46452c7c02ac969f56455e4b1c00c02ac969f56452c6c02efab25a7d5914b1f00ab25a7d5914b00d7002ac969f56452c035b00ab286969f56452c700300ab25a7d591459b23c02ac969f56452c700300ab25a7d52c201b00b6eac969f56452c7c02ac969f5645804b1f00ab25a921f56452c7c3b00ab25a7d5914b1f00ab25a7d5be6452c7
  | 8, 0, 2 => 0xc02ac969f56452c181f00ab25a7d5914b0d87c02aca525a7d5914b1f00ab25a7d5914b0a97c02ac969f5725914b1f00ab25a7d59155d2c7c7f00ab25a7d5914b1f15c02ac969f56452c7c02ac969f56452c3c5f00ab25a7d5914b080700300b6eac969f5645800c02ac969f559d2c600300ab25a6452c181b00ab25a7d5914b0cc7c02ac969f56452c41df00ab25a7d5914b02a7
  | 9, 0, 0 => 0xc02ac969f56452c6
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
  | 0, 0 => 0xf03f3c0000003cf3e000000ccb2b4000000cd352000000f0c3040000003f030000000003fc00000000000f
  | 0, 1 => 0xfffffffc0003fc00000000000fffffc000003fffff000000fffffc000003ffffd000000ffffc0000003ff00f
  | 0, 2 => 0x3c92500003c0f24940000203c9250000000f24000000203c024000008031c7000001003f03fffffc00fc0c00000
  | 0, 3 => 0x36000000340003600000d03ff27fffffc0ffc9c0000203c9fffffffc0f27fc0000203c925fffffc0f2494cd352
  | 0, 4 => 0x3ffff0000380ffffc0000003ff0000003c0f03f00000f0338e300003800db6b32cad0036da00003400db6800000
  | 0, 5 => 0x3fffffffffc0fffffffff003fffff0c33c0ffffc3f03f03ffff003ffc0ffffc0000f03ffff00003c0ffffc0000f
  | 0, 6 => 0xe036da0032b780036800ca01fc925000d48700094cd3521c0025000d43f00073c30c1fc001c000303f0000c00030
  | 0, 7 => 0xfc00ff003cc3f003fc00000fc00fc003fc3f0036800ff0fc0000003fc00003f000fc00000e30f3cf800038c00f30
  | 0, 8 => 0xfc00fffffffff003ffff00ffc00fff0ffc7f003fc3fff0fc00ff003ffff003fc00ff0fc00ff003fc3f003fc00fc0
  | 0, 9 => 0xfc0700f0c307f01c0003000ffffff003ffffffc0000fffffffff003fcbff27fc00fffffc9ff003fcbf0fffc00ff0
  | 0, 10 => 0x38030f3cf800e00c3c030e036da0c80b780d808320201c0925034d407f24940d0121c0901334d487024040d010
  | 0, 11 => 0xfc3f030fc0c3f0fc0c3f000fc3f030f00c3f0fc0c00000fc3f000fc0c3f0d8083f030fc00000fc0c000fc003f000
  | 0, 12 => 0xffff270fc0cbf0fffc3f030fc3f03fffffff0fc0fc0fcffc3f03ffc3c7f0fc0c3fff0fc3f030fc0fff0fc0c3f030
  | 0, 13 => 0x1cc104334d48730410c1040fc3fff0fffc000fff03ffc0ffffff0fc0ffff03f03f03fffffff0fc0cbfffc9c3f03f
  | 0, 14 => 0xc700f0c004030073c00c1e036dac08237801863020811cc905334140730494c13501fc925304108731c70c1041
  | 0, 15 => 0xfcc71cf0c303f31c73c3001fcc71cf00307f31c7000000fcc700f0c307f30073c30c1fc0618f0c307f00003c30c0
  | 1, 0 => 0xfcff1ff0c307f31fffc30c1fcc71cfffffff31c703cf3efcc71cffc3c7f31c73c3ff1fcc71cf0c33ff31c73c30c1
  | 1, 1 => 0xfcff1fffc3c403e07ffc0f1fcc7fff0ffc4031f8fc3f31fffffff0c33ffce38fc30cefc36daf0c337ff3cf7c30c3
  | 1, 2 => 0x3c825330d480f03f0c0fc203c024f03f3c0f0090c034203c0240000000f0000c0002030821030c480000000c310
  | 1, 3 => 0x1c0000334d407000000000003c924334d080f2484cd31203c900ffc03c0f2400cd00203c900000000000000cd000
  | 1, 4 => 0x1fc9253340087f2494c03421fc925030c487f2494000001fc900334d487f0090cd3521f0821334d48700003ffff0
  | 1, 5 => 0x1fc925fffffc7f249732cad1fc925f3cf4c7f2494ff3721fc925337fc87f2494cd35f1fc925334d487f2494cd350
  | 1, 6 => 0xe3c9da33728bff24f4cd3d2ffc927334dc87ffffccd35f1c36da334d747f3cf4cd3531fff27334d487f27fccd352
  | 1, 7 => 0xfc00003fcdc00ffc00ff002e3f6263c8d8bff3c94cf352ffc9ffffffffff27fccdff2ffc9ff000003f00000cdff0
  | 1, 8 => 0xfffffff3cf7fff3cf7cf3d3fc0000f3cf438c38e70e393ffffff3fffcbfffc9ffffffffff273fcdcbfffc9c00000
  | 1, 9 => 0x73c718f1c6c0036da0c30b400c30830c2c0030c200000000000030c200030000c003000030000c0c
  | 1, 10 => 0xd8c032000003630000d0000d800303000036000000000000c0323400000300c800000c0c030340000030000d
  | 1, 11 => 0xfcf03f3c0003f300fcde000dac032b400db6b00c8d0000d8fffffc000363c0fcf0000d8ccb2b400036300c8d
  | 1, 12 => 0x30da00000000036330cad0030d8cc323400c30b30c2d003000cc00347027670dc9de006d8c0b237f003ff00ffd
  | 1, 13 => 0x3600c0003400d8003000c0036000000000000033200d000000cc800000c36b30cad0030dac0323400c36830c2c
  | 1, 14 => 0xe03618cc823780d80b3202d0036dacc803400d803fffff003600ffc03c00d80332cad003600cc803400d80332000
  | 1, 15 => 0xd8ccb23400db0b32c2d0036c2cc803400db0830c2c0036c200000000d80332c2d0036c0ccb03470d8973235d
  | 2, 0 => 0xe00000ccb283800000000000036daccb2b400db6332c8d0036d8cc803400db6300c8d0036d800000000d80332c8d
  | 2, 1 => 0xe030daccb2b780036332cade000d8ccb28380036300c8de000d800000380000332cade030c2ccb2b38f249732ca2
  | 2, 2 => 0xe036da00003780db6800000e036d8ccb2b780db0b32cade03600ccb2b780d80332ca0e03600cc803780d80000000
  | 2, 3 => 0xe036da0c30b380db6830c20e036da0c003380db6800c0ce036da334d4b80db6b02081e036da0c808380db6800ca0
  | 2, 4 => 0xe036daccb23780db6b32c2de036dacc803780db6b32000e036dacc32b780db6b00c8de036dac0320380db6b0000d
  | 2, 5 => 0xe036dacff2f780db6b32ffde036daccb2bf80db6b32cade036daccb2b780db6b32cade036daccb2b380db6b32ca0
  | 2, 6 => 0xe03fdbccb2b780dbff32cade036daffffff80db6bffffde036dafff2bf80db6bf2fefe036dacfbeff80db6bf3ced
  | 2, 7 => 0xfc36ff003fc3f0dbfc00000fc36daccbff780dbfb32fede036fbccbef7f0db7b32cedfc36dbccb2f78fffff32caf
  | 2, 8 => 0xfc3f03cfc0f400fc03ff00f003f00cfc03780fb6f3ecbdfc37daccf2b7f0dbffffffffc36ffccbff7f0dbff32cad
  | 2, 9 => 0xfc3fffcffff7f0ff6fffffffc3fdbcff2f7f0ff6f32cadfc3fdb0fc0c3f0ff6c00000fc36dacff2f780ff6b3fcad
  | 2, 10 => 0x300e0003c380c0380000000000c0003c3000000000f0003000000003800000000000fcf7defcf3b7f0db6bf3ced
  | 2, 11 => 0x338030f00f80ce0003c00e03380000000000c0003c00c0000000f00000cc38830f2eff07e000fc380c038c00f3e
  | 2, 12 => 0xf3cc00000003c000000000003c00000000000000000000000000ce3803cf0e0338c20f30bbfce0703c0ce
  | 2, 13 => 0x30000f3cf00003003cf3c03c9250f3cc80c20843cf3200c71c0f3cc400e00c3cf300000e30f3cc00000003cf3e
  | 2, 14 => 0x300e00f3cf80c03803cf300300e0003c380c00003cf3e0036da0f3cf400c3083cf3c0030c20f3cc000c30800000
  | 2, 15 => 0x338e00f3cf80ce3083cf3e0338c20f00380ce0003cf3e0338000f3cc00ce0003c00e0330e20f3cf80cc38800f0e
  | 3, 0 => 0x338e30c3cb80ce38c00f0e0338e3003c300ce38c00f000338e30000380ce38c30c2c0338e3f0c3040ce38c00000
  | 3, 1 => 0x338e30f3cf80ce38c3cf3c0338e30f3cc00ce38c3cf0e0338e30f30b80ce38c3c00e0338e30f00300ce38c3c000
  | 3, 2 => 0x33fe30f3cf80ce3fc3cf3e0338e3fffffc0ce38c3ff3e0338e30f3ff80ce38c3cf3f0338e30f3cf80ce38c3cf3e
  | 3, 3 => 0xff38ff0f3ff80ce3fc3cffe03ffff0f3cfc0ffffc3cf3e03ffe30f3cfc0fe3fc3cf3f033efb0f3cfc0fe79c3cf3e
  | 3, 4 => 0xe036daccbeb40c03e300f8f0000d8c03e347fe79cfdf7e1ff9e7334d487f2494fdf72ff3fe30ffcf80cff8c3ff3e
  | 3, 5 => 0xe036dacfb2b40cf8033e00f003600cf80340ce3ef3cfbf0338fb0f3cf80003633cfbd0000d80f3cc38cdbeb32faf
  | 3, 6 => 0xe036daccb2b780db6800000e00000cfbec00cfb8f3ef3f033ee30f3cf800d8033ef3d0036000f3cc38cfb6b3ecaf
  | 3, 7 => 0xf000038cfbef3efbfe33efb0f3cfb8cfbef32cade33efb0000038ce38f3efbee036dacfbef780db683cf30
  | 3, 8 => 0x3c0e0f03c3c0f0363c0c8f0000d8f032340f0073c00cfffc003f000fc0f0003c000f03c000000000000003c000d
  | 3, 9 => 0xd8000000000303c0fcd000000f03f34000003c0fc003c024f03f0800fc0fc0fc0000000f03f0000000000000
  | 3, 10 => 0xd8f03f34000363c0fcc0000d8f03f00000363c0c8d0000d8f0003400036300f8d0000d8003c3000036300c8d
  | 3, 11 => 0x3c000f03f000f0003c000f0300f8f03f3c0c03e000f0e0300e0f03f380003f3c0fcd0000d8f03f3c000363c0fcd
  | 3, 12 => 0x3c0fc0000000f03f300c8d03c0fc0fc0c00f03f00000003c0e0f03f3c0f0363c0fcf03c0d8f0003c0f0003c0fcf
  | 3, 13 => 0x3c0fcf0323c0f03f3c000f03c0fcf000340f03f3c000003c0fcc03e3c0f03f000f0e03c0fc003c000f03f00000e
  | 3, 14 => 0x3c0fcf03ffc0f03f3c0fcf03c0fcf03f3c0f03f3c0fcf03c0fcf03f380f03f3c0fcd03c0fcf03f000f03f3c0f0f
  | 3, 15 => 0x3c700f0c03fff03ffc0fff03c0fff03ffc0fffffc0fcf03c9fdf03f3c0f03ffc0fcf03c0fcfffffc0f03f3c3fcf
  | 4, 0 => 0x3f600fc803c00d803f200d03f0fefc3fbc7f27f7cdfdf1fc9fd334d487f2497cdfd2ffc7fcf0ff3fff1ff3c30c1
  | 4, 1 => 0xe036daf03f0380db6b32cade036da000003800003f2fe003f6fcfcbf3c00d803f2fcde3f6dafcb2bf80db6bf2cad
  | 4, 2 => 0x3f8e30f3cf80fe003fc00fe3f6fefcbfbf8fdbfbc0fcfe3f6feccb2b78fdbf800000e3c0fcfcbfbf80db6bf2fed
  | 4, 3 => 0x338e3ff3ff80ce38c3cf3e0030daff3ff400c3683cf3c000000ff3fc00000003cf3003f8fcff3f3c0fe38ffcf3f
  | 4, 4 => 0x3f8ff0f3cf80fe3fc0000003c0fcff3ffc0f03f3c0fcf03c0fc0f3cc00f03f0000000338fbff3ffc0ce3ec3cf3e
  | 4, 5 => 0x3c900ffc0080003ffff000000000ffc00000000000000e3feffffbfff80db6bfeffd03f8ffff3ffc0fe3ffc0fcf
  | 4, 6 => 0x3600f0003400d8033e00d0036000f003000d8033200d00360000000000c003ff00d000000ffc034000003ff000
  | 4, 7 => 0x33800ffc03800fc03ff00d003600ffc03c00d803ff00d003600ffc03400d803ff00c003600ffc00000d803f200d
  | 4, 8 => 0x3f800ffc03c0fd803ff00f03f600f0003c0f0003ff00f03c000ffc0000f0003c000f033e00ffc03c0cf8003c00e
  | 4, 9 => 0x3ff000f00380ffc003c00003ff000000380ffc000000003ff00cc80340ffc00cd00203ff00003fc00ffc0000000
  | 4, 10 => 0x3ff00ffc0340ffc03ff00003ff00ff003c0ffc03f200f03ff00f0003c0ffc03c000d03ff00f000000ffc033e00f
  | 4, 11 => 0x3ff03ffc03c0ffc03fffff03ff00ffc33c0ffc03ff03f03ff00ffc03c0ffc03ff00f03ff00ffc03c0ffc03ff00e
  | 4, 12 => 0x1fff25334d487f2497ff352ffff1cffc33ffffc73c30c1ffff03ffc0fc0ffc0fff03f03ffffffc03c0ffc97ff00f
  | 4, 13 => 0xe036daffc00380db6b32cade036da000003800003ffca003ffd8fff23c000363ffc8d03ffc2fff0bc7ffc97ff35f
  | 4, 14 => 0xf3cc00fff83fff0fe3ffdafff2bf8fff6bff00fe3ffdaccb2b78fff6800000e3ff00fff2bf80db6bffcad
  | 4, 15 => 0x3ff000000000cfb8ffff3f033ee30f3cf80ce38ffff3e0338e30f3cf800db0bfff3d0036c20f3cf0000003fff30
  | 5, 0 => 0xe036dafffef40fff8ffff3f03ffe3ffc03c0fff8c3cf3e03ffe30000000ffc03fff3f03ff00ffc03c0ffc003cf30
  | 5, 1 => 0x3ff00ffff3c0ffc03ff00f03f6fcffff3c0f03f3fffcf03c0fcf03f3c00db63fffcd000000ffff038fffeffffbf
  | 5, 2 => 0xf3cc38ffffbfffefe036daffffb40ffff3fffcf03fffcffc03c0ffff3c0fcf03fffc0000000fff63fffcf
  | 5, 3 => 0xfc0000ccb283f00000cd350fc000000003ff000000000003fffffffffc0ffffc3cf3e03ffff000000000003ffff0
  | 5, 4 => 0xfc0000ff3fc3f00003f2fe0fc0000f03f03f00003c0000fc0000cfbec3f000003cf30fc00000f0003f0000000f00
  | 5, 5 => 0xfc0000ffffc7f00003ffff0fc0000ffffc3f00003ffff0fc0000ffff03f00003fff30fc0000fff283f00003ff000
  | 5, 6 => 0xffc925334d4bff249400000ffc900ffffcbff0093ffff2fcc71cffffc7f0fc0fffff0fc00ffffffc3f00003fffff
  | 5, 7 => 0xfc0000ffffc3f0000000000fc30c2fffff3fffc9fffff2ffc9ffffffcbff2497fffffffc925ffffcbff2497ffff0
  | 5, 8 => 0xfc3600000003f0c36bffffdfc30da000003f00363ffffdfc00d8ffffc3f0036300c8dfc00d8000003f00003ffffd
  | 5, 9 => 0xfc36da000003f0db63ffffdfc36d8000003f0db0bffffdfc36c2000003f0d803ffffdfc3600ffffc3f0d8033200d
  | 5, 10 => 0xfc36daffffc3f0db6bffcadfc36daffc037f0db6bf2fedfc36daf03f37f0db6b3efbdfc36da0f3cf3f0db6b32cad
  | 5, 11 => 0xfc3fdb000003f0dbffffffdfc36ff000003f0db6bffffffc36dafffff7f0db6bffffdfc36dafffff7f0db6bffffc
  | 5, 12 => 0xff3efb000003fce38fffffeff38e3ffffc3fce38c3cf3eff38e3000003fce003ffffeff00e0fffffbf0ff6fffffd
  | 5, 13 => 0xffc0fcffffffff03f3ffff0ffc0fcf03f3fff03f000000ffc000ffffffff000000000ff3efbfffffffcfbec3cf3e
  | 5, 14 => 0xffff00ffffc3fffc03ff00fffff00000003ffe3ffffffffff8ff000003ffdbfbffffffff6fef03f3fffdbf800000
  | 5, 15 => 0xfffffcfffffffffff000000ffffe3ffffffffff8c00000ffffdaffffffffff6bff00fffffda000003fffc03fffff
  | 6, 0 => 0xfffffff0c307fffffc3f030ffffff003fc3fffffc0000fffffff00000bfffffc00000ffffff000003fffffc00000
  | 6, 1 => 0xffffff000003ffffff32cadffffffccb283ffffff3200dffffffc03237fffffc30c2cffffff337fcbfffffccd352
  | 6, 2 => 0xfffffff0003fffffff3efbfffffff0f3cfbfffffc3cf30ffffff0f003bfffffc3c000ffffff003c3bfffffc00f00
  | 6, 3 => 0xffffffffc03fffffffff00dffffffffc003fffffffcffffffffffcbfbfffffffc0fcffffffff03f37ffffffc0fc0
  | 6, 4 => 0xffffffffffffffffffffffffffffffffffbffffffffffdffffffffffc3fffffffffcffffffffffcffffffffffcaf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55141800000154506000000441010000000441020000000000000000000000000000000000000000000000
  | 0, 1 => 0x55141800000000000000000551418000001545060000005514180000015450600000055141800000154506
  | 0, 2 => 0x108200000100000055141800000000000
  | 0, 3 => 0x1524800002405492000009000000551418000000000000000005514180000000000000000055141800000044102
  | 0, 4 => 0x1524800002405492000009015248000024054920000090110400000200549211040d01524800002405492000009
  | 0, 5 => 0x1524855143c0549215450f015248000024054920000090152480000240549200000901524800002405492000009
  | 0, 6 => 0x6152da0022a5800248008a00c0025000940300094443520c0025000941200050000c048001400030090000c00030
  | 0, 7 => 0x6c00b7002bc1b002dc00af06c00b7002bc1b002dc00af06c00b7002bc12002d000ac02400a3553cd890028c00a30
  | 0, 8 => 0x6c00b7553fd9b002dd54ff66c00b7002bc1b002dc00af06c00b7002bc1b002dc00af06c00b7002bc1b002dc00af0
  | 0, 9 => 0x90050000c002401400030006d52ff002be5b54bfc00af96c00b7002bc1b002dc00af06c00b7002bc1b002dc00af0
  | 0, 10 => 0x2428035f14d890a00c28030a1764a0880a6809008220201c09250249405024040901014090113444850240409010
  | 0, 11 => 0xb42d030ac0c2d0b40c2b030b42d030ac0c2d0b40c2b030b42d030ac0c2d0b40c2b030b42d030ac0c240b4002b000
  | 0, 12 => 0xb42d030ac0c2d0b40c2b030b42d035fd4dad0b40d7f536b42d030ac0c2d0b40c2b030b42d030ac0c2d0b40c2b030
  | 0, 13 => 0x18810431450862041081040fc2db70aebc360b6d02bac0b57f4b0ac0e6d5fd2c2b039b42d030ac0c2d0b40c2b030
  | 0, 14 => 0x90c708a0c005230872800c1c15658808227011862020811c890522414072049481250188104204100630c3081041
  | 0, 15 => 0xd8c71ca0c307631c72830c1d8c71ca0c307631c72830c1d8c71ca0c307631c72830c1d8c71ca0c307621452830c0
  | 1, 0 => 0xd8c71ca0c307631c72830c1d8c71cf5d71f631c73d75c7d8c71ca0c307631c72830c1d8c71ca0c307631c72830c1
  | 1, 1 => 0xfcef1faac3c5b3a87ea80f1fcc7bfa0ebc6d31eae83a31d9d75ca0c327665552830c8d9d75ca0c327631c72830c1
  | 1, 2 => 0xe8825330d492a02d0c4bc20a8024751d182a0090c43420a80242009000a0000c4102060821130c481820844c312
  | 1, 3 => 0x1e8925334d487a2494892501a8924334d085a2484cd3121289007754184a2400cd1021289002240004a2400cd102
  | 1, 4 => 0x1e8925334d487a2494cd3521e8925334d487a2494892501e8925334d487a2494cd3521e8925334d487a2495dd756
  | 1, 5 => 0x1e8925775d587a2495996541e8925334d487a2494cd3521e8925334d487a2494cd3521e8925334d487a2494cd352
  | 1, 6 => 0x7289923366897a24d4cd3d23e8927334dc87f6db4cd35b1fdb6d334d6c7b2cb4cd3531e8925334d487a2494cd352
  | 1, 7 => 0xbead273bcdca4ab400ef102aaa426398d8a7a3494cf3527e89b7777fd9fa26dccdbf27e89b7226bc1fa26dccdbf2
  | 1, 8 => 0xdfdf7db3cf6f7b3cf6cf3d3de8d35b3cf4b1938e64e393feadb73befcafab49dff776bead273bcdcafab49cab270
  | 1, 9 => 0x15248800024e6c719b1c6c2172ca4c30b484c30930c2c2130c20820a080820930c240130404c103004430110c0c
  | 1, 10 => 0x4152d8c43235054b6310c8d4152d8c43235054b62008894152d8c4323500024310c840152c8c430340549231040d
  | 1, 11 => 0x4952fcd53f3d254bf310ecd6152dac432b5054b6310c8d4152d8d5363d054b6354d8f4152d8c43235054b6310c8d
  | 1, 12 => 0x6172da8822a585cb6b30cad4172d8cc323485cb2b30c2d017248cc1035556f6719c9dc156d8c4b235b54bff10efd
  | 1, 13 => 0x817648cc903605d9233240d81764888802605d9233240d802400cc901185cb6b30cad6172dacc32b585cb6b30cad
  | 1, 14 => 0xc17658cc923685d92b3242d817648cc903605d9237650f817648dd943e05d9233240d817648cc903605d9233240d
  | 1, 15 => 0xc176d8ccb23685db2b32c2da176caccb0b685db2b32c2da176ca88a0a685db2b32c2d8176c8ccb03635d9b73265d
  | 2, 0 => 0xe02492ccb29380924a228a0e176daccb2b705db6332c8dc176d8ccb23705db6332c8dc176d888a22705db6332c8d
  | 2, 1 => 0xe176daccb2b785db6b32cade176daccb2b785db6b32cade176da88a2a785db6b32cade134d2ccb2b380924b32ca4
  | 2, 2 => 0xe176da88a2a785db6a228a9e176daccb2b785db6b32cade176daccb2b785db6b32cade176daccb2b785db6a228a9
  | 2, 3 => 0xe176daccb2b785db6b32cade176daccb2b785db6b32cade176da99a6af85db6a228a9e176da88a2a785db6a228a9
  | 2, 4 => 0xe176daccb2b785db6b32cade176daccb2b785db6b32cade176daccb2b785db6b32cade176daccb2b785db6b32cad
  | 2, 5 => 0xe176daccb2b785db6b32cade176daccb2b785db6b32cade176daccb2b785db6b32cade176daccb2b785db6b32cad
  | 2, 6 => 0xe176daccb2b785db6b32cade176daddb6bf85db6b76dafe176daddb6bf85db6b76dafe176daddb6bf85db6b32cad
  | 2, 7 => 0xed76ff88abe7b5dbfe22af9ed76ffccbbf7a5dbfb32eede576fbccbaf7a5db7b32cede576dbccb2f785db6b32cad
  | 2, 8 => 0xb57f4bced0f645fd237f50f917f48ced03795fb6f3acbdf177daccf2b7b5dbff76fffed76ffccbbf7b5dbff32efd
  | 2, 9 => 0xfd7fffcefbf7d5ff6f7fdbff57fdbcef2f7d5ff6f3bcbdf57fdb8ae2e7d5ff6e2b8b9f57fdbcef2f7c5ff6b3bcad
  | 2, 10 => 0x310e0553c380c438000a080310e0553c3808028154f0603104055143808000154506f9f7deecf3b7e7df7bb3ced
  | 2, 11 => 0x2738435f14f80ce1017c50e0338400a00200ce1017c50e0228005f14188cc38974f2e9315e055fc389c438d54f3e
  | 2, 12 => 0x2628a35f3cd898a28d7cf362628a35f3cd898a28d7cf362628a30a28c00ce3817cf0e2338c25f34b92ce1517c5ce
  | 2, 13 => 0x2738e35f3cf89ce38d7cf3e2628a35f3cd898a28d7cf36266aab5f3cdc98a28d7cf362628a35f3cd898a28d7cf36
  | 2, 14 => 0x2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e277aeb5f3cfc9ce38d7cf3e2738e35f3cf89ce38c28a38
  | 2, 15 => 0x2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e
  | 3, 0 => 0x2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d38e3c2738e30a28e09ce38c28a38
  | 3, 1 => 0x2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e
  | 3, 2 => 0x2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e2738e35f3cf89ce38d7cf3e
  | 3, 3 => 0x6f38f75f3ff9bce3dd7cffe277aeb5f3cfc9debad7cf3f277aeb5f3cfc9debad7cf3f277aeb5f3cfc9ce38d7cf3e
  | 3, 4 => 0xe376faddbebd0d4be354f8f4352f8d53e3cfee79dfdf7e3fb9e73b6de8faa69dfdf76b73de35ffcfadcf78d7ff3e
  | 3, 5 => 0xe37edadfb6be0df9237e50f837e48df943d9debef7cfbf677afbdf3efd9debef7cfbf677afbdf3eff8ddbeb76faf
  | 3, 6 => 0xe77efbcebaf79dfbee2aab9e62cb3dfbeda9dfbaf7ef3fa77eebdfbcfe9dfbaf7ef3fa77eebdfbcff8dfb6b7edaf
  | 3, 7 => 0x28000f5141b9dfbef7efbfe77efbdfbeff9dfbef3aebde77efb8aaae79cf3cf7efbee77efbdfbeff9dfbef7efbf
  | 3, 8 => 0x3d2e8f53c3d0f4b63d4d8f43d2d8f5363d2f4973d45cf27d24bf514fc0f4923d450f03d248a000240f4923d450f
  | 3, 9 => 0x4bd2fca02b252f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4a80b4f53f192a02d3d4fc64a80b4f53f192a02d280ac0
  | 3, 10 => 0x4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf390ecd
  | 3, 11 => 0x4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4b90f4f53f392f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf
  | 3, 12 => 0x4bd2fcf53f3d2f4bf390ecd4bd2fca02b252f4bf280ac94bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf
  | 3, 13 => 0x4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf
  | 3, 14 => 0x4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf
  | 3, 15 => 0x93d748f5d43dbf4bffd4fff6fd2fff53ffd2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf4bd2fcf53f3d2f4bf3d4fcf
  | 4, 0 => 0x83f648fd943e0fd923f650f6bf2fefd3fbd7f6ff7ddfdf5fdbfdb36f6d7a26d7ddfd6dbd7fcf5ff3f6f5ff283ac9
  | 4, 1 => 0xebf6fefdbfbfafdbfbb2eedebf6fea8aba7aa92dbf6fe6cbf6fcfdbf3f2fdbf3f6fcfe3f6dafdb6bf8fdb6bf6daf
  | 4, 2 => 0x27faebff3cfc0fe923fc50febf6fefdbfbfafdbfbf6fefebf6feecbbb7afdbfaa2ae9ebf6fefdbfbfafdbfbf6fef
  | 4, 3 => 0x6fb8f7ff3ff9bee3dffcffe6ffaffff3ffdbfebfffcfff6ea8b7ff3fd9baa2dffcff64bfafcff3f3c9febaffcf3f
  | 4, 4 => 0x6ffaffff3ffdbfebfea8af96ffaffff3ffdbfebfffcfff6ffaffff3ffdbfebfea8af96ffaffff3ffdbfebfffcfff
  | 4, 5 => 0x92ad00ffd41a4ab403ff50692ad00ffd41a4ab402ab000effeffffbfffbffbfffefff6ffaffff3ffdbfebfffcfff
  | 4, 6 => 0x93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23bb40d93ff48aac0264ffd23ff50f93ff48ffd43e4ffd23ff50f
  | 4, 7 => 0x93bd40ffd43a4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f
  | 4, 8 => 0x93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f
  | 4, 9 => 0x93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48eed0364ffd22ef10b93ff48aac0264ffd22ab009
  | 4, 10 => 0x93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f
  | 4, 11 => 0x93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f93ff48ffd43e4ffd23ff50f
  | 4, 12 => 0x9fff6dbbcd6e7ab497ff756dbff5cffd73f6ffd72ab0c9b7ff4bffd4fedffd2fff53f93ff48ffd43e4ffd23ff50f
  | 4, 13 => 0xf3ffdafff6bfcfff6bbbcadf3ffdaaae2a7cab64bffda6d3ffd8fff63f4fff63ffd8fb3ffcafff4be7ffdb7ff75f
  | 4, 14 => 0xb6ada3fffcda4fffa3fff0ff3ffdafff6bfcfff6bffdaff3ffdaeef2b7cfff6aab8a9f3ffdafff6bfcfff6bffdaf
  | 4, 15 => 0xb7ffebaae8e6dfffaffff3fb7ffebfffcfedef78ffff3eb7bde3fffcfadfffaffff3fb7ffebfffcfedab68ffff36
  | 5, 0 => 0xf7fffbfffefedfffaffff3fb7ffebfffcfedfffaffff3fb7ffebaae8e6dfffaffff3fb7ffebfffcfedfffaffff3f
  | 5, 1 => 0xdbfffcffff3f6ffff3fffcfdbfffcffff3f6ffff3fffcfdbfffcffff3f6ffff3fffcfdaadb4ffff1bdfffeffffbf
  | 5, 2 => 0xfeadb7ffffdbeffffbfffeffbfffeffffbf6ffff3fffcfdbfffcffff3f6ffff3fffcfdbfffcaaeb276ffff3fffcf
  | 5, 3 => 0xfeadb7eefbd3fab6deefbf2feadb7aaebc3fab6deabaf0fffffffffffffffffffffffffffffaaebe7fab6dfffff6
  | 5, 4 => 0xfeadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6
  | 5, 5 => 0xfeadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6
  | 5, 6 => 0xfeadb7bbefcbfab6deabaf0feadb7ffffdbfab6dfffff6feefbfffffdffab6dfffff6feadb7ffffdbfab6dfffff6
  | 5, 7 => 0xfffffffffffffffffeabaf9ffbdf7fffffbfab6dfffff6feadb7ffffdbfab6dfffff6feadb7ffffdbfab6dfffff6
  | 5, 8 => 0xffffffaaebe7fffffffffffffffffaaebe7fffffffffffffffffffffffffffffbbefdffffffaaebe7fffffffffff
  | 5, 9 => 0xffffffaaebe7fffffffffffffffffaaebe7fffffffffffffffffaaebe7fffffffffffffffffffffffffffffbbefd
  | 5, 10 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbefd
  | 5, 11 => 0xffffffaaebe7fffffffffffffffffaaebe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 12 => 0xffffffaaebe7fef7dfffffeffbdf7fffffbfef7dfffffeffbdf7aaebe3fef7dfffffeffbdf7fffffbfffffffffff
  | 5, 13 => 0xffffffffffffffffffffffffffffffffffffffffeabaf9fffffffffffffffffeabaf9fffffffffffffffffffffff
  | 5, 14 => 0xfffffffffffffffffffffffffffffaaebe7fffffffffffffffffaaebe7ffffffffffffffffffffffffffffeabaf9
  | 5, 15 => 0xfffffffffffffffffeabaf9fffffffffffffffffeabaf9fffffffffffffffffffffffffffffaaebe7fffffffffff
  | 6, 0 => 0xffffffaaebe7fffffeabaf9ffffffaaebe7fffffeabaf9ffffffaaebe7fffffeabaf9ffffffaaebe7fffffeabaf9
  | 6, 1 => 0xffffffffffffffffffbbefdffffffeefbf7ffffffbbefdffffffeefbf7ffffffbbefdffffffbbefeffffffeefbfb
  | 6, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 808 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 808 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 792 = true)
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
private theorem wjoin_768_808 : ∀ i, 768 ≤ i → i < 808 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_808 : ∀ i, 0 ≤ i → i < 808 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_808
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 808 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_808 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 808 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 25 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 57 → Z 4 i = true := span_ok z4_c1
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := z4_m0_0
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
private theorem z5_c22 : span (Z 5) 11 704 = true := by decide +kernel
private theorem z5_b22 : ∀ i, 704 ≤ i → i < 715 → Z 5 i = true := span_ok z5_c22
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 715 → Z 5 i = true := range_split z5_m0_10 z5_b22
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 715 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 715 → Z 5 i = true := range_split z5_m3_0 z5_m2_2
private theorem z5 : ∀ i, 0 ≤ i → i < 715 → Z 5 i = true := z5_m4_0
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
private theorem z6_c69 : span (Z 6) 21 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2229 → Z 6 i = true := span_ok z6_c69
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
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2229 → Z 6 i = true := range_split z6_b68 z6_b69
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2229 → Z 6 i = true := range_split z6_m1_16 z6_m0_34
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2229 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2229 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 19 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1075 → Z 7 i = true := span_ok z7_c33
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1075 → Z 7 i = true := range_split z7_b32 z7_b33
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
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1075 → Z 7 i = true := range_split z7_m4_0 z7_m0_16
private theorem z7 : ∀ i, 0 ≤ i → i < 1075 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18445794098884378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445794098884378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18445794098884378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112500__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (30 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112500__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18445794098884378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18445794098884378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112500__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112500__k11

theorem PEqualNP.Outside.V_meta_112500__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340264842978462030305826570201815056384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112500__k11.Seven.upper, PEqualNP.Outside.V_meta_112500__k11.Seven.lower⟩
