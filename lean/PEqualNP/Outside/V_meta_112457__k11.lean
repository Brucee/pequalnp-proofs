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

namespace PEqualNP.Outside.V_meta_112457__k11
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
def goal_63 : Nat := 0xfeeef000e8000000feeef000e8000000feeef000e8000000feeef000e8000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(11, 27), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (18, 50), (19, 27), (19, 51), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (33, 49), (34, 50), (35, 51), (36, 44), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 21, 21, 22, 22, 23, 23, 25, 25, 25, 26, 26, 26, 28, 28, 28, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [27, 44, 29, 45, 30, 46, 31, 47, 49, 50, 27, 51, 29, 53, 30, 54, 31, 55, 27, 29, 57, 27, 30, 58, 29, 30, 60, 49, 50, 51, 44, 45, 53, 46, 54, 47, 55, 44, 45, 57, 46, 58, 47, 59, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [28772239551538, 27608487959325, 16660567301420, 61671858051890, 16600773241885, 28695552143899, 57295252888364, 16592116263966, 25512543728177, 16733632077356, 16605066894124, 25353849547803, 28828293143858, 30894424070941, 27587450645531, 16592115872029, 43001467116338, 30894642180382, 42979991301170, 42992876071986]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 260
  | 6 => 1225
  | 7 => 876
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47f9a507
  | 4, 0 => 0xf20b08aaf113ccb1cf7784ecae9e66f7adf5f8cdad611adbac6ed25092c4e96f8aa207fc771026855d086c9036a7a5b42ab475841eda9a2b
  | 5, 0 => 0x44265ed33ff599c13f3a2e8e3f209d143e400e993dd729ca3dc192583d6a6bde3cbc082e3c753dcd3b4ea78132be135831ef5e4030a8a5df30380ba02e561f372d6717602d0168f52cf780c92b8d6f7e29b66bfe291d4eae28d3583327f52b3a27d74021278ac66a2726855e262bfe5125e99daf226abb732249b8ef21b07e1e21aec6a4215aa34421394d8b210111c11fd58a8f1fcacef91f44884e1f139f521d84554f1caa710f1c7c1bd31c6103031c33b4491b9cde3d1916dd9a183b7ad91753ff3115fa426f15bcc432142cc35c133a874c0e7033040ddb175f0cce0b190cc497a509c1d9630596d79d0524cb04030086590208b0e3007c54ae00180bec
  | 5, 1 => 0x7bba89477baee0047af0c1987aed95b07a98488c79ea6d5f780a1abe779ce8eb7659f05b74c81a4a7477ff107225cbc46fce7eac6f0007fd6e34ecbf6da850ef6d9486c16bd8a3816b7d1294688d14e66883fed0670058f966d1778b65d6d85565b8c4906525061f64ed2b7463ae9c4d62531cc86236f49561dab5b960e58a95600d765c5fd9e9c25f32447a5e56b7345e1291ae5d2c80295ce7d8345a21dd785a08481d59f2b0ab595a447359444cfb57bccbeb56a5d5b254d73976547a8f5b53bf8522532a60cb52681e9f515079bc50a8ff7e4ffaa5d14f29cdb14ef4cdc74e6cd0724e0886c04adf399548ea7d82472deec346dbb4a0467de38145021bf5
  | 5, 2 => 0xb9c18316b721c3dfb70acafeb6d01507b672dda8b3277058b259bc5eb230c865b1b0b315b0b68054b0619c78af500badaecaaf8aad5de144ab732be0aad3709da9eafa72a9d19a70a905a175a84ab352a6c3be9da6938e3aa3d8b867a2d00fa7a23161dca1c371f2a0a6fd3f9f1010519ef9034f9ee3d4e39c4c1fb79c1162b29a305b39999423bd9776c7ef974ddb9f944a52d793fb258a934156009315706e92d3a51e90d59c778fbf1cbd8ea2524a8d278fcb8c56c3798b5e6ede8a88da658a7bab5c8850a08a8809c1d487ce07d5875b5e24871baf08862db1c0862055e084b476178438ef9483ac1cfc8353706d834fc774811afd3e7f891de57bd020b9
  | 5, 3 => 0xfb9d9e9afb00f26ef9757ccff8b5a698f8780072f821a4b1f73a16b8f69043ecf47375c6f2fd331df2f2f485f2f2dc26f23f14b1f0aba777ef2a7141ef173545ee36bfaeed6f659decd3f994ec76cdc7ebe2ff61eb8abd9deb651c6bea45d7f3e7fa00c7e727e803e4864c75e1528627dc3b7e8ddc01c776db74f26ddadf9cc8d9ddd9f4d81f5379d769ce4bd75bc975d5dfb98ad4362b4dd3a88e3ad2c7cf6acce9e145cca365c0cc9b4939cc901f4ecc102abccbfa48afcbc8e274ca2873dbc7c28120c688d6b1c5cacf03c51cf6e8c50eb80fc3c5fd0ec3ad2e80c3619adcc3158424c222749dc17d99d9c163381fbf585474bf367cb8bc506f0eba6dd4a2
  | 5, 4 => 0xff26581cfd6ea8f9fcbe428afc8e98cd
  | 6, 0 => 0xdbe9d660d8980780d68808d0d2852330d024bcf0ceed2df0ce0e7820cc599460cc0f8d90cb26ec30c4cfba40c2079df0be385490bab00b30b7c4e350b38ebe60aae90480aa33f170a8f191a0a0fd6c309db0d9209b87a770935e1c208d830e208cea77508a13901088fc13e088388f50871fc6c084b23b00846951a07958bad076544d306fc084b06d8340c06b688fe06b19df906a0f18c06945a98067c6af705bc58da05a0c9810578b83004c639c9045dd3cc041ed5b4036480d7030e967c02cf3d8b02bf567602aabe900282d72b026c799901e159a201d1a7a201cfc98501915bcb0180b827015e878b011dbf8800f0f7d200d2cec200668cc1003333de
  | 6, 1 => 0x195d11de193ed7f9190f85b218f7901a18dea1dc18a5700018587b7d181fff1e17febdff17e84e8417c2afac17b01df217a4fc3a175b63b6173201d6173184a1171418b116f2b71315db347515c180f215ad423315231f5a14ba439b14b796ff14b67c2e1495a71414800fa21444ffe614390a691388ab8e1357029e13252d4a13006803125b452f1257206612529928123d766411e323be119f051411647fb01126f6aa1108cd9a10e2fda610b4450410a0234d10990704108d6dfb1058d8bd10583fa8101e79250facc87a0f85ffeb0f3882430f25242b0f1d4f220f09365f0eb3078d0e38b01a0dff27980de3c6b80ddef9b40dd920b80dd434d80dc9ed24
  | 6, 2 => 0x293ab39029136dc028e47172289af4c6287524372860e3f228578bdf27fb682727d6c82527717422272cf55927175de7264d853d262c23dc25d5c2eb25939c4724a018cd23f5c6a423b7c92e23b370362399e48a23993bc923844d182371d94322a98a4322a8c3ab22233d66220ed72c215bed4a21394d8b20f75b5a20f4f61620cce04720c36cd320c051c8209e212c2079e9312012dee11ffca32d1fe8adaf1fdf74c71fd10ed51f87832b1f1d5d6b1e0c170a1dcc46471d9b67cf1d9998ed1d8ed4111d795b491d793c9f1d70ab011d5b138f1d137f341ce86d9b1c9614ee1c01cdd81bf84d9d1ab036231aaf54da1995accb1995abc919801457195fc4ba
  | 6, 3 => 0x34ecdbd434b802b534477e9433bcdf1833a554dc335066123335b1f23334e2be332e550832931cd8321213ce31cb3db931c97665315c0d57315202b63116856b30cbe07c309c702a3098a7a1307af101306914e6305a5ddd3058c065302297472fc309892fbb95322f7bfd962f5ab2ba2edb52a32ec5bb312ebc4c382e8a1c342e6976b92e63948d2e5ce8c32e419e822e416c892e30d4252de46cf62d799ff52d6cede02d5221432d2b4a3a2d15b2c82d06d4eb2cd4fb9f2ca4c70e2c6fcbe02c6384752c328b172c1706cb2be61b3c2bdc6d1a2ba593ef2a69f4132a66fab029e98c4a29bb996029b13d062986c81e297ec3c129541ea329504b0229427218
  | 6, 4 => 0x448a7228444ca6ac43f18ef842cb120c42bb22d8429720cb42692cb741d0b38c41ac7d964198fc8241676f02411f39114117792c40ed28db40e4399240d5c5d340af2504409e56a53fdd36803f6dc2573f658c073f4d2ac13eb96c723e34a48a3e1cb3573e1787fc3ddade863d6abc863d6a6bde3d6149123d5525143d1019ec3d0964093d03a79b3cbc082e3cb0bb203c9b23ae3c998df33c88317d3c0eb80e3bd5ae8f3bcaf1633bb672a53b810c3b3a3d4a1b3a31a4cc3a2ad37f3a1718de39efcfc439d715a539d5d0ac399f79f5388b2fbb3882791f381b1671372947ae3702494d36a75b3736a04e4a3633890a363250b4362b530235bd609135a90238
  | 6, 5 => 0x4db0e5d54dac5e1f4d7f81104d69bcbb4d5425494d4ed8184d4e38404d18cd404d0522bd4d0335ce4cf69ca44ce105324cc978274c973cc44c90df3d4c5fcd964c4a26764ba8fc114b9538944b904dc84b7224b84b3cfb964b367c5a4b213aa84afac5024ae52d904a29a27349d6c2f049d4a19249b38f0749aa6efd490a157348dc2ce3489e5d5b4827a5e447f0b09e47e41fba479725804776d5e34732a8f046fe25c946f238e046eadc8b46e501f346d93eaa46c276fb46bce8864684d0d54659759f462cc1be4618114d45ecefed45d88fcf45d1d18145d0311c45c0774645aa191f455c568f455665ca452dd6fb44bc1bd744a77b0d44a080a444920245
  | 6, 6 => 0x5b8cab0a5b7f80805b45b3e15b4272a65b2cc3f15b24c7405abdb0d15ab5643b5a9fccc95a4a35135a3ab9d059bca518598f40cb597009a059261f8158df139658c3bd3f5751c4b95722f9d8570c3eef56cf1f1956c8afbe56864f1c5605320655b48776552e6f10550abdec54d31b00548d40e6546fa0ed5448f617542fa9575415a57f53d9e8455346aa805346a0b3532f173452f41fe152e5fe1d5290449e51d9883e51b63498519b5e41518c9852514b750c512cc94e51042cd050ae1bbf50723bfc50434ebe503accce501631724ffc34a64fb632954fa8ae874f9097724f6cd6a04efc39e04ef4cdc74ea54b154e6752a44e51bb324e4d86d44e24dc4f
  | 6, 7 => 0x6813f17d679aee0e676b8205671e27a766f2dab66659dae166484b3c6632b3ca65acf1296581a1616564cbee6560cf94653cbcf3653823436521f85165116b2264cf1649648dba39646c6487644cb1436403955063e127f563cc1f8063c99495635ac4c56343286f62d75178628acc2c627534ba626a2d946211e6b661a63532615ffae8614757af6145574c61313ef8612fbfda61104d2d60bfcbf360b37c5860970308604a91e86023d3335ff46bb55ff120485fdfc4e75fb4ab965f634dc05f32447a5f23304a5f1d55785ec9a9675e0ed8f95dda99f75d9e1a625d69a1635cdccc5a5ccd1fa25ca1853f5c8091a95c7b12bf5c6f92b05c657b4d5c04c5af
  | 6, 8 => 0x75db4fb375b1bfe5756e71907546442575094a0974fd45bd74cc0a5b74c3b91174c3104074650d0a73efa0f8737dea2a737d9e1e722597be7206a3bd718c0bb1715b5fcd715731eb70caec6670be493a70924b2e70778bd6704b9525703d8e666fde726c6fce7eac6fbd4e816fbb97076fa29ee66f8047b06e86c4476e67fb316e3f9ba66e3bd3816e31e42a6e20b2a66e0e86ba6e0726606db1567c6d58b99b6cccf6586c4f5fff6c204b5c6c0d33b56c08eb346bb49d3b6b748c796b6c363d6b6be00d6b4b9f8c6b324e146ab234d76a937e0a6a60d4496a5b304c6a4084ac69693c14695fe4d2690ea34068d60ea46899b2cf6846f5ca682e2a0768142456
  | 6, 9 => 0x822b4c4881e036f7818f83b581759f608115ff0681029ce380cae3bb808bda1d802683fb801533007ff315f97fe6a09b7f8ce1837f891de57dfc55fd7df672ba7dc4e6cf7dc42c327d92c6597d36d36a7d2c19b77c7b64437c696c817c68cc5b7c0129ff7beb928d7be11ee07b6b36727b1a46f77b1353157af8165b7a2ddffc7a1b738279fd4a7279dcfad579baccb279897e9e792834457923db4d7906839a78fc3eb978ef740f78eaae9c78a1f0a5788e6d49788d0a7c7801950377f81dd977caa03077c33c61776f8041776010d8773da9087730f7cf771adf5076f6151376e3448f7697a14d7685713276603bd6763d172c761785987601fb9d75f19626
  | 6, 10 => 0x8f4780bc8f46d1038f42f14c8ef934e88ee7445a8ebfe1518eaf431b8e35e5068e2c71928dd4abe98dc931968d69dee88d68c8a58d5331338c7c4eab8c66b7398c22ca0a8b9bbe198b982a8e8b67f2148b48e6848b0d9f6e8b05d7708af03ffe8ae92c2b8ad395fc8a7c8c768a71e7b589e0fe6889b7e9ab8950959a8921a23c88b6ddf288a54dd58884cad28847cad2881e10da878245b7875f26c0875c9fc48735fe3086feb18a86ee53f285972e5d85378f0e8521f79c84f91ec584d4a58184bd147584bbbe0f84a4658f8478f1b3846abfbb8459391a83cd53da83bd106a83b994ca83b2c971833ea177833889638321cf1582e5648582c5e5ca82954d88
  | 6, 11 => 0x9d2f9a949cfa8f039ce920829ccb56669c79a0d59c64f7779c3e1d799c1162b29bbafde49b3834b99b1a84369a9475c89a944ef99a7eb7879a6f9d909a2c86ee99f75bf799ede88399d274cc99c0122f996f2f4d993d5a9198465a7d9758a7fa972b49bc96da11df96b94fc196a3b84f969b27b39601fc7395c1b78c9569885d954da197953abf26952d84f894e8850394b6fe4194649efa945f04c8945ed843944b4dba9449c4f3940352b293a3241d938889679387f3139352764a930eec5892e3794a92c0287b9280850392776726923b4d4391c45f66919d30bc9169e69a9156398191544f2890d59c77908c45e39067e28e8ffae1398fadb5328fa71015
  | 6, 12 => 0xaa02a3b6a9f65c2ca9f38682a9eafa72a9a56cb1a93f0c6fa8b72938a8a6cc2ba8860ce2a87f567ea8399a58a82eaddba7e26ca7a7af5e17a7876473a76f6efba76714d6a76625afa74832bda7402b2ea7352ac6a71fe79fa71550b8a6dc7b81a6d91a4fa6a41ba5a67e74c8a67597d1a655c5eaa6402e78a5eb7ddea5a348c3a5860be7a55a74b0a554ba31a52d92a2a43b190ca42e96c1a4105ff6a40b7e37a3bdf1eba3711472a34e9104a34c690aa2d00fa7a2c27d31a2875fbea258083ca210f606a137312ea107b81fa074ef02a06b3019a05598a7a04044ac9f90bdbe9f7270f69f5d440c9eb5cfe19e7e13369e7a808a9e687bc49de3f5c09dd25b2f
  | 6, 13 => 0xb4de47eeb4a9ac4fb47a33c7b425ed45b3c594f3b3487eb5b33908c5b331d682b31d9618b3082e40b2feb76db2f9fbd7b2e55436b2c9f5a5b29e3fddb2107fccb1fb0419b1acf4cfb1911e6fb18b9d34b179608bb0fce107b0cd6be0b094842fb075012cb0619c78b04949e8b043c4f8b025cf52b01037e0afe7dc87afc950deafbdf924afa06c45af33549caf2d102faf08c9d0aecef14daecaaf8aaea2eb46ae761a3eae5f5ab6ae1a46bfadd15b64ada5464aada1eb12ad5e3b4dad4acf06ad463b3facf202e9acb904a5ac4b9171abf5954babcfc589ab905fe6ab759d1dab6263abab0ef098aaf4a897aaf3f215aad7c42faacf6b57aabbbd70aa0c4fd3
  | 6, 14 => 0xc5de68a4c4f8b4ddc4bce472c4bac978c4573584c444b9b7c42541b4c3de076dc3b221dbc3afc617c37ab2adc2f26ad5c2d4eaadc2806c96c271cc76c23c1fbfc1b0f6e7c05bce2ac003e921bfe76436bfd040cabfc9e301bf6b6051bf3f03b7bf176b9dbe4b7f02be47da2dbe251f1ebdd1f6bdbdb0fa83bd1e8435bcf374e6bce2b168bcb6816ebca2df68bbfb204bbb77577ebb6a425cbb678bc3bb1e73e5bb1d02e4bb185cc9ba926368ba7dc862ba7ceaa0b9e573e4b9986b42b9075127b7f80f91b7ec09bbb7e9bb8ab7cc6bbeb7b86075b7a2c903b74203acb709cdf7b7055a36b6ca632db630370ab5a724e5b587f407b53933beb51eae03b5058be7
  | 6, 15 => 0xd4573fa1d42d2643d3dfdfebd3ca4879d3bb1c89d38a77c7d36cc114d344a3cbd33551e6d31faac6d3011eefd2ce1349d2b9bc7bd2a19f05d24421bfd2098f46d2026a49d1f6bef8d1d895e8d1c03a04d15bca1bd123383dd0f25353d07297e1d069b8bfd00d0581cf35f069ce944664ce6ca9d0cdfd96b0cd391f2ccd34a37ecce1b1b3ccae141fcc7f8cedcc5fb16fcc5a1f5acbf93cb1cb6d6a53cb674dedcb5c7530cb5301bccb222afcca2873dbca0f04f8c9e4177ec9bbb067c96dca6ec8fd91fbc8f46d55c8d6c0e0c8ab7765c8a518efc895c8b0c88eb966c861adecc838169cc83637e1c813795cc7fde1eac7af3e81c6f8458ac6afe9e5c606effb
  | 6, 16 => 0xe19ee6d7e1933521e11ef245e1091038e0e07581e0c609b9e07e4a0cdfd3ca74dfccdaeedfc7a4badfb2d70adf565437df1f2867df0a453fde27c230de274909ddfb9ed0ddcd73e4ddb835e9dd35a43edd2e1100dd1fdaf9dc9f7f24dc8c2deedc68c8a8dbd0fff0dbb4576edb9a336ddb94e040db89b765db70220adb6c606cdb0a85eadae18d5ddac1be5ada5e0d86d9e6d6b2d9c9a431d9869a50d90a4097d8af0c8ed88dc970d8887bbfd801cf71d7ecf578d7badf23d7a547b1d775e161d7303fa7d70c055fd6d1b8f6d6c76f17d694bbb3d6859cf8d63f1363d62dfe99d62b9a69d61a96fad6169237d5ff7197d5620d4dd4f988fcd4949dead48eede0
  | 6, 17 => 0xefd32e25efd04255ef924ed6ef493bb6ef370ff6ef102f1cef102adcee7f03c5ee7a84c9ee70bfd5ee086729edf6860beddcaf22edd0674eed1ce0b4ecfa83f3ecf0a546ece3ed54eb955f74eb735b7feb6d7619eb0a860fea9b73f1ea6ccb69ea5e3483ea58f01aea18acbfe9f56816e9f4eed3e908ee1ce8ee5800e8b1101ce83d2b9ce832a85be7aa6fc9e79cde5ce735b330e731a210e6ea679ae6c6a498e6bd83fde6a085d6e68ce00ce683354be6217a37e5b9da2ce59f2db7e598f35be55cd9d3e546899ce50916fee4d0671ae49990a6e47faa4ae3918820e3451700e3433d8ae3120e08e2ddd790e2da49ffe257233ae24d6482e21c3aa4e1c42e7f
  | 6, 18 => 0xfe620abefe4c734cfe1b79eefe0fd99afe08e54afdff2131fd47ac96fd37faa6fd1cb711fd16b9f1fcf7cf8afcd77fedfcb0857bfc93b9f8fc8e98cdfc4fe987fc194883fb9d9e9afad479e1fac52548fac1ce00fab7042cfa407ab6f9d5a3f5f959d2aef904c2d8f8fd420cf8ce71c0f85d38cdf83bf308f7f7cad5f7de6ad3f7a7a401f720ee6af6d32e34f6cbef38f6782336f6678070f614f313f60e5294f50128d5f4a05e9df48d1ed8f486daccf47a1d96f41d8cf4f3521ca4f24e56fdf219efbff1d2a76df1d18543f1c933f9f19d343af16f0b5cf14c7d6ff1365899f118a607f114234cf0fc2051f0c0b67ef07894a5f054d6b3eff505e1efeea7d8
  | 6, 19 => 0xffe989c2ffcd5bcdff63f199ff62afe9ff628eccff549f7cfebfab31febe1ccbfe94fe9d
  | 7, 0 => 0x108d6dfb107e9cd91073d4a3106456270f6b97040f1d4f220ee46b7e0ec4739d0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a8f191a0a4423ee0a376628092efea209252d2c090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc77206fc084b06edc883068b8800065beee505fd5b9805963a690580a2f705314f570521868c04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274028f89f3027df79d025ceb71024753ff0232bda80143c50101414176010f494e00fce9f100f0f7d200d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x2452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e216351582151742e20cce04720c46e7420c36cd320bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e680e251e268b4a1dc4750a1d96888e1d8ed4111d793c9f1ca116c71c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501995accb18fbccf418723762182129ae173d374316be2ba416a993be16a299131660a9ab14ba5037148099ea145da40e13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11d001a611cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6
  | 7, 2 => 0x3397b420337bd49d335c07e333476ffd328c7aad3237c454323545cd31fb38f831c9766531b123d5317830773155c7bc30f9371a30cbe07c30ad9865307af101305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dd41b8d2da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a69f41329c0cf4729a703d029999734299687c829504b02293ab39028f9ea3a28d748e828b66c2d28a752cd2859db8b2844556e27f476ae27bd9fd72783a86726e9630d26c4925a269d98d625f1c52f253d100a2527789824fc49b024de895924b442f72458c755
  | 7, 3 => 0x46e268c946bce88646aad186468a39f045ecefed45dd3277455ae2854554486c453eb0fa45315ed044a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538422a5d5741d1bbf641b38e97416bc30e4131bcee40cf7f42405b27603fdd36803faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413cc5ed543c87552c3bca0a203bb48dc83b4b41b53b2b78583aca590b39084ce838ed93633882791f38200cff3800e7bd37f376e33728610b3726a6e3361062af35ee7aef35a0434c35847f2a3542839334ee3c503499b06f33cfe40333c0338b33ab47e9
  | 7, 4 => 0x58f343c758c48c98584e7c465795b1c45751c4b956e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d533e89c1532813f1529f66c251f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc506dc042505828d05040efe95004196a4fed32064e160cb64e0075444cf333df4ce293504cd677234c94ff0a4c7f67984c2c42b44c06b8254baf24c14b904dc84b238a544a3abaf44a1f669f4a13515249f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47f8152347ce360e47cd49bb47b89e9c4769b008470a126f
  | 7, 5 => 0x6bd916aa6b63c46a6b528ff76b51130e6a7a24be6a108697698ccbd569312ed56899b2cf6863cb0068085fc3672bcafc6645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea6520e91464de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61f8bec461e3275261ae9954613ba46160f571d2608d6d446059882c6058469f603a407f6018af03600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e099f4d5df407db5db84c685d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675b2cc3f15b03ac1d5acdc93c5ac0007d5ab5643b5a9fccc95a2630c359f055ac598f40cb
  | 7, 6 => 0x7ec4ae837e6f39f97e584d187df672ba7dcd5ae67d934e117d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c17866d7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a9678c17a3f5b7a7a3e34e07a1b738279a3ccf5793b9221793b0ec8792577567923db4d78ed8fab78e5caf777c869c377a4d5ec7733446677161f997608388a75cfafc575a50a60758f9198753e177d74cc0a5b73c9d6b47333f1ae7235adef7220167d720dae277202970771c040997189da48717442d67147ddb070caec66709395f4704d82d870300dc96fde726c6f5bd5f76f2c12466f1dcb1d6e67fb316d58b99b6d2c97716c1b0678
  | 7, 7 => 0x94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df0192f17729928085039242e69f922d4f2d9224dfdb91865312914c0baa904ea41b900c538b8ffa387b8fadb5328f8d1c798f4780bc8eab8a668e2d73338e1a28ba8dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8c0b19048b9bbe198b5ee6068b5e8acf8af4ea418aa87ae889b7e9ab899b077d898ed1d7896d46be88b6ddf288a54dd5884a1a7e871e73af871cce66868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b683cd53da83b40fc98285997581e036f781c9af7b8115ff06804e352d800c08e37fc9e4ab7f891de57ed86a56
  | 7, 8 => 0xa6efb4ada66b02e7a60b22fda5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3bdf1eba34c9010a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea138e8c2a0da3fd3a08bd44aa06b3019a05598a7a03727a69fa82ea49f8b53ff9f58456f9f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9cec116c9cd679fa9cc9eb919cb62c479c172ec79b1a84369afd85b69ab8b7ce9a2c86ee99eeea2499a208f7997ef51b9949cbf999330d2b98c33da398c0fff498995e8e983672d6978f8c239716e5d696d76d9f96a2744c961f70ec95fd810195267c5e94f982ed94f7acee94f56824
  | 7, 9 => 0xbc434c84bc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba926368b9fe2550b9cdc7a0b96f932cb9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b630370ab511a1d5b43a8cbdb4368c92b32ec8b4b2c3e744b1679528b151fdb6b0e3d783b0d55eebb025cf52b01eb719b01037e0afa94676af2d102faed4c7cdaec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3ac724a76abd1ce00abadfb45ab94c7c8ab759d1daad70a0aaaca9169aab824efaaa2ac27aa5c6920aa472735a98c50e3a9578f43a9399454a9219e7ba835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea73c887f
  | 7, 10 => 0xcd974070cd10d5feccae141fcc35c40ccba5222acb54035dcb222afccafd6bbdcaf3b50fcaed8b23caae8294ca5cc39cca472c2aca3c7572ca063748c927175ac9202378c86faa3fc85a12cdc8261d77c82357bdc756012ec74e1866c74069bcc730abb0c71353fdc5dfd410c5d77093c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc4dd8ad6c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec3b2fe71c32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1b5758fc18aba8dc11f18b5c0913df2c0804dacc0446056c021465fc003e921bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74
  | 7, 11 => 0xdeee27ecde5f78ecde274909de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb399693dab80af6da86b7b4da3cd856da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d24cefd8b486f5d8af0c8ed70322bed6cc3d42d62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5944037d541c232d5067746d4a036c4d3c8b82fd37a265ed36cc114d3460116d33551e6d29d4c98d1fce127d1f6bef8d1f178f1d1c02167d14559c6d0bfbff8cfcea77fcfab6502cf14380ccec24d60ce6ca9d0ce5e7691ce1679b9cdffe65c
  | 7, 12 => 0xf2dc3b6df2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf066946ef050fcfcf002dfd9efee9e34efea776eef860791ef3a9821ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ec8750edebfb57f7eae4bbcbeaddbe6fea351cafea18acbfe9e711a8e97bcb6ae909a3aee8f85e2ae8e3d4aae8937318e6cbbc2ce6c6a498e6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3ce87efe3b8f07de3451700e334c597e30e0f1fe2da49ffe27d7739e26bf825e1c42e7fe1933521e16a1d4de15485dbe1470e65e1077c27dfc7a4badf690edf
  | 7, 13 => 0xffd2a1d6ffbd0a64ff7b92f2ff63f199fed5e288fd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbb216adfb75c936fb579f69fac52548fa9f5b04fa5861d4fa42ca62fa0a7bdbfa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85e3d53f85def00f7f7cad5f7d55f41f78bea83f76d0a1af6a2d07af6782336f672b767f67123f6f62e76c6f5ef3d0af5577ae5f50128d5f4d64a59f48b452bf3d8ea4af365d986f2efe03b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597de274909ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000fffff0f000000000ffff000000000000ff00ff00
  | 0, 2 => 0xff000000ff000000f0f00000f0f00000eeee0000eeee0000cccc0000cccc0000aaaa0000aaaa0000555500005555000033330000333300000f0fffffffff
  | 0, 3 => 0x33003300330033000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff00000000
  | 0, 4 => 0xff00f000ff00f000ff000000ff000000fc00fc00fc00fc00fa00fa00fa00fa00f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa0055005500550055
  | 0, 5 => 0xffff0000ffff0000ff0fff00ff0fff00ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00000000
  | 0, 6 => 0xf000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a05ff05ff05ff05ff050505050505050503ff03ff03ff03ff030303030303030300ffffff00ffffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a
  | 0, 8 => 0xf3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0fffff
  | 0, 9 => 0x13131313131313131111ffff1111ffff1111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f5f0f5f0f5f0f5f
  | 0, 10 => 0x33332222333322223333000033330000330033003300330030303030303030302a2a2a2a2a2a2a2a22222222aaaaaaaa22222222222222221515151515151515
  | 0, 11 => 0x3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300333333330000000033333300333333003333303033333030
  | 0, 12 => 0x33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc
  | 0, 13 => 0x550055005500550050505050505050504c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff
  | 0, 14 => 0x55555555555555555555555555550000555555555500550055555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 0, 15 => 0x5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555ffff
  | 1, 0 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff
  | 1, 1 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888888888888888888888880000000088880000888800008800880088008800
  | 1, 2 => 0xaa55aa55aa55aa55aa22aa22aa22aa22aa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0
  | 1, 3 => 0xaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 1, 4 => 0xaaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222
  | 1, 5 => 0xaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 6 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 1, 7 => 0xaaaaaaaaffffffffaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 8 => 0xaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaff
  | 1, 9 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333b3b3b3b3b3b3b3b3afafafafafafafafaaffaaffaaffaaffaaeeaaeeaaeeaaee
  | 1, 10 => 0xcc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000
  | 1, 11 => 0xcccc00cccccc00cccccc0000cccccccccccc0000cccc0000cccc0000cc000000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44
  | 1, 12 => 0xccccc000ccccc000cccc8888cccc8888cccc8888cccc0000cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0c
  | 1, 13 => 0xccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000
  | 1, 14 => 0xcccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000
  | 1, 15 => 0xccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0
  | 2, 0 => 0xccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddcccccfcfcccccfcfccccccffccccccffccccccccffffffff
  | 2, 1 => 0xe0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfccffccffccffccffcceecceecceecceeccccffffccccffff
  | 2, 2 => 0xecec0000ecec0000eccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaa
  | 2, 3 => 0xeecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececccccececa0a0ececa0a0
  | 2, 4 => 0xeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000ecec0000eeee0000eaea0000eeee0000cccc0000eeee0000aaaa0000eeee000000000000eecceecceecceecc
  | 2, 5 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaacccc0000
  | 2, 6 => 0xf000f000f0f0f0f0f000f000f000f000f000f000f0000000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeececececeeeeeeeeeaeaeaea
  | 2, 7 => 0xf0a0f0a0f000f000f0a0f000f0a0f000f080f080f080f080f050f050f050f050f030f030f030f030f00ff00ff00ff00ff000f0f0f000f0f0f000f000ff00ff00
  | 2, 8 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f000f0c0f000f0a0f0a0f0a0f0a0
  | 2, 9 => 0xf0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 2, 10 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 11 => 0xf0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 2, 12 => 0xf0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0fff0f0f0ff
  | 2, 13 => 0xfa00f000fa00f000f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f800f800f800f800f800f000f800f000f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f0fff0fff0fff0ff
  | 2, 14 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00
  | 2, 15 => 0xfcccfcccf000f000fcccfcccccccccccfc00fc00fc00fc00fc00f000fc00f000fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 0 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfccc
  | 3, 1 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefe00000000fefe0000fefe0000fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0
  | 3, 2 => 0xff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00f000ff000000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ff
  | 3, 3 => 0xff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 4 => 0xff00ff0fff00ff0fff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000
  | 3, 5 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33ff0fff0fff0fff0fff0fff0fff00ff00ff05ff05ff05ff05ff03ff03ff03ff03ff00ffffff00ffff
  | 3, 6 => 0xffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 3, 7 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaa
  | 3, 8 => 0xfff0ff00fff0ff00fff0f0f0fff0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffee00000000ffee0000ffee0000ffccffccffccffccffccffccff00ff00
  | 3, 9 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000
  | 3, 10 => 0xffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff0000aa000000
  | 3, 11 => 0xffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000
  | 3, 12 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff3333ffff3333ffff1111ffff1111
  | 3, 13 => 0xffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000
  | 3, 14 => 0xfffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000fffff00000000000ffffeeeeffffeeee
  | 3, 15 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffffafa00000000
  | 4, 0 => 0xffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaa00000000
  | 4, 1 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000f0f
  | 4, 2 => 0xffffffffeeee0000ffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00
  | 4, 3 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeee
  | 4, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2065ad263
  | 4, 0, 0 => 0x20669185445000819363709c4002064d9262210008196c57126400197570dc26d000819a45dd174002066916d4990008196b3749c40020676d6b4b1000819363749b40020676d6b4c9000819363709b48199b5712622d400819db5ad294
  | 5, 0, 0 => 0x20675d363f49c50020676da4615155002064d8dd3509c50020676d6b3f49c50020675d363d8bc5001ce6815c2f05d500206570dd2942a5001fc6915c3749c5002065a0dd2702a5001fc63d5c3f477500206691433749c50020676da43f49150020676da43f4835001db6615c3f4bc5001f4691463a4bc50020676d363d4bc5
  | 5, 0, 1 => 0x20676d362585d5001f469146374bc5001d765d5c3f4bc5002066915c3f4a1500206570e62702a50020676da45708550020676d3a3f4bc50020676da45708c5002066915c498885001f4651463f4bc5002065c15c3749c5001f163d5c3f4bc50020676d363d89c58199b571263f4bc6002063749c0fc2a50020676d36374b55
  | 5, 0, 2 => 0x206570dd2002a5001a45709c1980c500206691773748e5856066915c4989c60020676d363f4b45001ce691583f4b85002066915c270645002064d8f62f01a50020676d5c2f0675002066915c498865001ce570fd2f02b5002065f15c3749c5002066915c4a09c50021476d363c0bc5001ce691583e4bc50020676d36370bc5
  | 5, 0, 3 => 0x2066f55c3509c5001ce691583f49c5001a45712622c0c5002066915c3709c5002066915c3f47f5001d765d5c374bc5001d765cfd2f03f5001ce6815c3f4bc5002066915c270665001fc63d5c3f4ac5002066915c44cdd5002064d8dd3589c5002065c15c498fd5002066815c3749c5001fc63d5c2f05d5002116915c3749a5
  | 5, 0, 4 => 0x1a0570fd2f01d50020676d363f47950020676d363acbc5002066415c3f4bc50020676d363f4965001d7570fd2f02d5002066915c2f0655002066915c4988b50020676d363f4aa5002066915c2946650020676da45ed1850020676cfd2f0495002064d8dd2702a50020676d36360775002066915c498f25002064d8fd2f01b5
  | 5, 0, 5 => 0x20675d363f4b55001db6915c2f0605001fc63d5c3f4bc5001a4570fd2f01c5002066918533c9c5002156915c36c9c50020675d363f49b5002064d8dd270935001ce6815c374bc5001ce680fd2f03f50020676d363d8775002066909c1983f500206570fd2f02f5002065f55c498bc5002066cd5c3749c50020675d363f4775
  | 5, 0, 6 => 0x2066915c200665001d765d363f4bc5002066912622c3f5002066915c444dd50020e819a4571265001f163d363f4bc50021e739363f4bc5001fc63d4c3f4bc5819db741363f4bc6002064d8dd2709550020676d363d8b55002066915c3949c500206691473f4bc50020676d363e0bc5002066915c48c9c5001d46914f374bc5
  | 5, 0, 7 => 0x1fc63cfd2f03f50021f819363749c50020675d362f05d50018f570fd2f00e5002064d9263f4955002066915c498b15002066915c4609c500206690dd270375001db6915c3f47a5002064d8fd2d41a5001d765d553f4bc5001f4691463f49c5001a4570dd2700c5001ce64d5c3f4bc5002066915c22c4e5002066915c374a45
  | 5, 0, 8 => 0x20672d363749c5002066915c488dd5001ce681363f4bc5002066d15c3749350020669136270665001f46915c3749c5002066914c3749c50020675d36370bc5002066915c3709b5002066915c3747e5001ce681583f4bc5002066915c490fd50020676da45b5295001a4570dd2940c5002066915c3749c5001fc63d5c374bc5
  | 5, 0, 9 => 0x1d74d8fd2f00c500206691364988b5002066515c3749c5846066915c498dd60020676d364bc955001ce6815c3f4b8500206691843749c5001a4570e62700c5002064d926358bc5002066915c374a5500206691683749c5001d765d5c3f49c5001ce6815c3e4bc5001a43749c0fc0c5002066f15c3749c5001d765d5c3d8bc5
  | 5, 0, 10 => 0x20675d363f4bc5001fc63d363f4bc50020676d5c35cbc50020676da4348bc50020676d6b3f4bc50020663d363749c50020676cf62f04a5002066915c3989c500206691403749c50020676d362f05f5001a4570dd2000c5001db4d8f62f00c50020675cfd2f04a50021076d363f4af50020676d36360bc500206690dd2703f5
  | 5, 0, 11 => 0x2065709c1982a5001f4691463f4a85001ce681353f4bc50020676da4615125002066915c494bc5002066915c4989250020676d364b8d650020676da4625135001d46914f3f49c5001db570fd2f02c5002066915c374805001db6915c3c4bc50020676d363d8bc500206690dd2943f5001cf6915c3f4bc5001ce6815c3f49c5
  | 5, 0, 12 => 0x20676da45dd1950020675d36374bc500206691583749c5002066915c3749b50020676da42f0695002066915c374a250020676d6c5713250020676d6b374bc5001db6915c3f4b05001fc63d5c3b4bc50020676da45b532500206691763749c500206690e62703f500206690dd2704a500197570fd2f01b5001a44d8dd2700c5
  | 5, 0, 13 => 0x2066913e3749c50020676d363f4b7500206690fd2f0455001d765d5c3f4b55002066915c3909c5001d765d5c3f49b5002066915c39880500206691553749c500206690dd2003f50020676d362d45d5001fc63d5c3f49c5002066915c498895002066915c498d35002065712622c2a5001d765d5c3f477500206691363749c5
  | 5, 0, 14 => 0x85e066915c4988b600206691363989c50015c3749c0a80c5002066915c45c9c5001db4d8fd2d40c5001fc570fd2f03050021b6914f3749c5002066916e571265001ce6815c3f4775002066915c384bc50020676d364c88850020676d5c3f4975001db65d5c3d8b55002066915c4a8dd50020669136374a55002066915c38c9c5
  | 5, 0, 15 => 0x20676d363f4b5500206691363748050020676da45dd1b500206769363f4bc50020676d363f49b5002065bd5c3749c5002066916d3749c5002065f55c3749c5002066915c374a350021f65d5c3749c5001db690fd2f04250020676d5c3f4815001d765d5c2f05d50020676cfd2d44a5001ce69158374bc50020676da45b52c5
  | 5, 1, 0 => 0x206691413749c5001d765d5c370bc5001db691503f4bc500206570dd2702a5
  | 6, 0, 0 => 0x20676da457080175800819a4571293749c6002066915c374db27180076da4570fd2940c60020676d363f4bc005800819a44d8fd1dc1a60021276da4570af175800819c1570d62f01a60020676da4380bc0fd800819db5c15c2f05d6002067a5a45709c175800819a45712c374bc60020676da4570fd27180076d5c3f4bc0a80c60020676da45712e359800819db571383f4bc6
  | 6, 0, 1 => 0x20676da4570fd32180087ddb65d5c3f4bc60020676da457119271800819db6915c374b860020676da4510fd2f1800819db690fd2e03f6002066915c42077069800819db6915c390bc60020676d363f4770a9800819db6915c3f47e6002067f58f570fd2f1800819a43f4bc0dc1a60021676da45712e3c1800819db6915c4bc7760020676da4554dd2f1800819a4570fd3989c6
  | 6, 0, 2 => 0x206785a4570fd271800819ef69136374bc60020676d7d570fd2f1800819a4570fd2f0156001db691433f4bc031800819db6915c488fd60020676db4570fd24d80087e064d8fd2f01a6002066915c3f4bc065800819db3f4bc0dc2a60020676da45f95c2f18007d1db6915c3f49c6002066915c3a4bc069800819db6915c41cbc60020676da4570cc2f1800819db6914c3f49c6
  | 6, 0, 3 => 0x1db690fd2703f031800819a45ecfd2401a60020676d6c570fd2f1800819db691353f4bc60020676da44dcfd2f1800819f7651463f4bc60020676da4571273f5800819a4570dd2bc9c60020676d814d8fd2f1800819a4570fd2f01a60020676d5c3a4bc0a9800819db5bd5c3f4bc60020676dcb4d8fd271800819a4570bc1581a60020676da4570e32f1800819db6916d3f4bc6
  | 6, 0, 4 => 0x1db6e15c3f495031800819b46915c3749c60020676d7d3f4d12f1800819db570bc1582a60020676da45712c2258007fdfc63d5c3f4bc60020676da457077175800819db4d8fd3d8bc60020676dc150cd62f1800819ff570fd2f03060020676da4570fd141800819db691533f4bc6001db6915c378bc031800819db570fd324216001db6915c3749c031800819db691723f4906
  | 6, 0, 5 => 0x20676da43b4bc0fd800819db6915c3f4c260020676da4570ff2f1800819e26915c3f47060020676da4570fd295800819db6915c3f4c56002067dda4518dd2f1800819db5ecfd2402a60020676da45a0fd27180076d683f4bc0a80c6002066915c498bc175800819db6915c448fd6002066915c3f4dd201800819db4d8fd2f02260020676d5c3f4bc0a9800819a4571324988b6
  | 6, 0, 6 => 0x819db739363f4bc255c00819db6915c2a05d60020676dae4d8fd1dd800819db6913646cbc60020676da0570bc175800819db6855c3f4bc60020676da7570fd2f1800819a4571363749c60020677da43f4bc0e9800819d76915c374bc60020675da43f4bc0fd8007d1a4570fd2f01a60020676db4570fd255800819eb6915c374bc6002066914c3f4bc069800819db691413f4bc6
  | 6, 0, 7 => 0x20676da4570fd2a5800819db6a95c3f4bc60020676da4570ec2f180088dce6915c3f47760020676d94570fd271800835db6915c3f47460020676d5c3f4bc0d18007d1db570fd2f02a60020676da46250f2f1800819db6915c1dc6660020676d36358bc175800819db570fd2f02760020672d363f4bc069800819a4570dd2708960020676d4c3f4bc0a9800819a45ed5c3749c6
  | 6, 0, 8 => 0x20676da4570dd271800819ce6915c3749c60020676da43f49c0fd80076d5c374bc0a80c6001db3f4bc0fc2a031800819db6915c45cbc600206691683f4bc069800819db691362705d60021b76da453cdd2f1800819b86915c3749c60020676da4570b51758006915c374bc2700c60020676da450cfd2f18006915c374bc0680c6001a43f4bc0fc1a031800819db690f62f03f6
  | 6, 0, 9 => 0x1fc76da4570fd2f1800819db5a0fd2f02a6001db5c15c3f4bc0318007a5a4570fd2700c60020676da45dcfd241800819db6e15c3f49560020676da3570fd2f1800819a4570fd20070600216819a4571262f1800819a46255c3749c600223739a0570fd2f1800819db69180344bc60020676da44d8e62f1800819db4d8fd2f06860020676da4570fd305800819db6915c378bc6
  | 6, 0, 10 => 0x2066515c3f4bc06980082a0676d363f4bc60020676da4570e21dd800819db4d8fd2547760021f76d97570dd2f1800819db691403f49c60021f76d973f4bc0fd800819e06915c3f4bc60020676da44f0fd2f1800819db59cfd2f02a6819db4d8fd2f095209c0076da4570fd2000c60020676da4568fd2f1800001d765d5c3f4bc5002067a1a4570fd271800819d56915c3f4bc6
  | 6, 0, 11 => 0x206690fd2f03f069800819db6915c4c4bc6819ce69182570fd2f1c007c5db691363f4bc60020676da4570cd145800819d765d5c3f4bc600206691362f05d069800819db63d363f49c60020676da45b4dd2f18007f1db6914c3f4bc60020676d7d570dd2f1800819db5f4fd2f03f6001db6915c3f4bf015800819db6915c3f4b760020676da45712922d800819db6915c3f4726
  | 6, 0, 12 => 0x206691363f4c7069800819db4d8bc1742a60020676da4570fd135800819f363d5c3f4bc60020676da4558fd2f1800819db690771743f6002066915c374bc271800819a44d8fd3749c6001db6915f3f4bc01d800819db4d8fd350bc60020676da4570fd281800819db691583e4bc60020676da457127375800819f3691333f4bc6002066915c374bc069800819db690fd2f0476
  | 6, 0, 13 => 0x20676da4570bc161800819db570fd2f02b6001db6915c3f477031800819db4d8fd2f0886002066c5a4570dd2f1800819db6555c3f4bc60020676da44d8f92f1800819db69136420bc6002067bda4570dd271800819db6915c448dd60020676d5c374bc0a9800819db3f4bc0fc2a60020676da4594fd2f1800819db729363f4bc6002066917b571263f5800819ff63d5c3f4776
  | 6, 0, 14 => 0x21276da4570fd2bd800819db6915c3f49e60020676da4528fd2f1800819db5c15c3f4bc60020676da45712e175800819db691583f4b86002067a5a4570fd2718006915c498fd2f00c60020676da4504dd2f1800819e56915c3f49c6002067fda4570dd271800819a4500fd2f01a60020676da4570dd295800819db690fd2943f60020676da45c8fd235800819a4570bc198566
  | 6, 0, 15 => 0x1db6815c3f4bc031800819db691363f4b8600206570fd1dc2a0698008198f4d8fd2f01a60020676da4570bc13d800819db6913639cbc60020676d403f4bc0a9800819db7055c3587760020676da4570bc179800819db6915c4c88860020676dad570bc1558007399763d5c3f4bc60020676da4570fd20180086e066915c3749c60020676d7b5c0fd241800819a45710831c1a6
  | 6, 1, 0 => 0x1db6915c3f4b5031800819db6915c3a47760020676da4570f92e1800819db6915c31c5d60020676da45711b271800859db6915c3c0bc60020676d683f4bc08d800775a4570fd2f0096001db4d8fd358bc031800819db6915c4acbc60020676da43f4bc121800819db69143374bc6001db6915c3f4a8031800819db690fd1dc3760021f76d5c3f4bc0b5800819e46915c3f49c6
  | 6, 1, 1 => 0x2067bd5c374bc0a9800819db6914b3f4bc600000819a45709c199400819db6e15c3749560020676db83f4950fd800819db6915c4c8866001db6915c3f4bc039800819db6915c410bc6001db691363f49c031800819db3f4d62f04a6002066915c374bc295800819db6a55c3f4bc60021f819db4d8fd1dd800819db69136440fd60020676d7c570fd2f1800819db690dd2703f6
  | 6, 1, 2 => 0x2067b9a4570dd2f1800819db690fd2704a6002066915c498fd2f180088dce6915c2f05d600216819db6915c4b9800739a4570fd2f0006002067bda4570dd29580081ddb6915c3f4bc60020676d363f4bc085800819db6915c3f47760020676da4571062f18007f1db6915c374bc600000739a0570fd2f1400819db5a0dd2f02a6001fc76da43f4bc0fd800819db6915c1dc566
  | 6, 1, 3 => 0x20676d703f4bc241800819a45711b2f01a60020676da4550fd2f1800819db691763f49c60020676db8500fd255800819d7691363f4bc6001f6739a4570fd2f1800819db6915c2b05d60020676da4570e92a180084a066915c3749c60020076da4570fd2f180076da4570f02f00360020676da44d8ed2f1800819a4571323749c60020676da457115175800819db6915c3989c6
  | 6, 1, 4 => 0x20676d36374d42f1800819db571363f4b560020676da4624d1271800819db6915c3f4a8600206690dd2f03f069800819db6915c1c05d60021f819db4d8fd2d5800819db6915c32cbc6001f476da4570fd1dd800819db6915c40cbc60020676da45711f2f1800819db6915c3f4a260020676da4530fd1dd800819db6815c3f4bc60020676da458cfd2f1800819ce6815c3f4bc6
  | 6, 1, 5 => 0x2066915c420bc051800819a465d5c3749c60020676d5c46cbc0a9800819db75d363f4bc60020676dab570fd2f1800691363f4bc0680c60020676da44d8f62f1800819db691583f49c60020676d70571323f5800819a4374bc2703f60020676d363f4bc0c1800819db6915c3a0bc60020676da4570fd1f5800819da6915c3f4bc60020676d363f4d62f1800819db6915c3f49b6
  | 6, 1, 6 => 0x1a4571082f01a031800819a4570f03749c60020676d9a4d8fd2f1800819db691363f49c6001db4d8fd2f02a031800819db71d363f4bc60020675da4554fd2f1800819a45709c1741a6001db6915c3747703180076da43f4770fc0c60020676d362f095175800819db570fd2f0256001db6915c4bcbc031800819db374bc0fc2a60020676da4570fd2d5800819db72d363f4776
  | 6, 1, 7 => 0x2066915c398bc271800819e26915c374bc6001f476da4570fd2a1800849db6915c374af60021276da43f4af0fd800819db6915c22c4b60020676da4570fd2ad800819db5c15c374bc60020676da4578fd2f1800819db5c0fd2f03f6002067a5a4570dd271800819e9690fd2703f60020276da4570fd2f1800819a4570e62f01a60020676da4570fe2f1800819a43f4bc1281a6
  | 6, 1, 8 => 0x20676d5c398bc0a9800819db6915c4209c60020676cfd2f04a0a9800819db691553d8bc6002066a1363f4bc069800819db6257d344bc6001db6915c4b8fd031800819db6915c2f06360020676da4570fd2d9800819db5709c1742a600000819a45712622d400819db6295c3f4bc60020676da4570dd201800819db690fd2003f60020676da45a0fd1dd800819db6915c3d4bc6
  | 6, 1, 9 => 0x21676da4570bc185800819a4570dd2f01160020676da4538fd2f1800819db4d8fd368bc60020676da45f9362f1800819a4560fd2f01a6002067fd8f570bc175800819db6915c458bc60020669189344bc0698007f9ce6915c3f4bc60021f76d974d8fd2f1800819db6915c3f45360020676dc04d8fd2f1800819db500fd2f095600206765a4570fd2f1800819db6915c3e49c6
  | 6, 1, 10 => 0x20676d9f570fd2f1800819a44d8fd2f01a6002067cda4518fd2f180084a066915c498fd60020676d583f4bc0a9800819db5f15c374bc60020676da4571282f1800819db6515c3f47760020676d89344bc0a9800819db5f5363f4bc60021676da43c0bc0fd80076da4570bc1740c60020674da4570fd2f1800845db6915c3f4af6001db6915c4c88b031800819db691553f49c6
  | 6, 1, 11 => 0x20676da4571323c9800819db4d8fd2bc9560020676da44f8fd271800819a4570dd2f08060020676d363f4bc0a9800865db691343f4bc600206570bc1742a069800819db6915c3747760020676da43f4770fd800819db6915c3b8bc60021f76d97554fd2f1800819db691361dc5d60020676da45712f2f1800819db6915c2f06460020676da4570df2f180076da4570fd31c0c6
  | 6, 1, 12 => 0x7f18f570fd2f1400819ff63d5c3f4ac6002066915c3f4bc1398008195c3f4c70a81a600215819a4570dd271800819db6515c3f4a86001db6915c2f066031800819db6915c4a8fd60020676da44d8fd2958008195c3f4dd2702a60020676da42f05d0dd800819db6915c3f4a66002066915c498dd2f1800819a4570f92f01a600206691263f4bc0fd800819a4571082f01a6
  | 6, 1, 13 => 0x21b76da43f4bc10d800819d76915c3d8bc60020676da0570dd2f1800819e96915c3f48060020676da03f4bc0fd80076da4570fd2b00c60020676da4500fd1dd80087e0676d362f05d60020676d643f4bc0a9800819db570f92f02a6001db6915c454fd031800819db691892f06a600206691553f4bc069800819db571082f02a60020676dc1570bc1a1800819db6915c4b8fd6
  | 6, 1, 14 => 0x1db6915c3f4af011800819db6915c2f05d60020676dab3f4bc0fd800819db6915c3f4a760020676da45713222d800819db6915c3b49c60020676d553f4bc0a9800819a4570dd3509c60020676d36374d62f1800819a4570fd2e01a60020676da442cbc0d9800819db6915c374a860020676da43f4a80fd800819f7691463f49c60020676d363f4bc26580088e066915c3749c6
  | 6, 1, 15 => 0x2066915c3749c269800819db6915c3ecbc68660676d363f4d62f1c00819db570fd2e02a6002066915c3f49c051800819fc63d5c3f4bc60020676da4570dd2d5800819db690fd2d43f60020676da4570bc16d800819a4518fd2f00f60020676da45ec90175800819d76915c3f49c600211819a4570dd271800819db598fd2f02a60020676d8f4d8fd1dd80076da4570fd1c00c6
  | 6, 2, 0 => 0x21f75d97570fd2f1800819db6b9363f4bc60020676da4530bc175800819db6e1363f4956002067bda4570dd1dd8006915c3f49c0680c60020676da455cfd2f1800819db6915c3d89c6001db4d8fd2f095031800819db6915c3f47660020676da4570fd1c5800819db6cd5c3f4bc60020676da4570fd31d80076da4570fd2740c60020676da44d8dd271800819db6915c3d0bc6
  | 6, 2, 1 => 0x21976da453cfd2f180076d5c3f49c0a80c60020676cfd2f095129800819db4d8fd2f09360021e819db4d8fd2f1800819db6915c3f4c66002066915c3f4c4069800819db6915c2f06660021b76da453cfd271800819c16915c3749c6001f476da4570bc175800819a4570dd2708e60020676d5c3f4bc0a5800819db5f55c4c8bc60020676da43f4bc0ed8007f1db691363f4bc6
  | 6, 2, 2 => 0x1db690bc1743f031800819a4570dd2f05660020676da4570fd2b180084a0676da45712f6001db739a4560fd2f1800851db6915c3c0bc60021f76d97570f62f1800819e96915c3989c60020676da4571153f5800001a4570dd2700c50020676da4570dc2f1800819db6915c2585d6002066915c3b4bc069800819db72d362f05d6002066915c4b0dd27180088dce6915c3f4bc6
  | 6, 2, 3 => 0x20676da4570fd28d800819db6915c46c776002066f5a4570dd271800819db691393f4bc60020669136374bc271800819d7570fd2f02a60020676da4570fd1c1800819db691682f05d60020676dbd570d42f180087ddb65d5c3f49c60020669136374bc06980076d363f4bc0300860020676d5c3b4bc0a98007fd8f570fd2f00c6002067dd463f4bc0a9800819ba6915c3f49c6
  | 6, 2, 4 => 0x20676d36374bc0a9800819db6915c3f4b460020676da4530fd2b1800819f76915c3749c60020676da4374770fd80076da453cfd2f00260020676da4570fd27d800819a4570dd2700c600206761a4570fd2f1800819db63d4c3f4bc6002067cd8f4d8fd2f1800819db6913b2f05d60020676d93570fd2f1800819db6912f2f03f6002066915c3d8bc069800819db6895c3f4bc6
  | 6, 2, 5 => 0x2066915c3f49c069800570fd2f02a0680c60020676d5c3d8bc0a980076d97570fd2f00160020676d6f570fd271800819db6915c388bc60020676d363f4bc255800819fd76d363f4bc6001db691363f477031800819db6915c414bc6001db7055c358bc031800819db6916d3f49c60021b6914f3f4bc069800819a4420bc0fc1a60020676da4570fd275800819db5f55c3f49c6
  | 6, 2, 6 => 0x20676da43f477129800819db6915c408bc60020e819db6915c4c9800819ef6915c2f06660020676cfd2f04a0dd800819db6515c2f05d60021b76d4f3f4bc0a9800819db691363f48060020676da45712e375800819db6912e3f43f6001db690fd2f037031800849db691363f4af60020676d704d8fd2f1800819db665363f4bc6002067a5a44d8fd271800819a4570fd270126
  | 6, 2, 7 => 0x20676d433f4d62f1800819ff63d5c3f4bc60020676da4571092f1800819a4571072f01a60020676da42f05d0fd800819a4570fd31c136002066915c374d6271800819db6913222c3f60021f65d5c3f4bc069800819db690fd2f03860021f76d363f4bc031800819a46255c498bc6001db6915c3a4bc031800002066915c3749c50020676da4570e61dd800819db570fd2702a6
  | 6, 2, 8 => 0x2236915c3f4bc07580087e0676cfd2f04a6001db6917b3f490031800819db6715c3f4bc60020676d5c3f4c80a9800819db691583f4776001db6915c3f4bc0318007f1db6915c3b4bc6002065f55c3f4bc069800819db6915c2f06d60020676da4624d11dd800819db4d8fd2f00860021676da44d8f02f180082ddb690fd2f03c6001db6915c2f056031800819db6015c358bc6
  | 6, 2, 9 => 0x20676da44d8fd1dd800819db7055c358bc6002067fd8f530fd2f1800819a4570771741a60020676d363f4bc0dd800819db6915c3f47560020676da43f4bc0f9800819db690d12f03160020676da4500bc175800819db691433f49c60020a76d5c3f4bc0a1800819db6915c474fd60020676da4570dd31d800819db690fd31c3f60020676da4570bc165800819db6915c3f4c36
  | 6, 2, 10 => 0x20676d5c1dc5d0a9800819db690fd2f03760020676d8f4d8bc175800819a4570fd2941a6002066915c53cdd271800819a4570fd3141a600223739a4570dd2f180088dce690fd2f03f60020676da0560fd2f1800819db4d8fd2f02660020669136498fd2f180076da4530fd2f00c60020676da42f0660fd8008195c3f4bc0a81a60020676da4614d12f1800819db6915c3f4be6
  | 6, 2, 11 => 0x20676da4570e92f1800819db681363f4bc60020676d5c3f4a50a9800819db6915c4c8b16002067c9a4570fd2f180076dcb4d8fd2f00c60020676da4614cf2f18007f1db6915c3f49c60020676d683f49c0a9800819db6915c3e47760021576da4570db2f1800819db6915c4207760020676da4570dd2b1800819db690fd2b03f60020676da457115375800819db691153f43f6
  | 6, 2, 12 => 0x20676dac3f4bc0dd800819a450cfd2f01a60020676da4570bc159800819db6915c48cbc60020676da45ecfd211800819db6f55c358bc60020676da45712c22d800819db6915c3747060020676da4554fd1dd800819db690fd1c03f600000819a4570dd295400819db691363f4a860020676da4588fd2f1800819e36915c374bc60021f819db4d8fd2f1800819db4d9323f4956
  | 6, 2, 13 => 0x819a4571263f4bc1ddc00819a4570dd2702a60020676da45c55c3f5800819db6915c3607760020676d72570fd255800819db6815c3e4bc60020676da45ecfd241800819f7690fd2f04660020676da4570e52f1800819db691363f4b56001db691683f4bc031800819db690fd27c3f60020676dcb3f4bc129800819db6915c3f4bc600206745a4570dd2f1800819a4570fd2f01b6
  | 6, 2, 14 => 0x1fc6915c3f4bc069800819683f4bc0a81a68660676d363f4bc255c00819a4570dd2708b60020676da4571192f1800819b8570fd2541a6001fa76da4570fd2f1800819fe63d5c3f4bc600206771a4570fd2f18007d1db6915c3a4bc6002066915c3749c069800819a43f49c0fc1a60020676d433f4bc0a9800819db6915c404bc60020676d36374bc255800819db6e15c3f4826
  | 6, 2, 15 => 0x20676da44d9162f1800819a4570fd2706660020676da4554fd2d5800819db6915c2f04c60020676da4570fd2a9800819db6915c3f4b9600206785a4570bc15980000206690dd2703f5001db6515c3f4bc031800819db6815c3f4b86001f476da4570fd2f1800819db6915c2f06260020676d5c3749c0a9800819db3f49c0fc2a60020676da4571303f5800819db6914c3f4bc6
  | 6, 3, 0 => 0x20676da5570fd2f1800819db6915c3f47960020676da4570ed1dd800819db6915c3acbc6001db6915c374bc03180076da43f4bc0fc0c60020676d684d8fd2f1800819f7691463f4776001db691362f05d031800819db6f15c3f4bc60020676da4570fd259800819ff63d5c374bc60020676dcb4d8fd2f1800819ff63cfd2f03f60020676d70570fd2718007f1db570fd2f02a6
  | 6, 3, 1 => 0x20676d9e570fd2f1800819db6913b3f4bc60020676da44d8dd1dd800819db704d62f03f60020676da42f05d129800819db691364bcbc60020676da45712b27180088a0676d363f4bc60020676da45a0fd2f1800819db6915c4a48960020676da45710c3f5800819a45dd5c3749c600000819a4570e62714007d1db691463f4bc60020675da4570fd1dd800819db691593f4bc6
  | 6, 3, 2 => 0x20676da4570f61dd800819f7691463f4a8600206759a4570fd2f1800819db691843f4bc60020676d94570e92f1800819db691363f4a660020676d96570fd2f1800819d46915c374bc60020676da4571143f5800819a44d9082f01a60020676d363f4bc2d580076da4500fd2f00c600206570dd2f02a069800818fd2f03f0a81a60021676da4570f0271800819db691673f4bc6
  | 6, 3, 3 => 0x20676da44d92e3f5800849a4570fd2bc1a60021b76da453cfd1dd8000020675d363f4bc5002065c15c3f4bc069800819db6915c3f47860020676da43f4bc101800819db6915c460bc60021676da45712d2f1a0676dce5f55c3f4bc70020676da4374bc0dd800819a4570dd2709360020676d364c8d62f1800819db7015c358bc6001a4570fd1dc1a0318008195c374bc2702a6
  | 6, 3, 4 => 0x2066915c498fd271800819db6b95c3f46f60020676da4570fd1cd80087e0676d36374bc60020676dc54d8fd2f1800819db690e92f03f600206749a4570fd271800819db6515c3f4bc6001db570fd1dc2a031800819db5cd363f4bc60020675da4570fd26d800819a4570fd2001a6001db63d363f4bc031800819db691582f05d60020676d5c358bc07d800819db594fd2f02a6
  | 6, 3, 5 => 0x21176da4570fd269800819db63cfd2f04a6002066915c498fd22d800819db691362f05d60020676da42f0560fd800819db570fd2002a600000819db4d8f62f1400819db691364c88b60020676da4570ea2f1800819db691773f48e60020675da4570fd2d5800849db570fd2bc2a60020676dad4d8bc175800819db570fd2782a6002067a55c3f49c0a9800819db6dd363f4bc6
  | 6, 3, 6 => 0x20676da44fcfd2f1800859a4570f02f01a60020676da44f4fd2f180087ddb65d5c3f47760020876da4570fd2f1800819db6917b374906002066915c3749c17580076da4570fd2f01060020676da4534fd2f1800002066915c374805001ef6915c374bc031800819db6915c3e0bc60020676da4570dd2f1800819db690fd2f03f60020676da46255c455800819c26915c3f4bc6
  | 6, 3, 7 => 0x21e739a4570fd2f180088dce691583f4bc60020676da4580fd2f1800819db4d8fd3589c6819db741a4570fd2f1c00819f6691463f4bc60020676da44d8fd31d800819a4570dd2709560020676d94518fd2f18007d1db6515c3f4bc60020676da4600ce2f1800819db6915c3d8b56002096915c3f4bc061800819a4570c71741a60020676d363c0d62f1800819db6815c3f49c6
  | 6, 3, 8 => 0x20676da44d8bc199800819db6915c420c760020676da45ed5c46d800819db691552f05d6001f476da4570dd2f18007d1db690fd2f03f6002066915c3f477069800819db690fd2f0416002066915c418bc069800819db6914c374bc60020676da4500fd2f1800811db6915c3f4bc60021676d5c3c0bc0a9800819a4571042f01a60020676d7d570fd1dd800819db69189454d16
  | 6, 3, 9 => 0x206571263f4bc0a9800819db6915c44cfd60020676da4570fd2b9800819db6f15c374bc6001db6915c3f4bc02d800819db691363f4ac6001db6915c46cbc031800819db6915c2e05d60020676d5c3f4770a9800819db72d36374bc60020676d8f4d8fd2f1800819db69136454fd6002067398f4d8fd2f180075da465d5c3f4bc6002066915c3749c19980088dce691363f4bc6
  | 6, 3, 10 => 0x2066915c420dd2f1800819db69168374bc6002067bda4570dd2f1800819363f4d62f01a60020676da4570bc1b180085a066915c3749c60020676da44d8fd1c180076dd765d5c3f4bc6002066915c3f4a806980076da6570fd2f00860020676da04d4fd2f180088dce6915c3e4bc6002066815c3f4bc0698008520676d363f4bc60021f76d97570fd2d580076da4374bc0fc0c6
  | 6, 3, 11 => 0x20676da43f4bc11180088dce6915c3f4b860020676da45ed0f3f5800819a44d8fd2701a60020676da4570fd2ed800819db4d8fd2f01e60020676da450cfd1dd800819db69184374bc6001db6915c398bc0318008420676d363f4bc6001db690fd2f04a031800819db570fd2a02a6002066915c3f4b5069a0676da45fd363f4bc70020676d924d8fd2f180076da45709c1740c6
  | 6, 3, 12 => 0x20675da4570bc17580076da4624d12f00c60020676da45711a2f1800819a4570dd270806002066915c498fd255800819db4d8fd2702a6002066915c374bc04d800819db5710a2f0226002066918b570fd2f1800819db6915c4c89260020676d94570dd2f1800819db650fd2f03f60020676da4570fd2e9800819db6915c4bc9c60020676d5c3f4b50a9800819f7691462f05d6
  | 6, 3, 13 => 0x20676da43f4bc0e5800819db690dd2f03f6002067fd8f4d8fd2f1800819db690fd3283560020676da43f4bc0f5800819db6917b46c90600206691613f4bc05980076da4570fd2f00a6001fc76da4570fd1dd800819db5a0fd1dc2a60020676da45711b2f180000206691363749c5001db691583f4bc031800819a4571263749c60021f819a4570dd271800819a4571082701a6
  | 6, 3, 14 => 0x1db6918c570fd2f1800819db6915c2705d6001db570bc1742a031800819a4571463749c60020676da4570fd2b5800819db570fd2542060020676d5c3f4bc091800819a46155c3749c60021b76da453cbc1758006915c3f4dd2700c6002066915c374d1271a0676d363f4bc254777001db691363f4bc0318006915c2f05d0680c60020676da44f0fd1dd800819db60136358bc6
  | 6, 3, 15 => 0x2064d8fd2f02a069800819d76915c370bc6002066915c37477069800819a43f4770fc1a60020676da4570ed2b180076da4570f92f00c60020676da4570e62f1800819db70536358bc60020676da43f4bc12980076da4571082f00c60020676da456cfd2f1800819db69140374bc6002066915c4bcbc069800819db6915c3f4b360020676da4570fd1f18006915c3f4c70680c6
  | 6, 4, 0 => 0x20676d8f4d8dd2f180076da4554fd2f00c60020676da84d8fd2f1800855db6915c3c0bc60020676d5c4bcbc0a9800819db6915c2f05760020676db3570fd271800819db6915c3f45260020676d5c37cbc0a9800819db719363f4bc6001ce691a0570fd2f1800819db570fd2f02e60020676da45d8fd2f1800819a4570dd270776002066915c374cf271800819db6915c3e8bc6
  | 6, 4, 1 => 0x20676d70570fd1dd800819ea6915c374bc60020676da45709c19980076da4570fd2e00c60020676da44d8e92f1800819db691583f4bc6002067c9a44d8fd2f18008195c420bc0a81a60020676da4624d12f1800819a45712e3f41a60020672da4570dd27180087ddb65d5c2f05d6002066a15c3f4bc05d800819db570dd1dc2a60020676cfd1dc3f0a9800819db6916a3f46e6
  | 6, 4, 2 => 0x1f176da4570fd2f1a06739a4571263f4bc7002066915c2f05d069a066915c499213f4bc7002066915c4c88b069800819db691362f05660020676dad4d8fd2f1800819ef690dd2f03f60020676d5c4b8fd0a980088dce6915c3f49c600206785a45709c175800819db6c1363f4bc60020676d7d570bc175800819db4d8fd270936001db739a0570fd2f1800869db6914f3f4bc6
  | 6, 4, 3 => 0x20676da457132225800819db570bc1742a60020676da45713234d800819db5713222c2a6002066915c498d62f1800819e36915c3f49c60020676da4570bc171800819a45d15c374bc60020676da45c5363f5800819a4570fd3749c60021276da45712d3f5800819db5c9363f495685e066915c498fd2f1c00819db691692f0546002066915c3749c241800819db691363f4bc6
  | 6, 4, 4 => 0x21e76d97570fd2f18007dda4518fd2f00c60020676da4570e02f1800819ff63d5c3b4bc6001f576da453cfd2f1800819db6e5363f4bc60020676da4590fd2f1800819db6915c3e4bc60020676da4570a5175800859db6915c3c0776002066915c3f4c7271800819db6915c420bc60020676da45712f25580076dd46914f3f4bc60020676da43f4900cd800819a4570fd31c1a6
  | 6, 4, 5 => 0x1d76915c3f4bc031800819db691663f4bc60020676da446cbc0fd800819a4570bc2706660020676d36470fd2f1800819a4570fd3181a60020676da4508fd2f1800819db691553f4bc6001db6915c3b4bc031800819a4570dd2703f60020676d363f49c255800819a4570bc1981a6002066915c4a4fd2718007d1db691363f4bc60020676d5c3f4c70a980076da4571002f0066
  | 6, 4, 6 => 0x21076da4570fd2bd800819db571153f42a6001f876da4570fd2f1800819db6dd5c3f4956002237395c3f4bc0a980076da44d8dd2f00c60020676da450cbc175800819a4571263f47760020676d5c2f0660a9800819db6915c360bc60020676da4570fd2e1800819a4570fd2b01a60020676da4571113f5800819a4571153f41a60020676da4570f72f1800819db6915c39cbc6
  | 6, 4, 7 => 0x20676da4374bc129800819db6915c2f05f60020676da4571103f5800819ff63d5c3f49c60020676da0570fd1dd800819a4570fd2707060020676da4570fd291800819db6909c1743f60020676d363f4bc209800819a44e4fd2f01a60021276da4570fd1ed800819a4570fd1c01a60020676da44f8fd2f1800819db570fd2b02a6001db6915c3d8bc031800819db6915c4988b6
  | 6, 4, 8 => 0x2066915c414bc0698007f1db6915c2f05d60020676d5c3f4700a9800819db5a0bc1742a60020676da4570fd301800819db6915c434fd60020676d363f4d61dd80076da4570fd2700c60020676db857095175800819a4570fd374a560020676d914d8fd2f1800819f7691463a4bc6001db571383f4bc0318007f5db65d5c3f4bc60020676da4398bc0fd800819db6915c4386b6
  | 6, 4, 9 => 0x206751a4570fd2718008195c3f49c0a81a60021276da45712f2bd800819db6915d3f4bc60020676da4570ed2f1800819db69158374bc60020676d944d8fd2f1800819db7055c3589c6002067dda4518fd2f1800819a463d5c3749c6002067795c3f4bc099800819db6915c3f4c460020675d5c4d8fd2f180087e0675d363f4bc60020676da4570ef2f1800819363f4bc2541a6
  | 6, 4, 10 => 0x20663d5c3f4bc0358000020676d363f4b55001db5f55c3f4bc031800819db69136374bc60020676da4570fd2f5800819db6915c2805d600206690bc1743f069800819a4571262f08b60020676d5c4d8f62f1800819db690fd2703760021f819db4d8f62f1800831db6915c2f05a60020669182570fd271800819e26915c3747760020675da4570fd2f18007f1a463d5c3f4bc6
  | 6, 4, 11 => 0x2066915c374c7069800819a43f4c70fc1a60020676cbc1743f0a98007f1db6915c3f4ac60020676da4570fc2f1800819a4570fd30c1a6001db691373f4bc0318007f1db63d5c3f4bc60020676da4530ed2f180087e0676d363f49c6001a4570fd2f01a031800819db6915c3d8bc60020676da4570e92718007ddf4691463f4bc6000008195c3749c0a9400819a43f4dd2703f6
  | 6, 4, 12 => 0x819db6915c2705660020676da43e4bc0fd80086ddb6914f3f4bc6001db6915c1dc5d031800819db691082f03f60020676da45b95c4c9800819db570fd2f0326001db70da4570fd2f1800819db571092f02a6
  | 7, 0, 0 => 0x819db6915c3f4bc22c7780020676da44d9333f4bc70020676dce6915c2f05d70020676da457146374bc70020676da4518fd2f03f70020676da4570fd3589c70020676da4570fd2f0437002066915c4c9263f4bc70020676da46155c374bc70020676db86915c2f05d700000819db6915c3f49c60000076d5c3f4bc0a80c60020676da4571403f4bc70020676da4570f0358bc7001db6915c3f4dd2f00c700212819db6915c3f4777
  | 7, 0, 1 => 0x20676da465d5c3f47770000087ddb65d5c3f4bc60020676da45710e3f47770021b819db6914f3f4bc70020676dc1691433f4bc70020676da4570fd2f05170020676da4570dd2f07770020676da43f4bc1dc3f70020676da4570dd33cbc70020676d8f571363f4bc70020676da46255c2f05d70020676da4570fd1dc7470020676dc96915c3f4bc7002067dda4570fd2f01a7002066915c3f4bc0680c70020d819db6915c3f4bc7
  | 7, 0, 2 => 0x206785db6915c2f05d70020676da4570fd2f03a700214819db6915c3f4bc7002067a5db6915c3f47770020676da43f4ca2f03f700000819db5f55c3f4bc60020676da45712e3f4bc70020676da4570fd3c07770020676d5c3f4bc0a82170020676dcb6915c374bc70020676dcb690fd2f03f70020676da463d5c3f4bc700206739a463d5c3f4bc7002067dddb570fd2f02a70020676d5c3f4bc0a80c70020676da4570fd2f03c7
  | 7, 0, 3 => 0x819db570fd2f02a60020676da46495c3f4bc70020676da4571513f4bc70020676da4570fd374bc70020676da44d8fd2f05d700000819db6915c1dc5d60020676da4571322f08b70020676da4570dd2f09070020676da43f4bc2403f7001db6915c3f4bc0300770021f819db65d5c3f4bc7002066915c3f4d62f01a70020676da4571493f4bc700000819a4570fd2f01a60020676da45714f3f49c70022376dce6915c3f4bc7
  | 7, 0, 4 => 0x20676da43f4bc0fc3670020676da45711e3f4bc70020676da4570fd31cbc70020676da4570fd2f08d7002067bddb6915c2f05d70020676da4570fd2f01e700000819db6915c3f4a560020676da4570fd2f09270020676da44d8fd2f09570020676d5c3f4d62f02a700210819db6915c3f4bc70020678ddb6915c3f4bc70020676db26915c3f4bc7001db6915c3f4bc2bc0c7002066915c3f4bc068147001db699a4570fd2f00c7
  | 7, 0, 5 => 0x1db6917b570fd2f00c70020676da4570fd2708b70020676da4571153f4bc70020676da46395c3f4bc7002067fda463d5c3f4bc700000819db691433f4bc6001db6915c4d8fd2f00c7002066915c53cfd2f01a70020676da4570fd2701a70020676da4570dd2f03f70020676da4571293f4bc70020676da4570fd36cbc70020676da4570fd2702a70021b819db6915c2f05d70020676dd16915c3f4bc7002067fddb6915c2f05d7
  | 7, 0, 6 => 0x20676da4570fd2f0947001db6e1a4570fd2f00c700223819db6915c3f477700000819db6e15c3f4956002067fddb63d5c3f4bc700224819db6915c3f4bc70020676da4570fd2f070700216819db691363f4bc70020676da4570fd2f00770020676da4570fd2f04a70020676da45a95c3f4bc700000819db6915c3749c600000819db690fd2703f6819db6915c3f4bc2547780020676d5c53cfd2f02a70020676da4570fd2f0ac7
  | 7, 0, 7 => 0x20676da43f4bc0fc3c70020676dc66915c3f4bc70020676db46915c3f4bc7001db69189570fd2f00c70020676da46255c344bc70020676da45710f3f4bc7002066915c3f4bc0a81a7001db739a4570fd2f00c70021a819db6915c3f4bc70020676dc16915c358bc7000007f1db6915c3f4bc60020676da4570fd2f0af700000819db5a0fd2f02a6002067fddb6915c3f4ac70020676da66915c3f4bc7002067bda4570fd374bc7
  | 7, 0, 8 => 0x20676da43f4bc0fc3a70021f819db691363f4bc70020676dd46915c3f4bc7002067f1db6915c3f4bc70020676d5c3f4bc0a81a700206815db6915c3f4bc7002066915c3f4bc22c1a700223819db6815c3f4bc700212819db6915c2f05d70020676da4571322f05d70020676da463d5c374bc70020676da463cfd2f03f7002066915c3f4bc2701a70020676da86915c3f4bc70020676da45dd5c3f49c70020676da4571583f4bc7
  | 7, 0, 9 => 0x20676dc16915c3f47770020676da4570fd34cbc70020676d5c3f4bc22c2a70020676dad6915c3f4bc7002067d5db6915c3f4bc70020676da45a55c3f4bc700000819a4570dd2f09c60020676da45711b2f09070020676db06915c3f4bc700209819db6915c3f4bc70020676da4570fd27093700000819a4570dd2f01a600000819a43f4bc0fc1a60020676da46095c3f4bc70020676d5c3f4bc2702a70020676da4571363f4bc7
  | 7, 0, 10 => 0x20676da4519363f4bc700000819e96915c3f49c60020676da4570fd364bc70020676db86915c3f4bc70020676da461d5c3f4bc70000076da4570fd1dc0c60020676da44d8fd344bc70020676da465d5c2f05d700000819db570dd2f02a600000819db3f4bc0fc2a60020676da43f4dd2f03f70020676da46355c3f4bc70020676da45712e3f4f070020676da45711b3f4bc70020676da4570fd2f08970020676da45ed5c3f4bc7
  | 7, 0, 11 => 0x20676da44d8fd2f07770020676dac6915c3f4bc70020676da457129374bc70020676da4570dd36cbc70020676db96915c3f4bc70020676da4570fd2f06b70020676da4570fd2705d7002067a5db6915c2f05d700000819db6915c3f4806001ef76da4570fd2f00c70020676dce6915c3f4bc70020676da4571553f4bc70021f819db691553f4bc700000849db6915c3f4af60020676da4570f02f05d700000819db5c15c3f4bc6
  | 7, 0, 12 => 0x859db6915c3c0bc6002067cddb691363f4bc70020676dbe6915c3f4bc700212819db6915c3f4af70020676da46215c3f4bc70020676dcb691363f4bc7001db739a45714f3f4bc7002067dddb6915c3f47770021b76da4570fd2f00c70020676da4570fd1dc0c70020676da45711c3f4bc700216819db6915c4c8bc70020676da4570fd2709570020676da46255c3f4bc7001ff76da4570fd2f00c70020676da4570fd398bc7
  | 7, 0, 13 => 0x819db6915c3f47760020f819db6915c3f4bc7002066915c3f4bc1741a7002067dddb6915c3f4a870020676d5c3f4bc0a82370020676da4570dd2f0af70020676da43f4bc2bc3f70020676da44d8fd2f09070020676da4570fd2f08270020676da4570fd3ccbc700226819db6915c3f4bc700206785db6915c3f4bc7002066915c3f4bc0681870020676da4570fd354bc70020676d9763d5c3f4bc70020676da4624fd344bc7
  | 7, 0, 14 => 0x20676da4570fd2f06e70021f819d76915c3f4bc70020676d5c3f4bc1742a70020676da45ed5c4c8fd7002067bddb6915c3f4bc700216819db6915c3f49c700213819db6915c3f4bc7002066915c3f4bc2541a700000819a4571263f4bc600216819db6915c3c0bc7002067dda4571463f4bc70020676da4570fd3587770020676da45ecfd2f09070020676da46455c3f4bc70020676da4570fd2f04b70020c819db6915c2f05d7
  | 7, 0, 15 => 0x2067b5db6915c3f4bc700000819db4d8fd358bc600223819db6915c2f05d70020676da4570fd2f000700000819db6915c3f4a860021276da4570fd2f00c70021b819db6915c3f4bc70020676da457136374bc70020676da44d8fd2f03f7001db6915c4c8fd2f00c700000819db6815c3f4bc60020676d5c3f4bc2542a70020676da46515c3f4bc70020676da4570fd3e4bc7002067fddb6915c3f4bc70020676da4571083f4bc7
  | 7, 1, 0 => 0x20676da4570fd2f01370021b76da45714f3f4bc70020676da45714f3f477700000819db6915c3f4b56002067d9db6915c3f4bc70020676db56915c3f4bc70020676da45b95c3f4bc70020676dc46915c3f4bc70020676da45d55c3f4bc70020676da4570fd2f02870020676da4570dd2f08970020676da45ed5c374bc70020676da4570fd2f01d70020676da45ecfd2f03f700220819db6915c3f4bc70021f819db6915c3d8bc7
  | 7, 1, 1 => 0x1db6915c3f4f02f00c70020676dce6915c374bc70020676dce690fd2f03f700216819a4570fd2f01a7001db69197570fd2f00c7819db6915c518fd2f03f80020676db86915c374bc70020676db8690fd2f03f70020676dbb6915c3f4bc70021d819db6915c3f4bc7819db739a4570fd2f08b800000819db691363f49c60021f819db6915c3f49c70020676da4570fd2f0877002067fddb6914c3f4bc70020676da4570fd270807
  | 7, 1, 2 => 0x20676da463d363f4bc70020676da4571463f49c70020676db8691403f4bc7001db6915c3f4bc030067002067a1db6915c3f4bc70020676dc16915c2f05d7001e976da4570fd2f00c700216819db570fd2f02a70020676db66915c3f4bc70020676da4571483f4bc70020676da4570fd3449c70020676da4570fd2f00170020676da46255c374bc70020676da4624fd2f03f70020676dbf6915c3f4bc70020676dac690fd2f03f7
  | 7, 1, 3 => 0x2067f9db6915c3f4bc70020676da4570fd324bc70020676da4570fd22c7770020676da4570bc1745a700000819a44d8fd2f01a60021f819a4570fd2f01a70020676da4570fd3b4bc70020676da4570fd2f01670020676da4570fd2707770020676d5c3f4bc0a826700212819db6915c3f4bc70020676da4570fd1dc1a70020676da4571323f4bc70000076da4570bc1740c60020676da4570fd2f08f70020676da4570fd1dc2a7
  | 7, 1, 4 => 0x20676da465d5c3f4bc7002067dddb6915c2f05d7002066915c3f4d12f01a70020676da45710e3f4bc7002067a9db6915c3f4bc700000819a4571082f01a60020676da4570bc1740c700000819db4d8fd2f02a60020676da44d8fd374bc70020676da46055c3f4bc70021f819db570fd2f02a700000819db6915c37477600000819db690fd1dc3f60020676da4570fd2f07470020676dcb6915c3f49c700000819db6915c4bcbc6
  | 7, 1, 5 => 0x206799db6915c3f4bc70020b819db6915c3f4bc700206795db6915c3f4bc70020676d5c3f4d12f02a7002067fddb6915c374bc7002067fddb690fd2f03f70020676da4570fd3c0bc70020676da4570fd27090700000819db6915c4b8fd6002066915c518fd2f01a70020676da4570fd2f0227002067bddb6915c374bc7002067bddb690fd2f03f70020676da44d8fd2f08d70020676da4570fd3d8bc700227819db6915c3f4bc7
  | 7, 1, 6 => 0x20672da4570fd2f01a700206805db6915c3f4bc7819db739a4570fd2f09580020676da4570bc17455700000819db6915c2f05d60020676da4571433f4bc700000819db6915c4c88b60020676dae6915c3f477700206779db570fd2f02a70020676d5c518fd2f02a7002066915c3f4bc1dc1a70021b819db6915c374bc70021b819db690fd2f03f70020676da4570fd2f00670020676da45d15c3f4bc7002067a5db6915c3f4bc7
  | 7, 1, 7 => 0x20676da4570fd2f06870020676da44d8fd2f0af70020676d68570fd2f02a7002066915c3f4bc2401a70020676da4570fd2f06a70020669161570fd2f01a70020676dcb570fd2f02a7002067c1db6915c3f4bc700000819db6915c3f4c760020676da44d8fd2f04a70020676da4570fd2703f70020676da4570fd2f035700206791db6915c3f4bc70020676d5c3f4bc1dc2a70022376da4570fd2f00c70020676da4570d62f05d7
  | 7, 1, 8 => 0x20676da4570fd2547770020676da457132374bc70020676da44c8fd2f03f70020676da4570fd2f08a700000819db6915c3f4ac6001db705a4570fd2f00c70020676da45714f2f05d7819db6915c3f4bc25482800000819db6915c454fd60020676da4570fd1dc5d70020676d5c3f4bc2402a7001db6915c400fd2f00c70000088dce6915c3f4bc600000819db6915c2f06660020c819db6915c3f4bc700212819db6915c4c8fd7
  | 7, 1, 9 => 0x20676da4570fd350bc70020676d5c3f4bc0fc2a70020676da4571203f4bc70020676da4570fd338bc70020676da463d5c3f49c70020676da45ed363f4bc700223819db6915c3f4bc700223819ce6915c3f4bc70020676da4570fd1dc6f700000819db6915c3f4706002066915c3f4bc0fc1a70020676d5c428fd2f02a700212819db6915c374bc700212819db690fd2f03f700215819db6915c3f4bc70020a819db6915c3f4bc7
  | 7, 1, 10 => 0x20676da4570bc1741a7001f776da4570fd2f00c70020676da4570fd2f06170020676da4570fd2f09870020676dca6915c3f4bc70020676db8691363f4bc70020676da4570bc1742a70020676da46015c3f4bc700000819a4570fd2701a600206789db6915c3f477700211819db6915c3f4bc70020676da465d5c374bc70020676da465cfd2f03f700000819db4d8fd2f09560020676da4570fd2f033700218819db6915c3f4bc7
  | 7, 1, 11 => 0x20676da4570bc22c5d70020676da4625363f4bc700216819db6915c3f477700000819db570fd2702a60020676da4570fd3749c7002067a5db6915c374bc7002067a5db690fd2f03f70020676da4570fd2f01770020b819db690fd2f03f70020676da4570bc2705d70020676da45e95c3f4bc70020676da4570fd2f08870020676da4570f0374bc70020676da43f4f02f03f70020676dce691363f4bc70020676da4570fd2f09a7
  | 7, 1, 12 => 0x2067eddb6915c3f4bc70020676da4570fd2f0467001db6915c3f4d62f00c70020677ddb6915c3f4bc70020676dc86915c3f4bc70000076da4570fd2f00c60020676da43f4bc0fc3570020676da45712c3f4bc700000819ff63d5c3f4bc6002066918f570fd2f01a700000819db690bc1743f60020676dc16915c3f4bc70020676da4570fd2f08e70020676da4570fd31c1a700000002066915c3749c50020676da4571003f4bc7
  | 7, 1, 13 => 0x20676da4570fd2f02d70020676da4570fd2f00c7002066915c3f4dd2f09c7000008195c3f4bc0a81a60020676da4570fd2f0047002066915c3f4dd2f01a70020676dbd6915c3f4bc700000819db691363f477600000819db7055c358bc60021f819db6915c3f4777002067dddb6915c3a4bc7001db6915c3f4bc0300570020676da4570fd2f05a70020676da4570fd2f08670020676d8f570fd2f02a7001dd76da4570fd2f00c7
  | 7, 1, 14 => 0x20676da4571453f4bc70021b819db691363f4bc70000087e0676d363f4bc6001db6915c53cfd2f00c700000819db6915c3a4bc600215819db6915c374bc70020676da4570fd2bc9c7002067fddb691363f4bc70020676da4570fd3447770020676d5c3f4dd2f02a7002066915c3f4c72f01a70020676da4571343f4bc70020676da4570fd2f0217002067bddb691363f4bc700000819db690fd2f0376002067dddb6915c3f4bc7
  | 7, 1, 15 => 0x2067addb6915c3f4bc70020676da4570fd358bc70020676da4570dd350bc700000819db6917b3f49060021f819db6915c3f4b570020676da4570fd2f055700000819db6915c3f4bc6002067dddb691463f4bc7001f77d1db6915c3f4bc700000819db6915c2f056600223819db6915c374bc700223819db690fd2f03f70020676da4570cd2f05d70020676db46915c3f49c70020676d5c4d8fd358bc70020676da4571463f4777
  | 7, 2, 0 => 0x20676dc76915c3f4bc70020676da4570fd340bc70020676da4570fd2708970021676da4570fd3c0bc70020676da45ed5c3f49c70020676da4570bc2545d70020676da4570fd2f01470020676dcb6915c3f47770020676da4570fd2f00570020676dcd6915c3f4bc70020676da4571363f49c70020676dd76915c3f4bc700206775db6915c3f4bc70020676da4570fd2f0b870020676da4570fd2f03070020676da46255c4c8bc7
  | 7, 2, 1 => 0x1db6915c3f4bc22c0c70020680ddb6915c3f4bc70020676d5c3f4bc2bc2a70020676db86915c3f49c70020676dc16915c374bc70020676dc1690fd2f03f7002067e5db6915c3f4bc70020676da4570fd240777001db6915c3f4bc2700c7000007d1db6915c3f4bc6001db6915c3f4bc0680c70020676da46755c3f4bc700000819db6914c3f4bc6002066915c3f4bc2bc1a70020676da46695c3f4bc7001db6915c3f4bc0a80c7
  | 7, 2, 2 => 0x2066915c4d8fd2f01a70020676da4570fd368bc70020677ddb690fd2f03f70020676da46255c3f49c7002067a5db6915c398bc7819db6915c3f4bc22c8680000076da4570dd2f00c60000076da43f4bc0fc0c600212819db691363f4bc70021f76da465d5c3f4bc70020676da44d9323f4bc70020676dc06915c3f4bc70020676da45714f3f4bc70020676dce6915c3f49c700000819db72d363f4bc6002066a1a4570fd2f01a7
  | 7, 2, 3 => 0x20676da453d463f4bc7002067fddb6915c3b4bc70020676dbd6915c374bc70020676d5c4d8fd2f02a70020676da4570fd3c8bc70020676da4570fd1dc3f700216819db6915c2f05d70020676da45c95c3f4bc7002066917b570fd2f01a700000819db691683f4bc6002067dddb6515c3f4bc70020676da45f55c3f4bc700209819a4570fd2f01a70020676da4570fd2f01f7002067d1db6915c3f4bc70020676dba6915c3f4bc7
  | 7, 2, 4 => 0x20676d895f55c3f4bc70020676da4570fd2f01270020676da4570fd2f01a700206739a4570fd2f01a7819db6915c4c8fd2f07780020676da44d8fd3c0bc70020676da4570fd2bc9570020676da45710b3f4bc70020676da4570fd2f02a7002066e1a4570fd2f01a70020676d7b570fd2f02a7002067dddb6915c374bc7002067dddb690fd2f03f70020676da4570dd2f00c70020676da43f4bc0fc0c70020676da465d363f4bc7
  | 7, 2, 5 => 0x20676da4570fd2f099700000819db690fd2f03f60020676db16915c3f4bc700000819db691362f05d6002067bddb6915c3f49c70021f819db6915c2f05d70020d819db6915c3f47770020676dce570fd2f02a70020676da4570fd2f08b70020676db8570fd2f02a70020669189570fd2f01a786e0676da4570fd2f03f80020676da4570fd2f09c70020676dcc6915c3f4bc7002067a5db691363f4bc700000819db6515c3f4bc6
  | 7, 2, 6 => 0x20676da4571333f4bc7001db6915c3f4bc2540c70020676da45dd5c3f4bc700000819a4570fd1dc1a60020676da4571462f05d700000819db691403f4bc6001db6915c3f4bc1740c70020676da4570d12f05d700219819db6915c3f4bc70020676da463d5c3f47770021b819db6915c3f49c70020676da4570dd358bc70020676da43f4d62f03f7002067fddb6915c3f49c70020676d89570fd2f02a700000819db6915c374bc6
  | 7, 2, 7 => 0x2066915c420fd2f01a70020676da4570fd2f09370021e819db6915c3f4bc700223819db691583f4bc70020676da45714f374bc70020676da453cfd2f03f70020676da460d5c3f4bc700000819db570fd1dc2a60020676da4570fd374777002067bda4570fd2f01a700000819db63d363f4bc60020676da4570bc1dc5d70020676da45712f3f4bc70020676da45a0fd2f02a70020676dae6915c3f4bc70020676db86915c3f4957
  | 7, 2, 8 => 0x1db6915c3f4bc0300870020676da4570fd334bc70020676da4570fd2f0237002067fddb570fd2f02a700223819db691363f4bc7002067bddb6915c3f4a5700000819ef6915c374bc60020676da4571153f4d170021b819a4570fd2f01a7002067bddb570fd2f02a7002067b1db6915c3f4bc70020676da4570fd2f00d70020676dcb6915c2f05d70020676da4570fd2f00270020676da4570fd2f0a57002067fda4570fd2f01a7
  | 7, 2, 9 => 0x221819db6915c3f4bc70020676da4601363f4bc70020676da4570fd2f05d70020676da4571323f48b70021676da4570fd2f00c70020676da4570bc1745470020676da4570bc1745670020676d5c4d8fd2f09570020676da4570bc2405d7002066915c3f4bc06813700212819db6915c3f49c70021b819db570fd2f02a70020676da4571323f49c7002067b9db6915c3f4bc70020676da4570fd2f01870020676da44d8fd338bc7
  | 7, 2, 10 => 0x20676da46655c3f4bc70020676da4570dd2f09c70020676da43f4bc2703f70020676da45a95c3f47770020676d7b5c15c3f4bc70020676da4570dd2f01a70020e819db6915c3f4bc70020676da43f4bc0fc1a70020676da4570fd2f0957002067f5db6915c3f4bc70020676da442cfd2f03f70020676da4570dd2f02a70020676da43f4bc0fc2a700223819db6915c3e4bc70020676d5c3f4bc0a8287001db6915c3f4bf2f00c7
  | 7, 2, 11 => 0x20676da4570fd2f06670020676da4570fd3c09c700000819db690dd2f03f600223819db6915c3f4b870020676da4570bc1743f70020676da4570fd2bc77700000819db6915c46cbc6001db6915c3f4bc0300970020676db8570fd2f09570020676dc1691363f4bc70020676da4570fd2f06f70020676da4570dd2f08b70020676da43f4bc22c3f70020676da4570fd1dc7070020676da465d5c3f49c70020676da45c15c3f4bc7
  | 7, 2, 12 => 0x819db690fd2f04a600212819db570fd2f02a70020676da45e55c3f4bc700000819db6915c2705d60020676d5c4c8fd2f02a7819db739a46255c3f4bc80020676da4570fd2f0087001ff7f1db6915c3f4bc7002066915c3f4bc0681670020676da45712d3f4bc700206789db6915c3f4bc700212819a4570fd2f01a70000076da44d8fd2f00c6002067a5db6915c3f49c7002066915c4c8fd2f01a70021f76da4570fd2f00c7
  | 7, 2, 13 => 0x20676da4570bc1745170020676da44d9343f4bc70020676da4570fd2f0377001db6915c518fd2f00c7002067dddb691363f4bc70020676d5c3f4c92f02a70020669197570fd2f01a70020676da45ed5c3f47770020676da44d8fd2f00c70020676da4570fd2f01170020676da4570fd2fcbc70021c819db6915c3f4bc700216819db6915c3f4bc7001db6915c3f4d12f00c700000819db6915c398bc60020676da4571363f4777
  | 7, 2, 14 => 0x20676dce6915c3f47770021276da4570fd2f0af70020676d5c3f4bc0a8227002067a5a4570fd2f09c70020676da4570fd2f00970020676db86915c3f47770021f819db571363f4bc7002067a5a4570fd2f01a700000819db691583f4bc60020676da463d5c2f05d70020676d97570fd2f02a7001db6915c3f4bc1dc0c70020676da4570fd2f0267002066915c3f4f02f01a70020676da4570fd2f0b1700000819db69189344bc6
  | 7, 2, 15 => 0x20676da45ed5c3f49070020676da46255c3f477700000819db691363f4bc60020676da4570fd2f07b7002067a5db570fd2f02a70020676da4571263f4bc70021f819db6915c3f4bc700000819a4570bc1741a60020676da4571323f49570020676da46815c3f4bc7001db72da4570fd2f00c70020676da4570fd1dc6b70020676d5c3f4f02f02a70020676da4570fd2f08070020676da4570fd2f00370020676dd26915c3f4bc7
  | 7, 3, 0 => 0x20676da4570dd2f09570020676da43f4bc2543f700000819db6915c3e4bc60020676da4570fd344bc700223819db6915c3f49c700000819db6915c420bc60020676da4570fd2f0317001db6915c3f4bc2400c700000819a4570fd31c1a600000819db570bc1742a60020676da4570dd2f05d70020676da43f4bc1743f7001db6915f570fd2f00c70020676da4570fd2f020700000819a4570fd3749c60020676da44d8fd358bc7
  | 7, 3, 1 => 0x819db6915c3f4b860020676da453d363f4bc70020676da4570fd2709a70020676dcb571363f4bc70020676da4570fd2f07770020676dc1570fd358bc70020676da4570fd33cbc70020676da45712f2f0af700000819db691553f4bc600211819db6915c3f49c70020676da46195c3f4bc700206779db6915c3f4bc70020679ddb6915c3f4bc70020676da4571463f4bc70020676da45714c3f4bc70020676da46155c3f4bc7
  | 7, 3, 2 => 0x20676da4570fd3a4bc70020676da45c9363f4bc70020a819db570fd2f02a700223819a4570fd2f01a70020676da45a15c3f4bc70020676da4570fd328bc7002067fddb6915c3f47770020676dc16915c3f49c7002067cddb6915c3f4bc70020676da4570fd2708e70020676da4570fd1dc6e70020676dcb6915c3f4bc7002067bddb6915c3f4777001db6915c3f4bc0fc0c70020676da4571523f4bc70020676da4570dd2f0667
  | 7, 3, 3 => 0x819db739a4571323f4bc80020676da4570fd2f05670020676da43f4bc0fc37700223819db570fd2f02a70020676da4570fd2f090700222819db6915c3f4bc70020676da4570bc2bc5d70000076da4570fd2700c60020676da457d5c3f4bc70020676da45855c3f4bc70020676da4570fd2f0a8700216819db6915c374bc700216819db690fd2f03f70020676da4570fd2f08470020676da45712c3f49c70021b819db6915c3f4777
  | 7, 3, 4 => 0x20676da4570fd2f036700225819db6915c3f4bc70020676daf6915c3f4bc70020676da45e15c3f4bc700000819db6915c3b4bc6002066915c3f4bc0681770020676da44d8fd2f09c70020676da45710a3f4bc70020676da457132358bc70020676da44d8fd2f01a700000819f7691463f4bc6819db6915c4d8fd3c0bc80020676da4570fd2f0b570020676da44d8fd2f02a7001db739a465d5c3f4bc70020676da4570fd2f0547
  | 7, 3, 5 => 0x20676db76915c3f4bc700000819db69136374bc60020676da4570fd2f03f70021f819db6915c374bc70021f819db690fd2f03f70020676da4571082f01a70020676dc56915c3f4bc70020676da4571362f05d700206705a4570fd2f01a70020676da45cd5c3f4bc7001db6918f570fd2f00c70020676da4570fd2f0b27002067dddb6915c3f49c70020676da44d8fd2f08b70020676da4570fd2700c700000819d76915c3f4bc6
  | 7, 3, 6 => 0x20676da4570dd344bc70020676da43f4d12f03f70020676da4571323f47770000086ddb6914f3f4bc600219819db691363f4bc70020676dc1570fd2f02a7000006915c3f4bc0680c600000819db6915c3d8bc60020676da45ed5c2f05d70020676da4570fd2f00f70020676dad6915c2f05d70020676da45a55c2f05d7
  | 8, 0, 0 => 0x819db6915c4c8fd2f1e1b819db6915c3f4bc7819ff76da4570fd2f1e067bddb6915c3f4bc70020676da4570fd1dda0676da46255c3f4bc7819db739a4570fd2f1e0676db86915c3f4bc7819db6917b570fd2f1e0676da4571363f4bc7819db6915c3f4bc2bdc00819db570fd2f02a6819db6915c3f4dd2f1c00819a4570fd2f01a6819db6918f570fd2f1c00819db6915c3f49c6
  | 8, 0, 1 => 0x819db6915c3f4bc271e0676da4570fd2f01a7819db6915c3f4bc0a9e0676da45714f3f4bc7819db6915c3f4d62f1c00819db6915c3f4bc6819f776da4570fd2f1e0676da4570fd2f00c7001db6915c3f4bc031a0676dc16915c3f4bc788e0676da4570fd2f1c00819db6915c2f05d6819e976da4570fd2f1e0676da4570fd3c0bc7819db69197570fd2f1e12819db6915c3f4bc7
  | 8, 0, 2 => 0x819db6915c3f4bc0fde0676da4570fd2f0907819db72da4570fd2f1e0676da4570fd2f0777819db6915c518fd2f1e0676da4570fd344bc70020676da44d8fd2f1a1f819db6915c3f4bc785a0676da4570fd2f1e0676da4570fd2f0957819db6915c3f4bc175c00819db6915c374bc60020676da43f4bc0fda0676da4570fd2f08b7
  | 9, 0, 0 => 0x819db6915c3f4bc6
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
  | 0, 0 => 0x703f0fe0000000e3cef100000001f3dcd0000007e0c23200000071c310e0000000fc0f01000000003ff0000000000000ff
  | 0, 1 => 0xfe0380000010001fffffffff0001ff80000000000007ffffff0000007ffffff0000007fffffe0000007ffff000000007fc00ff
  | 0, 2 => 0xfe0000000ff0001fc00000fe00fdfb80000fd00f1e300000f100cd9a80000cd0032650000032000e1c800000e00fe03fffffff
  | 0, 3 => 0x1f001c80031000300038000f0000fffffffffff00fffffffff0000ffff803ffff00ffff80000ff00ffff80000ff00ffff8000000
  | 0, 4 => 0x1f01fc003ff001f0000003ff001c01ff003fe001c01fe803fd001c01fc003f0000001e3003ce0000019a8033d001f0065000c200
  | 0, 5 => 0x1ffe00003ffff1fffff803ff011f01fffffffff1f01ffffc00ff1f01ff803ffff1f01ff803ff001f01ff803ff001f01ff8000000
  | 0, 6 => 0xe0fe000fc000100f0030e00e0100cc0281c0d01ff33ff8e3ff00e332010e00200ff0fff81fff00e30e0081c01001fffff803ffff
  | 0, 7 => 0xe3fe038fc0f01e3fe038fc0f00e3fe038fc0001e3fe038000000e3fe000fc0f01e300000fc0f00e0fe030fc0e01e0fe028fc0d01
  | 0, 8 => 0xfffe1f8fc3f01e3ffff8fc0fffe301fc0fc0ffee3ffff8fc0f01e3fe03fffffffe3fe03f03f0fee3fe038ffff01e3fe038fc0fff
  | 0, 9 => 0xff0e04f1c0102fffffff0000ffff02047e0c232ff020471c310eff02047000002ffffff8ffff01fcfffc0fff001fffe678fccf01
  | 0, 10 => 0xff0c18f1c310cff000071c3100e00e0071c000e1c001c700300e00cc1a81c3d0d000c1881f3dcd000c1881c310cff32057e00202
  | 0, 11 => 0xff0e1cf1fff0eff0e1cf1c31ffff0e1cf1c310eff0e1cf1c3100ff0e1cf1c000eff0e1c8000000ff0e0071c310eff001c71c310e
  | 0, 12 => 0xe00fe371fce0efffffff1c31fffff1e371c31f1ff3e7df1c313efffe1ff1c310fff0ffff1c310eff0e1cfffffffff0e1c8e3cef1
  | 0, 13 => 0xe032007e000321c0064700c03200f0630e0ce310030610e3cef10030610e0c230fffe1fffc3f0f1cf01f7e03e0fff0ffff1fff0e
  | 0, 14 => 0xff32657e0c232ff32657e0c200ff32657e00032ff32650000000ff32007e0c232ff00647e0c232ff30617e0c230ff00007e0c200
  | 0, 15 => 0xffcd9afe0c2cdff3e7dfe0c23efffe67fe0c233ff33fffe0c232ff32657ffffffff326501f3dcdff32657e3ff32ff32657e0c2ff
  | 1, 0 => 0x18000300c0ff3e7dffcf33e003c798fcf33cfffe67ffccf331ccc66f1ccd33ff33fffe3ff32e0339afe33d32fffffffe0c2ff
  | 1, 1 => 0x1980000000000000003300000000000000ccffc3867030cc300c1820030cc100c18200000000000000030c0000c00000000c1
  | 1, 2 => 0x1fcc6501cc2cd00cc1881c31cd00cc0001c00cd00cc00000000000000001c000000c19a0033ccde333990e332cc00019800330cc
  | 1, 3 => 0xcc0281f3d0100019a81f3d0000000001f3dcd00000001f3d0000000001c0000000000000000000cd9801f30cd00cd8201f0ccd
  | 1, 4 => 0x19801f3d0000000001f3dcc00c18201f3dc100c18201f3d0000c00001f3dc100018001f3dc000326501f3d32000c1881f3d0c
  | 1, 5 => 0xcd9a800000000cd9801f3dcd00cd8201f3dcd00cc0001f3dcd00cc0001f3d0000cc0001c00cd00c19a01f3dcd00019801f3dcc
  | 1, 6 => 0xcd9a81f30cd00cd9a81f0ccd00cd9a81c00cd00cd9a81c000000cd9a8033ccd00cd9a80330cc00cd9a8030cc100cd9afe0c232
  | 1, 7 => 0xcd9afffffff00cd9a81fffcd00cd9a81f3dff00cd9a81f3dcd00cd9a81f3dcd00cd9a81f3dcc00cd9a81f3dc100cd9a81f3d00
  | 1, 8 => 0xffff81f3dff00ffff81f3dcd00ff9a81f3dff00cdfe81f3dff00fdfb81f3dfd00cf9e81f3dcf00ff9b81f3dcd00cdff81f3dcd
  | 1, 9 => 0x3c00000000000000f0ffcf9ef1f3dcfffcf9ef1c310eff0f9cf1f31cee3ff9b8ff3fcd1fcdff81fffcd00cdfb81fffcd
  | 1, 10 => 0x1ff01c8e031f100f0000e000f100f00000000000000000e0000000c1e2003ccf1e30fe081fc1f00001e0003c0f00001e00000000
  | 1, 11 => 0x1e30e3ce000000000e3cef10000000e3ce000000000e00000000000000000000f1e00e3c0f100f1820e30cf100f0610e0c2f1
  | 1, 12 => 0xe3cef000c1820e3cec100c1820e3ce0000c0000e3cec10001800e3cec00030610e3ce30000e1c8e3ce0e00f0030e3ce01
  | 1, 13 => 0xf1e00e3cef100f1820e3cef100f0000e3cef100f0000e3ce0000f0000e000f100c1e20e3cef10001e00e3cef00001e00e3ce00
  | 1, 14 => 0xf1e30e30cf100f1e30e000f100f1e30e0000000f1e3003ccf100f1e3003c0f000f1e30030cc100f1e371c310e00f1e30000000
  | 1, 15 => 0xf1e30e3fff100f1e30e3ceff00f1e30e3cef100f1e30e3cef100f1e30e3cef000f1e30e3cec100f1e30e3ce0000f1e30e3c0f1
  | 2, 0 => 0xffff8e3cef100ffe30e3ceff00f1ff0e3ceff00fdfb8e3cefd00f3e70e3cef300ffe38e3cef100f1ff8e3cef100f1e37ffffff
  | 2, 1 => 0x1f8003f0fcfff3e77e3cef3fff3e77e0c232ff33e57e3c2f2e3ffe38ffcff11ff1ff8e3fff100f1fb8e3fff100ffff8e3ceff
  | 2, 2 => 0xe3fe0000f1e30e3cefd00cdfa81ffdfd00cdfa81f3dcd0001e001ffdf000cd9a81ffdcd00000001ffd0000cd9a81f3dfd
  | 2, 3 => 0xfde30e3cef100fd9a8ff3dfd00fd9a81f3dcd00fc000fc00fd00f1fb0e3fefd00f1fb0e3cef100f1e30e3fef10001980e3fecc
  | 2, 4 => 0xcd9a81f3dcd0000000ffff000000000e3fe0000000001ffd000000000e3ce0000000001f3d00000000000000000fde30ffcefd
  | 2, 5 => 0xfdfb8e3cef100fdfb81f3dcd00fdfb800000000f1e30fffff100f1e30e3cef100f1e301f3d0000cd9a8ffffcd00cd9a8e3ce00
  | 2, 6 => 0x703f0fe00000070000fe00000070000000000000000000000000700000000fdfb8fffffd00fdfb8e3fefd00fdfb81ffdfd
  | 2, 7 => 0x19870000fe00000070330fe00018070300fe1c0064700c0fe1c001c70030fe030003f000ffe0001fc70000fe0000007fc00ff
  | 2, 8 => 0x1cfe03f03f0011c0000703f0001c000000000000001f8703f0fe0001e0703c0fe0001e070000fe000000703c0fe00019870330fe
  | 2, 9 => 0x1c01fc00000001c01e0703f0fe1c0198703f0fe1c0000703f0fe1c0000703f0001c000070000fe1c01e0703f0f01c0198703f0cc
  | 2, 10 => 0x1c01fc703c0fe1c01fc70330fe1c01fc70000fe1c01fc70000001c01fc003f0fc1c01fc003c0f01c01fc00330cc1c01fc0fc0f01
  | 2, 11 => 0x1c01fc7ffffff1c01fc703fffe1c01fc703f0ff1c01fc703f0fe1c01fc703f0fe1c01fc703f0f01c01fc703f0cc1c01fc703f000
  | 2, 12 => 0x1f01fff03f0fe1f01fc703fffe1c01ff703fefe1c01fef03fdfe1f01fd703f2fe1f01fcf03f1fe1cfffff03f0ff1c01fff03f0fe
  | 2, 13 => 0x71c00fe1cc1fe703fcff1c01fc703fcfe00c00070000ff00000070000feff33fd7e3f2feff0ffcf1ff1fe1f01fff03fffe
  | 2, 14 => 0x1c01fc71ffdfe1c01fc703f0fe1ccd9af1ffdcd1c000071ffd001ccdfc71ff0ff00cd9af1f3dff00cd9a81f3dcd00cc0071c00ff
  | 2, 15 => 0xf1e370000fe00f1e30e3cef100f0007e000ff0000007e000fe1ccdfef1ffdff1ccdfef03f0fe1ccdfe81f3dcd1ccdfe8000000
  | 3, 0 => 0x1cf1ff0e3cef11cf1ff00000001c01fc7e3fefe1c01fc703f0fe1cf1e37e3fef11c00007e3fe001cf1fc7e3f0ff00f1e37e3ceff
  | 3, 1 => 0xe000007fc0000e0000000000001cfdfffffffff1cfdff80000001c00007ffff0000fc007fc00ff1cf1ff7e3feff1cf1ff703f0fe
  | 3, 2 => 0xe0fe000000000e0f0007fc00ffe0cc007fc00ffe000007fc00fee000007fc0000e0f0007fc00f1e0cc007fc00cde001ffffc0000
  | 3, 3 => 0xe0fe007e000ffe0fe0071c00ffe0fe0070000fee0fe000fc00fde0fe000fc0000e0fe000e000f1e0fe0001c00cde0fe00003ff00
  | 3, 4 => 0xe0fe03ffc00ffe0fe007ffffffe0fe007fc00ffe0fe007fc00ffe0fe007fc00fee0fe007fc00f1e0fe007fc00cde0fe007fc0000
  | 3, 5 => 0xe0ff827ff0cfffffe657fcc2fffffe1cffc31ffe3fe03ffc0fffe3fe03ffc00ffe3fe017fc02ffe3fe00ffc01ffe0ffffffc00ff
  | 3, 6 => 0xe0ff9affc00ffe0ff9a81f3dcde0ff9a8000000e0fe007ff3dffe0fe007fc00ffe0cd9afff3dcde000007ff3d00e0ff987ff30ff
  | 3, 7 => 0xe0ffe30e3cef1e0ffe30000000e0fe007ffceffe0fe007fc00ffe0f1e37ffcef1e000007ffce00e0ffe07ffc0ffe0ff9afff3dff
  | 3, 8 => 0xfcfe007fff0fffc01fc7fff0fefc00007fff000e0fffbfffffffe0fffb8000000e000007ffff00e0ffe37ffceffe0ffe37fc00ff
  | 3, 9 => 0xff000000000ffff00000000000fcffff7fffefffcfffeffffdfffcfffc7fff0fffcfffc7fc00fffcfffc703f0fefcfffc0000000
  | 3, 10 => 0xff00007fc0000ff00007e3fe00ff000071ffd00ff0000703f000ff00000ffff00ff00000e3ce00ff000001f3d00ff000001c0000
  | 3, 11 => 0xfffe03fffff01ff01fffffff00ff00007ffffffff00007ffff00ff00007ffff00ff00007fff000ff00007ffce00ff00007ff3d00
  | 3, 12 => 0xffcd9a81f3dcdffcd9a8000000ffcc007ffffcdff01987ffffccffc1827ffffc1ff32657ffff32ff0e1cfffff0eff02047ffff02
  | 3, 13 => 0xfff1e37fffff1fff1e37ffff00fff1e30e3cef1fff1e30000000fff0007fffff1ff01e07fffff0ffcd9afffffcdffcd9afffff00
  | 3, 14 => 0xff01fc7fffffeff01fc7ffff00ff01fc703f0feff01fc0000000ff00007fffffeff00007ffff00ff00000000000fffdfbffffffd
  | 3, 15 => 0xfffe007fffffffffe007ffff00fffe007fc00fffffe000000000fff1ff7fffffffff1ff0000000ffcdfefffffffffcdfe8000000
  | 4, 0 => 0xffffff8000000ffffff8000000fffffc7fffffffffffc0000000ffffe37ffffffffffe30000000ffff9afffffffffff9a8000000
  | 4, 1 => 0xffffff80330ccffffff8030cc1fffffffe0c232fffffff1c310effffff8fc0f01ffffff803ff00ffffff80000ffffffff8000001
  | 4, 2 => 0xffffff8ffff00ffffff8e3cef1ffffff8e3ce00ffffff8e000f1ffffff803c0f0ffffff81f3dcdffffff81f3d00ffffff81c00cd
  | 4, 3 => 0xffffffffc00ffffffffffc0000fffffffe3fefffffffff1ffdfffffffff03f0fefffffff03f000fffffff0000feffffff8fffffd
  | 4, 4 => 0xfffffffffffffffffffffffffeffffffffffff1fffffffffffcdfffffffffff00ffffffffff0fffffffffffcefffffffffff3dff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3495054000000265445100000012d144500000024040100000001081004000000024040100000000000000000000000000
  | 0, 1 => 0x36d5455000000000000000000036d545500000036d545500000036d545500000036d545500000036d5455
  | 0, 2 => 0x56ac00000aa0056ac00000aa0054a800000a80050a000000a00044880000088001224000002200060c000000a00000036d5455
  | 0, 3 => 0x5001080021000300038000b000056ac36d54ff0056ac36d54ff0056ac00000aa0056ac00000aa0056ac00000aa0056ac00000aa
  | 0, 4 => 0xf0153802ab000f0153802ab000e0153002aa000d0152802a9000c0150002a0000a01430028a0005011280229000a00410008200
  | 0, 5 => 0xf57ff802abaa0f0153802ab000f0153b6fff550f0153b6fff550f0153802ab000f0153802ab000f0153802ab000f0153802ab00
  | 0, 6 => 0x60a8000b4040142a0030a40e012188028340d014f2153882ab0042200108002002f0953812ab0021080081001000f57ff802abaa
  | 0, 7 => 0x63a8038b40f0163a8038b40f0163a8038b40f0163a8038900b0063a8038b40f0163a8038b40f0162a8030b40e0161a8028b40d01
  | 0, 8 => 0x67a8138b42f0163feaf8b40fab63feaf8b40fab63a8038b40f0163a803bfd5f5563a803bd95b5463a8038b40f0163a8038b40f01
  | 0, 9 => 0xb10a04c1001029056ac40000aa9002046404012900204508100690020440000026fa9538b6af016ca9500b6a4016ba8438b48f01
  | 0, 10 => 0xb50c18d18310cb50810d183104b00e0c518100e94061c508300e258c1a93c3d0d250c1893d354d250c18918310cd222054800202
  | 0, 11 => 0xb50e1cd18310eb50e1cd18310eb50e1cd18310eb50e1cd18310eb50e1cd18310eb50e1cc10210ab50e1cd18310eb50e1cd18310e
  | 0, 12 => 0xba0f4f51a9a0eb55ebcd1831aeb558b0d1831a4b51e3cd18312eb50e1cd18310eb50e1cd18310eb50e1cf7d755fb50e1ce75655b
  | 0, 13 => 0xd032246c04032981264640c0324ab0632e4ce314a30612e5c6714a30612c0c230f7ae1fdbc3f0fd6a61f5ac3e0fbf0f5fd1abb0e
  | 0, 14 => 0xda32656c0c232da32656c0c232da32656c0c232da32654808222da32656c0c232da32656c0c232da30616c0c230da20416c0c210
  | 0, 15 => 0xda64c96c0c298da366d6c0c23ada32656c0c232da32656c0c232da32657edd677da32655ad9667da32656c0c232da32656c0c232
  | 1, 0 => 0x418000300c0ff3e7dfd8f33e6f3c79bd8f33cfbba67ef4cf33b99a66e74cd33df3377ec2eb32d53336ec26932da76ed6c0c2ba
  | 1, 1 => 0x44598002208804011010b304400448810910cc90c3864270cc300c1820270cc100c18200208800081020270c4100c08002504c1
  | 1, 2 => 0x2accc913d96cd25cc9893d35cd20cc8813d14cd20cc88010008820880013d144504c59a12f3ccd46659918b32cc04459810b30cc
  | 1, 3 => 0x25891293f3d4525891293f3d4525891293f3d4525891293f3d4525891293f3d45258912812290024cd9813f34cd20cd8a13f1ccd
  | 1, 4 => 0x25cd9a93f3dcd25cd9a93f3dcd25c99293f3dc525c99293f3dc525c99293f3dc525c99293f3dc5259b3693f3d67258d1a93f3d4d
  | 1, 5 => 0x25cd9a812298825cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd
  | 1, 6 => 0x25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a91b39cc25cd9a8372dc925cd9aa526998
  | 1, 7 => 0x25cd9ab7f7ddd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd25cd9a93f3dcd
  | 1, 8 => 0x25dfbe93f3def25dfbe93f3def25dfbe93f3def25dfbe93f3def25ddba93f3ded25cf9e93f3dcf25cd9a93f3dcd25cd9a93f3dcd
  | 1, 9 => 0x80140243c0500050a024140f0b5cf9ed3f3dcfb5cf9ed1a398eb54f9cd1b31ce67ed9b9bf3fcd2fcddb93fbfcd2fcddb93fbfcd
  | 1, 10 => 0x45f0b0ae565f140f0a02e544f140f0a008000a040a0002e5445108d1e2267ccf12959e0a53c1f00851e0243c0f00851e000280a0
  | 1, 11 => 0x4aa1432e7ce514aa1432e7ce514aa1432e7ce514aa1432e7ce514aa1430828a0048f1e02e7c4f140f1a22e74cf14af0e12e5c6f1
  | 1, 12 => 0x4af1e32e7cef14ae1c32e7ced14ae1c32e7ced14ae1c32e7ced14ae1c32e7ced14ab1632e7ce714aa74f2e7ce5b4aa1432e7ce51
  | 1, 13 => 0x4af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef1
  | 1, 14 => 0x4af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32c3caf04af1e30a78ee14af1e318a9aa44af1e30828aa0
  | 1, 15 => 0x4af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef14af1e32e7cef1
  | 2, 0 => 0x4af7ef2e7cefb4af7ef2e7cefb4af7ef2e7cefb4af5eb2e7cef94af3e72e7cef34af1e32e7cef14af1e32e7cef14af1e33efdef5
  | 2, 1 => 0xc55f834bf0fcdaf3e76e7cef3daf3e76c2cab2da73e56c3c2f26bf9e3af7cff14ff1f3ae7eff14ff1f3ae7eff14af7ef2e7cefb
  | 2, 2 => 0x4ea1533effe554af5eb3efdefd2dddfab7ffdfd2dddfa93fbded2dd9f2b7ffdf52dcddab7ffddd2d8952b7ffd5525ddbab7f7dfd
  | 2, 3 => 0x6afdeb2f7cef965fdbabff7dfd65fdba9bf3ded60fca83fd54fd4ef5fb3effefd4ef5fb2e7eef94ef1f33effef54ee5db3effedd
  | 2, 4 => 0x6feddb9bfbfcd6fa953bffff556fa953bffff556fa953bffff556fa953af7ef516fa9539bfbf456fa953892ab006afdeb3ffdefd
  | 2, 5 => 0x6ffdfbaf7eff96ffdfb9bfbfed6ffdfb892aba86ff9f3bfffff56ff9f3af7eff16ff9f39bfbfe56feddbbffffdd6feddbaf7efd9
  | 2, 6 => 0x9056ac74950fe9056ac74950fe9056ac74950fe9056ac40000aa90000074950546ffdfbbfffffd6ffdfbbfffffd6ffdfbbfffffd
  | 2, 7 => 0x9457bc74b70fe9457bc74b70fe9057ac74b50fe9856ec749d0fe9456bc74970fe9356aff495bfe9056ac74950fe9056ac76d54ff
  | 2, 8 => 0x9c015074bf0549c015074bf0549c0150402a0009c57fc74bf0fe9857ec74bd0fe9857ec74bd0fe9857ec74bd0fe9457bc74b70fe
  | 2, 9 => 0x9c57fc402a0aa9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c51f074bf0f49c45d874bf0dc
  | 2, 10 => 0x9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc643e0fa9c57fc50bb0ee9c57fc426a4ab
  | 2, 11 => 0x9c57fc76ff4ff9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe9c57fc74bf0fe
  | 2, 12 => 0x9f57fff4bfbfe9f57fff4bfbfe9e57ff74bfafe9d57fef4bf9fe9e57fd74bf2fe9d57fcf4bf1fe9c57fc74bf0fe9c57fc74bf0fe
  | 2, 13 => 0xb0deac77d54ff9cd7fe76ffcff9cd7fe76ffcff90d6ac76d54ff90d6ac76d54ffde77fd7cbf2febd5ffcf5bf1fe9f57fff4bfbfe
  | 2, 14 => 0xbddffef7ffdffbddffef5bf9febdcddaf7ffdddbd8952f7ffd55bcdffc77ff4ffb5dfbef7f7dffb5dfbed3f3defb0deac77d54ff
  | 2, 15 => 0xdaf7ef7cbdafedaf7ef6e7cefbd0f6ac7ed54ffd0f6ac7ed54ffbddffef7ffdffbddffef5bf9febddffed3fbdefbddffec12a9aa
  | 3, 0 => 0xdef7ff6e7eefbdef7ff482aaaadef7ff7effeffdef7ff7cbfafedef1f37effef5dea1537effe55dcf7fc7eff4ffdaf7ef7efdeff
  | 3, 1 => 0xf0a8007fd5455f0a8004900000fffffffffffffffffffc92abaaffa953fffff55f0feac7fd54ffdef7ff7effeffdef7ff7cbfafe
  | 3, 2 => 0xf0feac49000aaf0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54fff0f8a07fd54f5f0ec887fd54ddf0a8007fd5455
  | 3, 3 => 0xf0feac7fd54fff0feac7fd54fff0feac7d950fef0feac7fd54fff0feac7fd54fff0feac6f544fbf0feac5bd14eff0feac49000aa
  | 3, 4 => 0xf0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54fff0feac7fd54ff
  | 3, 5 => 0xf0ffae7ff5cfffafeed7fdd6fff5febcffd75fff3feafffd5ffff3feafffd5ffff2fead7fd56fff1feacffd55fff0feac7fd54ff
  | 3, 6 => 0xf5ffbefff7dfff5ffbedbf3deff5ffbec9229aaf5ffbefff7dfff5ffbefff7dfff5ed9afff7dddf5a912fff7d55f4ffbc7ff74ff
  | 3, 7 => 0xfaffef6f7cefbfaffef4928aaafaffef7ffdefffaffef7ffdefffaf9e37ffdef5faa9437ffde55f8ffec7ffd4fff5ffbefff7dff
  | 3, 8 => 0xfcfffc7fff4fffcfffc7fff4fffca9507fff455fffffffffffffffffffc92abaaffa953fffff55faffef7ffdefffaffef7ffdeff
  | 3, 9 => 0xffa953c92ab00ffa953c92ab00feffff7fffefffdfffeffffdfffcfffc7fff4fffcfffc7fff4fffcfffc7dbf0fefcfffc492a0aa
  | 3, 10 => 0xffa953fffff55ffa953fffff55ffa953fffff55ffa953fdbfb54ffa953fffff55ffa953ef7ef51ffa953dbfbf45ffa953dbfbf45
  | 3, 11 => 0xffa953fffff55ffa953fffff55ffa953fffff55ffa953fffff55ffa953fffff55ffa953fffff55ffa953fffff55ffa953fffff55
  | 3, 12 => 0xffeddbdbfbfcdffeddbc92ab88ffeddbfffffddffeddbfffffddffe9d3fffffd5ffbb77fffff77ffaf5ffffff5fffab57fffff57
  | 3, 13 => 0xfff9f3ffffff5fff9f3ffffff5fff9f3ef7eff1fff9f3c92aba0fff9f3ffffff5fff9f3ffffff5ffeddbfffffddffeddbfffffdd
  | 3, 14 => 0xfffffffffffffffffffffffffffffffffdbfbfeffffffc92abaaffffffffffffffffffffffffffffffffc92abaafffdfbffffffd
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffc92abaafffffffffffffffffffc92abaafffffffffffffffffffc92abaa
  | 4, 0 => 0xffffffc92abaaffffffc92abaafffffffffffffffffffc92abaafffffffffffffffffffc92abaafffffffffffffffffffc92abaa
  | 4, 1 => 0xffffffd9bbbeeffffffcb7afebffffffed2ebbaffffffd9abbaeffffffcb6afabffffffc92abaaffffffc92abaaffffffc92abaa
  | 4, 2 => 0xfffffffffffffffffffef7effbffffffef7effbffffffef7effbffffffed3ebfaffffffdbfbfefffffffdbfbfefffffffdbfbfef
  | 4, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfbfefffffffdbfbfefffffffdbfbfefffffffffffff
  | 4, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 552 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_552 : ∀ i, 480 ≤ i → i < 552 → wireDOK i = true := range_split wjoin_480_528 wcheck_528
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_552 : ∀ i, 384 ≤ i → i < 552 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_552
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_552 : ∀ i, 0 ≤ i → i < 552 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_552
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 552 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_552 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 552 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 1 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 14 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := z4_b0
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
private theorem z5_c8 : span (Z 5) 4 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 260 → Z 5 i = true := span_ok z5_c8
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 260 → Z 5 i = true := range_split z5_m2_0 z5_b8
private theorem z5 : ∀ i, 0 ≤ i → i < 260 → Z 5 i = true := z5_m3_0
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
private theorem z6_c38 : span (Z 6) 9 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1225 → Z 6 i = true := span_ok z6_c38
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m0_18 z6_b38
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1225 → Z 6 i = true := z6_m5_0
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
private theorem z7_c27 : span (Z 7) 12 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 876 → Z 7 i = true := span_ok z7_c27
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
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 876 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 876 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 876 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 876 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 876 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18369883816773812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369883816773812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369883816773812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [15, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112457__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (29 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (27 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112457__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18369883816773812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18369883816773812224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112457__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112457__k11

theorem PEqualNP.Outside.V_meta_112457__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871516534544620106809344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112457__k11.Seven.upper, PEqualNP.Outside.V_meta_112457__k11.Seven.lower⟩
