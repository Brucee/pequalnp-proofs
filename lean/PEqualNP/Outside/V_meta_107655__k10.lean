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

namespace PEqualNP.Outside.V_meta_107655__k10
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
  let x := ((w ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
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
def goal_63 : Nat := 0xfffefffefee00000fffefffefee00000fffefffefee00000fffefffefee00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 34), (32, 36), (32, 40), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 24, 24, 24, 24, 32, 32, 32, 32, 48, 48, 48, 48]
def r2sG : List Nat := [33, 34, 35, 36, 21, 37, 22, 38, 23, 39, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 25, 26, 28, 56, 33, 34, 36, 40, 49, 50, 52, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 9
  | 3 => 76
  | 4 => 565
  | 5 => 1218
  | 6 => 666
  | 7 => 47
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdfd5c15eaae9f2029475d4d18b3b6e82726d16af6bc0631a5764342b2ec0d6b21d3ef0b8
  | 3, 0 => 0xd49ef856d04e6179c65aea81c4bb898cc216ab7bc049b303bbffddf2baca707ab870392ab86e7958b57bb527b3a7caa3b360a022b1080abcaea72f0fae14a128acc0f0aaabca8c5eab6332e2a91f4fc5a7633afea59d118da32823f29d1d794c9c5f9eb093d2cc7c8e4225428dbc7cf98d3045fb8c6d892c88dde4c4838b5443826240648183af097ee0ff297e7d4c1276b30f597318719a6a11ad016030b7865ec2e0d956946d475515725b4fef861d4f8ee64b462a33e04368c02c42111a403cadeaa433cf8ad72e69dccf2e3b323a29291f6e226c6d071d2f199c1cc14ff71465c29a10af1c2a1028dd1b0eb897eb08d2eaad040ede24026b0e5502272af9
  | 3, 1 => 0xf90c5140f749bbdaf49384b2f38b9089ee60bc60ec8fbf44e8480afce767d91ce56dacdfe25225d5d9cde3cbd6ed44c0
  | 4, 0 => 0x1d33eaec1d2d9ba71cce0fe11bb7fc5e1b28ef5b1add849d1a9d6fcc1a809cda1a58b24119dab08918f027031825a7a1181de90017eb9cc217bd65e31790db00171210cd16278c0b160466d4160217dd15bfd31615a2af3e1588f85815726ef015067a49135a33be12415d751146919110db2c980f8d9c1d0f7f2e6e0f5f35b20f582fd00f4aacb00dc23beb0d03b4540cd952850bfc9ec60b9a3a7c0b60cf190a9ab52c0a67153f098b46e8091ceacc082c9b32078e3ed6076ed108067360210614de5005af934e0558760504f10f2704565222041a3b040366aac703082f6b0254576e01f8264b01aed2740158175f01082e2a008465770081fe68001c7489
  | 4, 1 => 0x3ce03a823cd5b44f3ca099ec3c892a8c3c6395913bd44a4b3b10ce443aab64523aa1d5bc38f68a8b3824e4ea38171a4f37f33cc93776af9436cce921360678013574a97f356025e93559bc323547c37c35195cfc3403f7ef3367418c334a493333334ae13139dc3031232b29308ce84e2f0074222ec4d1b62eb9e13d2ea733af2e2990852e1d2e1a2dcb06aa2d82d90d2d588d9a2cc81c7e2c3d98cb2c3644192b4f4d3b2b18f8b12a8ac50f28e93e8d28e80a1e28474b2d270734ad26a860d32661365226579209263f27c724fa106124aca92424ab5fe1239e28172370322b2251c38821d3161f2193e58721404ed2211537581fcacef91f1abc971e5a4a63
  | 4, 2 => 0x59ea02a659d3ac55589cb62f5855a3f958387ed75813c1705784e1b055fd3b7955b4cff955a1f1ff54bf2e7d53d1000253c1e5f1534c23585332cfc0532ea1a352f4a467523dcf82521f9ee151525a88502502474f0dc0e84ef7752f4e08fa204df3f8ee4d9d55ed4d7a22bb4cefa27a4cef16c94cb7c4554c8a7f5d4c5789c04c286d4b4c082f474b8632294b38dcca49cca10649b4311549259d8549042f1d48319c2547dd07a94770f2ed473f8b6a46e23d3d4689c26f466bb88f462a33e045ce4ade457275aa452bf24d44dc542c44cbf2eb440e581f439b30ad43742fab42c7a34d412dda1e4027610a3f6c73553f1569993f038a213d9c8bc53cf2f608
  | 4, 3 => 0x76295f5d74ffc37a74f355c274903975740f1f11736fc167733990f37283f69f726c15b2724a967b7208f1f9717c0e61716feebb7158a22d71323b8e704da53a704ca9f670101ca86f9c5fba6f7e805a6efbd1ee6eb5be896d14e0986ca8f4ea6c2f850b6c2879cc6bb11aa46aee5a426acd82ca69d3048e698d2ca8691c1fde68fa87d268bb288f6894552967fa2b41671fdcb066ea6ba9668936e7665b7936660dfed165c88ecb658cbc3064d14bca64b0197563ec7a3263b8dbbf6340afb363239b086267ae6461ef5f4761e533ad60a4d23b5fc81d8a5f5aa10d5df211aa5d84d9215d67afe55d5e8a0c5d13cf895d0788245ca6637f5be8e0ea5a6a6e37
  | 4, 4 => 0x92120d6091de3ec291b26c6f91b10e5f90b95704906eeae1902d923f900e52248feeba238fc3c2688fc1e6278faeba848f5a9b4b8df3de1f8de402278cecff458c339a518bcc6c4d8ba6bb408b9707fd8b7e92488b56ec8b8af99e5e8adb9b868aa81fae8a9ddecd8a3645c789e9281589dd356c89b1b7b88945cce28914b68688c18c1788a670168822da8c87437521871d58e386693cb1864e3610861f9482860699af86005ce085453b3f8329734b80f3cf4880ed15707f1313787ec2faa47e7cc48f7e72d8147e2b6ad07dcbbcee7dc77c2c7d49836d7b7eae9e7b2f37a778ce410c78c2105e78b65f21789ca80377abfcaf774aac0276b30f597680b245
  | 4, 5 => 0xa9dfefeca9ca14f1a933c056a8e8aceba87e32e6a826e4cba7b38b2ba78e9465a76b053fa7416c6da67bc641a668bab5a666a9dfa6484f29a646f730a610ed0ca5ddd013a591123aa4bdd9cea32a2a15a32823f2a2ddebdaa2c2497ca24ed86ea06044f2a0224c979f6930ad9f50d3879e5f67eb9dee38ee9ddb5ad69d20f70f9cb417509cabeaf79c6d051a9c2824539c1da7d49bb7019f9ba187c69b9c42d19b0a6a909a78b2549a3536ad98d68f9e98a46b72987a539c97b2447e976c9ffa97586ba19714334196bc64789656ab8995c303609576934a94e6fbde9484d8e0945dc3489458cf02943c636893252209930ed65092f3a12f92b94ea092833fbf
  | 4, 6 => 0xc9157941c90d7183c89c5136c8389e1fc816088bc7a76b5ec6c17a1ec69430e2c683540bc4da5c1ac4bb898cc4a79da0c1c6d95ec158c1fac15701d4c142327dbec7d3debea973e5be0b767abd40b63ebcf0cd09bb440694badb5f5dbaa918e2ba1b0e39b90ab6e3b7ffe274b79a7e5ab749bda7b6ca4c39b67bc116b64f7c3db5b5feadb5a89f8cb53986d0b4640b17b395e17bb312643db28c165fb28a3cbbb22b215bb1080abcb0f4af25b09367dcb092e643b08e3b31b07a8a26b06bd50fafd141bcafc1cc78af3332adaf281666af1d8ef3aefcd9adadcc52bdad3c5c54ad109d2bacd289b0ac62cd8fac40e52aab9f27d7ab809195ab71cb59ab45d6c8
  | 4, 7 => 0xe43a9927e42fea0ce3f8f64de3c0bf2ee38091cee21d9acae211cb9ee20eb36ae20ab5cee2059a0fe12921d2e0d058eae0a6e5c2e07bd053e03f4ee2de789ff7dc91b4bddbd933d4db5340d8da55f6b8d965cc71d8fc97acd8e3f85dd8c223f5d896ad5bd7a09b3dd6f1962ed6cc055bd69aa0e0d646a90ad6415120d6296e81d5ced8a4d5cc311ed5a76500d591be84d5586a62d5464ea1d4959074d425b345d3db2389d384c776d371fc6cd3314db6d1740b4fd0a4047bd04e6179cfdc3966cfa687accf4401c3cf35a9f2ce4da6e8cdce13b7cdc13233cd684a45cd5d2e03cd560181cd0cdaaccc3e26abcb9435c4cb67cd4dcb4fa201ca88019fc983509b
  | 4, 8 => 0xffbe1feaff5b67b5fef24393fec07a03fe2d5422fd0724eefcabbe9ffb66d982faec2900fabf584ffa4f1f38fa0e65b9f9c000adf8f12b18f7c2e33ef79cd3fff6a37780f6940331f612444df5f63b52f52fd9aaf4231181f3f97326f35ddd79f34a93cef3143acef2f702bdf1d3f719f17a1215f127fe4cf10b0a0eef8ae48aedb74716ed462104ece375ffebcaec4cea887f32e9df8eebe9b3a589e96ddbfae8d95c0ee8a1d0fde82637aae7737fb0e714327ae7019790e6f54cfbe6d9aa9de635bdbae61af0bde6110dd0e54d0a6be4a650c6
  | 5, 0 => 0xf093a8b0ee701980eb797cf0e842a880e62efad0d1110850cfb57fe0ce8d9c20ce0e7820cc609db0ca154640bdc7fa30bc69fa20b845d9d0b1253e10ae97d0f0ac0653b0a67153f0a1f10470a1e6f4a0a0fcb2e09371a260900ea4a088fc13e0883171b086e96a50864c5f20854beec08464833082aa6b307d8baba07856f10076ed108076544d3073d06f2070d108606fc084b06f9162106bdf7ef06b905de06ac1f1606aa83e806aa428206a973f706859ddc055c00da04acf97404a2b7d3045dd3cc041a3b040413b4fd031c72af0300d05102fb42df0270f0a70265b7de02620266024b661801f5d5e301bb348101050fb4007f68e7003b41460037c2b0
  | 5, 1 => 0x1ae79fb71a697de21a5f56881a2f19b619ffae0b19807552195ba19d18ff53d018f0270318a64f0117febdff17f3474717805254177c8440176f5c791768039c173a1fc517239c521718801016f4bd9116d21b3716c82cb916ade642169e361f169cf4921682720416109ea015f978b815ec7f3215e7266115231f5a150fb63a14ea855a14d9ca7014b3dabc144353ac13d56c2a139bfebd135ab4b513538b80133dc03b12fdfd7f12e25bb912e1e07c12a2e18d128e153d12415d7511e323be117c6c9f1162bd6b1112772f10eed4ff10db8f9d10b4450410a964f91094c6c3107ccc2b106adeb6105b8025103ea6180fb221f80f398c1d0f37f1ba0f0ea32e
  | 5, 2 => 0x29136dc028b2c6c8286fe8c128525c1a284744fa2806c1a427e2d517278c8ba3275c7821272c99c1271c0af926d69a1126c1dae0264d06ca262c23dc262903e825e26893259485e1258c68e324f23b8224aca924241148c523714564235d44952349fb552331aafa23127b41227d76022251ff68224712a02244764d221dc49d22094a8b220256a9215bed4a214f135720f75b5a20f6fdc920ee334f20bed2b120875768203cf2842012dee12001fb171ffca32d1fd42bf01f87832b1f75dcc81f01a0ae1eb4d6691de9dcf51de105521d7f3d131d7078ef1d2f53de1ce0861c1cc66daf1c8a61981c827abb1c1311bc1b88b9dd1b793bd71b2d80241b207d88
  | 5, 3 => 0x361bb3a536109cdc35adb6fc351d184935171bf534643a1a3460a2d13419ca3533bb8756339ae0f8338ce9aa336ef79633334ae133292e073317e3ce3315412c32b55ace3294ae1b32931cd8325d230a3257749e31f9685531e189b7317fab923174cb8a31445117312ed1bd312679f530cf848730cbe07c30b09f08309c702a30843acc3082e2d3305a5ddd3058c0652f9e92a72f8040142f323d9e2f2a78ea2f085c782ec403f42e81f2c72e61a2d32e300de02e2bf3172e0d17b62df5eb342db4485a2d7c113b2d77f2592d5acd8c2d588d9a2be9b8532bd43f8b2bc607db2b7395ee2a97bfe12a5331df29faa0ef29b13d062986c81e295d9abd291e187f
  | 5, 4 => 0x435b29ca434f3f2d4271953f426e31ad424420e44220466b41d88efb41a393f941a338c2417e354b4158260c4139983440e6490440d85b2b40af25043ffc979e3fdfb5703fb6f1993fb1f4b13fa14d473f658c073f349da03f038a213eeb2bb73ed92f213ddface93ddade863dd6e1d83dd1cd1e3d192f863cd498913cb254ca3c998df33c0eb80e3bc7d2223b7827413b616c933b1828e53b1789a53af8e8843aef28523aee34a93ae911df3ae350593aab64523a947d8d3a477b043a3ec4f93a1201cd3a0d2d5f39f7657e39d5d0ac3961e96c38ca476838c4d85538934fe53882791f3824e4ea3772992336a75b373692e320367ff6ad3650b6d63649c639
  | 5, 5 => 0x50f19bae50d24404502502474ff3e0c44fe6b6ea4fa0289b4f8e79ec4f77bb1e4f05ade74ef7752f4eac61344ea95e284e11a42f4dd43a164dbec2084da31faa4d9404604d6d785c4d1c1b924ce7223f4cc381784c90df3d4c422ef44b9a50bd4b6b2a514b6a24814b3e30e04b3c5ae14b35336e4b13696c4b0e66dc4ad83fdc4ac380374a6883bb4a1d127b4a03053e49f22c5e49d7c69649cca106497971f7494b8cf44910922648cf0f1c48b8d41048ad95a04864be7f4859009247e8a62f47abf32c473f8b6a46e23d3d46c276fb466e751a466710ac4651017e45aa01d445849e59455665ca44d3bb3144a77b0d447aaa5c43d9018d43c9b7c6437b52ba
  | 5, 6 => 0x5f5243e45ec931b75e5a3ae25e170f2c5df0df425dc0b3195dba53a35d3462a05bfcaf825b8cab0a5b5180e65b2aafd55b1c856a5b0c1eb25adff01e5a03e053599f16e6598f40cb597fed665948ee2a593a807b592e034459261f81591381dd58cc3dc558a952bb5886c890586d6b1157b35fde57981f095784e1b0577d8df8576df88e5755215c5743a3bd56f9419d56f7c4d656d28a0656bf0661569a469a5694a4925626acf655ecdc97559cf362558c69a555203926550758cb54c6fa2254bf2e7d546fa0ed5456073954526b095412ab5253358992530e998452d83cd9529fba645290449e5257248351fdf42c51e7ed3f518c985251585e4450fd65c1
  | 5, 7 => 0x6d9e293f6d8fec2b6c0d15956bdd55766bb627936ba3feaf6b8e682c6b40bb4f6b39252b6b336c1a6ae2d1656aa59c146a9ec9ab6a7b3a856a2cb86969d3048e697bff8968d60ea468d3848068bb288f68218c6c67d1a33767b8c618679aee0e66ef3cf9668961ee6663650c665e73c16654e5d3660dfed165edf46965c88ecb6589ef1065734e6b64e4416864d14bca6458c1d9642a4002642654726414044e6403955063c71e9c638d3de963767e4c62d0424562ab79106269df1162167bf361f2a93861e533ad61d93b0d61c634c6610f3f5c60fcd2e260cd62da608975ba600baa4f600ac4475fbfb8e15fbd69ea5f9c3d365f7e42475f634dc05f5e014b
  | 5, 8 => 0x7c0d23d87c0129ff7b8c09027b10ef017af52e3d7aaa444179da817f7995a453792eadd87928344578ef740f78b0297e7875334a785bace47845aa9b77e9886277e7b0be77e4e29277bc3d627763c6a8776215b8772f44ef771adf507713dfa776d5ebe576836e8b7636d3ad7630cf6775f8ead875f1962675c9bd8f7562b30b750a9f4874f355c274e3419d7471befe7404e46b73f8924373ce6cb2736c96ae7362fa857341da0b731547b1727fe44a727230fc72600510722b697171c4d2a971642a3971323b8e70be493a7071a95d704ca9f67012e416701275936ffa79d46ff6330b6fde726c6f9d1de26f7e805a6efdca066e67fb316e34e1f06da4fc4c
  | 5, 9 => 0x8d7d9de38ce6703d8c6f8f308c6bdf208c17a3398b8670258b4b25398b263dd18ae92c2b8ae4e4b78a3645c78a0d662289e2b31789867d52891f5a358910ab3588bedc2e88a54dd588418f1a882eccaf87bb5834878a07b985f012f585baf51a85a6dfa285972e5d858f9c588587a68e8558e5ff8550f9558536cce685266f5f84eb2ff984d4a58183dbee6383c726c483be585883b2c97182b1dc98825fcbe28252a6c481f8d22381e036f7818f83b581386302813201a180f33087803226f5800b503b7f6bc54d7f64d16b7f37193f7f2ffb8c7f0689737e7cc48f7e2962ee7ded31cd7dc26e057dbf49fc7d92c6597d7559a37d5801f07d2293997c99da40
  | 5, 10 => 0x9979738a9970388c996f2f4d98c2252c987a539c987a046798636bbf98594b8497c23ce797af4afb979dde0e9758a7fa974c2a1a973574c89716d45f970ee74596cdb80d9673166295f60e66952f0602952d84f894f42ed7949861fc94947bb794649efa945f04c89445a31494279a9f93ff338893a8539f93984f599387f31393070dd892f8097f92eefa8692e0ef9292b72fbd92aa26149282c7b69271bf4691f1649d91d1ef2c919859b69193c3f3917e44869141237990fcb8e990fadd7790a8405e900e52248fc3c2688f6eaea38f5a9b4b8f5592018f25c7fd8f2514528ef934e88ee7445a8e5fd7478e24b6c48de402278dc9aa2c8d97146f8d827fa6
  | 5, 11 => 0xa62ca264a5e78c65a5de2fb5a5ccff2ea5cab584a5143403a4bd820da491c302a47080cba43a1c3ba4230b70a405b46ea3c564fca395a368a38efe62a37fa95fa37aaee1a369a505a2f7c798a2ddebdaa2cbfee0a2c2497ca2845312a258083ca210f606a188d53da174d95fa14033bda1226c62a07da0d4a01af7619fd1d4cb9f5d440c9f4e51a19f4a8e769f4210f69f3d0c1d9f33e68b9f28829d9ed8210b9eb5cfe19e7a808a9dee38ee9dd7d8eb9da6a1ec9d961f619d8c520f9d7d37fe9cee21cd9cc6615d9c8f88b89c64f7779c2b36049c0d54c89c03bd259b3834b99b0878569b0058059ae9eb279ab61b029a9316049a6f9d9099e0545499a3cac6
  | 5, 12 => 0xb1b57d4eb19c4d5cb0e408f7b0db2ebdb0be4a35b063891cb057b1efb04713a1b043c4f8b01d5eb6b016cb43aff4b697afe7dc87afc950deaf606eeeaf35fc04af14b8dfae8c9dd7ae44198aae1a0d34add09876adb1b80daceae5a1ace77e6dacd289b0ac7324b9ac62cd8fac425f7eac230071abe6bf91abb24f2faba6a522aba085baab45d6c8aacff31eaa73f7dbaa6c46f4aa0b27dba9e9dfe3a9435844a9348e2ea915f31aa903b9cba8d7a505a8860ce2a86ccb6ba86b4551a85cfc8da81af671a77e123fa7465b91a7402b2ea72ab8daa720c412a719dc19a712740ea6d91a4fa6c2da31a68fadf3a68f083fa688a08aa675d4e4a6478dcca62ddd14
  | 5, 13 => 0xc2a6eb1dc263bbf3c223ba82c20278d9c18cbac4c0a8c041c088d1e1c003e921bfe4b16abfd040cabf8b158dbf8278e6bf285022bf2582a5bf17dff2bf0941aabee3e1bebeaea7cfbe4b8b82be251f1ebe0f36eabd40b63ebd2233a3bcf0cd09bcd035f3bcc6e9c0bc42098bbc2a6125bb37606ebb13f43abaed8d9bbadbcd1abaa918e2ba544cd8ba0da37eba08f747ba07fc03b9829e9cb8b723fbb8749894b7e9bb8ab7c36885b78872f4b7177cb5b7040821b6d032a5b5a89f8cb547eb6db5058be7b4fdb552b4e42c5fb4a9ac4fb48fef3cb41ceda0b3f5d38db38e569bb367b997b3487eb5b33c7d7db321e34fb2d771ebb2ac420db24fa736b2240c85
  | 5, 14 => 0xd08b30cbd0147dcfcf8d7f52cf7e45bacf3c2a5fcf257720cf008d4cceef3b3ece24c743cd4d26edcd02d997ccee41b1ccbcaef6cc9b7c2ecc6d8373cc679555cbf93cb1cbdf713acbcb2035cb222afccafefe2acaaf2155ca28ab72ca118b63ca077416c9f908a1c9bf36f0c95da465c90bced1c8f9af64c8d6c0e0c8ce6585c8ab33dbc896380dc8951560c838169cc83637e1c801446dc7f3b449c7c519e1c7af3e81c7a76919c7530b09c71c2625c6f8458ac6d21beec6c34accc6b88296c6a9041ac683540bc64c85a6c60715a0c50fd29fc4f8b4ddc4bce472c4684ca5c4573584c4310020c4300942c3d0fd31c38f6332c341454ac2f71cb6c2b25f50
  | 5, 15 => 0xdd90d4abdd09404ddba2f86bdb8c67d2db6c606cdb23374cda9d7548da6c1550da61fc46da55f6b8da52e58cd9ecb7c5d9e9be6fd9e8e44cd9c9a431d8c924fbd8b11a7ed8af0c8ed884918bd87c001bd87665e9d85e0e22d83efbc0d83963c8d81694a9d7beaccdd7afb07ad7af302cd7a7ff4bd79f5434d7091c67d6e4235ad6c76f17d6c66b00d6a68302d6871de9d681da97d62dfe99d62a9b16d617b895d5f18e7cd5620d4dd539e455d531dc97d5218509d5123e98d48eede0d46b393dd425b345d40922fdd3db3681d3988779d369c5ffd350b339d3011eefd28779c3d1f93d7fd1f07087d1de2c99d170c263d103f68dd0fec72ed0fd980cd0d10b43
  | 5, 16 => 0xe79a75afe754bd06e74fbb2ce7250ec4e6e36001e6dc491ce6ae5d5de6742d63e66f695de63bd0bee6285727e5d8f9e1e5bf5f27e58c3a80e58a3785e55cd9d3e54b2cabe50916fee4c5bc9de4ab34e7e425ee49e3f088bae35a60bbe3546d3ee3451700e33c6384e305bb18e2bf38f0e291e1abe25fbd7fe235a5a9e2059a0fe1a55fc4e19ee6d7e1971ddfe17507c2e16d968be11ef245e0f0fd7ae0d52f85e0b4b003e07c5898e077b685e0580566e03dd0ede01b1e46dfebb1c3dfde4527dfb2d70adf8e6396df7f6183df4f95dadf3e982ddf31e557df076dcfdefb1a20debb4b64dea24debde890361de3924a1de14210fde0dba0fddf7b575ddc8565a
  | 5, 17 => 0xf2206198f20eb813f1f93bbbf1e7f997f1e236d8f1c3136bf1bc8af1f18fefa8f12f73a6f126574cf10f06fef0b9d819f04cd8f9f037184ef0310809f021fbecf006a9ecf0026914f002493defeca372efe54278efcc3f19ef992220ef924ed6ef5b5839ef4cfadbef4a3ae5ef324156eeafbebbee4595b0ee2288fced6d0efeed6b54d6ece57c22ece375ffec993de7ec82a672eb873186eaa70f14ea74cc9cea6731ebea63f9ebea58f01aea18acbfea1769f3ea1491f6ea04092de9feed86e9eff5dce9e4604fe9dd9ea4e9c08290e9b3a589e9814875e970e734e91d00bde90e92ede8d128a0e8863f7ee87c7247e82637aae81ab9f8e8194f49e7bcde6a
  | 5, 18 => 0xffa004abff995fd2ff7150baff6b3f2fff63f199ff549f7cff37de0cfe954d16fe8c1ab1fe2cbfc3fe1f5d24fe11f7aefe08e54afdae5dfbfd2716bcfccee7e3fc9d3e49fb9f9078fb05d875faec2900fac1ce00fab00132fa667169fa4eb9e9fa4e3850f9d84b5df9c84bc8f9bf80b7f9ba6bfdf97d1e85f95d7ec7f95285f0f91bf32bf8e36873f8d8e100f8b8da71f884ccacf86510bbf7e8d76ff7b07101f7142d35f70f7feff6e61aa1f6d32e34f6cbef38f6940331f61e1f9cf5d4f9ecf58488e9f55b3fc5f55a79e4f54d9ea7f50128d5f4fb6a18f4ad7734f486daccf47beec4f44a1176f38566fef32330cff2f702bdf2ef1263f2cc031ff2a3fef8
  | 5, 19 => 0xffef6679ffeae9d9
  | 6, 0 => 0x1de105521dc4750a1d96888e1cbeb3591babc2941abf489a1ab8ea191a8c5d5019ffae0b17e01950173a1fc516f4bd9116be2ba416a993be15ec7f3214ba503713d2224a13b45aae137a88fd1318f67212e1e07c12518a1a11f189ee11bc967a11806bee1162bb261135bc0111228fcc110e5d16108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0e239eb20cfc97570cf752210cb26ec30c6db15d0c623d2a0c1f0e000bdda9100bdc7fa30bbdcae60b480cd10a5f18750a4423ee08e3a22f08a9cc26089f33cb07ca88f706fc084b06ac1f16068b880005fd5b9804971f27040f9ee5030a85b50143c50100d2cec200bf5a2e006d3fd3
  | 6, 1 => 0x3058c065302f7f702ff722cb2f7ab1342f2a78ea2e5ce8c32e300de02d15b2c82d0fbf4b2cf7b5912c7a8afd2c224c902be9b8532b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a70021029d6705329c0cf4729a703d029999734293ab39028f9ea3a28b66c2d28562fd12844556e27f476ae2783a8672769a896275c7821274c26b8271c0af92710a2c326e78aef26c4925a25f1c52f24de89592458c7552427675d241d4e53241148c5233e2fb22335a38b22847708224712a021d1e6b6216b0287216351582151742e20c46e742061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891f75dcc81f2268931e268b4a
  | 6, 2 => 0x4318d0d442fdbfc542d74538425f623e42401eb941b38e9741a393f9416bc30e4139983440cf7f4240cad1fc40a16cae3faa0f863f904bf93f3fdaf63f39a0f53f08f0b43f0870cd3ee009b63eb6bc253e3740d13e1787fc3e0563833cb254ca3c87552c3bca0a203bb48dc83ba34ba43b77dcfe3b4b41b53aca590b3a90ed8d3a1201cd39a0948539084ce83907abd038ed936338c4d8553882791f3800e7bd37f376e33747a33c3728610b3726a6e33692e320363df87f3542839334ee3c50341f4bf833cfe40333ab47e9337bd49d3317e3ce32dbd39832d852ca328c7aad3237c45431e189b731d4a156317830773155c7bc30d0e92330cbe07c309eb20e
  | 6, 3 => 0x5c49674a5bfcaf825bde174d5bc4df255b1c856a5acdc93c5a9fccc95a2630c359fe078c598f40cb58f343c758c48c9857eef7d656b6aa0b56a42bcf5597d1b0558c69a554ebfe0954d31b0054ba759954a4cf1c547bb74853d9c15753cb1d3b534c1b7f51940cc750c8629350b4682e507949fc506dc0425040efe94dacd50e4cb694ec4c2c42b44c06b8254bc5b85b4b0e66dc4a9d762e4a5318cb4a3abaf44a1de24b49f6935349f314bd49cca10649a63be64926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb4769b00847262b3a46e4935346e268c9468a39f0467a5793455ae28544a77b0d445a49b84421c37643839dd5437ad2c4
  | 6, 4 => 0x78ed8fab78e5caf777e7452477c869c37778a69a7733446677161f99762b060775a50a60758f9198740e83ec73206751720dae277202970771b2f21c7189da487147ddb06fde726c6f47baf06efccbdb6e67fb316dd7f2e46d2c97716ccdcd4e6c1b06786bdd55766bd916aa6a7a24be6a154a5669c4b7ec69312ed568d3848068702876672bcafc6654e5d36645b3a565440bea64dbcf95648dba396424cfef6403955063ea6bc362ab791062167bf361ae9954613ba46160fcd2e260f571d260e091e0608d6d446059882c6058469f605073745fa7d13f5f7e42475f7664e15f634dc05ea5d7675e099f4d5d1606c25cf912485cb94f8c5c9d32895c5e339a
  | 6, 5 => 0x9274261d911ca6ec90fadd77900c538b8f68ffbf8ee8e5178e2d73338de402278da00f1e8c60d3658c55ddf08c2ce74c8c2983ba8c283f288b93e1088b5ee6068b5e8acf8af4ea418aa19b118a0d662289dbf04e89b7e9ab899b077d897243a6896d46be88bedc2e88a54dd5879afef6879233e5868fea9e8654e00085f012f58583242f8533794e851cbea084b43a9184a986b68402cd1183cd53da83a9fb29831d3b7982859975822ee91d81e9f29581e036f78115ff06804e352d800c08e37fcbeee97fb4639d7ed86a567d7559a37d483bb77c88d2687c70acdb7c4e6ee57c45ad7e7c12c6ab7b3afd9f7b301d977b10ef017ae1cc027a3e34e0793b9221
  | 6, 6 => 0xa6efb4ada68066a6a5e78c65a547fd17a50cd2f3a4a056e5a49b422ba3bf3260a33b3f73a2cbfee0a291472fa264a4c8a2421a9da228bd1ea1e21acea1781f09a1537116a1107369a0b493aaa05598a79fa82ea49f5cc4f29f58456f9f47bbb29f3d0c1d9e7a808a9e0dbd169dcdfd5f9d60278a9cec116c9cc9eb919c03bd259b13b0519ab8b7ce9a5088a299e0545499af32d199a208f79979738a9949cbf999330d2b99035f2a98c0fff498995e8e978f8c2396d76d9f96d169f596a2744c966807b495fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c894279a9f93ff338893d864889387f31393566aa39306df01929db498
  | 6, 7 => 0xc4421c25c2f71cb6c25502c8c21af5f3c216fef1c200fca8c13b59b7c11f18b5c0cd5560c0913df2c0579f48c003e921bfbcc91cbf8b44f0bf1e0518bee3e1bebdc2b6aabdc03678bdb3e450bd27e8bbbd1e4c92bcd099bebc2d8309bc1b571dbbe6bb7ebb8024b6bb1d02e4baed8d9bba07fc03b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b7f033fdb7604e59b74b3e38b74203acb6bd55d1b5caf07ab4fc0d5cb4368c92b38e569bb17d5d6cb0e408f7b01eb719b01037e0afa94676af2e2725ae8c9dd7adbee75dabd1ce00abadfb45aba085baab4cedb1aaca9169aab824efaa18b43aaa0b27dba9578f43a9399454a8a51b5aa88483c4a86b4551
  | 6, 8 => 0xe1077c27defb1a20deee27ecde00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc2d1153dbacb6aadb4f75d6db399693dafbf2fedab80af6da0b4f18d9c9a431d910e40ed8e11a0ad8e0665fd8c924fbd8b486f5d8af0c8ed79f5434d7091c67d6ca8e81d62ae13dd541c232d5067746d4a036c4d3c8b82fd2cbfd42d1fce127d1f93d7fd14559c6cfab6502cf764727cf3c2a5fcf14380ccf0c4b62ce5e7691cd974070cc35c40ccb222afccaf3b50fcaae8294ca56b2f6c927175ac9202378c8f26b4cc7e4b4fbc74e1866c730abb0c71353fdc6d21beec6a9041ac6936ca8c5622e4dc5475b0fc4cc410ec465964e
  | 6, 9 => 0xf4662174f43dba5df42f49e8f4279901f2efe03bf2bf0bd8f226975ef2184e9af1d6487ef101ad9ef0e60ae7f0cdc61bf04a5a4cf03126f1f002dfd9f0026914efe92f21efe7f471ef9981c2ef860791eecf8610ee4d150fee2bd2d8ee2288fcedf56e48ed80b709ed50f575ec993de7ec8750edec846a27ec1a6e62eb873186eaddbe6fea4becf7ea18acbfea1491f6e98d26d8e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7bcde6ae6cbbc2ce64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e4f2d7fbe4bbaa12e4716d0fe35f1cd3e3451700e334c597e2bf38f0e27d7739e235a5a9e2355674e1933521e17d8ef4e17507c2e173b94e
  | 6, 10 => 0xff7b92f2ff63f199ff37de0cfcf7cf8afc4243fafbdf5e92fb9f9078fb579f69fa9f5b04fa0265aef9bf80b7f9ba6bfdf9b7fa5ff91bc0fbf8d00aecf7d55f41f7b07101f78bea83f76d0a1af6a2d07af62e76c6f5ef3d0af50128d5f4ad7734f48b452bf47beec4
  | 7, 0 => 0xfa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d79f5434d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x11110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 0, 2 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0xaa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011001100110011000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 4 => 0xff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00eeeeeeeeee00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 0, 5 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000
  | 0, 6 => 0xeee0eee0eee0eee0000000000000000000000000000000000000000000000000e0e0e0eeeeeeeee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa
  | 0, 7 => 0xf0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f00
  | 0, 8 => 0x11110000ffff0000000000000000000000000000000000000000000000000000111100001111000000000000000000000000000000000000000000000000000011001100ff00ff00000000000000000000000000000000000000000000000000110011001100110000000000000000000000000000000000000000000000000010f010f010f010f000000000000000000000000000000000000000000000000010101010f0f0f0f000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff
  | 0, 9 => 0x22222222222222220000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000001f001f001f001f0000000000000000000000000000000000000000000000000011ff11ff11ff11ff0000000000000000000000000000000000000000000000001111ffff1111ffff00000000000000000000000000000000000000000000000011111111ffffffff00000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000001111111100000000
  | 0, 10 => 0x330033003300330000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa
  | 0, 11 => 0x33ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300ff00ff00
  | 0, 12 => 0x50505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f003f003f003f00
  | 0, 13 => 0x5555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000055005500ff00ff00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050f050f050f050f000000000000000000000000000000000000000000000000050505050f0f0f0f0
  | 0, 14 => 0x8080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000005f005f005f005f0000000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff
  | 0, 15 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800
  | 1, 0 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2
  | 1, 1 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000
  | 1, 2 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 3 => 0xaaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888
  | 1, 4 => 0xaeaeaeaeeeeeeeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaeeaaeeeeeeeeee000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa
  | 1, 5 => 0xc4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000aeeeaeeeaeeeaeee
  | 1, 6 => 0xcccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 1, 7 => 0xcccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000ffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 1, 8 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc00000000
  | 1, 9 => 0xccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 1, 10 => 0xceeeceeeceeeceee000000000000000000000000000000000000000000000000cecececeeeeeeeee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000cceecceeeeeeeeee000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffccccccffcc
  | 1, 11 => 0xeaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 12 => 0xee00ee0000000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa
  | 1, 13 => 0xeee0eee0eee0eee0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 1, 14 => 0xeeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0e0eeeee0e0e000000000000000000000000000000000000000000000000eeee00eeeeee00ee000000000000000000000000000000000000000000000000eeee0000ffff0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea
  | 1, 15 => 0xeeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeececeeeeecece000000000000000000000000000000000000000000000000eeeecceeeeeeccee000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaeaeeeeeaeae000000000000000000000000000000000000000000000000eeeeaaeeeeeeaaee000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 2, 0 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea
  | 2, 1 => 0xeeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0
  | 2, 2 => 0xeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec
  | 2, 3 => 0xeeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeffeeeeeeffee000000000000000000000000000000000000000000000000eeeefefeeeeefefe000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa
  | 2, 4 => 0xf0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef000000000000000000000000000000000000000000000000eeffeeffeeffeeff
  | 2, 5 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f05050f0f05050000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000f0f01010f0f01010000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000ffff0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000
  | 2, 6 => 0xf0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 2, 7 => 0xf0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0e0f0e0
  | 2, 8 => 0xf1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0000000000000000000000000000000000000000000000000f0f0fefef0f0fefe000000000000000000000000000000000000000000000000f0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0fafaf0f0fafa000000000000000000000000000000000000000000000000f0f0f0f0ffffffff
  | 2, 9 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 2, 10 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 2, 11 => 0xfafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0
  | 2, 12 => 0xfcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa
  | 2, 13 => 0xfcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 2, 14 => 0xfeccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec
  | 2, 15 => 0xfef0fef0f0f0f0f0000000000000000000000000000000000000000000000000fef0f0f0fef0f0f0000000000000000000000000000000000000000000000000fef00000fef00000000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeefeee0000000000000000000000000000000000000000000000000000feeefeeeeeeeeeee000000000000000000000000000000000000000000000000feeeeeeefeeeeeee000000000000000000000000000000000000000000000000feee0000feee0000
  | 3, 0 => 0xfefefefe00000000000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefef0f0f0f0f0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0fef00000
  | 3, 1 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fefefefefefe0000000000000000000000000000000000000000000000000000fefefefefef0fef0000000000000000000000000000000000000000000000000fefefefefeeefeee000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa
  | 3, 2 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ff005500ff005500000000000000000000000000000000000000000000000000ff003300ff003300000000000000000000000000000000000000000000000000ff001100ff001100000000000000000000000000000000000000000000000000ff000f00ff000f00000000000000000000000000000000000000000000000000ff000000ffff0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000
  | 3, 3 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00
  | 3, 4 => 0xff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fe00fe00
  | 3, 5 => 0xff11ff11ff11ff11000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000ff00ffeeff00ffee000000000000000000000000000000000000000000000000ff00ffccff00ffcc000000000000000000000000000000000000000000000000ff00ffaaff00ffaa000000000000000000000000000000000000000000000000ff00ff00ffffffff
  | 3, 6 => 0xffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33
  | 3, 7 => 0xffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 3, 8 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa
  | 3, 9 => 0xffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc
  | 3, 10 => 0xffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffe0ffe0ffe00000000000000000000000000000000000000000000000000000ffe0ffe0ff00ff00000000000000000000000000000000000000000000000000ffe0ff00ffe0ff00000000000000000000000000000000000000000000000000ffe00000ffe00000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffc0ffc0000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 3, 11 => 0xffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffee0000ffee0000
  | 3, 12 => 0xfff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffee0000000000000000000000000000000000000000000000000000ffeeffeeffe0ffe0000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeefeeefeee000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee
  | 3, 13 => 0xfff0fff0fef0fef0000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0faf0faf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0
  | 3, 14 => 0xfffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff00000000000000000000000000000000000000000000000000000fff0fff0ffe0ffe0000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000fff0fff0ffa0ffa0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 3, 15 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffaf0f0f0f0
  | 4, 0 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe000000000000000000000000000000000000000000000000fffefffeff00ff00000000000000000000000000000000000000000000000000fffefffef0f0f0f0000000000000000000000000000000000000000000000000fffefffeeeeeeeee000000000000000000000000000000000000000000000000fffefffe00000000000000000000000000000000000000000000000000000000fffe0000fffe0000
  | 4, 1 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffee0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fefe0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000cccc0000
  | 4, 2 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffff0101ffff0101000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000ffff0011ffff0011000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0000ffffffff
  | 4, 3 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff1111ffff0000
  | 4, 4 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000
  | 4, 5 => 0xffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000
  | 4, 6 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffee00ffff0000000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffe0e0ffff0000
  | 4, 7 => 0xfffffafafffffafa000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000
  | 4, 8 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefeffff0000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcffff0000
  | 4, 9 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000ffffffeeffff0000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffff0000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffff0000
  | 4, 10 => 0xffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000
  | 4, 11 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000
  | 4, 12 => 0xffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffee000000000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffe0e00000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000
  | 4, 13 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeee0000
  | 4, 14 => 0xffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffee0000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffefe0000
  | 4, 15 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2507d57b3941e5600e5075d8e399de44f8e507598f39adf4468e507d17c3995a6638e50791813
  | 3, 0, 0 => 0x9ea6d7c11a49420f7d58c49ea6d6998a49a20f7893e499a0f7953e4941f45909b49ea6b7d51a49420f78d8f49ea507958149b63c7c11a49920f6998f4941a64e91149ea507d57c49a20f6998b49b63c6998a4941f4540ca4
  | 3, 0, 1 => 0x9ea677953e4941a24f91149aa0f7d51a4941a54e51a49420f75d8f49420f7957e4941a65ed3e4941d774d8f49ea737b11a49420f7d57949ea656998f4941a14e5124941a66011a4941a64e51149ca0f7813e49ce467b11a4
  | 3, 0, 2 => 0x9a6366998b49420f7d5e14941d763d8249ea737813e49420f7bde54941a14f9174941a14e51a4941a64f1114941a14f51a4941e44f8e849ea696998b4941a64ed114941f57997c49ce467813e49420f7958d4941a6638dd4
  | 3, 0, 3 => 0x9b20f7c11a49420f7958149b20f6998a49420f7d57c4941a14e5134941d36998f4941e67958f49ea5075d8f4941a44f91149ea697893e49adf43289b49420f7cd8f4941f57618f4941a14f9114941e55f53e49420f7518f4
  | 3, 0, 4 => 0x9ca0f7b11a4941a14e5114941a64e5144941f55f1784941f55e11a4941e5761814941f5795824941f44911a4941d64f91a4941a34f9114941e56057d49a6367893e4
  | 4, 0, 0 => 0x9420f6993e08d65083dd763cdd59a6366993e41567a96da64f91a59b60f7c13346965083dd25a09b5941a14e51a32965083d964f91a59420f6913e469650799c3580ca5941a64f91a16967a9cd9b4f91a59ea507413e4696508d9a64f9115941a66393e46965084da64f91a5
  | 4, 0, 1 => 0x9820f6993e46965083df55f13e5941a64f91a2e566d83da65691a5942476853e469650931a64f91a59420f6991a10966c83da65bc9b59ea50699684696508dda64f8f359ea636997126d66a83da64f91a5942266995d469650699394691159420f70d5432965083da64f91d5
  | 4, 0, 2 => 0x9420f6994446967d941a64f9115941e670d3e46965083dd05c51a59420f6995d3f1650901a64f91a5941a66113e3cd65083da64f9105941a64f91a11d65083df55d51a5941e66993e4696506853e444ca59420f6993e2a165a83da64f91a59ea506893e46965083dd76998f5
  | 4, 0, 3 => 0x941f57992446967a965a6580ca59ea516993e46967a941a64ed1a59ea446993e46965083de56053e59420f7496846965083da64f8fa59ea506953e46965083da14f91359420f7053e4696659420f6998f59420f6997346965083da64e11a59420f6997e46965083dc3604ca5
  | 4, 0, 4 => 0x941f57613e46967f941a14f91a59420f6b13e46965083df55f0ca59ea066993e46965083e036991a59ea637413e26d65e83da65d09b5942466853e4696739420f7b11a59420f75d8f26d65083dc45d09b59420f7513e46965083da64f87559420f6ed3e46966c83df03289b5
  | 4, 0, 5 => 0x941a64f92a46967383de066d3e59ea5075d3e46965083da66351a59420f6998b46965083df54951a59ea506995d46965083da34f91a59421e6993e46967a941a64f11a5942306993e46965083dd75d09b59420f6993e0dd67a941a64e51159ea676993e46965083df34f91a5
  | 4, 0, 6 => 0x941f46993e46965083da64f8f55942366993e3cd65083de54f8e659420f7c56032967a97da64f91a59422e6997146965074da64f91a59420f6dd6032967a965a64f91a5941f4490ca26d65083de5604ca5941e67953e46965083de56793e59420f6991a15567283dbe4f8ca5
  | 4, 0, 7 => 0x9420f7d56226d65083da64e5125941a14e4c626d67a985d24f89b5941a64e51a3cd650699a14e51a59420f7898b46967a941a64f91259420f765a64f9650899c14f91a5942476453e46965083dd763d1a5941f57995032965083daa4f91a59420f75d6046965083de16993e5
  | 4, 0, 8 => 0x9420f6993e4396679420f7953e5942386993e46965083de54f8ef59420f7953e42d6507a1a64a51a59ea066993e44d650685393289759ca0f7b0ca26d65083da14e51a59420f7153e46965083dd75d11a59420f809a64f967a941a14f91a5941d86998f4f9650699864a51a5
  | 4, 0, 9 => 0x941e46993e46965083def6991a59ea5070d54329650845a64f91a59420f6993e469650699a14f91159420f7c53e46965083dc357cca59ea507496826d6507d9a64f91a59b63c6996f26d65083db74f91a59420f7953e3a165083dc14f8fc59ea506913e469400941a64e5114
  | 4, 0, 10 => 0x9420f6ad3e46965083da64f8fe5941a64f9294456699420f6998b59420f7193e46965083da14f91159420f6997c4f9650685394689b59420f4f91a181650919914f91a59422e7413e4696506853e3189759820f7493e26d65083dec6451a59420f7d5e563d65083da64f9145
  | 4, 0, 11 => 0x9420f7d57c49165083db24f91a59420f6993a46965083da74f91a5941f57996426d65083da64f90f59420f7893e4696638b9a65c49b59420f7497326d65083dca4f91a59420f7d52446965083da64685659ea246993e4696506997d4f91a59420f6992b46965083da64f8d65
  | 4, 0, 12 => 0x941e57613e3a165083da94f91a5976266995d3296508f1a64f91a5941e66998f46965083df5700ca5941e66996046967a941a14f91359420f6996c46965083df56997c59420f7d53746965083df55c89b59ea507053e46966883da64f9055941a14f91126d66d8f1f03289b5
  | 4, 0, 13 => 0x9420f795a660565083da64f91359420f70d54469650799a65d11a5941a66453946967a9adf53289b59ce0f7753e469650799d24f91a5941d86993e46965083da663cdd59720f6995d32965083da65511a59420f699713e167c941a64f911598a0f6997126d66c83da656cca5
  | 4, 0, 14 => 0x9420f7b1a64696638b9d04f89b59420f7d57c26d65083df5540ca5941a64f91a09d65083da64f8d759420f6992d46965083da64f8d359ce5083de04f96508c9a64f91a59420f7197438567a819a64e51a59420f6dd60395650899a64f91a59423c6992946965083da652d1a5
  | 4, 0, 15 => 0x9420f64d3e469650699914f91159420f6998146965083d3e4686b59420f76d3e46967a9b5a65bc9b59ea5f6997426d650795a66093e5941a14f91a44565083da663cdb59420f795813a1650859a64f91a59ea506998b46965083dd14f91a5942466993e46967a941a34f91a5
  | 4, 1, 0 => 0x941a66093e469650699815f51a5942186993e46966283dd04f89b5941a65f1784f965083df549d1a59a65083de24f965083de56049b59ea066993e44567283dcd4f89b59420f70d81469650699784f91a59ce466f93e32967a941b7580ca50025083dd763d25083da663cef5
  | 4, 1, 1 => 0x942266993e44d65083df55dc9b59e2506993e46965083da65991a59422e6993e44967a9b5f03289b59a60f6998b41565083df55f11a59420d6993e46967a975a6574ca59ea506853946966483da64f91a59420f6994246967a941a64e51259420f6994a46965083dd04f8f85
  | 4, 1, 2 => 0x9ee506993e445673919ec3289b59420f6995846965083da64f8a459420f7b9a646967a941b74f91a59ea507953e3a165083dc3550ee59420f6993e29d65083df5544ca59420f6998a4f965083da660d3e59420f6996746965083dc3548ca59420f6993d46965083db5580ca5
  | 4, 1, 3 => 0x9420f6993e46565083da66292959420f7958146966c83da64cd1a5941a64f93944567a941a64f91459420f7d52646965083da64e51a5942366998b46965083df55909b59420f78d3e469650769a64f8f359420f7197426d6507a9914f91a59ea506993e4696507d5a66091a5
  | 4, 1, 4 => 0x9420f6992c46965083de06453e59420f7f5a646965c83dc14f8ca59420f6991a10d67a8e9a64f91a59420f6992e46965083da663d2759ea736f93e32965083db75811a59ea507193e46967a941a14f91159ea506997c4f965083da65fd1a5976267053e32965083da64f9175
  | 4, 1, 5 => 0x9ea506993a46965083ded70cca59ea5069d3e4696508b9a64f8f859420f7c93e46965083da663d3659ca0f66d3e46967a941e24f91a59b60f7ada64696506998f608dd59fa506993946967a941f54911a59ce0f7313e46965083df04f91a5942467b1a6469650899a64f8fc5
  | 4, 1, 6 => 0x9420f71974469650799d25d09b59420f8113e4696506993e4686d5002506853946925083da65c51a59a60f6993e4156508f1a66293e59420f4f91a13565083df04a51a59420f6993e45966d8f1a656cca59421a6993e46965083da64f91159420b6993e46965083db54f91a5
  | 4, 1, 7 => 0x9ea506998f37567383dbd4f91a59420f7a53e46967a941a65511a59ea737b0ca26d6508f1a64e51a59420f6853e44967a96dc34f8ca59ea6b6993e4696506853e468f359420f7f93e46965069939444ca59420f6995f46965083df5578ca59420f7d56446965083da6468685
  | 4, 1, 8 => 0x9420f7d57632965083df86991a59420f6993e46d6506993e4688a5941a14f92946965083da64e51359422f6993e44565083da663d0859420f6993f46967a941a64f9135942366993e46966983da661d3e59422a6993e469650849a64f91a59420f7d57c5916508f5a64a51a5
  | 4, 1, 9 => 0x941fb6993e46966d83da64cd1a59420f6997a4f967a941ec6991a59ea507d550329676941a64f91a59420f6993e46165083dd26049b596a0f70d3e329400941a14f91149ea2c6993e469650871a64f91a59423c7c13e46965083dd15d09b59a60f7893e415650801a64f91a5
  | 4, 1, 10 => 0x9420f6993e3d965083df94f91a59420f6998c4f967383d9b4f91a59420f7413e46965083da64f91559420f4f91a11565083de06993e5942367893e46967a941a66051a59424e6993e46965083da66151a59420f7055d46967a975c14f8ca59620f6996032965083da662cf35
  | 4, 1, 11 => 0x9420f7b9d226d65083dd26051a59aa0f7d4ca26d650695393289b59ea656993e46965083da64686959420f7d59f469650795914f8f359420f6996846965083dd25989b50025083df55f125083de76991a59ce467353e26d65083dd54f91a59420f6553e46965083dd763d3e5
  | 4, 1, 12 => 0x941dc6453e46965083df55851a59420f6993e47967a941a66293e599a0f6993e46966d8f1a64cd1a59420f4f91a1cd67a941a64f51a5942276993e445650889a64f91a59424a6993e46965083d944f91a59420f6893e46967a9b5a656cca59620f6993e469670941a64f91a5
  | 4, 1, 13 => 0x9420f7d57c54167a819a14f91a59420f75d603296508dda64f9115941a663d293cd6508a1a64f91a59420f7096032967a941a64e51a59ea507d56426d65083df5538ca59ea507197426d65075dd34f91a59ea066993e44965083df55411a50025083de560525083da64f8fd5
  | 4, 1, 14 => 0x9ea507c13e4696508f9a64f91a59420f7c97426d6508b9a64f91a59420f749683ad66983ddd6993e59420f7c18a4f965083da654d1a59420f6991a09565083da64ed1a59420f75d8f32965083d3e4683959ea506993e45d650881a64f91a59420f6953e46967a941a64f9195
  | 4, 1, 15 => 0x97a0f6993e46965083da64e51159420f7d52246967383dec66d1a59ea506993e459650909a64f91a5941a64e4c625d650919e06993e59420f7113e46967a941a64f91159420f7b1e069965083da65e53e59420f7d56526d65083de24f8f359ae5083df546967a9cdcd4f89b5
  | 4, 2, 0 => 0x9423d6993946965083dd74f91a59420f6d93e4696507d5914a51a59420f7093e46965083da65751a59420f6994146965083da65491a59420f6993c46967a941a65c51a59ea696993e41565083df573c9b5941a14f4ca26d65083da64f83659ce0f7ad3e4696739199b4f91a5
  | 4, 2, 1 => 0x942156993e4696506993e468f459420f4f91a16167a941a64f91b59ea506993944d6506993e4680b59ea346993e46966d9420f6998a59ea506993f469650699394449b59b60f699874696506853e4e51a59420f69943469650685393289b59ea506853e44965083da04f91a5
  | 4, 2, 2 => 0x9420e6993e46966d83da65b91a583e016993e46965083da14f91a5941a66493e46965083da64f8f959420f7b5a646967a9b5a64cd1a59420f795754f96506993e4683b59420f6cd3e46967a941a64f91859420f6993e44966d83da66293359420f7d56454165083df55351a5
  | 4, 2, 3 => 0x26d9420f7c11a59ea506993e45567a985a64f91a59ea50781a64f9650921a64f91a5
  | 5, 0, 0 => 0x98e0f6993e418c060025083dd25a09b59420f761a64f91a69420f69971468ca69a60f6993e414ca69ea50699914f91a69420f725a64f91a69420f7893e4689b69420f735be6993e69be5083da64f91a69420f6993e4682c69424e6993e3289b69420f7055d3289b69420f6993e4687769420f6993e4681269b60f6993e4cd1a6
  | 5, 0, 1 => 0x25083dc3550ca59420f6993e328a369420f6993e400ca69420f6f9a64f91a69ce0f66d3e3289b69420f6993e4bd1a69420f6993e4680169a65083da663d3e69420f7413e3289b69420f6993e328a669760f6995a4f8ca69420f6993e26c3369420f735a64f91a69420f749682cc9b69420f7d550490ca69420f6993e3f0916
  | 5, 0, 2 => 0x9ea506993e468b86002508dda64f8f35942266993e3289769420f6993e4687e69b65083df56991a69420f699712e09b69420f70d3e3288769420f699634f89b69420f70da64f8ee69ea506993e3289a69420f7e53e3289b69420f6993e4049b69420f7953e468e869420f7d5a6540ca69422683da64f91a69420f6993e49d1a6
  | 5, 0, 3 => 0x9420f6993e468a569420f6993e414f369420f6993e4d91a69420f6993e4680869420f79da63289b69ea506993e44cca69420f6993e468bf69420f6993e4681569420f6993e3dcca69423c6993e4689b6942366993e468ca69765083da64f91a69ea506993e3289969423d69929468ca69420f6553e3289b60027a9413e468295
  | 5, 0, 4 => 0x9420f6993e3288069420f698ca26c6969420f699684f91a6941d86993e4689b698e0f731a64f89b69420f6993e37cca69420f6998f3749b69420f6993e3549b69420f7d59f3289b69420f6993e4686e69420f6997c4f91a69420f699683289b69420f699544689b69ea506993e3949b69424683da64f91a69420f699604f8fc6
  | 5, 0, 5 => 0x9420f6993e4682069420f699514f8ca6942266993e4689b69620f6993e3289b69420f70da64f8fc69420f6993e44c9b69420f6993e468c469ea506996f4f89b69fe5083da64f91a69420f749914f91a69420f699774f89b69420f6999b4f91a69420f6993e468d969422983da64f91a600250799a64f91a59420f6993e328a16
  | 5, 0, 6 => 0x9422783da64f91a69420f4f8ca26c7369ea506993d3289b69420f6993e3b89b69422483da64f91a6942226993e3289b69420f69981468e8694e5083da64f91a69422383da64f91a69420f7b1cd6989b69ea506993e26c6269424a6993e3289b69420f6993e468c069b60f69933468ca69420f6893e3289b69420f70d3e328826
  | 5, 0, 7 => 0x9420f781a64f8ca69420f6993e4991a69420f7d5503289b69ee7a941a64f91a69420f699644f89b6942276993e3289769ce0f6f99b4f8ca69420f7d5613289b60025083dc14f91a59ea506993e31c9b69420f699743749b69420f6993e4680769420f699554f91a69b63c699333289b6941a663d824f91a694246735a64f89b6
  | 5, 0, 8 => 0x942286993e3289b69ea506993e4e51a69420f7c16f4f89b69ea50699393289b69ce0f66d3e468ca69420f6993e4682f69420f7413e468ca69ea506993e468dd69ea50699742b89b69422183da64f91a69420f699824f91a6942466993e4689b69424983da64f91a6941e5761a64f91a69420f7b1a64689b69ea506993e468916
  | 5, 0, 9 => 0x9420f70d4d4f8ca69420f70d9c4f8ca69420f6993b3289b69420f6993e468416942266993e3288969420f6993e4c51a69420f6993e3b09b69420f6993e4686169420f4f8ca26c3969420f6993e4690869420f70d3e328846942206993e3289b69420f6953e3289b69420f699814689b69ea066853e3289b69423783da64f91a6
  | 5, 0, 10 => 0x9420f69960468dd69423e6993e3289b69ea50699604f91a69420f7d5644909b60027a819a64f91a59422e6993e3289b69565083da64f91a60020f6993e1240c59420f7413e2e09b69a65083de56993e69ea506993e4911a69420f699533289b69420f698ca26c2569420f6993e3f09b69420f699603287d69420f6993e4685f6
  | 5, 0, 11 => 0x9420f6993e4289b69420f7053e41c9b69420f7d5a65909b698a5083da64f91a694a5083da64f91a69420f719a65d09b69420f6993e468ff69420f6993e4687a69ea506993e3189b69420f6998f468dd69420f6995b4f8ca69ea506998f4f91a69420f69968468ca69ea507c13e3289b69420f6993e3289669420f6998a5bd3e6
  | 5, 0, 12 => 0x9420f7d5223289b69ce0f7b19b3289b69420f6993e468ee69420f6993e468ab60025083da662d1a59ea5083da64f91a69ea50819a64f91a69420f7113e3289b69420f6993e4681b69420f699844f91a69ea5070da64f91a69ae5083df53289b69420f6993e3288d69420f699393189b6941a66093e4689b69420f7493e3a09b6
  | 5, 0, 13 => 0x9420f6995e4f8ca69420f699644f91a69420f69939328976942276993e3288969ea506993e468e869725083da64f91a69420f6993e4682e69a65083da64f91a69ce0f7ad3e3289b69420f6995b4a4ca69420f69974468dd69ce4666d3e3289b69ea506993e3289769ea50699744f91a69420f6993e468b1697a0f6993e3289b6
  | 5, 0, 14 => 0x9420f6995d4f91a6941f5645293289b69420f6993e4687869420f7093e3289b69420f6993e4688869420f699543b89b69420f6995d3289b69420f6993e4685d69420f6993e4688669420f6997430c9b69420f699413289b69420f7c1a64f91a69420f699523289b69760f6993e3289169ea50699713289b69420f6993e3288b6
  | 5, 0, 15 => 0x9420f7d5d25d09b69fa7a941a64f91a69420f6997c5913e69420f6993e468cd69420f6998a4f89b69ea5069939468ca69420f6993e3c0ca69ea50735a64f89b69420f7dda64f8ca69423d699393289b69420f6993e4681669420f75d3e3289b60025083db7580ca59420f6d93e3289b60025083da64f84959420f6993e468e76
  | 5, 1, 0 => 0x20f6993e4680c59420f699764f8ca69420f6993e3049b69420f6993e3189769420f7b1a666d1a69420f6993e468fc69ea506993e4689b69ea506993e46849698e0f6993e3009b60025091d914f91a5941a14f9393289b69420f6993e3ec9b69420f749a64f91a69b65083da65bc9b69420f6993e4687d697e5083da65d09b6
  | 5, 1, 1 => 0x9420f6993e4687669420f6993e3389b69ea508bda64f91a69424183da64f91a69420f6993e4683f69b60f6996f4cc9b69420f70d543288469421783da64f91a69420f699394689b69420f7ada64f91a69420f6e5a64f8ca69ea506993f3289b60027a941a64f91259422e6993e468ca6942466999b4f91a69420f6993e328516
  | 5, 1, 2 => 0x9420f6993e4680569ea6d941a64f91a69420f72da64f91a69420f7493e468e8698e5083da64f90669423c6995b4f8ca60027a941a14f91a59420f7d54d3289b69ea506993e3289c69ea506993e468c669420f6993e3409b69ea5091da64f91a69ea50699504f8ca69420f4f8ca26c5869420f6993e4685b6941a64f8ca26c0b6
  | 5, 1, 3 => 0x9420f7c13e4689b69ea50795a64f91a69420f6993e48d1a69420f6993e4681e69ea506993e444ca69ea506993e3249b600251941a64f91a59423d83da64f91a69420f6993e4682a6941a64f8ca26c3b69420f6cd3e3289b69420f6993e4680c69ea506993e4680069760f6993e4690569422e6993e2e09b6002504f91a0a4185
  | 5, 1, 4 => 0x9420f779a64f8ca60025083db74f91a50025083de54f8e859420e6993e3289b69420f6993e3309b69b60f6996e3289b69420f6993e4a11a69420f6993e26c6569420f6993e4684869420f6993e3b49b69422783da64f8fc69420f6853e3289b6941a66493e3289b69420f6993e4811a69420f7b5a63289b69ea6d699333289b6
  | 5, 1, 5 => 0x9ea507413e3289b69423683da64f91a69420f6993e4685769b65083da663d1a69420f75d3e468ca6942136993e3289b60025083da64f91a59b65083df03289b69423d83da64a51a69765083da6574ca69420f6993e4449b69b65083da65811a69ea616993e3289b69420f6995d468ca6941a64f929468f36942486993e3289b6
  | 5, 1, 6 => 0x9420f6993e3283169420f70d3e3289569420f6993e4680669420f7fda64f91a69420f6593e3289b69420f6993e32c9b69420f831a64f91a69420f6998a4f91a69421083da64f91a6941a64f8ca26c5a69420f6993e4689769420f6993e4682b69422b83da64f91a69ea7366d3e3289b69420f6993e468b369ea5083da64f9136
  | 5, 1, 7 => 0x9420f7493e3109b6976266993e3289160025083dc64f91a59ea5d941a64f91a69420f6999d4f91a60025083da61243d59420f7a9a64f91a69420f6993e468ad698e0f6993e468c060025083da65f13e59ea5b6993e3289b69420f749684f89b69b60f7c1333289b69420f6993e4681369420f699714689b69a60f6993e4149b6
  | 5, 1, 8 => 0x25083df54911a59720f6993e3289169ea50699683289b69ce5083df54f91a69424b83da64f91a6941a64f91a3280b69423f83da64f91a69aa0f6993e3289b69420f6993e40cca69420f6993e3889b69420f699603288769420f70d544f8ca6942266995d3289b69420f6993e3285369b65083da65d11a69420f6999f4f91a6
  | 5, 1, 9 => 0x9ce5083dbe4f8ca69fe7a941a64f91a6942366993e4689b69ea506999b4f91a69423583da64f91a69420f6993e448ca69b60f6995a3289b60020f6991a0f40c5942476853e3289b69423d699294689b69ce0f6999b4f91a69420f741a64f91a69420f6993e4cd1a69420f699474f91a69420f6993e4711a69420f6993e47d1a6
  | 5, 1, 10 => 0x9420f699744989b69420f6993e41c9b69420f699614f91a696a0f6993e3289b69ea506893e3289b69760f6f5a64f8ca69420f6993e2e89b69820f6993e3289b69420f6993e4684469420f6993e4681c69423a83da64f91a69420f71da64f91a69ea506993e44c9b69420f6993e468b660025083de24f91a5941a64f8ca2e49b6
  | 5, 1, 11 => 0x9420f6993e469116002506993e4680059420f6993e4681469ea50699644f89b69420f7493e3acb369420f6994e4f8ca69420f699994f91a69420f699334a51a6941e66993e3289b69420f6993e468c269ea5089da64f91a69420f6853e468ca69420f6993e3284f69ea506993e3b89b69420f699504f91a69ea506993e468c06
  | 5, 1, 12 => 0x9420f7e9a64f91a6002508f1a64f91a59420f699733289b69420f6993e4683569420f6993e4681169420f6993e4681869420f699443289b69b60f699334689b69f65083da64f91a69420f6997c5413e6941e670d3e3289b69420f741713289b69420f6993e468d869420f6993e4682969420f6993e418ca6942406993e3289b6
  | 5, 1, 13 => 0x9420f781a64f89b69ea506993b3289b69ea446993e3289b60025083da65511a59420f749683289b69ea5070d3e3288469a60f6993e4690569ea506953e3289b69420f6993e4687b69420f6bda64f91a69ea508dda64f91a69ce0f7359b4f89b69420f6996f56d3e69420f7053e3289b6942276993e3ccca69420f6993e468896
  | 5, 1, 14 => 0x9420f6998b4690569420f6ed3e3289b69420f6993e3acca60025083da64f91359ce0f66d3e4689b69420f7413e4689b69423383da64f91a69420f6993e3209b6941f5799243289b69ea516993e3289b69420f6993e4688769ea506993e3f09b60025083da64683d500250761a64f91a59420f6e1a64f91a60025083da663cdd5
  | 5, 1, 15 => 0x9ea50699393189b69420f699594f91a6942466853e3289b69420f6993e3e0ca69420f6998f4f8f369420f7493e2c49b69ce5083dec3289b6941f5799a64f91a6941a66453e468f369ea506995b4f8ca69420f699654f89b6942376993e3ccca696e5083dc34f8ca69ae5083da64f91a69420f6993e44c97600250899a64f91a5
  | 5, 2, 0 => 0x9420f699684689b600250919a64f91a59765083da64f90769420f73da64f89b60025083dec6991a59fe506853e3289b69420f6993e4690769420f6b13e3289b69420f699704f89b69420f6993e384ca69420f6c5a64f91a60025083df5540ca59420f69971468c069ea066993e3289b69420f6993e4891a69423c6993e4cd1a6
  | 5, 2, 1 => 0x9421e6993e3289b60025083da66051a59ea5d6993e3289169ea50699393289769422c83da64f91a69420f6993e4680d69422e6993e3189b69420f6993e4680269420f6993e4688e69ea69941a64f91a6941a66453e4a51a6941e66993e468ca69420f6993e4688269ca5083da64f91a69ea5083da64e51a69420f6996b4f91a6
  | 5, 2, 2 => 0x9420f6998b4f91a6941a64f92a3289b69421983da64f91a69420f6993e468aa69420f781cd6993e60027a941a64f84959420f6993e3288c69420f6998b3289b69420f6993e4682469420f7d5253289b69420f7193e384ca69420f6993e4349b69ea506995d3289b69420f68d3e3289b69420f7c15b4f8ca69420f6995d468916
  | 5, 2, 3 => 0x9420f781a64f91a69420f6993e418b869d65083da64f91a69420f6993e4685c69ea596993e3289b69ea50749a64f91a69765083dc14f8ca6942266993e41c9b69420f7053e468ca69420f6993e2f09b69420f6993e33c9b69420f75d3e468dd69420f698ca26c5569422e83da64f91a69420f6993e4681769420f781be6993e6
  | 5, 2, 4 => 0x9ea5083da64f91169420f6994d4f91a69420f6999c4f91a69420f7d5914f91a6941f46993e3289b69ea50699394689b600250699824f91a50027a6993e4680c59ea506993e3189769420f6dd604f8ca69ea5f6993e3289b695e5083da64f91a69420f6993e4688469424583da64f91a69422e699713289b69ea636993e3009b6
  | 5, 2, 5 => 0x9ea066993e468ca69420f6993e3289f69420f6993e4685e69420f6993e4682269420f781a666d3e69420f6993e26c666942267053e3289b69420f75da64f91a69420f6f9914f8ca69420f6993e3a4ca6942476453e3289b69420f6993e3489b69420f70d3e4688469420f6a93e3289b69420f6993e4686a69420f699645413e6
  | 5, 2, 6 => 0x9ea506853e3289b69420f7493e2cc9b69420f6995b4f91a69420f795a64f8f369420f6993e3285269420f6993e4680a69420f6993e4690569ea508f5a64f91a69420f699564f8ca69420f6993e3a8ca6941a6685393289b69420f6996a4f89b69421d83da64f91a69ea506993e4680c69422e6993e4689b69420f6993e26c646
  | 5, 2, 7 => 0x9420f7499d4f89b69ea506993e4449b69420f6993e4683869420f6993e2bc9b69420f6993e3c49b69420f6993e4681069420f6993e4689e69965083da64f91a69420f685393289b69ba5083da64f91a60025083da66293e598e5083da64f91a69420f7153e3289b69420f6993e430ca69525083da64f91a69420f7413e468c06
  | 5, 2, 8 => 0x9ea506993e32c9b60025083da64e51a50025083df55909b59420f699874f91a60025083dc65d09b59ea506993e4689769ea506993e468b369420f6993e4682669420f6993e468936942386993e3289b69b65083da656cca69420f70d3e3a0ca60027a941a64f91a5941e8699293289b69420f6998b468ca69422f6993e3cc9b6
  | 5, 2, 9 => 0x9420f6995d4689b69b60f6995b4ccca69420f6993e4687169420f7c53e3289b69420f739a64f89b69420f6993e4680469420f7d5c3580ca69420f821a64f91a69760f6993e4689169420f6dd603287f6941f66993e3289b698e0f699713009b6942276993e4688969420f771a64f91a69420f6993e4680b69420f6dd3e3289b6
  | 5, 2, 10 => 0x9420f699742d89b69420f7b1913289b69420f6998a4f93369420f7493e2d89b69420f6994f4f8ca6942116993e3289b69420f721a64f89b69420f75d3e4689b69420f6853e3189b69420f699603287f69420f6993e4687069420f6993e468f369ce5083da64f91a69420f7893e4690569420f699a14f91a69420f6993e3289b6
  | 5, 2, 11 => 0x9420f6993e468ae69420f6993e3281f69420f6993e38c9b69420f6993e4682d60025083df04f91a59420f69954468846942476453e468ca69422f6993e3e0b869ce5083dc34f91a69420f4f8ca26c6069420f6fda64f8ca6942466453e3289b69420f6993e4681d69422e7413e3289b69420f749614f89b69420f6993e328926
  | 5, 2, 12 => 0x9420f6992b3289b69420f749a65a09b69420f6996e4f91a69420f6993e3289869421483da64f91a69422583da64f91a69420f6993e4a51a69420f6853e3289769420f699603289469420f6993e4c91a69ea506993e448ca69420f6996d4f91a69de5083da64f91a69420f6993e424ca69420f7193e3289b69ea506993e4cd1a6
  | 5, 2, 13 => 0x9420f7293e3289b69420f7d53e4911a69420f6995d3288969ea506853e468ca69420f6993e4686f69ea506993e3284f69420f7493e468b369420f6993e468ac69420f6993e3288569420f7d5243289b60025083da64f9115941a64f91a26c0b69ea506993e41c9b69420f699754f91a69420f698ca26c5669ea246993e3289b6
  | 5, 2, 14 => 0x9ea506993e418ca69ea506993e4691169420f69960494ca60025083da65c51a59420f7d5a64f91a60026983da64f90559420f6993e26c2169420f6993a3289b69420f69d3e3289b69ce5083dcd4f89b69420f6993e4489b69420f7893e3289b69420f6993e4d51a69420f6993e4684e69420f70da6550ca69420f7193e468ae6
  | 5, 2, 15 => 0x9420f7053e4689169420f6f9a64f8ca69420f6dd3e4687f69420f6853e4689b69420f6993e468be69ea506993e4681869420f769a64f91a69420f699464f91a69420f6993e468a969420f7c13e4cd1a69f67a941a64f91a69422f6993e468f369423983da64f91a69ea506993e4682969420f6c93e3289b69420f70d3e3b8846
  | 5, 3, 0 => 0x9ea506993e4687b69420f6dd3e468ca69420f699404f91a69420f6996c3289b69420f699454f91a69420f7953e3a0ca69420f7d5373289b69420f6993e4688f69420f6993e380ca69ea507053e3289b69420f6993e448c669420f7d5c34f91a69420f6995c4f8ca69422e6993e468c069420f6993e4687469ea506993e468896
  | 5, 3, 1 => 0x9423c6993e3289b6002508f5a64a51a59420f6993e4689569420f7d5a64a51a60027a941a64683d59420f6993e468ca69a65083da64f90569f2506993e3189b69420f6993e468546941e6699603289b69420f6993e4685969420f825a64f91a698e0f6993e4149b69423783da64f8f369420f6993e4687f69e65083da64f91a6
  | 5, 3, 2 => 0x9420f6993e4689469420f699543289b69ea506993e44c9769420f6993e4683269f25083da64f91a69420f6d1a64f91a69ea506993e3acca69420f6995a4f91a60027a941a64f91359420f6993e468d46002508d9a64f91a5002506993e1241859420f6a53e3289b69420f699744f8f869ea506993e3209b698e0f7413e3009b6
  | 5, 3, 3 => 0x941e6699743289b69420f705a64f91a69420f6993e4683d6941a6645393289b69ce5083de54f91a69420f7193e468ca69420f6998f4f8dd69420f799a64f91a69420f6993e3149b60025083d3e124295941e67493e3289b69ea506993e3e0ca69420f699744f8e16941d86993e3289b69420f699544f91a69420f6997c4f8ca6
  | 5, 3, 4 => 0x9420f69974384ae69420f7d524468ca69423483da64f91a69ea06699393289b69420f6993e4680f69420f6993e4109b69ea506993e384ca6942266993e3289b69420f6993e4684b69423c699293289b6001a64f91a0600c59420f815a64f91a69420f6994b3289b69420f699604d0ca69420f70d543289b69420f6993e4680e6
  | 5, 3, 5 => 0x25083de06993e595a5083da64f91a69420f7d5504f8ca69ea5068d3e3289b69420f7b1a63289b69422f83da64f8f86941a64f8ca26c2769420f69971418ca69420f699604f8e569420f7893e468ca69420f6993e4683e60020f4f91a0a40c59420f6993e4951a69420f6992d3289b60026d83da64cd1a5942376993e3cc9b6
  | 5, 3, 6 => 0x9420f699914f91a69420f699813289b69420f4f8ca26c6b69ea066993e3189b69420f6993e4683c60027383d9b4f91a5941e66993e4689b60025083dd04f91a59b65083da64cd1a69420f6993e4684669420f6993e4684f69420f775a64f91a6942166993e3289b69420f7453e3289b6942466993e3289b69420f7b1a64f91a6
  | 5, 3, 7 => 0x9420f70d914f91a69420f6993e4683a69423c6993e468ca69865083da64f91a69ea506993e4688469420f6993e468da69420f6993e4690669422f6993e2e09b69420f64d3e3289b69420f6993e26c6369420f7d5e54f91a69420f699814f91a69ea506993e4685c698e0f6996e4f89b6942276993e3f089698e0f6993e469056
  | 5, 3, 8 => 0x9420f6993e468b860025083da65a11a5941d86993e468ca69420f6998f374ca69420f69954468ca69ea066993e3289769420f69960374ca69ce5083d9b4f91a69420f6993e3289a69420f6993e4690269420f7f1a64f89b69420f7053e4689b6942276993e468f369420f6993e4c11a6002506993e4681859ea0f819a64f91a6
  | 5, 3, 9 => 0x9420f6998a56d3e69420f6993e4681a69420f6dd3e3949b6941a66093e3289b69420f6993e46881696e5083da64f91a69420f6993e3289d69420f69968468b369420f6993e3289969421f83da64f91a69420f6e9a64f91a69420f699624f89b69420f6993e41c8960025083d3e4682959420f699984f91a69420f6993e4d11a6
  | 5, 3, 10 => 0x9420f699603947f69420f6dda6580ca6942376993e468f369420f6993e3949b69420f81da64f91a69420f699423289b69420f6993e4684a6942266993e468ca69ea506993e4690569420f6993e468eb69420f6993e468a269420f6993e4687c698e2e6993e3009b69420f6993e44cca69420f6993e3909b69420f6994a3289b6
  | 5, 3, 11 => 0x9420f7b1a6468ca69420f7053e3288969ea066993e4689b69420f6993e26c3469420f6996f4f89b69760f6995d3289169ea50685393289b69420f6993e4684c69ea63941a64f91a6942466f9a64f8ca69420f6993e468f869420f6993e468b769ea507493e2cc9b698e5083da65c49b69420f735914f89b69420f7b1be698ca6
  | 5, 3, 12 => 0x27a941a64e51a59420f6993e4684069420f699494f91a69420f699673289b69420f6999e4f91a69420f699864f91a69420f6993d3289b69420f7413e418ca69420f6993e26c6269420f6993e4689069e2506993e3289b6942466993e468ca69420f6993e468e169420f699663289b69420f699904f91a694247699914f91a6
  | 5, 3, 13 => 0x98a0f6993e3009b69420f795a663d3e69420f6a1a64f91a69422f6993e468b869420f6993e4688369420f6993e3285069424783d914f91a69ee5083da64f91a69420f6993e4686c69420f699583289b69420f7b9a63289b69420f69981468ca69420f6993e3283069ea506dd3e3289b69420f6993e31c9b69420f6993e468096
  | 5, 3, 14 => 0x9ea5083da64f91269420f699742b89b69420f699894f89b69ea506853e3189b69ea50699603287f69ee506993e3289769ea506993e468f369420f6998b4689b69ea73941a64f91a69420f6993e3e0c069ea50699a14f91a6941ea6453e3289b69b25083da64f91a69ea506993e3289b69420f6993e4689169420f6996f4a49b6
  | 5, 3, 15 => 0x9ea506993e468ae69ea5083da14f91a69420f795914f91a69420f77da64f89b69b20f699333289b69420f6b5a64f91a69420f6993e4e51a69420f7a1a64f91a69420f6f1a64f91a6002508b9a64f91a59420f7d5644f89b69420f6993e468e669420f719744f89b69420f7d5263289b69420f699393289b69420f6993e468dd6
  | 5, 4, 0 => 0x9760f6993e414ca69420f795a64f8e86002506991a0f41859ea506853e3289769420f699694f91a69ea3a6993e3289b69420f719742b89b69420f6993e4911a6941a66093e468ca69420f6992e3289b69420f829a64f91a69424483da64f91a69420f6dd603289b69420f699742b09b69ea507193e3289b69424f83da64f91a6
  | 5, 4, 1 => 0x9420f6993e468e569420f6993e4687969c65083da64f91a69420f699604f91a6942467b1a63289b69420f6993e468b069420f6c1a64f91a69423b83da64f91a69420f699484f91a69ea506993e3289869420f7f5a63289b69420f699744d49b69665083da6580ca69ea506993e4a51a69420f6dda64f91a69465083da64f91a6
  | 5, 4, 2 => 0x9420f6993e468db69420f6993e2ec9b69b60f7ada63289b69420f6993e4851a69420f6997c4f92469fa50699393289b60025083d1a0f42959ea506993e4686f69420f6993e3189b6001a64f91a0300b5942476453e4689b69420f6998f4f91a69ea507d5243289b69ce0f7313e3289b69420f7c13e3289b60027a941a64f9115
  | 5, 4, 3 => 0x9420f6993e4dd1a69423c6996f4f89b69420f699724f89b69420f6993e468f269ea507d5a64f91a69420f6d53e3289b698e5083dd04f89b69420f6993e468b569ea506993a3289b69420f70da64f91a69ea5069d3e3289b69420f7c93e3289b69420f6996f4f91a69ea506993e4489b69420f699683acca69ca0f66d3e3289b6
  | 5, 4, 4 => 0x9420f6993e468bd69ea506853e4689b69420f7c1293289b69420f6b9a64f91a60025083dd74f91a59420f6993e468ef69420f6993e4690b69420f699604a51a69a25083da64f91a69420f719a64f91a6942366993e4690569420f6993e4686260025083da65751a59421a6993e3289b69ce5083dd24f91a69420f819a64f91a6
  | 5, 4, 5 => 0x9420f7d5a64911a6941a64f8ca26c6d600250685393289b59420f699713289b69ea506993e4687f69420f6993e468e869ea506993e448c669420f6998a4f8ca69420f6998f4a51a6941a64f91a0300b69420f6993e2d09b69420f6993e32897699e5083da64f91a69420f699744f91a69420f701a64f8ca69ea506f9a64f8ca6
  | 5, 4, 6 => 0x9424383da64f91a69420f735a64f89b69420f7d5643289b69422e6993e418ca69420f7d5a65811a69420f698ca26c6869420f719743289b69420f6993e378ca69423183da64f91a69420f66d914f91a69420f70d3e468e869420f69974468ae69420f6993e468dc69420f731a64f91a69ea506993e468ca69420f699714f91a6
  | 5, 4, 7 => 0x9420f6dd3e4689b69420f6993e468c369fa5083da64f91a69f27a941a64f91a69423c699393289b69420f7953e3a09b69420f699744a51a69421b83da64f91a69420f7d5a663d1a69ea6b6993e3289b69420f6993e468b269420f6993e4680369420f69939468ca69420f7f93e3289b69420f789a64f91a69420f6995f3289b6
  | 5, 4, 8 => 0x9420f699604687f69420f749a64f8eb69422a6993e3289b69420f699974f91a69423d699293289b69ea506993e4683d69420f6993e4689b69420f6993e328a069420f6993e4684969665083da64f91a69ce0f6f53e3289b69422f6993e3189b6002506993e4680b59420f7a53e3289b69420f6993e4687269ea50699543289b6
  | 5, 4, 9 => 0x9420f6993e468676941a64f8ca26c8a6941a14f9293289b69420f7c13e468ca69420f7d5a65d11a69420f749a64f8f869420f6995d41c9b69422f83da64f91a697e5083da64f91a6942266993e4689169420f7d5d24f91a69760f6993e41c9169420f6993f3289b60025083da64f9125942366993e3289b69423d6993e4a51a6
  | 5, 4, 10 => 0x9420f699884f8ca69b65083da64f91a69420f7193e4689b60025083da14f91a59420f6993e3289c69ea2c6993e3289b69420f6999a4f91a69421c6993e3289b69423c7c13e3289b69420f6997c4f89b69420f6993e468c669424783da64f91a69420f699504f8ca69420f7e1a63289b69420f6993e468d169424d83da64f91a6
  | 5, 4, 11 => 0x9420f7d5244689b69865083dd24f89b6941fb6993e3289b69420f6f5a64f91a69b60f699333289b69420f6994c4f91a69420f795a64f91a69420f699574f91a69420f6993e4682869420f6993e444ca69ea507b1a63289b69420f6993e4681969420f6993e3249b69d25083da64f91a69422d83da64f91a69420f6993e468006
  | 5, 4, 12 => 0x9760f7053e3289169423c83da64f91a6
  | 6, 0, 0 => 0x9420f6993e418ca26de7a941a64f8ca26c5c79420f6993e468ca1fde5083da66453e3289b79420f6993e3289b0f1c009ce0f66d3e3289b60025083dd04f8ca26da6d9420f699333289b79420f6993e3289b13de5083dec6993e3289b795a5083da64f8ca26de5083df56993e468ca79420f6993e3289b0f9c0083d3e3289b0a40c69420f6993e494ca26de5083da64f9334689b7
  | 6, 0, 1 => 0x9420f6993e328b826dc009420f699683289b60025083da64f86f171a5083da64f91a26c7b79ce5083d9b4f8ca26de5083da64f9303289b79420f6993e4689b225c00941a64f8ca26c1869ea0f819a64f8ca26de5083dc36453e3289b79420f6993e3289b0e9e5083da64f91a26c1870025d9420f6993e469a619420f6993e3289b79ea506993e3289b211e5083da64f91a26c297
  | 6, 0, 2 => 0x98e5083da65d13e26de5083da64f8eb3289b79420f6993e328a226de5083da64f8ca26c7c70025083da666d3e469a5083da64f8ca26c1a79420f6993e3289b205e5b9420f6993e3289b79420f69968328b326de5087e0f6993e3289b70025083da64689b0f5a5083da64f91a3283d79420f6e9a64f8ca26dc009420f4f8ca26c2969420f699984f8ca26de5083da64f9343289b7
  | 6, 0, 3 => 0x27a941a64e4ca26da5083da64f8ca26c4079420f699494f8ca26de5083dc3699604f8ca79420f6993e3289b241e5083da64f8e13289b79420f699904f8ca26de5091da66453e3289b70025083da65913e26da7a98e506993e3289b70025089e0f6993e4698009420f6993e3b89b69420f6993e3e0ca26de5083da64f8ca2dc9b70025083da64f91a301a5083e076993e3289b7
  | 6, 0, 4 => 0x25083da64f8fc26da7a9ce506993e3289b79ea50699a14f8ca26de6c9420f6993e3289b79420f749a64f8b326de5083da64f8ca26c9179420f6a1a64f8ca26de508bda64f8ca2e09b79420f6993e3289b20dc009420f70d3e3288469424783d914f8ca26de7b9420f6993e3289b79420f6993e3289b1b1c009423783da64f91a69420f699914f91a329e5083da64f8ca26c097
  | 6, 0, 5 => 0x9420f6993e26c6f189c009ea506993e3189b69ea506993e328ae26dc009420f6995b4f8ca60025083d3e468ca0a5a5083da64f91a328b879ea5083da14f8ca26de5083da64f91a26c5c79420f6b5a64f8ca26de5083da64f9393289b79420f7a1a64f8ca26de5083dbc6993e3289b7002508b9a64f8ca26da5083da65d13e2b89b7002506993e468ca061a5083da64f8dd3289b7
  | 6, 0, 6 => 0x9420f699604f8ca26de5083da64f8ca2c09b79420f6c1a64f8ca26de508ee0f6993e3289b79420f699484f8ca26de7a941a64f9293289b79420f6993e3949b1fde5083db76993e3289b79465083da64f8ca26dc00941a63289b0f41869420f699694f8ca26de5083da64f9243289b79420f6993e4689b211e5083e0a6993e3289b79424483da64f8ca26de5093e0f6993e3289b7
  | 6, 0, 7 => 0x25089da64f8ca225a5083da64f8ca2d49b79420f70da64f8ca26de5083da65bd3e3289b7002699420f6993e46980083da64f8ca1bc0c60027a941a64f8ca25d8009420f3289b0f42969ea506993e3289b1bdc006993e3289b0300b69420f6998f4f8ca26dc009420f6993e1704f60027a9420f6993e469a5083da64f906328c079420f6993e394ca26de5083da64f8ca26c797
  | 6, 0, 8 => 0x941a64f8ca26c0c02de5083da65d13e3289b79420f6993e328bd26de5083dae6993e3289b7000009420f6993e12565083da656d3e4ccca79420f699604a4ca26de5083dc66993e3289b79420f6993e3289b189c009420f6995d3289b69ce5083dd24f8ca26de5083e066993e3289b79420f6993e4dcca26de5083da64f91a4149b70025d83da64f8ca245a7a941f56993e3289b7
  | 6, 0, 9 => 0x83da64f91a03165083df5699603289b79420f66d914f8ca26de5083da64f91a374ca79420f69974328ae26dc009ea506993e4689b60026383da64f8c026da5083dcc6993e3289b79765083da64f8ca245e5083da64f91a3289179420f699714f8ca26de5083df5699243289b70025083dd26993e469a7a941a64f8ca26c7f79420f6993e3a0ca26de639420f6993e4689b7
  | 6, 0, 10 => 0x9420f699974f8ca26de5083da64f91a3cc9b79ce5083da64f91a26de7a941a64f8ca26c3d79420f6993e3289b125c009420f6993e3286f69665083da64f8ca26dc00941a64f8ca26c0b69420f6993e3289b1c9e5083da64f8ca30c9b79fa5083da64f8ca26de7c9ea506993e3289b79420f699744a4ca26de5086e0f6993e3289b79420f6993e328b226de5083da64f8fc26c897
  | 6, 0, 11 => 0x9420f6993e344ca26de5083da663d3e468ca79420f6993e3289b19de5d9420f699604f8ca79420f7d5a65d0ca26de5083da65813e468ca7002508f60f6993e469a508be0f6993e3289b70025083da64f91a031a5f9420f6993e3289b7942266993e3289b245e5083df57493e3289b798e5083da64f8c026de508f5a64f9293289b79420f699603289b1fde5083da64f924468ca7
  | 6, 0, 12 => 0x9420f699574f8ca26de5083da64f8ca26c2879420f819a64f91a329e5083da64f8ca26c1979d25083da64f8ca26de5d9420f70da64f8ca79420f6993e4a51a26de508b60f6993e3289b79420f6993e3289b001e5083dc36993e468ca79b65083da64f8ca26dc009420f6853e3289b69420f6993e468ae26de5083da66693e3289b79420f6993e328c626de5091e0f6993e3289b7
  | 6, 0, 13 => 0x9ea50699914f8ca26de5083dc96993e3289b79be5083da64f8ca26de5083da64f91a3a0ca70025083da64f91a2cda5083da64f8ee26c8479420f699744f91a329e5083da64f8ca26c7779420f6993e4689b1bde5083da64f8ca26c1279b60f6993e4ccca26dc000025083da64f91a59423c83da64f8ca26de5083dbd6993e3289b79420f6994c4f8ca26de5083de56993e3289b7
  | 6, 0, 14 => 0x25083da64f933469a5083da64f91a3289b70020f6993e26c5c031a5083da64f91a3284970027a9413e3289b0a5a7a941a64f8ca2e09b79420f6993e3289b1f9e6d9420f7d5a63289b79420f6993e4689b1fde5089a0f6993e3289b79420f6f9a64f8ca26de5083da64f92f3289b79420f6993e3289b005e5083da65d13e2e09b79420f735a64f8ca26de5083df56993e4689b7
  | 6, 0, 15 => 0x9422983da64f8ca26dc00941e66993e3289b69b65083da64f91a329e5083da64f91a26c3d70025083da64f8ca13da5083da65a13e3289b70025083da63286f0f5a5083da64f8ca26c6e79424783da64f91a329c009420f6993e41c9b69424683da64f8ca26de5083da64f8ca2949b79422f83da64f91a329e5083da64f8ca2fc9b79420f6993e3289b055e5d9420f6993e3289b7
  | 6, 1, 0 => 0x25083da64f8aa26da508920f6993e3289b794e5083da64f8ca26de5088e0f6993e3289b798e5083dd26993e26de5083da64f8ca3009b70025083da64f91a0a5a5083de56993e468ca70025083da64f906329a5083da64f8ca26c2079422f83da64f8b826de5083da64f8ca3109b79fe5083da64f8ca26de5083dd26453e3289b79420f6999b4f8ca26de5083da64f8d93289b7
  | 6, 1, 1 => 0x9ea506993e4e4ca26de5083da64f8ca26c2f7000009420f6991a0f56508860f6993e3289b79424983da64f8ca26de7a941a64f8ca26c9170025083da64f89b171a5083da64f9263289b70025083da64f91a1eda7b9ea506993e3289b70025083dc14f8ca26d8009420f6993e4688969420f6993e3289b01de5083da65553e3289b70025083da64f91a061a5089e0f6993e3289b7
  | 6, 1, 2 => 0x9420f6993e3289b1e9c009420f6993e384ca69ea50699604f8ca26de5083dbe6999b4f8ca70027a819a64f8ca26d800941a64f91a26c1869565083da64f8ca26de7a941a64f9243289b79765083da64f91a329c009420f6993e3e0ca69420f6993e3289b17de5083da64f8ca26c6179420f6993e3acca2cde5083da66453e4689b79423783da64f8ca26dc009420f6993e3acca6
  | 6, 1, 3 => 0x9420f6993e3289b0b9e699420f6993e3289b79ea50699744f8ca26de5083da64f8ca2c49b79422783da64f91a329e5083da64f8ee3289b79420f6993e328ab26de5083da64f91a328c079ea5083da64f8ca26de7a942066993e3289b79ea5070da64f8ca26de5083da666d3e468ca798a5083da64f8ca26de529420f6993e3289b70025083d3e4689b0a5a5083da64f91a2e09b7
  | 6, 1, 4 => 0x9fa7a941a64f8ca26de508de0f6993e468ca79420f6993e334ca26dc009420f6993e4688469420f6993e3289b059c009420f6993e1bc6269420f6995d4f8ca26de5083da64f8ca26c7879420f6993e300b826de5083da64f8ca26c8879420f6993e3289b175e5083da64f8ca26c8670025083da64f91a171a5083df06993e3289b79420f699644f8ca26de5c9420f6993e3289b7
  | 6, 1, 5 => 0x9ea508bda64f8ca26de509060f6993e3289b79420f6993e3289b0fde5085e0f6993e3289b79420f7ada64f8ca26de50919a666d3e3289b70020f6993e3289b031a5083da64f91a3749b79420f7b1a666cca26de5083da64f8fc3289b70027a941a64f8ca1bda5083da64f91a26c9170025091d914f8ca26d8009420f6989b1703d69420f749a64f8ca26de5083da64f8ca26c7d7
  | 6, 1, 6 => 0x9420f6993e3289b0a9e5083da64f8ca26c0c79ea506993e3289b001c0098e5083da64f91a69420f6993e4911a26dc009413e3289b0a41869420f6993e3289b015e7a9b6506993e3289b79420f72da64f8ca26dc009ea506853e3289b60025083dd24f8b326da7a941a64f8ca3189b79ea5091da64f8ca26de5083da64f8ca26c5b79420f6993e3289b1d9c009420f6993e469056
  | 6, 1, 7 => 0x9b65083da6580ca26de5083dc36993e4689b70025083db74f8ca26da5083da64f9283289b79a65083da64f91a329e5083da65413e490ca79420f6993e32891225c000027a941a64f91a59420f6998f4f91a26de5083da64f8ca1704f79420f699604f91a26de5083da64f9233289b79420f6993e3289b079e7a9420f6993e468ca700251941a64f8ca26da508f60f6993e3289b7
  | 6, 1, 8 => 0x9420f6993e468e826de5083e0c6993e3289b79421083da64f8ca26de5083da64f8ca26c9779420f6993e3289b0ade5083da65d13e4689b79422b83da64f8ca26de5083da64f8ca2cc9b70025083da6580ca1fd8009420f6993e468f36002739420f6993e469a5083da64f8ca26c5770025083da64f8ca26d8009420f6993e3284969423d83da64a4ca26de5083e066993e4689b7
  | 6, 1, 9 => 0x9b65083da65d0ca26de5083da667d3e3289b70020f6993e468ca0318009420f7193e3289b69ea5d941a64f8ca26de5083da66753e3289b70025083da64f91a2b9a5083dea6993e3289b79420f6993e328ad26de7a941a64f91a3289b798e0f6993e328c026de5083da65813e3288979420f6993e3289b04de5083da64f8ca26c0679420f749a64f91a329e5083dff6993e3289b7
  | 6, 1, 10 => 0x9420f6993e328b626de7f9ea506993e3289b79ea506999b4f8ca26dc0083da63289b0f40c69ce0f6999b4f8ca26de5083da64f91a26c4979420f741a64f8ca26de5083da64f9333289b70025083da64f91a1bd8009420f7d5243289b69ce5083df54f8ca26de5092e0f6993e3289b79420f70da64f8ca225e5083dd26993e2e09b79423f83da64f8ca26dc009420f6993e4a51a6
  | 6, 1, 11 => 0x9420f699334a4ca26de6d9420f6993e4689b70025083dbe6993e329a5083da64f8ca3089b79ea5089da64f8ca26de5091e0f6993e4689b79420f699504f8ca26de7a941a64f8ca3009b79420f699614f8ca26dc009420f7d5a64f91a69422f83da64f91a26de5083da64f8ca26c1c79423a83da64f8ca26de5083dc76993e3289b79423d83da64f91a329e5083da64f91a3280c7
  | 6, 1, 12 => 0x9420f699644f92426dc009420f699543289b69420f6993e3289b1ede5083da64f8ca26c8979420f7e9a64f8ca26dc009423c6993e3289b69420f6993e468ca2cde5083da64f8ca26c1179420f6993e3289b061e5083de56993e4689b70025083da64f91a329a5083da64f8d83289b79420f6993e3289b0a5c009ea506993e26c5c6002506993e3289b0018009420f6993e4687f6
  | 6, 1, 13 => 0x9420f70da64f8ca211e5083da65c4ca3009b79420f6993e488ca26de508f1a64f9333289b79420f699594f8ca26dc00941a64f8ca1bc1869765083da64f91a26de5083da64f933468ca7941f5799a64f8ca26de6b9420f6993e3289b700250899a64f8ca26d8009420f6993e364ca60025083da64f91a0f5a5083da64f8ca26c8770025083da63289b0f5a5083db86993e3289b7
  | 6, 1, 14 => 0x9420f6999b4f91a26de508b20f6993e3289b79420f6993e3289b035e5083da64f8ca26c0279420f6993e3289b239e50699914f9293289b79420f6993e3289b209e729420f6993e3289b79ea5083da64e4ca26de5083da65ad3e3289b70025083d3e3286f0a5800942466993e3289b60025083dec698ca26da5083da64f9073289b79420f6c5a64f8ca26de5083dcd6999b4f89b7
  | 6, 1, 15 => 0x9420f6993e468ca1edc00002506993e4681859420f6993e468ca225e5089e0f6993e4689b79422e83da64f8ca26de5083da64f8ca26c1779420f6993e468ca061e5083da64f8ca2a89b79420f6993e468c026de5083da64f8ca26c2479420f749a65d13e26dc009422f6993e2e09b69420f6993e468ca0a5e5083da64f8e1328ae79420f6995d3289b245c009420f699914f91a6
  | 6, 2, 0 => 0x9420f6993e3289b1a9e508de0f6993e4689b79420f6994d4f8ca26de5083da66713e3289b79420f7d5914f8ca26dc009e9a64f8ca26c0c695e5083da64f8ca26de5083da64f8ca26c8479424583da64f8ca26dc000025083d3e4682950025083da64f91a2e18009420f6991a3283d69ea5083da64f8c626de759420f6993e3289b79420f6993e3289b171e7a941d26993e3289b7
  | 6, 2, 1 => 0x9ba5083da64f8ca26de639420f6993e3289b79420f7413e328c026de5083da656d3e3289b70025083da64f89b189a5083da64f8ca26c0a79420f6993e414ca26de7a9423d6993e3289b70025083da65bd3e26da508760f6993e3289b79ea506993e3289b031e5089e0f6993e3288979420f6993e3289b179e7a9420f6993e3289770025083da64f8e526da5083dc34f8ca26c847
  | 6, 2, 2 => 0x9420f6996f4f93326de5083da64f8ca26c0b79a65083da64f91a26dc009420f699393289b69ea506993e3289b25de7a941a64f8ca2cc9b79420f6993e3289b099c009420f6993e468dd69420f6993e3289b24dc009420f699742b89b60027a941a64f8ca26d8009420f6993e4689169ea5083da64f91a26de5083da64f8ca26c3879420f6993e3289b041e5083da64f8ca2789b7
  | 6, 2, 3 => 0x9420f6993e3289b075c009420f6993e4911a69420f699604f8ca1fde5083da64f8ca26c7070025083da64f89b125a5083da64f8f33289b79ce5083da64f8ca26dc00941a64f89b1701869420f6993e468ca211e5083da66853e3289b79420f6993e3289b1c5e5083da64f8ca26c0479420f821a64f8ca26de5d83da64f8ca26c9179420f6993e468ca171e5089da64f8ca26c897
  | 6, 2, 4 => 0x9422583da64f8ca26de5083da64f9293289b70020f6993e4689b031a5083da64f9323289b79420f6996d4f8ca26de7a941a64f9333289b70025083da64f8c626da5083da64f8ca2b89b70025083da663d3e469a5083da64f8ca26c2d70025083df04f8ca26da5083da6550ca26c8470025083d3e26c5c0a5a739420f70d3e3289b70025083da65813e469a5083dd26993e4689b7
  | 6, 2, 5 => 0x9420f6993e4d4ca26de639420f6993e468ca70025083da64f8ca25d8009420f699744f91a69420f7193e328ae26de5083df54f9243289b79420f6993e3289b1bde5083dd24f8ca2cc9b79420f6993e3e0ca2e1e5083da64f8ca2b09b70025083e066993e469a5083da64f90726c9179420f6996e4f8ca26dc009420f70da64f91a69420f6993e46905329e508520f6993e3289b7
  | 6, 2, 6 => 0x9ea506993e3289b225e5083dc14f8ca26c9179420f6dd3e3289b1fde5083da64f8ca2f89b79ea506993e3289b061e5083da65193e3289b79420f6993e328a926dc009ea506993e468ca69420f7c13e4ccca26de508e60f6993e3289b79ea506993e3289b0a5c009420f699713289b69420f7d5a64f8ca26de508f60f6993e4689b79420f6993e4689b031c009420f6993e468e86
  | 6, 2, 7 => 0x9420f6993e468f3329e739420f6993e468ca79420f7d5a64a4ca26dc009ea50698ca26c3d69420f6993e3289b151e5083da64f8ca26c5979420f6993e3289b1fde799420f6993e3289b79ea506993e3289b1ede5083da65013e3289b79420f699454f8ca26de5083da64f8ca26c8f79420f7d5c34f8ca26de508b9a64f8ca3009b79420f6993e3289b1d1c009420f735a64f89b6
  | 6, 2, 8 => 0x25091e0f6993e4698009420f699504f8ca69420f6993e468ca2b9e5083da65513e3289b79420f6993e3289b251e5083da64f8ca26c327002508be0f6993e469a7c9420f6993e3289b79420f6d1a64f8ca26de5083da65693e3289b79420f6993e350ca26de5083da64f91a2cc9b7002508f5a64a4ca26d8009420f6993e4689b69420f6993e3289b255c009420f6993e468496
  | 6, 2, 9 => 0x9420f6993e468ca1bdc009b60f699333289b60025083de56993e4698006993e3289b0600c69420f6993e4a51a329e5083da64f8ca26c0e70026d9420f6993e469a5083dc16993e3289b79420f6993e3289b0f5e5083de66993e3289b7
  | 7, 0, 0 => 0x9420f6993e468ca26dc000025083da64f91a59b65083da64f8ca26de5091e0f6993e3289b79422f83da64f8ca26dc009420f6993e3286f69420f699744f8ca26de5083e066993e3289b79420f70da64f8ca26de5083da65813e3289b79420f6993e490ca26de5083da64f8ca26c9170025083d3e3289b0a5a5083da64f8ca2e09b7002506993e3289b061a5083da66453e3289b7
  | 7, 0, 1 => 0x9420f6993e3289b061c009420f6993e468ca69420f6993e3289b0a5e5083da64f9333289b79420f6993e328b326dc009420f6993e3289b69423d83da64f8ca26de5083da64f8ca26c0c70020f6993e3289b031a5083dd26993e3289b79ea5083da64f8ca26dc009420f6993e26c5c69422783da64f8ca26de5083da64f8ca3009b79420f6999b4f8ca26de5d9420f6993e3289b7
  | 7, 0, 2 => 0x25083da64f8ca26c3d70025083da64f91a26da5083da64f8ca26c7f79420f7d5a64f8ca26de5083da64f8ca26c6f79420f6993e4a4ca26de5083da64f8ca2b89b79ce5083da64f8ca26dc009ea506993e3289b698e5083da64f8ca26de5083da64f8ca26c8479420f6993e3289b171c009420f698ca26c3d69420f6993e3289b1ede5083da64f8ca26c897
  | 8, 0, 0 => 0x9420f6993e3289b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc7878f1800038f999b3500ff1c199932803fc0e1e1c3900ff00018102003c3fe01fc07000fff8000ffc000001ffffff
  | 0, 1 => 0xf000001810203c000001fc070f00000000ffc03ffffffffff00ffff800000003c001fffc00000f007f80fe00003fff9fbf7
  | 0, 2 => 0xf00000000000000001fffc000000007f80fe0000001f9fbf70000007878f18000001999b350f000019993283c00001e1c39
  | 0, 3 => 0xe3e666cd400038e000335ff0f1c000032bfc3c0e000039ff0f000000023fc03fe0000070fffffffffffc3c0001ffffff
  | 0, 4 => 0xf0ffff8000003c03ffe000000000f007f80fe0003c000003f80000fffe7efdc0003fe0003f70000fc7878f180003f00003c6
  | 0, 5 => 0xe38066017ffc070006402fff0038007007ffc000000400ff0ffffffffffffffffffffffff0fff8000ffffc0000000000
  | 0, 6 => 0xff807efdc0003fff9fbf70000ff807e01c0003f001e3c60000fc7878f180003f001e0060000e38066cd400038f999b35
  | 0, 7 => 0xfff0ffffffffffffffffffffffff0ff807f01ffc0000000000f0ffff8000003c3c3fe00000000f0007fff00003c00001fc00
  | 0, 8 => 0xf0ffff8000003c3fc0000000000f0007fff00003c000060400000f000180fe0003c01fe03f8000f000180023fffffe01ffff
  | 0, 9 => 0x386060c7fffffe07fc0f00f00001ff003fffffe0607ffffff007ffffffffffffffffffffff000181023fc0000000000
  | 0, 10 => 0xf0000787000003c001e03f8000f007f80fe0003c001e00380000e386660d400038e181b35000003e666cd400038f999b35
  | 0, 11 => 0xffffff8787ffffffc0fffffffffffffffffffffffc0e1e1c39ff00000000003c3fffe000000f0ff03800000003c001fffc00
  | 0, 12 => 0xf0019803200003f061e0c60000fc1818f18000071e1e3c60000fc7878f180000706060c2ffffff87ff0fc03c0001ffc00
  | 0, 13 => 0xffff1c199932bfc0000000000f0ffff8000003c3fc7000000000f0007fff00003c000666400000f001980fe0003c01fe03f8
  | 0, 14 => 0x6000c03fffc7e7e7cfb00001f9e1e3cffffffe67fccf00f00019ff003fffffe6667ffffff1c7ffffffffffffffffff
  | 0, 15 => 0x6600cc000000000000000000000000000000019800000000e06060c100000000000000000e00000000000001818000
  | 1, 0 => 0x6666cc0000381999b04000003e6660c400000199980000000000000000000000000000000e06660cd000000f981b31
  | 1, 1 => 0xe3e600cc000038f8183040000e386060c400038e0198050000e38000cd403fffe0000000000e38000000000000000000
  | 1, 2 => 0xe38000000000001999b3000000066660000000019803300000e06060c1000000e181831000000000000000038f999800
  | 1, 3 => 0xe3fe7efdc03ffffffffff0000fffe7efdc00038fffffff0000e3e666cd400038f9998000000e3e600cc000038f818304
  | 1, 4 => 0xfffe7efdc0003ff99fb37ff0fffe666ffc0003fff9fbf70000ffe666fdc3c038fffffff0000e3ffffcd400038fff9bfd
  | 1, 5 => 0x1c7818f08000001e003c000000000000000000000000000000007800003ffff8f9f9f3dfff0ffe67fcdc0003ff99fbf7
  | 1, 6 => 0x1e1e3c00000e07878c10000071e1e0c200000078780000000000000000000000000000000381e183c4
  | 1, 7 => 0xfc78780000003f1e003c00000fc6060c100003f06060c20000fc00780180003f00003c600ffff80000000003f0000000
  | 1, 8 => 0xfc6060c100003f00000000000007878f00000001e1e0000000007800f0000038181830400001c1818308000000000000
  | 1, 9 => 0xfc7ff8ff80003f1f9fbf700ffffffffffc0003fff9fbf70000fc7fffffc0003f1e1e3c60000fc78780000003f1e003c0
  | 1, 10 => 0xfff87efdc0003fff9fbf70000fff87ef1ffc3fffe1e3ff0000fffe7efdc0003ffe1e3f70f00fc7fffffc0003f1ffffc6
  | 1, 11 => 0xe3e666cd400038ff99b350000007e00fc00000000000000000000000000000001f80000fffffc79f9f3bffc3ffe1ffc7
  | 1, 12 => 0xfc7e78fd80003f1e1e3c60000fc7878f180003f1f9e3c60000e3fe66fd400038f999b35
  | 1, 13 => 0x7e7efc00003f1f9fbc60000fc7878f180003f1e1e3c60000e3fe7ecd400038f999b350000e3e666cd4000001f9f800
  | 1, 14 => 0xe3e666cd40003fe01f8070000ff8000fdc03fffe0000000000ff80000000000000000000000fc7e7efd800038ff9fbf5
  | 1, 15 => 0xfffe00fc00003ffe1fbc70000fff878fdc0003ffe1e3c60000fc7878f180003ff99fb370000ffe666fdc0003ff999b35
  | 2, 0 => 0xfc7878f1800038f999b3500000000000000003fff9fbc60000fffe7ecd40003fff9f8000000fffe78fd80003fff99bf5
  | 2, 1 => 0xe3fe7efd4000001f9fbf00000fc7e7ef1800038ff9fb350000007e7e0000003f1f9e3f60000e3fe66fd4000001f803f0
  | 2, 2 => 0xfffe7e0000003fff9e3f60000fffe66fd40003fff803f00000fff878f180003ff999b350000ff80000000003f1f9fbf6
  | 2, 3 => 0xf00ffffffffc0003fffffff70000fffffeffc03ffffffffff0000ffffffffc0003fff9fbf70000fffe7ef180003fff9fb35
  | 2, 4 => 0x7f80fc0000001fe03c00000007f80cc0000001fe00000000000000000000000000000fff0fffe7ffdffc3ffff9fbff
  | 2, 5 => 0xf006600cc0003c006600c8000f0007800e0003c00060008000f000000fe003fffe000000000f000000000000000000000
  | 2, 6 => 0x7f80000000001f803f00000007800f000000019803300000000000000003c01fe0000000f007e00fc0003c01e003c0
  | 2, 7 => 0xf007fffffc003c01fe03f8000f007f80000003c01f803f0000f007800f00003c01980330000f000000000000001fe03f0
  | 2, 8 => 0xffff007f81fe3fc3ffffe03ff0f0f007fffffc003c01fffff8000f007ffeffc003c01ffe3fe000f007fe6ff403ffffffffff
  | 2, 9 => 0xe3e666cd400038f999b350000007fe6000003f81ff83fc000f007f80fe0003c01ff83f8ffff1c7f99febfffc0ffe1ff9
  | 2, 10 => 0xfe3e666cd400038f999b35000fe38000000003c01ff9bf8000f007f80fe0003c01fe03f80000e3ffe6fd400038fff9b35
  | 2, 11 => 0xf007fe6fe000038fff9b35000f007f80fe000038ff99bf50000e3e666cd4000000000000000fe3ff80fe0003c01fe03f8
  | 2, 12 => 0xf007f80fe0003c01fe03f80000fc7ff8fd80003f1ffe3c60000fc7878f180003f1e1e3c60000007ff8000003f8fff9bfd
  | 2, 13 => 0xfc7878f18000000000000000ffc7f80fe0003c01fe03f8000ffc7878f180003f1e1e3c6000ffc0000000003c01ffe3f8
  | 2, 14 => 0xfc7ffef1800038ffffb350000007ffe000003ff1ffe3fe000f007ff8fe00003f1ffe3c6000f007f80fe00003f1f9e3f6
  | 2, 15 => 0xf007f80fe0003c01fe03f8000f0000000000003fffffbf70000ff80000000003fff9fbf70000fffe7efdc0003fe000000
  | 3, 0 => 0x3ffffe03f8000f007f80fe0003ffff9fbf70000fffe7efdc003ffe000000000f007ffefe0003c00000000
  | 3, 1 => 0xffffffeffc003ffe000000000f007ffefe00003fffffbf7000f007f80fe00003fff9fbf70000fc7878f1800038f999b35
  | 3, 2 => 0xf000666600003c00066640000f000078700003c00006040000f000007f00003fffe00000000f0000000000000000000000
  | 3, 3 => 0x7f80000000001f9f8000000007878000000001999800000000000000003c001fe000000f0007e7e00003c001e1e000
  | 3, 4 => 0xf0007fffffc03c001fffc0000f0007f8000003c001f9f80000f000787800003c00199980000f0000000000000001fff800
  | 3, 5 => 0xffff007fff023ffc3fffffc070ff0007fffffc03c001fffff800f0007ffffdc03c001ffffc600f0007fffcd403ffffffffff
  | 3, 6 => 0xf0007fffcc003c001fffc0000f0007fff00003c381ffff0400f0007fff00003c001ffff00ffff1c7fff32bfffc0ffffc39
  | 3, 7 => 0xe3fe7ecd400038f999b35000000000000003c38ffffc0000f0007fff00003c38f999b350000e3e666cd403c38e000000
  | 3, 8 => 0xf0fc000000003c001ffffc000f0007fff00003c001fffc0000f0e3ffffcd403c001ffff3000f0007fff00000038fff9b35
  | 3, 9 => 0xfc7ff8f180003f1f9fbc60000fc7878f1800000000000000f0fc7fff00003c001fffc0000f0fc7878f180003f1e1e3c6
  | 3, 10 => 0xf0007ffffc003c00000000000f0007fff00003c001fffc0000f000000000003c3f1ffffc600f0007ffff0003c001fffc00
  | 3, 11 => 0xfc7878f1800038f999b35000000000000003c3fffffc0000f0007fff00003c3fff9fbf70000fffe7efdc03c3fe000000
  | 3, 12 => 0xf007f80fe003fc0000000000f0fffffffdc03c3fe00000000f0007ffffc003c001fffc000000fffffefdc0003fff9fbf7
  | 3, 13 => 0xf007ffefe0003c01ffe3f8000f007fe6fe0003c01fe03f8000000000000003fc01fffc0000f0007fff00003fc01fe03f8
  | 3, 14 => 0xe3e666cd403ff8e00000000ff007ffffe003fc0000000000f0007ffffc003c001ffffc000f0007fffcc003c001fffc00
  | 3, 15 => 0xfffc7fffff803c001fffc00000f007f80fe00003f1e1e3c600fffc000000003ff8ffffffd00f0007fff000003c01fe03f8
  | 4, 0 => 0xf000e38000003c0000000000000ffffffffffc03c001fffc00000f007f80fe00003fff9fbf7000000000000003fffe000000
  | 4, 1 => 0xf0ffff8000003c3fc00000000f0f0ff8000003c3c000000000f00fff8000003c03c00000000f000ff8000003c003f0000000
  | 4, 2 => 0xffffff807f01ffffffe000000ffffff8001003fffffe0003ffffffff8000003fffffe000008ffffff800001fc3ffffffffff
  | 4, 3 => 0xf0ffffe060c13c3fffe000000ffffff999932bfffffe000000ffffff87870e7fffffe000000ffffff8181023fffffe000000
  | 4, 4 => 0xf0ffffe666cd7c3fffe000000f000e3e666cd7c00000000000f0ffffe666003c3fffe000000f0ffffe600cc3c3fffe000000
  | 4, 5 => 0xf0fffff878f1bc3fffe000000f000fc7878f1bc00000000000f0fffff878003c3fffe000000f0fffff800f03c3fffe000000
  | 4, 6 => 0xf0fffffe7efdfc3fffe000000f000fffe7efdfc00000000000f0fffffe7e003c3fffe000000f0fffffe00fc3c3fffe000000
  | 4, 7 => 0xf0ffffffe6ff7c3fffe000000f0ffffff80fe3c3fffe000000f00f007f80fe3c00000000000f0ffffff80003c3fffe000000
  | 4, 8 => 0xf0ffffffff003c3fffe000000f0f0007fff003c00000000000f0fffffffefffc3fffe000000f0fffffff8ffbc3fffe000000
  | 4, 9 => 0xf0fffffffffe3c3fffe000000f0fffffffffdfc3fffe000000f0fffffffff1bc3fffe000000f0ffffffffcd7c3fffe000000
  | 4, 10 => 0xff00e06060c13fffc706664caffff0387870e7fffc00060408fff0ff807f01ffc3ffe0003ffff00007fffffffc0000000000
  | 4, 11 => 0xff00007800f03fc0000000000ff00e3e666cd7fc038e000000ff00006666003fc0000000000ff00006600cc3fc0000000000
  | 4, 12 => 0xff00007e7e003fc0000000000ff00007e00fc3fc0000000000ff00fc7878f1bfc03f0000000ff00007878003fc0000000000
  | 4, 13 => 0xff0ffc7ff8ffbfc3f8fff9bfdff0f007f80fe3fc3c00000000ff00007f80003fc0000000000ff00fffe7efdffc03fe000000
  | 4, 14 => 0xfff0fffffffdfffc3fe000000fff0fc7ffff1bffc38fffff35fff0007fff003ffc000000000ff0ffffffeffffc3ffe000000
  | 4, 15 => 0xffffffffff003fffffffe03f8fffffffe7efdfffffffe1e3c6ffffffe666cd7fffffe000000ffff007ffffe3fffc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x226c282850000458688891000660c08881000154060a0810004400008000000c12400a8000003248000540000000000000
  | 0, 1 => 0xc000001010202c00000154070700000000abc01ddb6aaa95000776daaaa54001d124aaa800004724aa8054000cdb6a8a950
  | 0, 2 => 0xf00005555abc2000015554000400005500aa00c00015152a70200005050a180400011112250e00001111228340000141429
  | 0, 3 => 0x1111e3a222cd444068a000335660a14000032954240a0000394408000000020cc02480000070f776dffffffc3c00015556af
  | 0, 4 => 0x707fffaaaa541c02eda000150444f24aa80fe1102c920003f83333ffaa2afdccc0eda0003f72222fc2828f18880ad00003c6
  | 0, 5 => 0x1110c30066016aa806000640299900300070062200000004007f0bb6d555ffdddfffeaaabff770bb68000ffddc22480002af
  | 0, 6 => 0x3333ff807efdccccffea9f9573330db007e01c888bf001e3c62222fc287851888836001e0061111e38066cd444478e899915
  | 0, 7 => 0xbfb0db557fabeefdffeabfd57bbb0db007f01eee0248015407b0f7ffaaaa542c2c36c00a80088f4492aff00222c12401fc00
  | 0, 8 => 0xc0ff6daaaa54303300002000088f4492bab002231000060400444f248180fe1113c92ae0158444c000180023feeffe01ffff
  | 0, 9 => 0x11110386060c7fff36c07fc0f88f44901ff003ff3eda0607ffcfcc0055d5abf33fdb6aead58cccc000181023322000040408
  | 0, 10 => 0x88d4010787001113c921e03f8444f24af805e11134021e00381111c386660d444468e181b35111103c6468d444458e989931
  | 0, 11 => 0xffdfb78787fff7f740f5f5ebfddff6fafaf5e777740e1e1c39dd880205050a743fdbeaaa950d0dd03828204223d124bebc00
  | 0, 12 => 0x444e041980320888b7061e0c62222bc1818f188888716162c622227c38387088888706060c2fffddb87ff0fe23d1241ffc00
  | 0, 13 => 0xeeee1c199932bba204044448ae0ff7daaaa54383b87022204088f4493bbb002239020666400444f249980fe1113c92ee01d8
  | 0, 14 => 0x206000c03fffc7e7e7cfb33331f9e1e3cffffb7c67fccf88f44919ff003ffbefa6667ffefee1c5dddbbfbbfdf6eeedda
  | 0, 15 => 0x120e600cc0000001100220000120a2004400000019800000000e06060c100002010102040000e02020400000101818000
  | 1, 0 => 0x1161e666cc0004385999b04111143e6660c400410599980000000044440000041048888000001e0e660cd044448f981b31
  | 1, 1 => 0x1011e3e622cc040478f898b141111e3a6264c444478e8999151111e3a222cd441dfbeaaa9501011e3a222440400208000000
  | 1, 2 => 0x1111e3e666cd444478f999b351110c3666689444068b9913351100e26464c9444460f191a35110082444489440478f999910
  | 1, 3 => 0x1311e3f676edc45dfbfbbbb751133efee6edd444478f999b351111e3e666cd444478f999b351111e3e666cd444478f999b35
  | 1, 4 => 0x3333ffee7eddcccc7ef99fb37771bf7e666ffccccfffb9bbf73313f7e666fdc7c478fdddfbf1911e3f777cd454478fdd9bbd
  | 1, 5 => 0x22223c7818f08000891e003c00000005000a00000890a00140000000780000377778f9f9f3dbbb1fbe67fcdccccfff99fbf7
  | 1, 6 => 0x20009000000000089b1e1e3c00020e87878c10888971e1e0c200204878780000000014140000020482828000000b91e183c4
  | 1, 7 => 0x2022fc7878500808bf1e0a3c02022fc6868d10888bf0e0e1c22222fc2878518888bf0a0a3c62077fdaaaa540808bf0a0a140
  | 1, 8 => 0x2222fc7878f18888bf1e1e3c62222fc7878f18888361e1e2862202b47850f188803c1c1c38622229c5858b18880241414286
  | 1, 9 => 0x2622fc7d78fb88c8bf1f1f3e72277fdfafaf5888cff7e9ebd62222fc7878f18888bf1e1e3c62222fc7878f18888bf1e1e3c6
  | 1, 10 => 0x3333fff87efdccccfffe9fbd73332ff787ef1ddcaffbe1e3ff3333fffa7afdccc8ffbe1e3f72f22fc7d7dfbca88bf1f5f7c6
  | 1, 11 => 0x1113e7ee66dd444478ff99b35000324fe00fc00000015002a0000324aa00540000001f80000eeeefc79f9f3aeecbfde1ffc7
  | 1, 12 => 0x545400000c124a8a8002223fcfe78fd8888bf1f1e3e62223fcfa78f58888bf1f9e3c61113e7fe66fd444478fd99bb5
  | 1, 13 => 0x336dfe7efc088cbf5f9fbc62222fc7c7cf1888cbf5e9ebc61131ebfe7ecd444478fd9db351131ebee6ecd400c125f9f800
  | 1, 14 => 0x3111f3e666cd4cccffea9f9573333ffaa2afdcc1dffeaaa9503033ffaa2a540c002480000002233fdfe7efd844cfbff9fbf5
  | 1, 15 => 0x3033fffe2afc0cccfffe9fbd73333fffa7afdcc8cfffe9ebd63222fe7878f18cccfffb9fb773333ffee6efdcc4cfffb9bb75
  | 2, 0 => 0x3322fe7c7cf9ccc47cfd9dbb73300925454a9cc8cffff9fbd63133fffe7edd4c0cffff9f9503233fffe7afd8c4cffff9bbf5
  | 2, 1 => 0x3333fffe7efdccccffff9fbf73332ff7e7ef9cccc7eff9fbb73330db7e7ea9ccc8ffbf9f3f73313f7fe76fdccc0edbf953f7
  | 2, 2 => 0x3333fffe7efdccccffff9fbf73333fffe7efdccccffff9fbf73333fffe7efdccccffff9fbf73333fffe7efdccccffff9fbf7
  | 2, 3 => 0x3f33ffff7fffceccffffdfff73733ffff7effccddffffbfbf73333fffe7efdccccffff9fbf73333fffe7efdccccffff9fbf7
  | 2, 4 => 0x4724ff80fc0011891fe03c0004520ff80cc0011001fe00000000005500000011000aa0000bbb3fffe7ffdddceffff9fbff
  | 2, 5 => 0x404f24ee80dc1113c92ee01d8444f24af805e1113c92ae0158444f24aa80fe101fdb6aaa950404f24aa80541002000000000
  | 2, 6 => 0x444c007f80aa1102c93fc03f8440a247d00fa1102483dc03b84408005500aa1013c93fe0150404f24fe80fc1013c93ea03d0
  | 2, 7 => 0x444f24ff80fe1113c93fe03f8444f24ff80fe1113c93fe03f8444f24ff80fe1113c93fe03f8444f24ff80fe1113c93fe03f8
  | 2, 8 => 0xcccf24ff81fe1dd3edbfe03ff4f4f24ffd5ffd313c93ff57f8474f24ffd4ffd193c93ff43fe454f24ffc4ff511fdb7feabf8
  | 2, 9 => 0x1111e3f766cd445578fbb9b350054417fe6001113f93ff83fc444fa4ffc0ff1113d93ff83f8eeef3cff99feb777c9ffe1ff9
  | 2, 10 => 0x515fe7eee6dd544678f999b35505fe7aaa2541117d97ff9bf8444f24ffc4fe1117d97fe8bf81157e7ffe6fd445578fff9b35
  | 2, 11 => 0x555fe7ffe6ff555778fff9bbd554fa6ffc4ff5546f9ffd9bfd5519e3f766ef55422095512ad545fe7ffa2fe1513e9bfe03f8
  | 2, 12 => 0x444f24ffd0fe111bdb3fea3f82267fcfff8fd8899bf1ffe3c62222fc7d78f18899bf1ebe3c60064487ff8001557f9fff9bfd
  | 2, 13 => 0x662afc7d78fb99822415542ae646ffcffa8fe1913ed3fe03f8626ffcfaf8f5988abf1e1e3c6606ffcaaa854111bdb3ffe3f8
  | 2, 14 => 0x2276fd7ffef1845d7affffb350074497ffe00199bff3ffe3fe666ffcfff8ff999bbf1ffe3ee664fb4ffd0ff998aff3fde3fe
  | 2, 15 => 0x444f24ffd4fe111fdb7feabf8407f6daaaa540cddffffffbf73377fffffefdccccffffdfbf73377fffefefdcc1dffeaaa950
  | 3, 0 => 0x7708925554abdd1fffffeabf8744fb6ff80fe1cdfffffbfbf7733bfffe7efddc1fffeaaa950447f6dfffefe111fdb7fffbf8
  | 3, 1 => 0x777ffffffeffdddfffffffbff777ffffffeffdddfffffffbff774fb6ffd4ffddceffffdfbff772afe7d7cfbddc67cfdddbbf
  | 3, 2 => 0x80f4496eee00223d124eeec0088f4492faf00223d124aeac0088f4492aff00203ddb6aaa95080f4492aaa002020000000000
  | 3, 3 => 0x88c4007fd500222c125fdfc0088a0487d7d002224105dddc00888000555500203d125fea80080f4497efe00203d125ebe800
  | 3, 4 => 0x88f4497fff00223d125fffc0088f4497fff00223d125fffc0088f4497fff00223d125fffc0088f4497fff00223d125fffc00
  | 3, 5 => 0xccfc497fff022efd36dfffc078ff4497fffabe33d125fffea88bf4497fffa9e2bd125fffe8689f4497fff89623ddb7fffd50
  | 3, 6 => 0x88f569ffffcc223d125fffe2088f569ffff44223d3a5ffff0488f4c97fff81223d1a5ffff00eefe5d7fff32b77f52ffffc39
  | 3, 7 => 0x99b1ebff7fcd666478fdddf35998082555589663d7affffd1098f4cb7fff00247d7afbbbb359191e3e666cd643d7aeaaa910
  | 3, 8 => 0xa0f6fd2aaa50223d9b5ffffc088f4497fffa0223d9b5fffd4099f5ebffffcd667d7afffff3599f4cb7fff89667578fffdf35
  | 3, 9 => 0xaae6fc7ffdf1aaacbf5fdffc6aaa2fc7d7df1aaa0241555686a8f6fd7fff502a3d365fffc00a2f6fd7afaf1a8a8bf1e1e3c6
  | 3, 10 => 0x88f76dfffffc223ddb7fffff088f4497fffa8223ddb7fffd5080f76daaaa542abdbf5ffffc6aaf6fd7ffff1aabd365fffe86
  | 3, 11 => 0xbba2fe7d7df9eee47cfdddfb7bb80925555a9ee3dffffffd50b8f4db7fff002cfdffffbfbf7b3b3fffe7efdec3dffeaaa950
  | 3, 12 => 0xc4cf24ff80fe303fdb6aaa950bbf7fffffffdeefdffffffff7bbf7fffffffdeefd36dfffea7bbf7fffffffdeeecffffdfff7
  | 3, 13 => 0xccff6dfffffe333bdb3fff7f8ccdf65fff7fe3333c93ff57f8cc88005555aa323fdb7fffd50c8fc497fff00313fdb7feabf8
  | 3, 14 => 0xdd99e3f777ef743ffbeaaa950ccff6dfffffe333fdb7fffff8ccff6dfffffe333f9b5ffffe8ccfd69ffffee333f125fffea8
  | 3, 15 => 0xeefffdffffffbbbf365fffeaeeecfb4ffd5ffbbaabf1f5f7eee0fffdaaaa54377ffbffffffdddfccb7fffab7773e9bff57fd
  | 4, 0 => 0xf099f3a222443c22248000000ffffffffffffffff36dfffeafffcfb6ffd5ffffeeffffdffffff88925555abfc3fffeaaa950
  | 4, 1 => 0xf0ffffaaaa543c3fffeaaa950f0ffffaaaa543c3f36caaa800f0ffffaaaa543c33edaaa0150f0bbffaa2a543c2abf8a0a140
  | 4, 2 => 0xfbffffaaff55feffffeabfd57f8ffffaaab543dffffeaaabfff7ffffaaaafffd3fffeaaa958f3ffffaaaa55fc3fffeaaa950
  | 4, 3 => 0xf0ffffeaead53c3ffffabab54feffffbbbb76bfbfffeeeeddafdffffafaf5e7f7fffebebd79fcffffabab563f3fffeaead58
  | 4, 4 => 0xf1ffffeeeedd7c7ffffbbbb75f199f3e666cd7c62249111225f0ffffeeee543c3ffffbbb950f0ffffeeaadc3c3ffffbaab70
  | 4, 5 => 0xf2fffffafaf5bcbffffebebd6f2aafe7878f1bca2249414286f0fffffafa543c3ffffebe950f0fffffaaaf43c3ffffeaabd0
  | 4, 6 => 0xf3fffffefefdfcffffffbfbf7f3bbfffe7efdfce22495152a7f0fffffefe543c3fffffbf950f0fffffeaafc3c3fffffaabf0
  | 4, 7 => 0xf5ffffffeeff7d7ffffffbbfdf4ffffffaafe3d3fffffeabf8f4cfb6ff80fe3d222495402a8f0ffffffaa543c3fffffea950
  | 4, 8 => 0xf8ffffffff543e3fffffffd50f8fcdb7fff003e22249555400f7fffffffefffdffffffffbfff6fffffffaffbdbffffffebfe
  | 4, 9 => 0xfcfffffffffe3f3fffffffff8fbfffffffffdfeffffffffff7fafffffffff5bebffffffffd6f9ffffffffdd7e7ffffffff75
  | 4, 10 => 0xff88f27575ebfffba797776efffdd93d7d7affff32495756afffb8db557fabffe2edb5557ffff88925555abffe22495556af
  | 4, 11 => 0xff8ab67d55fbffe2ad9f557efff99f3f777efffe67cfdddfbfff98d37777abffe634ddddeafff89b2f755efffe26cbdd57bf
  | 4, 12 => 0xffb8db7f7fabffee36dfdfeafff8bb6ff55ffffe2edbfd57ffffaafe7d7dfbffeabf9f5f7efffa8da7d7dabffea369f5f6af
  | 4, 13 => 0xffeffefffdfffff7fdfffdfffffcfb6ffd5fffff3edbff57ffffcc927fd5abfff3249ff56afffbbffff7fffffeeffffdffff
  | 4, 14 => 0xffffffffffffffffffffffffffffeff7ffffbffff7efffffbffffcdb7fffabffff36dfffeaffffffffffffffffffffffffff
  | 4, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 640 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 640 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 640 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 640 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_c0 : span (Z 2) 9 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 32 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok z3_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c2 : span (Z 3) 12 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 76 → Z 3 i = true := span_ok z3_c2
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 76 → Z 3 i = true := range_split z3_m0_0 z3_b2
private theorem z3 : ∀ i, 0 ≤ i → i < 76 → Z 3 i = true := z3_m1_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 32 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok z4_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c3 : span (Z 4) 32 96 = true := by decide +kernel
private theorem z4_b3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok z4_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c4 : span (Z 4) 32 128 = true := by decide +kernel
private theorem z4_b4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok z4_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c5 : span (Z 4) 32 160 = true := by decide +kernel
private theorem z4_b5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok z4_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c6 : span (Z 4) 32 192 = true := by decide +kernel
private theorem z4_b6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok z4_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c7 : span (Z 4) 32 224 = true := by decide +kernel
private theorem z4_b7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok z4_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c8 : span (Z 4) 32 256 = true := by decide +kernel
private theorem z4_b8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok z4_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c9 : span (Z 4) 32 288 = true := by decide +kernel
private theorem z4_b9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok z4_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c10 : span (Z 4) 32 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok z4_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c11 : span (Z 4) 32 352 = true := by decide +kernel
private theorem z4_b11 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok z4_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c12 : span (Z 4) 32 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok z4_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c13 : span (Z 4) 32 416 = true := by decide +kernel
private theorem z4_b13 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok z4_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c14 : span (Z 4) 32 448 = true := by decide +kernel
private theorem z4_b14 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok z4_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c15 : span (Z 4) 32 480 = true := by decide +kernel
private theorem z4_b15 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok z4_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c16 : span (Z 4) 32 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok z4_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c17 : span (Z 4) 21 544 = true := by decide +kernel
private theorem z4_b17 : ∀ i, 544 ≤ i → i < 565 → Z 4 i = true := span_ok z4_c17
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m0_8 : ∀ i, 512 ≤ i → i < 565 → Z 4 i = true := range_split z4_b16 z4_b17
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 565 → Z 4 i = true := range_split z4_m3_0 z4_m0_8
private theorem z4 : ∀ i, 0 ≤ i → i < 565 → Z 4 i = true := z4_m4_0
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
private theorem z5_c23 : span (Z 5) 32 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok z5_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c24 : span (Z 5) 32 768 = true := by decide +kernel
private theorem z5_b24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok z5_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c25 : span (Z 5) 32 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok z5_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c26 : span (Z 5) 32 832 = true := by decide +kernel
private theorem z5_b26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok z5_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c27 : span (Z 5) 32 864 = true := by decide +kernel
private theorem z5_b27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok z5_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c28 : span (Z 5) 32 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok z5_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c29 : span (Z 5) 32 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 960 → Z 5 i = true := span_ok z5_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c30 : span (Z 5) 32 960 = true := by decide +kernel
private theorem z5_b30 : ∀ i, 960 ≤ i → i < 992 → Z 5 i = true := span_ok z5_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c31 : span (Z 5) 32 992 = true := by decide +kernel
private theorem z5_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 5 i = true := span_ok z5_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c32 : span (Z 5) 32 1024 = true := by decide +kernel
private theorem z5_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 5 i = true := span_ok z5_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c33 : span (Z 5) 32 1056 = true := by decide +kernel
private theorem z5_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 5 i = true := span_ok z5_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c34 : span (Z 5) 32 1088 = true := by decide +kernel
private theorem z5_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 5 i = true := span_ok z5_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c35 : span (Z 5) 32 1120 = true := by decide +kernel
private theorem z5_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 5 i = true := span_ok z5_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c36 : span (Z 5) 32 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 5 i = true := span_ok z5_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c37 : span (Z 5) 32 1184 = true := by decide +kernel
private theorem z5_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 5 i = true := span_ok z5_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c38 : span (Z 5) 2 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1218 → Z 5 i = true := span_ok z5_c38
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
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 5 i = true := range_split z5_b26 z5_b27
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 5 i = true := range_split z5_b28 z5_b29
private theorem z5_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 5 i = true := range_split z5_b30 z5_b31
private theorem z5_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 5 i = true := range_split z5_b32 z5_b33
private theorem z5_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 5 i = true := range_split z5_b34 z5_b35
private theorem z5_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 5 i = true := range_split z5_b36 z5_b37
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1218 → Z 5 i = true := range_split z5_m0_18 z5_b38
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1218 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1218 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1218 → Z 5 i = true := z5_m5_0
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
private theorem z6_c20 : span (Z 6) 26 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 666 → Z 6 i = true := span_ok z6_c20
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 666 → Z 6 i = true := range_split z6_m1_4 z6_b20
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 666 → Z 6 i = true := range_split z6_m3_0 z6_m2_2
private theorem z6 : ∀ i, 0 ≤ i → i < 666 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 15 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 47 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := z7_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 1 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok z8_c0
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_b0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_full : Lower dom_63 roots_63 goal_63 9 := S_full.noCircuit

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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462594418999296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594418999296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462594418999296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (21 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (21 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107655__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446462594418999296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446462594418999296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107655__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107655__k10

theorem PEqualNP.Outside.V_meta_107655__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544503595485432726139579662336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107655__k10.Seven.upper, PEqualNP.Outside.V_meta_107655__k10.Seven.lower⟩
