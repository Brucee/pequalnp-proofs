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

namespace PEqualNP.Outside.V_meta_107136__k10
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
def goal_63 : Nat := 0xfefccc00f0000000fefccc00f0000000fefccc00f0000000fefccc00f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (34, 42), (34, 50), (35, 43), (35, 51), (36, 52), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61), (48, 50), (48, 52), (49, 51), (49, 53), (49, 57), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 56, 56, 56]
def r2sG : List Nat := [42, 43, 28, 29, 30, 46, 31, 47, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 29, 57, 30, 58, 31, 59, 42, 50, 43, 51, 52, 53, 46, 54, 47, 55, 42, 43, 57, 46, 60, 47, 61, 50, 52, 51, 53, 57, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 2
  | 3 => 35
  | 4 => 264
  | 5 => 1157
  | 6 => 841
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd5cadc37a9caccdb
  | 3, 0 => 0xf9e4218bf3b33536f3792cf4ec9ee5fde90d4199e6197ccddd07eb66d9d57616d8a8ef74d5d90453d28cf713bf011c67bbb51d2abb827407b292ea209a7650d1968bd80d8f797ed589214ceb74ef74d0741aa1255bb02740445b99d041b7ae88414752233b881f4e35ffb55d2a60dc532847b14d1d34d12e109972480f6318d409de98c406b19c66054dfa4c
  | 4, 0 => 0x3543ab573355be6d3203447231ce1d0e305f93c52ff8d56c2f9788bd2ec98d162ddc0abb2da3dabb2c8c8b412aaf411f2a8b40832a31fc6c2993c73b296fc96f28e1468628b216132849186327f6f7e027f046902721941b2625b1bb25fbe1c025501db3254973ce253578a024ff39692471e05d2249b8ef219799f121394d8b1fc611111d57406e1aff165b1a96616a197b4991195b00e81926952817d68177170a0ac6165768fe14221895139ebe3c12df0807105024620fa5cc3e0f0030a60e00de190dfde1480deeab950dd932cd0bf6c5410afa963c09bc0a18098d06100885b0a40799b249076926ec06b19c66041930c10394f2be0318bf9c030db0ee
  | 4, 1 => 0x73b27a00735abd467230660b7203743c70e1a9f270a53a7f709e1e5c6ed27d6d6e631c426e120ca06daf2d636d3d38f56c48ad9666f0233b66da3d75666a13a565ea2fed65d6d8556465a105645e041b64164744627e59e961c4a13f5f32447a5e4236f25e355e855de4e2555cb60b205bd1b7a45a57e08e58e8b885563c656256255ece53eda0a6528249005140bf8a50b7aa82505e6ad04eba5e574dc65a374dc1b9d44bf9d5084a1b4fd849b79c36451264d9450d2f6744f43891418de9ad405ea2033f24e0d83f0d30f83e6dec593e3f1edf3d7e31a03d6a6bde3d3cc48c3d2cf15e3d2566643cd8bf1f3c8580643c753dcd3b821b443887db5b37bc8253
  | 4, 2 => 0xb07bbb3cb02905adaf6b6410ae2468a8ac1a23c3ab6c6de2aad3709daa891512aa012ffaa94bc335a90e48b5a8410093a67c6fada5f4afb1a59a053ba54cefdca4b75292a3c474e7a1ff47fe9e950eb49dabaeb99cb17de39ca4594d9b56774397c28b009750c9d396b68e0493fb258a9302eb72905e5c1a8f2494618ea2524a8d79c90f8d278fcb8d1aa4e28cc72a218c9df41d8c4b3e8e8b4acd698a88da65893897c5889c16a583ac1cfc8212d02f8032deef7f37191f7db5561c7c4e92cd7be97ea57b57b0547b45482a7b1469487aaad45f7957b428794c7cb4789da6df788e8d60779c9fd47752735a770d7f81760d5d2175b579427594d8e87477ff10
  | 4, 3 => 0xf61be714f2d81eb5f29c0322f06eff43f04a50c8efa1cd72ee2d3de3ecb8e437ec9bc4c4ec143646eb10b50ce8eb8e62e8c70648e88a4af6e7fa26e9e66abddae6213e36e52dd40be510eb3ce3b000cce37df72be23eec1de22fd969e228194be1a06b00e1128545df3c149ddf10221bdec2c4dfdcf6fe42dbcd71e7da8e52cfda4e28fcda447399d9ca0642d8749870d75bc975d4362b4dd2d17a92d29c04d4d25dc788d0cb3bb1d0acf36ed0972508d0778746d002c483cd836ac4cc9b4939cbaf8ee3cb139bd1c7746716c6324e4dc4379ff6c3e1e172c222749dbc74ce34b9dceefeb823b437b6638c64b3acb3c1b30236feb2cc4cb8b1775a9cb0ee86be
  | 4, 4 => 0xffd43436ff6e2c71fe12958efb1c0ce7fab63c23fa6273d8f7d827d5f77a3d18
  | 5, 0 => 0xc6a680a0c1b642b0be45d6c0be3ffc30be385490bcaffed0b845d9d0b61740f0b3e9b630aa819660a9ed4870a5bd7e109b87a7709b48a7009584bb00951204c0935e1c208df58de08d010fd0898f0cd088378050861316d07b1435207958bad076544d3073d06f20711436506fc084b06fbdb8d06fbca9d06d8340c06aa83e806aa42820625450a060dde450578b830053de0eb052a262c04d91b3504acf974047f78e8045dd3cc0451d96503f7a40b039af6260328857a031c72af0300d0510276de4e0270f0a70268e32c020c917501b0da2c01b052b5016264f8015474d60120f50d011524d300f588b400f0f7d200a0b0a5009a58ef00405c1f00094a57
  | 5, 1 => 0x19c50dc119c2bfe6195d11de195bbb351939724f190f85b218f4a5d618f04d82188fc63d185c3dff17ae2d62172fbdb516c22c9d1694ea6d168abb4f15ec7f3215e72661153af07715231f5a14d9ca70147ca21714390a69142369861412610513bfec821388ab8e135ab4b51333d47013218285130681b112ba71a612a2e18d125b452f12572066123d766412383f1a11e323be117c6c9f116d3044114cacdb10f9194710e4d0ef10e3b43c10ba421110b4450410306e62102c0afa100d1aec0f4cb4460f3882430f25242b0eecf1720ec97f570ea401460e7aff9d0dfb1ccd0deeab950dbc86a40d9470d50d92f77c0d28bfdc0cfb57fe0ce5d9e60ce0e782
  | 5, 2 => 0x2721941b271c0af92703204026bb471926b4c9c92641dc7c262f3b9c262c23dc25ee3a2725a9f5f82583c12225826ef3254d6443254cb41f254a09ad250324b124cfebb824ca8ed42468e7302455efeb2401a4d023f7ce7d23e255b5239759de22ff1e5d22f4695d227d76022279f7682253b8b02244764d223c258a22094a8b21ce3b2421971085215bed4a21394d8b20f75b5a20f4f61620ee334f20cce0472079e93120232cb22012dee11ffca32d1f87832b1f4400ec1ef9d3d61eb8c9421e99e3811e46412c1d9b67cf1d94782d1d7f3d131d57406e1ca879d21c57ee821c4fd5821c249b121ade1e521adbcd6b1a861a521a26422919f7b75e19e56f5f
  | 5, 3 => 0x35a90238358cfa84357ba9c2355a3f8f354e2362351d1849351abba7349cce1f3460a2d133c3db0a339d1d0a3302167e32905c96328f0b85323f48cf31d106d031cd9a1331cb3db9316f0b9b31445117312ed1bd30cbe07c30acd89e309c702a3098a7a130843acc305a5ddd3058c0652fd678f22fbb95322f25560b2f1eca322ec403f42e4ecb8a2e492a822dd734972dd3b0c72d6cede02d06d4eb2cd4fb9f2c7287cf2c07d9562bdc6d1a2bce28e12b8e800e2b0586a02ab420572a75b3bc2a25a1182a24ac5929c9c7df29b13d062986c81e2962c10c294708c52874d9422860e3f2282c4c2527bad7dc278c8ba32771742227651b752748a479274262f9
  | 5, 4 => 0x45cf542245aafb8845453c0f454225cc452dd6fb4509764244a77b0d44a5e0ed44920245447fdc73446a008d440c65d743f18ef843861a9e42e0304d420f55f0417553e041676f024122f78440e6d24340b1df4a40af2504402a721a40174a3b3ff1b3ea3f94d0b83f79ded03f64bba13f6082803eb96c723e65f05e3e5889e93e34a48a3e13f52c3d9d43143d712e043d6a6bde3d45870e3d1347d43d03a79b3cb70cd13c765bdc3c709b403c309ec03be8198e3ba996df3b6cdba33ad63a713aaa0f793aa243643a3ec4f93a3e870d3a0d2d5f39f7657e39d5d0ac3882791f3873d9773833c58f3812bc173800b9603750150f36a6617a369cb653369a03a8
  | 5, 5 => 0x5346aa8052d83cd952a7fbef529fba6452916cdf5205b3f851b63498518c9852515267f851042cd050c3a06450ae1bbf502fe964501631724fbf89bc4fbb12c84fb1276a4f6cd6a04f05ade74ebb874b4eaf5a494ea54b154ea3d3374e3aeacd4e24dc4f4def34be4ddd40bb4dd467a74daffe394d94e8e84d9404604d4e38404d0522bd4cc978274cb16f3d4c90df3d4c4f74084bc1fa4c4b6f44bd4b3cfb964b367c5a4b3556a24a63575a4a1021ad49c2f1f649aa6efd48f4880a48cbcb90482421f848092e6f47d517cd47852f7b476781d1475281cd4732a8f046f4629b46c276fb4684d0d5466e751a466710ac463015484618114d460082e445ecefed
  | 5, 6 => 0x63d9222c630b7bff62e996dc62d41e1462c47e65629186a0626a2d946269df11624a6bf4620d4c1461878c316176eefd614757af613bd13b60e2802c60cd62da605f4d416025c7b46012bb0b5f634dc05f32447a5f23304a5e5cf4c55e0864435df0df425de3bd895dc0b3195d69a1635d081c555c8091a95c6c3a955c52ff2c5b8cab0a5b5c916a5b4e64d85b419de15b2f8bbf5b2aafd55b1c856a5af182335a82c9205a8035d45a4a35135a3ab9d05a2e1bb35a0242a658c3bd3f587dceb9587a953e57c55f415722f9d856d28a0655fa041655e2e3c855972db95545d1d354dbb4e454da633554835b5c546fa0ed542fa95753c5a94f5369f347535b9afd
  | 5, 7 => 0x70e8ab1970caec66707b7d7b70778bd6704b95257041abca6fde726c6f9c06236f99c3356f8e87076f7596346efdca066eab58dc6ea7c7856e67fb316e3f9ba66e2d326a6e0726606dede8cc6de88ffb6de0e53a6d55ad396d437bf36cd24f296cd16cbe6cccf6586c9a44756c9066906c0cf96f6bdd55766bc7ab7a6bc4638e6bab8e4b6b6be00d6b4548f06b00f3086aa59c146a5b304c6a4084ac697a9e47696691be68d384806899b2cf681424566806c50167d58aef679aee0e670b46bb66d0fe6c66ccc7c46659dae165bdfac2659bc3546568ac146560cf94652973c365287fdd649a070e645365ba644cb143643bdc2a642c7e8c6403955063e127f5
  | 5, 8 => 0x7ef3c5187e5c93067e5c28fa7e2239197e1ecdbb7dc90b447d8b91417d7618797d2e04327d044f717c882c217c21a4f87b77141a7b68a77f7b0611457ace48c97a3223ef7a0dbdfd79715e36796ccba478c733a478c23ed9788d969a7875334a7872e561784bbf617810c3237801950377fe283177d2768077c33c61779c9fd477866b67776f8041771adf5077062fd076e3448f760ff42c760d5d2175f1962675ea0aa775e3984675db4fb375c150cf75a9e0d47599d1ce756cde6375612056755c567675538bfe75105a43750bec8c747a482474650d0a740711bd738e49c973854e7172dd5fa2722b2f1872069c6171df85a371c4d2a9716c39a8711f3842
  | 5, 9 => 0x8e24b6c48de242328d9c7ce88d4ed89d8d2f9f898cae379e8c6e553a8c02e8408bf436388b4211188ae92c2b8ad473e48a61ad658a3e9f428a2798838a271f0189dbd34189882ff289867d528941adca8921a23c88b28cf688a54dd58884cad2885bc454884b631388312cd9882bd40887f77c9c87e203d487cc16fc87bb583486f4177c86e4002686dbe0a9864adbad85ff8aa385d23bc385b2a79685a6dfa2859f625c85972e5d8587a68e84eb2ff984d4a581842b52f383c2ec5183bd106a833ccb088331ea95831ffd5a82f981f5826c12a681f8d22381e036f78199b4cf80d625bd80bfad44804f83a1803eebfd7f8d50a47f7ce7937f7a6f7b7f4005a5
  | 5, 10 => 0x9cad37d39ca4594d9c79a0d59c64f7779c3a17bc9b8b010e9b3834b99b2fec0e9b1a73469ae3237e9a6f9d909a2c86ee99b5081e996f2f4d98f4454498da40c398d3df8998636bbf98594b8498465a7d977a19f69758a7fa972b49bc970ee7459631f167961a90139606f86f9601fc7395f5585f95f2c4f6956870619533171e95317b1b952d84f8947052bf94649efa945f04c89432c4619387f3139356fb89931e785192fd625092f8097f92c49f5a92c07c289279eafa924d9c759209a6609205d12a91e6983d91c45f66919d30bc9193c3f3912be68e90abe62b904d46d08fd925d48fd048e28fc3eaba8eed27798e57380e8e55ab488e5358248e35e506
  | 5, 11 => 0xab9c29b9ab455871aaf4a897aa7fd5c6aa67e611aa0b27dba9b615bea994c2b6a83fa4ada80b6768a7af5e17a76625afa761c5f0a74832bda7402b2ea720c412a71550b8a6d91a4fa6cf8c91a6cf7934a6b7f7a0a6927e36a68fadf3a688a08aa656e7c3a640d54ca5eb7ddea5e0f3d7a5894032a5860be7a55a74b0a517c1f0a5024928a4c91966a4afc1c5a44e6c8ea3c474e7a360309fa2f7c798a2f6125ca2822732a25f8e54a258083ca210f606a1172848a0c89a53a0c1d40aa074ef029f5d440c9f28829d9ee36dd59eccec0a9eb5cfe19eb2ed179e8dd9029e7a808a9e306dd19dd9ea629dc023059d6fc8f59d098c519d07c8ca9cee21cd9ce92082
  | 5, 12 => 0xba1c4224b9e573e4b9d2e6acb9d08c15b9cd3d68b9cb3344b8ad7f39b8749894b8509e1fb7dbe09bb7b29f24b7a351a3b755253db72f1013b6d032a5b698a011b68a4ec4b65ace33b649d858b645556bb5a724e5b58fea87b58bc654b58baf65b57eb71bb5379186b52cb270b51e74c3b5058be7b4ffa72ab4fdb552b4de47eeb4a9ac4fb47a33c7b34b8815b3487eb5b2f9fbd7b2d771ebb2ac420db2850406b2727b01b22aedb1b2107fccb1ce4744b1b320d6b19da80eb17f4a1cb0afbbb6b088d264b07bbb3cb075012cb04b57e4b043c4f8afbdf924af35fc04af3504c1aebf4213ae5f5ab6ae1a46bfade3b66aad84b975accb79afacb5262fac11f89b
  | 5, 13 => 0xc7f3b449c7af3e81c7abe21cc769850bc71c2625c6fddcc1c6c0ce4ac6bd50f6c69134bfc60715a0c5f545eec5f2776ac5ebaa19c5e399fdc5d17f93c5a0bc33c59c8622c5769d1cc56ca22bc5472e34c4f8b4ddc4bce472c4573584c3f2edc9c33d36f0c2856a2fc26d7433c22bc2f8c17ee991c14a5b8ec108c83ec0fb0f87c07d2ccfc0142c05c003e921bfcef5f8bf3f03b7bf176e63bec9fad7be40990cbe251f1ebe02c72ebde87088bde7287ebdb26f93bd9f315ebd1e8435bcda1c8bbcbad3a3bcb6816ebca2df68bc82cd3abc73d320bc51f8d3bc4af4cebc254964bbca9038bbaeac0dbb9335d1bb5cf69abb0ab1c1bae9c2f0bad9efc2baca3eaa
  | 5, 14 => 0xd7f74064d7beaccdd7b0afd5d7a4c347d7766248d75cce08d6c76f17d6ae20bad6871de9d64be3f6d62dfe99d6169237d5218509d4b4dbd7d48eede0d47b0a26d3fa6733d3dbeed1d3bb1c89d3988779d38e3526d355e9aed3367c50d3011eefd2ec9e12d2e33d95d2ce36d3d2a19f05d2422f7ad2026a49d1efbd0bd18fd6add15bca1bd131f07dd11a34bbd07dd17dd0529b9bd04f4769d00ca78ecfe7f674cfd61482cef4e31acec41f20ce9bae59cdd158b1cdc5c0efcd6f5d7ccd1bd4d9cc526e38cc30f845cb44a517caaf2155ca6a4f5ac9723bc0c94af8bac92249cbc8f9af64c8e55ee7c8aaa2a0c85313d9c847f7b8c8400c60c83b68bac838169c
  | 5, 15 => 0xe3cd2715e3b3cdd7e3489015e3451700e33fb3c4e3337c46e314961fe2b37d6ce2732dc8e24d63abe1cb61fee1c8b963e1c4ef9de1bf96cce18b382be14277ade13dadcde11ef245e0fbf505e0c609b9e04e7595e017178ce0001163dff76d0edfb2d70adf4cbc42df332520dec2fc49debb4b64dea24debde9978adde7bc926de711e67dd780f48dd5061ecdce4b188dcac43bddc078996dbd0fff0dbbfc9c3db8b834bdb7d5d7adb70220adb6c606cda76c366da6b1fe8da537008da499a3bda495288da0e89c1d9fc28ebd9c9a431d9b42b69d960ce75d937cfa8d8f0a8fbd8d9e978d8d3c869d8c470b0d8af0c8ed8997d34d8876c2bd86ba574d859518d
  | 5, 16 => 0xf19d343af17885b4f1385405f054d6b3f04cd8f9ef924ed6ef727ca4ef493bb6ef492c0bef433c3bef324156ef102f1cef102adceee96a41eed42203ee679ff3edc88810edc18e4eed7b0c26ecf0a546ec993de7ec696376ec30daf8ec2b8227ec084871ec050bdeebb1794beb735b7feb49ab8eeb249dd9eaed0ffbea74cc9cea18acbfe9f4eed3e9eff5dce99f107be96ce898e96347a6e957ad7ee8ee5800e8d06baee8859f11e880ea3de83f6d4fe83b3bdfe788c630e76f9db5e7337c71e6c6a498e6742d63e65d21d5e65ca490e5e9e77ee5c296c6e59f57d4e57e2131e55cd9d3e53b7b3fe4d0671ae4bf5b63e4953cd9e46836a8e4568aa1e4098050
  | 5, 17 => 0xff7150baff694a6aff63f199fee8feb7fec8bf2dfea5f6b1fe92c84afe2cbfc3fe22bd51fe201c31fe0fd99afe08e54afd49d960fd37faa6fd1cb711fcd77fedfcb17198fc9d3e49fbbd2346fb7326b3faff73f6fac1ce00fab41671fa970b5efa152de4f9ebca0af9c84bc8f9ba6bfdf971c79ef8c33da4f88d4e8ff85d38cdf7f7cad5f7de6ad3f7a7a401f777e805f72fdda0f6cbef38f6a20a2cf687f9d1f6782336f66d5357f64304bcf61ff699f61a9dc8f60e5294f55a79e4f50128d5f500f331f486daccf4429f86f4289207f427506cf3e1d4aaf3d8d3f3f3c398d9f3a17601f3521ca4f2ef1263f2ecd598f2d60a2cf26d34e9f20eb813f1c0a5ba
  | 5, 18 => 0xffe65423ffe1985effd43436ffa4f0bfff9fc3d0
  | 6, 0 => 0x13d3d5aa13bcccb013b45aae137a88fd1318f6721252c7fe12518a1a123d766411f189ee11bc967a1162bb26114cacdb11228fcc110e5d16108d6dfb107e9cd91073d4a31064562710472cc60f1d4f220eecf1720ee46b7e0edf44480e239eb20d8bff020cfc97570cb26ec30cb0c0710c9536490c6db15d0c6a680a0c1f0e000bbdcae60b399cc60b2913090b1211600a4423ee0916179c08a9cc26089f33cb0898f0cd0889bb0307ca88f7071954df0711436506fc084b068b88000625450a05fd5b98053de0eb051651540514648204971f27040f9ee5030a85b50298d1d7024753ff0232bda8020c91750143c50100f0f7d200d2cec200bf5a2e00ab1040
  | 6, 1 => 0x2458c7552427675d241d4e5323f7ce7d23c7684123625cbf233e2fb22335a38b2284770821e1a5bf21929846216351582151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21fcdac661face0891f8163731f2268931e99e3811e46412c1e3fc1051e268b4a1dc4750a1d96888e1d919b581d793c9f1cbeb3591c4fd5821bf18f371babc2941b27ec1c1afc76ca1abf489a1ab8ea191a8c5d501a6b01df19a03eb419421b8b183566f6182129ae180c4f2217b3255717a1d4e016be2ba416a993be16a2991316997c46162b89361606daaf15ec7f32157dfcbb151aebab14ba5037145a67be1426c875
  | 6, 2 => 0x3380075e337bd49d33201ef3331203073302167e32dbd39832d852ca328c7aad3237c454323545cd32227313320176c331c97665317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342e5ce8c32e33539c2df856482dd3b0c72d15b2c82c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2ae931522ada44522aac4f872a9081922a7002102a25a11829a703d029999734299687c8293ab390290b4a5328f9ea3a28b66c2d286c676f2844556e280f9e2127f476ae27b687b82783a867271c0af92710a2c326e78aef26c4925a265163c925d677f725b6467b24de895924ca8ed424b442f7
  | 6, 3 => 0x4769b008470a126f46e95f6c46e268c9468a39f0467a579345ecefed45bf80f7455ae2854509764244f5657844a77b0d4421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e422a5d574203767241b38e97416bc30e4131bcee40cf7f423faa0f863f904bf93f3fdaf63f39a0f53f08f0b43ef8d7bc3e7195ec3e3740d13e1787fc3e0563833dc3e2e03c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53aca590b3a8d9b7c3920297239084ce83907abd038ed936338d81a4f3882791f3800e7bd37f376e3379f1bc63747a33c3728610b3726a6e33686c9cc3635668a354283933499b06f33efb1fa33cfe40333ab47e9
  | 6, 4 => 0x5acdc93c5a9fccc95a2630c359fe078c59f055ac591f854a58f343c758c48c98587a953e5868a8445800af9357eef7d656b6aa0b56a42bcf566162e95597d1b054ebfe0954d9b58154d31b0054ba759953d9c15753a382e3532813f151a0668951940cc751554ac750c8629350b4682e509dca56507949fc5040efe94ff8981e4f161cee4e3aeacd4e0334ef4def34be4dbd02604d94237d4d02db804c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4b238a544b22cbbf4a5318cb4a3abaf44a1f669f4a13515249f6935349f314bd49aa6efd49a63be6499bdcec4964c3174926913c4913bc09490ff18948f3301948509f2348476cbe47fb653f47cd49bb
  | 6, 5 => 0x6f222de16e86f1a16e67fb316e1475e36dba8b396d508f746d2c97716d15c5bb6cd24f296c35b3346c1b06786bfca8066bdd55766bd916aa6a7a24be6a154a5669312ed568d38480689d6acd6899b2cf68085fc3674fca3a672bcafc668268046680b25b6645b3a56628f90d65b5203965440bea648dba39647c700c64452b846424cfef6403955062e996dc62a9da60626c9aee61ae9954613ba46160f571d2608d6d446059882c6058469f5fa7d13f5f8f9c1d5f7664e15f634dc05ecc520e5ea5d7675e6e6bde5e3d3ec55e099f4d5e07eeb55d3fcaab5d1606c25cf912485c9d32895c93f7045c909a9e5c5e339a5c49674a5bde174d5b419de15b1c856a
  | 6, 6 => 0x81e3a36a81e036f781a360e58199b4cf8191497781752d298115ff06804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567e6f39f97df672ba7dcd5ae67d8b91417d4d035b7d483bb77c70acdb7c6ec5527c4e6ee57c45ad7e7c12c6ab7b3afd9f7b301d977b10ef017aee79cd7ae1cc027a3e34e07a1b7382793b922178ed8fab78e5caf77893c61a7826769477d2768077c869c377bc7acf7778a69a7733446677255e1c77161f99762b060776257b457608388a75e3984675a50a60758f9198755c5676754f335c74cc0a5b74808b227320675172b5b260720dae277202970771c040997147ddb07134d34870caec667094e4687051442e6fde726c
  | 6, 7 => 0x96a2744c9631f167961f70ec960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e99497c384945f04c893dd017f93d864889387f31393566aa39306df01929ce33c926bdd1391a67efe918653129167163a901a8c90900c538b8f68ffbf8ee8e5178e2d73338d5e72bd8d13ca228cc4b79b8ca5c5cb8c60d3658c2ce74c8c2983ba8c283f288c0f4c408b9539878b754cd58b5ee6068b5e8acf8af4ea418a61ad658a3e9f4289b7e9ab899b077d89917c1f896d46be88a54dd588312cd987f77c9c87f62e2887b401de868fea9e8663ed938654e0008533794e851cbea084b43a9184a986b683cd53da83673d73828aeb1582859975
  | 6, 8 => 0xaa0b27dba9f8df53a98c50e3a9578f43a9399454a9050f13a727e641a6efb4ada6abb062a66b02e7a656e7c3a547fd17a517c1f0a49b422ba33b3f73a309b862a264a4c8a2421a9da228bd1ea1e21acea1781f09a1537116a138e8c2a0f1c4f4a05598a79fb13b5a9fa82ea49f58456f9f47bbb29ee135369e7a808a9dcdfd5f9d6fc8f59d60278a9d5987ce9cd7c86e9cc9eb919c71b1e49c296cd39be0d8e19bd87a229b2fec0e9b1a73469b13b0519ab8b7ce9a8677eb9a8478e99a5088a29a2c86ee99a208f79955506a9949cbf999330d2b992c389698c33da398c0fff498995e8e98758bd397b44c86978f8c23977fb57d9711b12696d76d9f96d169f5
  | 6, 9 => 0xc09048bdc05c9a54c021465fc0162ac8c003e921bfbcc91cbf982cf8bf8b44f0bdc03678bdb3e450bd87199fbd27e8bbbd1e4c92bd158983bc97c672bc4af4cebc2d8309bc1b571dbbe6bb7ebb8024b6bb1d02e4ba4012e6b9cdc7a0b9586fefb8bf053ab8b91c13b7f033fdb74b3e38b74203acb698a011b65ace33b6245d62b5eea7e8b5caf07ab566e058b4368c92b3f83c3eb3df80e7b379c6fbb2c3e744b2601deab1b320d6b193d19cb17e4e9cb17d5d6cb1679528b13c39dcb0e3d783b0e18d4fb01eb719b01037e0afa94676af5c2a1baf455a95aed4c7cdade3b66aadbee75dad78ba00ad4d1a65abd1ce00abadfb45ab4cedb1aaca9169aab824ef
  | 6, 10 => 0xd5067746d4d32304d4a036c4d4823c91d3c8b82fd392c3c9d2869fc0d1fce127d1f6bef8d18fd6add14559c6d131f07dd0bfbff8d04f4769cffc5625cfab6502cf14380ccee2f620ced8a4abce5e7691ce22c4f4ce0cb97dcd974070cd10d5feccd6c929cc743a09cc526e38cc42b533cc35c40ccb54035dcb44a517caf3b50fcaae8294ca821623ca33a57dca063748c927175ac9202378c87e89e0c81ab465c74e1866c730abb0c71353fdc6936ca8c5906acac5622e4dc54f379bc5475b0fc4cc410ec4421c25c39557abc3281db1c300d66fc26d7433c25502c8c216fef1c200fca8c18feadcc1792907c167c752c13b59b7c11f18b5c0cd5560c0913df2
  | 6, 11 => 0xe9e711a8e9bd5441e97bcb6ae920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee766eb92e71c54f6e6c6a498e6a496e0e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e5a9966ae56514f8e5627e90e4bbaa12e4716d0fe36a6108e3451700e334c597e30e0f1fe27d7739e1c4ef9de1c42e7fe1933521e18661b7e1077c27deee27ecde5fb41fde00f521dde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd293507dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb70b12adb4f75d6db399693dab80af6d9c9a431d94ee17bd8e0665fd8d3399bd8b486f5d8af0c8ed7a4c347d62ae13dd5bfeeb8d541c232
  | 6, 12 => 0xfcd77fedfc4243fafbdf5e92fb579f69fa9f5b04fa0265aef9ce9059f9ba6bfdf9b7fa5ff979ff51f91bc0fbf8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f78bea83f76d0a1af7403d5df6d64198f6a2d07af6782336f670783cf62e76c6f566c459f50128d5f48b452bf4662174f43dba5df42f49e8f365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f226975ef2184e9af1365899f101ad9ef0e60ae7f0cdc61bf0a05725f03b6c13f002dfd9efee9e34efaeab31efa6e514ef860791ef0e13f6ee4d150fee2bd2d8edb739eced80b709ed750da2ed559ca8ec993de7ec8750edec30daf8ec2f8c84eafad8feeaddbe6feadcbe92ea4becf7ea18acbf
  | 6, 13 => 0xfffb26d5ffc22430ff7b92f2ff694a6aff63f199fe6ceccffd54fe89fd2be6b5fcf7cf8a
  | 7, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb29b2fec0e94c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0x33003300330033000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc
  | 0, 3 => 0xff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055
  | 0, 4 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000020202020202020200000000000000000000000000000000000000000000000000ffffff00ffffff
  | 0, 5 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa
  | 0, 6 => 0x2222000022220000000000000000000000000000000000000000000000000000220022002200220000000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00000000
  | 0, 7 => 0x30303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000002222222200000000
  | 0, 8 => 0x33ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000003232323232323232
  | 0, 9 => 0x55555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f
  | 0, 10 => 0x888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff
  | 0, 11 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a0000000000000000000000000000000000000000000000008888888888888888
  | 0, 12 => 0xaa00aa00aa000000000000000000000000000000000000000000000000000000aa00aa00a000a000000000000000000000000000000000000000000000000000aa00aa0088008800000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa00a000aa00a000000000000000000000000000000000000000000000000000aa008800aa008800000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000aa00000000000000
  | 0, 13 => 0xaa00ffffaa00ffff000000000000000000000000000000000000000000000000aa00ff00ff00ff00000000000000000000000000000000000000000000000000aa00ff00aa00ff00000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00ffffffff000000000000000000000000000000000000000000000000aa00aa00ff00ff00000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 0, 14 => 0xaa88aa8888888888000000000000000000000000000000000000000000000000aa88aa8800000000000000000000000000000000000000000000000000000000aa88aa00aa88aa00000000000000000000000000000000000000000000000000aa888888aa888888000000000000000000000000000000000000000000000000aa880000aa880000000000000000000000000000000000000000000000000000aa80aa80aa80aa80000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a
  | 0, 15 => 0xaaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aaa0aaa0a0a0a0a0000000000000000000000000000000000000000000000000aaa0aaa000000000000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00000000000000000000000000000000000000000000000000aaa0a0a0aaa0a0a0000000000000000000000000000000000000000000000000aaa00000aaa00000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00
  | 1, 0 => 0xaaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000aa000000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0
  | 1, 1 => 0xaaaa888800000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffffffff000000000000000000000000000000000000000000000000aaaa0000ffff0000
  | 1, 2 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa888888888888
  | 1, 3 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8
  | 1, 4 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa
  | 1, 5 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 1, 6 => 0xaaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 1, 7 => 0xaaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb
  | 1, 8 => 0xaaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb
  | 1, 9 => 0xaaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aaff00ffaaff00ff000000000000000000000000000000000000000000000000aaff0000aaff0000000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffffffffff
  | 1, 10 => 0xafafafafafafafaf000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffffffaaffffff000000000000000000000000000000000000000000000000aaffaaffffffffff000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaff00ff00ff000000000000000000000000000000000000000000000000aaffaaff00000000
  | 1, 11 => 0xcc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000babababababababa
  | 1, 12 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000
  | 1, 13 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000cccccc0000000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 1, 14 => 0xcccccccc88888888000000000000000000000000000000000000000000000000cccccccc88880000000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00cc00cc000000000000000000000000000000000000000000000000cccccccc0000cccc
  | 1, 15 => 0xccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000
  | 2, 0 => 0xcccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000
  | 2, 1 => 0xccccffffccccffff000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffffcccc000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ccccccccfcfcfcfc000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccccccdddddddd
  | 2, 2 => 0xeaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccfcccfcccfcccfc
  | 2, 3 => 0xeaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eac0eac0eac0eac0
  | 2, 4 => 0xee00ee00cc00cc00000000000000000000000000000000000000000000000000ee00ee00aa00aa00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececccccececcccc
  | 2, 5 => 0xeeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ee00ee00ff00ff00000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 2, 6 => 0xeecceecc00000000000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eecccccccccccccc000000000000000000000000000000000000000000000000eeccccccaa000000000000000000000000000000000000000000000000000000eecccccc00000000000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 2, 7 => 0xeeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeccccceeeccccc000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecceeccaa00aa00
  | 2, 8 => 0xeeeecccc00000000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000eeee0000aaaa0000
  | 2, 9 => 0xeeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeccccaaaa0000
  | 2, 10 => 0xeeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeecceeeeeecc
  | 2, 11 => 0xeeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa
  | 2, 12 => 0xf0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eeffeeff00000000
  | 2, 13 => 0xf0f08080f0f08080000000000000000000000000000000000000000000000000f0f05050f0f05050000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000f0f0f0f0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f00000f0000000000000000000000000000000000000000000000000000000f0f0000000000000
  | 2, 14 => 0xf0f0f000f000f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c0c0f0f00000000000000000000000000000000000000000000000000000f0f0c000f0f0c000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000f0f0a000f0f0a000
  | 2, 15 => 0xf0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000
  | 3, 0 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 3, 1 => 0xf0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0fafaf0f0fafa000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f5000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff
  | 3, 2 => 0xf5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fffff0f0f0f0000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0
  | 3, 3 => 0xfa00fa00f000f000000000000000000000000000000000000000000000000000fa00fa00aa00aa00000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000fa000000fa000000000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0
  | 3, 4 => 0xfaaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000fa00ff00fa00ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa00
  | 3, 5 => 0xfaf0f0f0f0f0f0f0000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000faf0aa00f0f00000000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000faf00000f0f00000000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000fac8fac8fac8fac8000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 3, 6 => 0xfafa000000000000000000000000000000000000000000000000000000000000faf8faf8faf8faf8000000000000000000000000000000000000000000000000faf8faf8f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0aa00aa00000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0
  | 3, 7 => 0xfafac8c8fafac8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000aaaa0000
  | 3, 8 => 0xfafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000fafaf0f000000000000000000000000000000000000000000000000000000000fafaeaeafafaeaea
  | 3, 9 => 0xfafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaf0fafafaf0
  | 3, 10 => 0xfafafffffafaffff000000000000000000000000000000000000000000000000fafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa
  | 3, 11 => 0xfcfc0000f0f00000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafffafffafffaff000000000000000000000000000000000000000000000000faff0000faff0000
  | 3, 12 => 0xfcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcccccf0f0c0c0000000000000000000000000000000000000000000000000fcfcccccf0f00000000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfccccc00000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 3, 13 => 0xfe00fc00fe00fc00000000000000000000000000000000000000000000000000fe00ee00fe00ee00000000000000000000000000000000000000000000000000fe00ee00fa00aa00000000000000000000000000000000000000000000000000fe00cc00fe00cc00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000
  | 3, 14 => 0xfeeefeeefeeefeee000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feccccccfecccccc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fe00fe00fc00fc00000000000000000000000000000000000000000000000000fe00fe00fa00fa00000000000000000000000000000000000000000000000000fe00fe00f000f000
  | 3, 15 => 0xfefcfefc00000000000000000000000000000000000000000000000000000000fefcccccfefccccc000000000000000000000000000000000000000000000000fefccccc00000000000000000000000000000000000000000000000000000000fefc0000fefc0000000000000000000000000000000000000000000000000000fefc0000f0f00000000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0f0f0f0f0
  | 4, 0 => 0xfefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefe0000fcfc0000000000000000000000000000000000000000000000000000fefe0000fafa0000000000000000000000000000000000000000000000000000fefe0000f0f00000000000000000000000000000000000000000000000000000fefe000000000000000000000000000000000000000000000000000000000000fefcfefcfefcfefc000000000000000000000000000000000000000000000000fefcfefcf0f0f0f0
  | 4, 1 => 0xfefefcfc00000000000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeefafaaaaa000000000000000000000000000000000000000000000000fefeeeee00000000000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefecccc00000000
  | 4, 2 => 0xfefefefefcfcfcfc000000000000000000000000000000000000000000000000fefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefcfcfefefcfc
  | 4, 3 => 0xff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00cc00ff000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe
  | 4, 4 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00
  | 4, 5 => 0xff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000
  | 4, 6 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff33ff00ff33
  | 4, 7 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 4, 8 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc
  | 4, 9 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff00000fff00000
  | 4, 10 => 0xffff0000f0000000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa
  | 4, 11 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000
  | 4, 12 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff
  | 4, 13 => 0xffffcc0000000000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 4, 14 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000
  | 4, 15 => 0xfffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000
  | 5, 0 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000
  | 5, 1 => 0xffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000
  | 5, 2 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333
  | 5, 3 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00
  | 5, 4 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa
  | 5, 5 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x951ed78ce2c809e33
  | 3, 0, 0 => 0x97e2c78dbb49522c78c864a2a1d77cb449522c78c824a021a61d364a2a2c77d48497e24784b449521c7a8b4497e25784b44a2a1c77cb449522c78d5d49522c78dbe4a2a2c78d424a019a61d0449522c78cb4496e216cd044
  | 3, 0, 1 => 0xa2a2c7ed0449522c78c9f4a2a2c78d404a2a5f7b5e349522c82de3497e2c829e3497e2c785bd49522c78d52497e2c78dc9497e2c7f5874a2a2c77d4a49622c784b449ca2c77cb4496d874950449522c78c68495224794b44
  | 3, 0, 2 => 0x97e2c785cd4a2a2c811e349522c78dd54
  | 4, 0, 0 => 0x96e21755874116548b1e15a8b45a2a5f8b1e32d168a9522c78cb459522461d042d165f8b1cb61cef59522c6f96a3bd65f8b1ea724ef5a2a2c5a9423bd68a8b172509045a2a588b1e52d14009522c78cb4497e255f0fa2d165b885874109f597e257a1042d165b88587410645
  | 4, 0, 1 => 0x9522861d0427d68a8b20661d0459522c6e9873bd65f8b20f61d0459ca1d61ce62d168a8b1fc61d04597e2c725873ed68a97e2c78dbe595e2161d042d16548b16a574ef5a2a3f5a8e12d16548916a410b45a025f6818741168a97df9591045a2a5f7cd873bd68a875e061cb45
  | 4, 0, 2 => 0x96e215a9042d168a97d874106e5a2a5f93d9f41165f8957c3bcb45a2a5f61d2941165f8b21161d045a2a5f8b1ad41165f8b20a795875a2a1d5d4e62d168a9d62c77cb459522c5a95141168a8b2065a9045a2a5f8b1e35756548b183400b45a2a2c5d94241165b88587410b45
  | 4, 0, 3 => 0xa2a5f8b1fe61d68a97df17a8ef5a2a5f7b18741168a97e2c7e1045a2a2c5a94b41165f8b187581045a2a2c5a93141165f8b2115a904597e2c600ef27d65f8b20a7956a5a2a836698741168a97e2c795bd597e2c61cef3416548a1d561d045a2a5f8b1f561d6548a187410675
  | 4, 0, 4 => 0x97e2c7fd8741165f8b1b761cef596e2c61cef27d6548b1833bcb45a2a2c811ea3bd6548b16a3bc8259522861d042d168a97e1c7a8b459521c61d042d165f8b1b161cef59ca2c5a8e62d168a8696a3b0b45a021a61d0427168a869793b0b45a7e5f8b1b141165b88587575045
  | 4, 0, 5 => 0xa2a5b61d284116548a18757504595e2c61cef2d16548b1e361cb45a2a2c8158741168a97e1d61d3a5a2a5f8b1e57356728b1e061cb45a2a5f8b1874cd680869d561d045a2a5f901874a169e97e2c784b45952285a9042d168a8b1df410865a2a5f60128411680869874109f5
  | 4, 0, 6 => 0x97e2c8296a41168086979410b45a2a83869874d968a8b1e55a94259ca2c5d4e62d168a8b2067acdd5a2a2c8191541168086987410b4597e2c8298741165f8b21161cde5a2a2c5a94a39968a8b1e561d4258b2118198741168a97e1d61d3659522c78d6a2d168a97e2c7a9485
  | 4, 0, 7 => 0xa2a2c80d8741168a8b16a501045a2a5f895b441168a8b16a410cd597e2c6015141168a97e1d7a8b459e62c5a8ef2d168a8b1e061d4a5a2a5f7c58741165f8b1bb5a8ef5a7e5f8b1e12d16548b16a3bc86597e2c845eb3756548b1e3410b45a021a5a9042d165f8b1bb61cef5
  | 4, 0, 8 => 0x97e21600ef2d168a97e2c78c865a2a2c6e9873b16548a187410825a2a5f6858741165f885803f4b45a2a2c8118741168a97df061d045a2a5f8b1874f568a97e2c6cd045a2a5f8b1874d568a97e4661d245a2a5f8b1874d968086987575045a2a758b1874c565b88580410b45
  | 4, 0, 9 => 0xa2a5f685924116548a187400b4596e2161cef2d168a97e2c61d34597e2c725873e96588b17c3e8b459622c7a1042d165b885873f4b45a2a2c819873bd6548b16a3bc6859522860d042d165b8b18754504597e2c845ea41168a97e25794b45a2a5f8b16a4d96a397d87495045
  | 4, 0, 10 => 0x97e548b1e32d168a97df361d04597e2c705873bd65b88569410b4597e2c7a9c941168a97e2c790b45a2a2c5a94241165f931643bcb45a2a5f7c98741169e9522c794b45a2a5f8b1e31a16548a187410b0597e2c845873bd68a97e24794b459ca5f8b1874e965b88587410865
  | 4, 0, 11 => 0x97e2c725873bd6588b17c3bcb459ca5f8b1ea2d168a97dee7956a5a2a5f935a041168a97df35a90459522861d042196568b16a3bcb4596e2161d041a16548a1873bcb459521c61cef2d168a97e2c6bd045a2a5f7b9e561d68a9d22c77cb45a022c6e98741168a8b20961ce65
  | 4, 0, 12 => 0x9522c5a9523bd680869873bcb45a2a5f7c5ea4116548a187410685a021a61d0426568a8b175509045a021a61cec2d168a97e2c80104597e2c8218741165f8b1c95a8ef59be1a61d042d16749522c7a8b45a2a5f61d294356588957c410b45a2a2c5a94141168a8b1df3bc865
  | 4, 0, 13 => 0x9522c77cef2d168a97df161cef5a2a5f8b1e354968a819f361d04596e2161d042b565b885874108559522c78cef2d165f8b1e8735045a2a2c811ea41165f8b2155f1045a2a5f8b1ab41168a97df661ce15a2a5f8b1ea52969c97e2c794b45a2a2c5a8ec21968086987410865
  | 4, 0, 14 => 0xa2a5f895b341168a8b20461cef5a2a2c819e561d6548b16a400b45a2a5f8b1b33bd65f845f361d0459522c5a8ef27d68a97e2c6d50459be2c5a9042d168a97e2c82de35a2a2c5a9403bd68a97def61d045a2a5f7b98741168086987410615a2a2c8356a4116548b1743bcb45
  | 4, 0, 15 => 0x97e2c725873dd6548b16a3e4b4597e2c84d873bd65f8b1e15a89f5a2a5f8b1e327d68a8b16a4fd045a2a708b1ea2d168a8b2067956a59522c7556a3bd65f8b2117a8ef5a8e5f885b341168a97df37acdd597e2c7858727d68a97da061cec5a021a61d041a168a97dee5a9045
  | 4, 1, 0 => 0x9522c5a8ef2d1680869873a4b45a2a1d5a8e62d168a8b1d861d045a2a5f8b1e375568a9622c6d1045a022c5a90421965f8b1cd5f0ef5
  | 5, 0, 0 => 0xa2a5f8b1eb5d4b46a2a5f9022c61d5d6a2a5f8b187410a66a2a5f89587410b46a2a5f8b1874107f6a2a5f8b1bb61d046a2a5f8b1a85a9046a2a5f8b1d761d046a2a5f8b1ac61d046a2a5f8b187410666a2a5f8b1874349f6a2a5f8b187410866a2a5f8b1874102d6a2a5f87587410686a2a5f8b1d53bc5d6a2a5f8b187410a96
  | 5, 0, 1 => 0xa5a5f8b1c961d046a2a5f8b172410b46a2a5f8b1793bcb46a2a8186987410b46a2a5f8b187410806a2a5f8b187410606a2a5f8b1b34109f6a2a5f93da8591046a2a5f8b16a3f4b46a6a5f8b187548ef6a2a5f8b1b3410646a2a5f8b187410d8697e548b1873bc866a025f8b1874109f6a2a5f8b1ea575046a6e5f8b187545046
  | 5, 0, 2 => 0xa2a5f8e587410616a2a5f8b187410a16a2a5f8b187410cf6a2a5f8b16a410866a2a548b16a410866a2a5f8b187410cd6a2a5f8b16a410a96a2a5f8b179410866a2a5f8b187410cb6a2a5f8b187531046a2a5f8b16a3bcb46a8e5f88587410b469e65f8b1873bcb46a2a548b16a3bcb46a2a5f8b187480866a2a5f8b187410d66
  | 5, 0, 3 => 0xa2a5f8b1c461d046a2a5f8b173410b46a2a798b16a410b46a2a5f8b187515046a2a5f93d64410866a2a3f8b16a410b46a2a7c8b16a575046a2a5f8b1d561d0d6a2a5f905873bcb46a2a8386987410686a2a5f8b1ce61d046a2a5f93d643bcb46a2a5f8b187501046a2a5f8956a410b46a2a5f8b1bb5a9046a2a5f8b1be61cef6
  | 5, 0, 4 => 0xa2a5f8b187410ca6a2a5f8b187528566a0e8086987410b46a2a5f8b18754d046a2a5f87987410b46a8e5f8856a410b46a2a5b8b1875750469da5f8b1875750460028a97e2c78cb45a2a598b1d561d046a025f8b1d561d046a2a5f8b1e161cb46a2a5f8b1c861d046a2a5f8b187574ec6a2a5f8b16a410806a2a5f8b187511046
  | 5, 0, 5 => 0xa2a5f8b187410c06a2a5f8b187418b46a2a5f8b187410926a2a5f8b1923bcb46a2a5f8b187410c36a2a5f8b1874105e6a2a5f91987384686a2a5f8b187410616a2a5f8b1be5a8ef6a2a5f8b187548f76a2a5f8b169410b4697e2c72587410ef6a2a5f8b187469046a2a5f93d64410806a2a7c8b1ba61d046a2a5f8b1be5c9046
  | 5, 0, 6 => 0xa7e5f8b17c575046a2a5f8b1e15a8b46a2a5f8a587410b46a2a5f8b1aa61d046a2a5f8b187410296a2a5f8e587410686a2a5f8b1d7649046a2a5f8b1c45a9046a2a5f8b192410866a2a718b187398b46a2a5f8b187574fd6a2a5f89187410b46a2a5f8b1e63bcb46a2a588b187410686a2a5f8b187474ef6a2a5f8b187575146
  | 5, 0, 7 => 0xa2a5f8b1873bcd36a2a5f8d987410686a2a5f8b187410986a2a5f8b187548586a4e5f8b1874109f6a2a5f8b1873acb46a2a5f8b16a410616a765f8b1873bcb46a2a5f89587575046a2a5f8b16a469046a2a5f8b1eb61d4a6a2a5f88580410b46a2a5f8b21561d046a2a5f8b16a54d046a2a5f8b21661d046a2a5f8b187574ef6
  | 5, 0, 8 => 0xa2a5f8b187434b46a2a5f8b1a061d046a2a5f8b187410bf6a2a5f8b16a574ef6a8e5f885875750460028a8b20661d045a2a5f8b172575046a2a5f8b1874107a6a2a5f8b187410686a2a5f8b16a410296a6a5f8b1873bc9f6a2a5f8916a410b46a2a838b16a410866a7a548b187410b46a2a7597e2c61d3a6a2a5f8b16a410926
  | 5, 0, 9 => 0xa7a548b16a410b46a2a7d8b1ba61d046a2a5f8b185410b460025b88587410b45a2a6c8b187410866a2a598b187410b46a2a5f8b1874d8b46a025f8b187410b46a2a5f8b1c44105d6a2a5f8b176410b46a2a5f8f587410686a2a5f8ad87410b46a9e548a187410b46a2a5f8b18741063697e548b1873bc686a2a5f8b1983bcb46
  | 5, 0, 10 => 0xa8e5f8b1873bc9f6a2a5f8b187545046a2a5f8b19e61d046a2a5f8b1ea548ef69ca5f8b187410866a2a5f8b16a410686a2a548b16a410686a2a5f8b187410776a2a5f8b187410a46a2a5f8b179410686a2a5f8b1b3410b469ca5f8b1873bcb46a2a5f8b187440b46a2a5f8b1d54105b6a2a5f8b1ba61cef6a2a5f8f5a061d046
  | 5, 0, 11 => 0x25f8b21161d045a2a5f8b1ca61d046a2a5f8a1874109f69d2548b1873bcb46a2a5f8b20961d046a2a5f8b16a434b46a2a5f8b1ae61d046a2a5f8b187410af6a2a5f8b1a05a9046a2a5f8b1c261d046a2a5f8b1874c9046a2a5f8b187410a06a2a5f8b187410d26a2a5f87987575046a6a5f8b1d561cef6a2a5f8b187410b76
  | 5, 0, 12 => 0xa2a5f8b187410bd6a2a5f8b987410b46a2a5f8b1873bc786a2a5f8b1874108c6a2a5f8b183400b4697e2c61d7c545046a2a588b187410846a025f8b16a410b46a2a5b88587410b46a2a5f8b1873bc276a2a5f8f56a410686a2a5f8b187574576a025f8b179410b46a2a5f8b1873dc9f6a2a5f8b1eb735046a2a5f93d64410686
  | 5, 0, 13 => 0xa2a5f8b1ca5a9046a2a5f8b1753bcb46a2a5f8b21161d046a2a5f8b1ae5a9046a2a5f8b187410a76a2a758b187398866a2a5f8b193410b46a2a5f93964410b46a2a5f8b16a545046a4a5f8b1873bcb46a2a5f8b181410b46a2a5f8b187410bb6a2a5f8b187565046a2a5f8b20761d046a2a5f8b187410c86a2a5f8b187410c46
  | 5, 0, 14 => 0xa2a5f8b16a410bd69522186987410b46a2a5f8a1d561d046a2a5f8b1eb3e8b46a2a5f8b18e410b46a5a5f8b1874109f6a2a5f8a187410676a2a5f8b1874108a6a2a5f8b177410b46a2a5f8b1d061d046a2a5f8b183410b06a2a6d8b187410866a2a5f8b175410866a2a698b187410866a2a5f8b1d961d046a2a5f8b192410686
  | 5, 0, 15 => 0xa2a688b187410866a2a8397da061d046a2a5f8b16a410a7697e2c61d0427c4d69ca5f8b187410926a2a5f8b1875750d6a2a5f8b1e5588b46a2a5f8b1ea3e8b46a2a5f8b1874f1046a2a5f8b1873a4b46a2a5f8b1ea380b46a2a5f8b187509046a2a5f8b187410846a2a5f8b187410656a2a5f8b1874a9046a2a5f8b1d561cf76
  | 5, 1, 0 => 0xa2a5f8b16a509046a2a5f8b1d461d046a2a5f8b1874103b6a2a7597e2c7a8b46a2a5f8b1f461d046a2a5f8b1873ccb46a2a5f8b187400b06a6a5f8b1873bcb46a5a5f8b16a4109f6a2a5f8b1874e8ef697e528b187410b46a2a6d8b16a410866a025f8b187575046a2a5f8b176575046a2a5f93164410b46a2a5f8b187410836
  | 5, 1, 1 => 0xa2e5f8b187410b46a2a5f8b187410756a2a5f8b1e561c9f6a2a5f8b1cd61cef6002548a187410b45a2a5f8b1c161d046a2a5f8b1873bc826a2a5f8b178410b46a2a5f861f361d046a2a5f8b18751d046a2a5f8b1f361d046a2a5f8b1873bc796a8e8a97d874a1046a2a5f8c187410b46a2a5f7cdd561d046a2a5f8b1ea3bc9f6
  | 5, 1, 2 => 0xa2a5f8b1874f9046a125f8b187410b46a2a5f8b17541092697e568b1873bcb46a2a5f8b2216cd046a2a748b187398b46a6a5f8b16a3bcb46a2a698b187410616a2a5f8b187410216a2a5f8b1874dd046a2a5f8b1dd3bcb46a2a5f8b1be4105b69ca5f8b187410686a2a758b187398926a2a5f8b19561d046a2a5f8b1872d02c6
  | 5, 1, 3 => 0xa2a568b16a410b46a2a5f8b1833bcb46a2a5f8b1e55a89f6a2a5f8b1ea754ef6a2a5f8b1874108d6a2a5f8b1873dcb46a2a5f8a187410b46a2a588b187410aa6a2a548a187410b46a2a5f8f187410646a2a5f87187410b46a2a5f7cdeb61d046a2a5f8b17f410b46a2a5f8b187528ef6a2a758b187509046a2a5f8b1873bc3a6
  | 5, 1, 4 => 0x97e2c755c961cef6a2a5f8b1e5755876a2a5f8b187505046a2a2c5a942410b46a7e5f8b17c3e8b46a2a5f8b1cd4105c6a2a5f8b183410866a2a748b187394b46a2a5e8b187410b46a2a5f8b187410856a2a5f8b187424b46a7e5f8b1e8410b46a2a5f8b21061d046a2a5f8b1eb374866a2a5f8b16a2d02c6a2a5f8b187410976
  | 5, 1, 5 => 0xa2a5f8b189410b46a1a5f8b187410b46a2a5f8b16a3dcb46a2a5f8b187414b46a2a5f8a16a410b46a2a5f8b1c961d046a2a588b17c410b46a2a5f92d64410b46a2a5b8b180410b46a2a5f8b1754106869522c61d6a3bcb46a2a5f895873e8b46a2a5f8b1873d4686a2a5f8b187410ad6a2a5f8b1873e8866a2a758b187398686
  | 5, 1, 6 => 0xa2a5f8b1e57556a6a2a5f8b187410ae6a6a5f8b187574ef6a2a5f8b18d410b46a2a5f885a061d046a2a5f7cd87410b46a2a5f8b187410726a2a5f8b1b461d046a2a5f8b1873f0b46a2a5f8b187410aa6a2a5f8b18748d046a2a5f8b18742cb46a2a5f91587380b46a2a5f8b16a410976a2a5f8b1874102a6a2a5f8b1874109b6
  | 5, 1, 7 => 0xa2a5f8b17b410b46a725f8b187410b46a2a5f8b1803bcb46a2a5f8b18753d046a2a5f8b1a961d046a2a5f8b187410a56a0a548b187410b46a2a5f8b1874103d6a2a5f8b16a410ad6a2a5d8b187410b46a9e548b1874109f6a2a5f8b187400866a2a5f8b18741cb46a2a5f8b1803f4b46a2a5f8b170410b46a2a5f8b187410c96
  | 5, 1, 8 => 0xa2a5f8b1ea3bcb46a2a5f895eb410b46a2a788b16a410b46a2a5f8b18756d046a2a5f8b1873bcb06a2a5f8b1b45a9046a2a5f8b16a410aa6a2a5f8b1c061d046a2a5f8b1d561cfb6a2a5f8b1874e8556a2a5f90187384b46a565f8b1874109f6a2a5f8b180410866a2a5f8b1873d8866a2a5f8b1c95a9046a2a5f8b1b261d046
  | 5, 1, 9 => 0xa2a5f8b187574f7697e2c725873bcb46a325f8b187410b46a2a5f8b1e561cb46a9e548b1d561d046a2a5f8a187575046a2a5f8b187410396a2a5f8b1873bc916a2a5f8b187410cc6a725f8b16a410b46a2a5f8b1873b4b46a8e5f88580410b46a2a5f875874109f6a2a5f8b1ea410866a2a5f89d87410b46a2a5f8b1e361cb46
  | 5, 1, 10 => 0xa2a5f8b1e5374b46a2a5f8b1e35a8b469522c5a9043bcb46a2a5f8b1875490460028086987410b45a2a83869874109c6a2a5f8b1f961d046a2a2c5a95d509046a2a5f919874c0e16a6a5f8b187545046a2a5f8b1a361d046a2a5f8b1875210469522c8856a410b46a2a5f8b187410936a2a5f8b1874108f6a2a5f8b1bf61d046
  | 5, 1, 11 => 0xa2a5b8b1873bcb46a2a5f8b187539046a2a5f8b1e55a8b46a2a548b1e55a8b46a2a5f8b16a410396a2a5f8b183410686a2a7c8b16a410866a2a6d8b187509046a2a5f8b1b44105d697e548b187548ef6a2a5f8b187410766a2a5f8b1eb374686a2a5b8b1873f4b46a2a708b1873bcb46a2a7c8b16a3bcb46a2a5f8b190410b46
  | 5, 1, 12 => 0xa2a5f8b18750d046a2a5f869874a1046a2a8086987410b46a2a5f8b1e536cb46a2a5f8b1a861cef6a2a5f8b1a35a9046a2a5b8b187410866a2a5f8b1e56f9876a2a5f7cd87575046a2a5f875d561d046a2a5f8b1873e8686a2a5f8b187410966a2a83869874109f6a2a5f91a2c61d4a6a2a5f8b187574586a2a5f8b1873b0866
  | 5, 1, 13 => 0xa2a5f8b16a574586a8e5b88587410b46a7e5f8b17c3bcb46a2a5f919873849f6a2a778b187509046a2a5f8b182410b46a2a5f8b1873f4866a2a5f8b187541046a2a5f8b1c561d046a2a5f8b1874c1046a2a5f8b187410c76a2a5f8b1873ecb46a2a5f8b1c761d046a8e5f8b187545046a2a5f8b187408b46a2a5f8b16a549046
  | 5, 1, 14 => 0xa2a5f8b1e3410b46a2a5f8b187410c66a2a5f895873bcb46a7e5f8957c410b46a2a5f8b187410366a2a5f8b1874e8e169522c869873bcb46a2a5f8b1873bc866a2a5f8b1e56f96a6a7e5f8b17c410866a2a588b1874109f6a2a5f8b1eb368b46a2a5f8b187400686a2a5f8b187519046a2a5f8b187498ef6a2a5f8b16f410b46
  | 5, 1, 15 => 0xa2a5f8b187410816a2a5f8b1874109c6a2a5f8b16a4c1046a625f8b1873bcb46a8e5f885873f4b46a2a5f8b16a410c76a2a5f8b18747d046a2a5f8b2167a9046a2a5f89587410666a2a5f8b180410686a2a5f89587410866a2a5f8b1ea574ef6a2a5f8b1c75e5046a2a83869d561d046a9e548b187410b46a765f8b17c410b46
  | 5, 2, 0 => 0xa2a5f8b187410646a2a5b8b169410b46a2a5f8b1c361d046a2a5f8b1874106a6a2a5f8b16a3bc866a8e5f88587410866a2a5f8b18749d046a2a5f8b172410866a2a5f8b16a519046a8e5f885873bcb46a2a5f8b20d61d046a2a5f8b1723bcb46a2a5f8b1b961d046a2a5f8b1e561d5d6a2a5f8b187410d46a2a5f8b1873bc806
  | 5, 2, 1 => 0xa2a5f8b16a47d046a2a5f8b1794109c6a2a5f8b1874108b6a2a588b1d561d046a2a5c8b187410b46a9e548b16a410b460028a97e2c61d365a2a5f8a987410b46a2a5f8b174410b46a2a5f8b1874109f6a2a5f8b1874108e6a2a2c5a9042d02f6a2a5f8b1df410b46a2a5f8b187500ef6a2a5f919d561ce16a2a5f8b1ea410686
  | 5, 2, 2 => 0xa2a5f8b187410ba697e548b187400b46a2a5f8b1874bd046a2a5f8b1e55a95d6a2a5f8b187489046a2a5f8b187510ef697e548b1873bc9f6a2a5f8b1042d03f6a2a5f8b16a4109c6a2a5f8b1c461cef6a2a5f8b1cf61d046a2a5f8b1874108769be5f8b187410b46a2a5f87587410b46a2a5f8b187410ac60028a97e2c6cd045
  | 5, 2, 3 => 0xa2a5f8b1875790d6a2a558b16a410b46a2a5f8b1873c0b46a2a5f8b187410746a2a5f8b1873bc926a2a7c8b16a410686a2a5f8b16a4109f6a2a548b16a4109f6a2a5f8b1873bc616a2a5f8b16a410646a2a5f8b1794109f6a2a5f8b187410d56a2a5f8b1a561d046a2a5f8b192410c76a2a5f8b20161d046a2a5f8b18754cef6
  | 5, 2, 4 => 0xa2a5f8b1b44105a6a2a5f8b187491046a2a5f8b1fa61d04697e548b1d561cef6a2a5f8b21661cef6a2a5f8b1874ad046a2a8386987410b46a2a5f8b21861d046a2a5f93d644109f6a2a5b8b187410686a2a5f8b1d561d046a2a5f8b187410246a2a5f8b1874106769ca5f8b1874108f6a2a5f8756a410b46a2a5f8b1873b0686
  | 5, 2, 5 => 0xa2a5f8b1d55e5046a2a5f61d644a1046a2a5f68187410e16a2a5f8b1874e8586a2a5f8b1874fd046a025f8b187410996a825f8b1c961d046a2a5f8b1bc61d046a2a5f8b1873f4686a2a5f8b1874b9046a2a5f8b1e261cb46a9e548b187575046a2a5f8b187410c16a2a5f8b1c05d5046a2a5f8b1d0601046a025f8b1873b0b46
  | 5, 2, 6 => 0xa2a5f8b1c661d046a2a838696a410b46a2a5f8b187561046a2a5f8b2185a9046a2a5f8b187410b66a2a5f8b1924109f6a2a5f91987384b46a2a8386979410b46a2a5f8b1874ed046a2a5f8b18755d046a2a5f8b1873bc686a7e5f8b17c410686a2a5f8b1d55a9046a2a548b1d55a9046a2a5f8b1874b1046a2a5f8b1874103c6
  | 5, 2, 7 => 0xa2a5f8f5874a1046a2a5f8b21361d046a2a5f8b1ea384b46a2a5f8b1bc5a9046a2a5f8b1e25a8b46a025f8b1873bcb46a2a5f8b18754c576a2a5f8b187434866a2a5f8f5873bc686a2a5f93dd5591046a2a5f8a183410b46a2a5f89587410686a2a5f8b1874a1046a2a588b187410b46a2a5f8b1a061cef6a2a5f8b1e55d4b46
  | 5, 2, 8 => 0xa2a5f8b1ea370b46a2a588b16a410b46a2a5f90987384b46a2a5f8b187528586a6a5f8b1ea3bcb46a2a5f8b20c795876a2a5f8b187544ef6a2a5f9196a384b46a2a5f8b16a3bc686a2a5f8b1d161d046a8e5f88587410686a2a5f8b172410686a2a5f8b1874d8866a2a5f87587575046a365f8b1873bcb46a025f8b187410866
  | 5, 2, 9 => 0xa2a2c6e987410e66a2a5f8b1a661d046a2a5f87587398b46a2a5f8a187400b46a2a5f8b1d54105d6a2a7a8b16a410b46a2a5f8b187410b46a2a5f76987410686a2a5f8b1d5649046a2a5f8b1ca61cef6a7e5f8b1ca5f1046a2a5f8b1874e1046a2a5f8b1cd5f1046a2a5f8b187410c56a2a5f899d561d046a2a5f8b16a4a1046
  | 5, 2, 10 => 0xa2a5f8b20c7956a6a2a8386987575046a2a758b187518e669fa5f8b187410b46a2a5f8b1714109f6a2a8286987410b46a2a608b187410b46a2a5f8b187410a3697e548b1873bcb46a2a618b187410b46a2a5f8b1873bcbd6a2a5f8b187438b46a2a5f8b1a761d046a2a5f8b1873e8aa6a2a5f8b187410bc6a2a5f8b1984109f6
  | 5, 2, 11 => 0xa5a5f8b1873bc9f60028a8b16a509045a2a5f8b1874109a6a2a5f8b187410b16a2a6d8b1873bc866a2a5f8b187410256a2a5f8a187410b06a2a5f8b16a410b46a2a548b16a410b469ca5f87587410b46a2a5f8b187555046a2a5f8b179410b46a2a5f8b1873bca76a2a5f8b187480b469ca5f8b1874109f6a2a5f8b1b4591046
  | 5, 2, 12 => 0xa2a5f90587410b46a2a5f91987574e16a2a5f8b187508ef6a2a5f8b187430b46a2a5f8b187410716a2a5f8b1874d8616a7a8a97e2c794b46a2a5f93d64410b46a2a5f8b187410d1697e548b16a3bcb46a2a5f941a061d046a2a5f8b1be61d046a2a5f8b1a261d046a2a5f8b1874107c6a2a5f8b16c410b46a2a5f8b180410ad6
  | 5, 2, 13 => 0xa2a548b1be5a9046a2a5f8b1754109f6a2a5f8b16a4107c6a2a7587587398b460028a97df361d0459ca5f8b1d561d046a2a5f8b1d5599046a2a6d8b172410866a4a5f8b1874109f6a2a758b1873989f6a2a5f8b184410b46a2a5f8b587410b46a2a5f8b16a480b46a2a5f8b187410a26a2a588b187575046a2a5f8b1873a8b46
  | 5, 2, 14 => 0xa2a5f88187410b46a2a5f8b187475046a2a5f9362c755046a2a5f8b1873e0b46a2a5f87575410b46a2a5f8b187410736a2a5f8b18756d006a2a5f8b1cc61d046a2a5f8b192410b46a2a5f8b1cb61d046a6a5f8b1873bc866a2a5f8b1e5590b46a5e5f8b1873bcb46a2a5f89987410b46a2a5f8b165410b46a2a5f8b1be5a9046
  | 5, 2, 15 => 0x9ce5f8b1873bcb46a2a5f8b1b3410686a2a5b8b187410856a2a5f8fd87384b46a2a5f8b1874106b6a2a5f8b187575046a2a5f8b1874d8686a025f8b187410686a2a5f8b187410266a2a5f8b1874106f6a2a5f91587384b46a2a7c8b16a410976a2a5f8b187434686a2a5a8b187410b46a2a5f8b1e6410b46a2a5f91d874a1046
  | 5, 3, 0 => 0xa2a5f8a1873bcb460025f8b1c961cef5a2a5f8b17a410b46a2a5f871873bcb46a2a5f8b1873fcb46a565f8b187410826a2a5f8b1f761d046a2a5f8b1d55d5046a2a5f8b1d361d046a2a5f8b1c44105b6a2a5b8b187410ad6a2a5f8b187410d36a2a5f8b1bd61d046a2a758b1d561ce6697e548b187574ef6a9e548b187410826
  | 5, 3, 1 => 0xa9e548b183410b46a2a5f8b18b410b46a2a5f8b19a61d046a2a7b8b16a410b46a2a5f8b1873f4ad6a2a5f8b198410b46a2a5f8b1d55f5046a2a5f8b19f61d046a2a5f8b1873dc866a2a5f8b19b61d046a2a5f8a187410866a2a5f8b1873bc976a2a5f8b16a575046a2a548b16a575046a2a5f8b1be4105d6a2a5f8b179575046
  | 5, 3, 2 => 0xa2a5f93564410b46a2a5f8b1ba61d046a2a2c8620661d046a2a548b1ba61d046a225f8b187410b46a2a5f8b18753cec6a2a5f8b1873bcad6a2a5f8b16a410d36a7e8a97e2c6d1046a2a5f8b187434bd6a2a5f8b1bd5a9046a2a5f8b171410b46a2a5f8b1eb47cdd6a2a2c819d561d046a2a5f93d64575046a8a548b187410b46
  | 5, 3, 3 => 0xa2a5f8b1b461cef696e2c88587410b46a2a5f8b19b5a9046a2a5f8b1873bcaa6a2a5f8b187479046a7e5f8b17c410aa6a2a5f8b21861cde6a2a5f8b1ea549046a2a5f8b1873c4b46a2a5f875eb61cb46a2a5f8b1874107e6a2a5f8b1c961cef6a2a5f8b187410596a2a8197d87410686a2a5f8b16d410b469ca5f8b187410b46
  | 5, 3, 4 => 0xa2a7c8b1e55a8b46a2a5f8b18746d046a2a5f8b1874109e6a2a5f8b1874107b6a2a5f89587410aa6a2a5f8b1873c8b46a2a5f8b187410276a2a5f8b1834109f6a2a5f8b187459046a2a5f8b1b661d04697e548b187545046a2a5f8b20661d046a2a5f8b1eb3749f6a2a7497e2c7a8b469d2548b187410b46a2a5f61d041a04b6
  | 5, 3, 5 => 0xa2a5f8b18741069697e2c8621161d046a2a758b187398b46a2a5f8b1d565d04697e5b88587410b46a2a5f8b18755104697e2c845d561d0469ca5f8b16a410b46a9e548b187400b46a2a5f8b1ba5a9046a2a5f8b187410786a2a5f8b1873e89f6a2a5f8b187535046a2a2c819eb61d046a8e5f88587410ad6a2a5f8b192575046
  | 5, 3, 6 => 0xa2a5f8b187410a86a2a5f8b1eb754dd6a2a5f919873847969aa5f8b1873bcb46a9e548b187410b06a2a5f8b1d5455046a2a5f8b187410b36a2a5f8b16a410276a2a5f8957c410b46a7e8a97e2c794b46a2a5f8b175410b46a2a5f8b1b361d04697e2c7a1874109f6a6a5f8b1873bc686a025f8b1873a4b46a2a5f8b1873d4b46
  | 5, 3, 7 => 0xa2a5f8b187410b96a2a5f8b187410b26a2a758b16a398b4697e2c845eb61d046a2a5f8b1db61cb46a2a5f8b1873bc396a2a5f8b2187acdd6a2a5f8b18752d046a2a5f8b1d560d046a2a5f8b218455046a2a5f8b1874c5046a2a5f8b187449046a2a6e8b16a410b46a2a5f8b1ea3bc866a2a5f8b187410d06a2a5f8b1874009f6
  | 5, 3, 8 => 0xa2a5f8b1874e9046a7a5f8b168410b46a2a5f8b187548ef6a2a5f8b18f410b46a2a5f8b1ba4105d6a2a5f8b20c61d046a2a5f8b187520ef6a2a5f8b1804109f6a2a5f8b187571046a2a5f8b18754c586a2a5f8b1e561c866a2a5f8b1d561cfa6a2a838b1ba61d046a2a5f8b1f661d046a2a5f8b187471046a2a2c81987410b46
  | 5, 3, 9 => 0xa2a5f8b1874109d6a2a5f8b187410826a2a5f8b20c5a9046a2a5f8b1b061d046a2a5f8b1e55a8866a2a5f8b187410796a2a5f8b1d561d006a2a688b16a410b46a2a5f8b20e61d046a2a5f8b1ea4109f6a2a5f8b1db5a8b46a2a5f8b187410376a2a5f8b1873dc686a2a5f8b187420b46a2a5f8a1874106869ca5f8b187575046
  | 5, 3, 10 => 0xa2a5f8b16a4e904697e548b1873bc826a2a5f8b1873b09c6a2a5f8b1dd410b46a2a5f8b1d5601046a2a7186987410b469ca5f8b187398b46a2a5f8b186410b46a2a5f8b16a548ef6a2a5f869873b0b46a6a5f8b1873bca76a2a5f8b187410ab6a2a588b1873e8b4697e2c84587410b46a2a5f8b187495046a2a5f8b1cd61d046
  | 5, 3, 11 => 0xa2a5f8b16a410796a2a5f8b187518ef6a2a5f8b187410b86a2a5f8b187529046a2a5f8b1d261d046a2a7c8b16a4109f6a665f8b1873bcb46a2a5f8b1b861d046a2a758b187574e66a2a5f8b1874d9046a2a5f8b1874103a69522c8a187410b46a2a5f8b187410286a2a5f8b1874c0ef6a2a5f8b187404b46a2a5f8b1873bcc76
  | 5, 3, 12 => 0xa9e548b1873bcb46a2a5f8b1e33bcb46a2a5f8b187410706a2a5f8b183410b46a2a548b183410b46a2a5f8b1ea755046a2a5f8b1cd5a9046a2a5f8b175575046a2a5f8b16a410826a2a5f8b1873b09f6a2a548b16a410826a2a5f8b1eb374b46a2a758b1e061cb46a2a5f8b170410686a2a5f8b1b161d046a2a5f8b187410ce6
  | 5, 3, 13 => 0xa2a5f8b187559046a765f88587410b46a2a5f8b187410946a2a5f8b187548576a2a5f8b1873bc9c6a2a5f8b1ea374b46a9e548b187410866a2a5f8b18747cef6a2a5f8b1873e8b46a2a5f8b2167a8ef697e548a187410b46a7a5f8b17c410b46a2a5f92d62410b46a2a5f8b1b761d046a2a5b8b1874109f6a2a5f8b187410956
  | 5, 3, 14 => 0xa2a5f8b1873bc646a2a5f8b187574de6a2a5f87587410626a2a678b187410866a2a5f8b187410906a2a5f8b187410386a2a5f93e2c735046a2a588b1eb410b46a5a5f8b187545046a2a5f8b16a529046a2a5f8b1873f49f6a2a5f8b187544586a2a2c81987575046a2a5f8b16e410b46a2a5f93da061d046a2a5f919874a1046
  | 5, 3, 15 => 0xa2a5f8b1a461d046a2a5f875873bcb46a2a5f8b1d661d046a2a5f8b187400b46a2a5f8b1d561cec6a2a5f8b16a3e8b469d6728b187398b46a2a5f8b187585046a2a5f8b187554fa6a5a5f8b1873dc9f6a2a5f8b1743bcb46a2a7c8b1d55a9046a2a5f8b1873bc9f6a7e5f8b17c4109f6a2a5f8b1df3bcb46a2a5f8b1ea3bc686
  | 5, 4, 0 => 0xa2a5f8b180410b46a2a5f8b187574e3697e2c61d7c3bc9f6a2a5f8b1873d8b46a2a5f8b187410406a2a6d8b1ba61d046a2a5f8b1cd4105d69ca5f8b175410b46a8a5f88587410b46a2a5f87587410866a2a83869873b0b46a2a5b8b1d561d046a2a5f8b187461046a2a5f895874109f6a2a5f8b0ef2d03f6a2a5f8b1e561c686
  | 5, 4, 1 => 0xa2a5f8b187410b06a2a5f8b187465046a2a5f8b187574e76a2a5f8b1d561cfd6a2a5f8b16a3bc9f697e4c8b1873bcb46a8e5f885874109f6a2a5f8b1873f8b46a8e5f8858741064697e2c84587575046a2a5f8b1724109f6a2a5f8b187410896a2a5f8b1874b5046a2a5f8d587410686a2a2c5a904398866a2a2c61d6a509046
  | 5, 4, 2 => 0xa2a578b187410b46a2a83869873bcb46a2a5f8b21861cef6a525f8b1874109f6a2a5f8b1ea410b46a525f8b187410646a2a5f8b1d561cef6a7e5f8b1d55f1046a2a5f8b187410886a2a5f8b187525046a2a5f8b1e55a8686a2a5f8f18741068697e2c61cef2d0436a2a5f8b21a61d366a2a5f8b16a400b46a2a5f8b21461d046
  | 5, 4, 3 => 0xa2a5f8b187410be6a2a5f8b1874b8ef6a2a6c8b187410826a065f88587410b46a2a5f8b183575046a2a5f8b18745d046a2a5f8b21761d046a2a8386987410866a2a5f8b18c410b4697e548b1ea3bcb46a2a5f8b1eb574dd6a2a2c61d042184c6a2a5f8b187410916a2a758b175398b46a2a5f895d561d046a2a5f8b1874106d6
  | 5, 4, 4 => 0xa2a5f8b1d360d046a2a5f8b187410c26a2a5f8b187528e66a2a5f8b187388b46a2a5f8b1873d0b46a2a5f8b187579046a2a5f8b1d55a8ef6a8e5f885d561d046a2a5f8b18757d046a2a5f8b1873b8b46a2a5f92987410b46a2a5f8b1d55c9046a2a5f8b187560fd6a2a5f8b1873e4b46a2a5f8b187574fa6a2a5f8b16a410b06
  | 5, 4, 5 => 0xa2a5b8b187410b46a022c86987410b46a2a588b1874108669da5f8b187410b46a9e548b187410686a2a5f8b188410b469ca5f8b1eb61cb46a2a5f87587410926a2a5f8b1873b0b46a7e5f8b1c961d046a2a5f8b1874a0ef6a2a588b1873bcb46a7e588b17c410b46a2a5f91987384866a2a708b187410b46a2a7c8b16a410b46
  | 5, 4, 6 => 0xa2a5f8b187410626a2a5f8b21261d046a2a5f8b19d61d046a2a5f8b1874106c6a2a5f8b16b410b46a2a5f8b187410b56a2a5f8b1874e5046a2a5f9296a410b46a2a5f8b16a3e4b46a2a5f8b19c61d046a2a5f8b187575006a2a5f8b1a861d046a2a5f8b191410b46a2a5889587410b46a2a5f8b187410996a2a2c78187410866
  | 5, 4, 7 => 0xa2a518b187410b46a2a5f8b1873bcb46a7e5f8b17c410b46a2a7c8b1be5a9046a2a628b16a410b46a2a5f8b1874e0ef6a2a718b16a410b46a2a5f8b187569046a2a5f8b1874107d6a2a5f8b16a3b0b46a025f8b1874109c6a2a5f8b18740cb46a2a5f8b180575046a025f86987410b46a2a5f8b1793b0b46a2a5f8b1873f4b46
  | 5, 4, 8 => 0xa2a5f8b187499046a2a5f8b187428b46002548b16a3bcb45a2a8386987410616a2a5b8b16a410b46
  | 6, 0, 0 => 0xa2a5f8b187410b40e5c00a2a5f8b187410806a2a5f8b18741068155e8a97e2c61cef370b47a2a5f9362c61d042d1e91a2a5f8b187410b47a2a5f93e2c61d5d411e8a97e2c61d0427c647a2a5f8b16a410b40c5e8a97e2c61d043848670028a97e2561d042d1a8a97e2c61d042d03270028a97e2c61d0421980097d87410b40780a6a2a5f8b187599042d1e8a97e2c61cef384b47
  | 6, 0, 1 => 0xa628a97e2c61d042d1e8a97e458b1873bcb47a2a5f8b1875f0ef2d1e8a97e2c61d644109f7a2a5f8b187549042d1e8a97e468b187410687a2a5f8b18757504175e8a97e2c86987410b470028a97e2c5a904219a8a9522c86987410b47a2a5f8b187410b40c1e96a2a5f8b1873dcb470028a97e2c5a8ef2d1800a8e5f88587410b46a7e8a97e2c5f1042d1c00a2a5f8b172410b46
  | 6, 0, 2 => 0xa2a5f8b1875f5042d1e8a97e2c61d04398b47a2a5f8b21a5a9042d1c00a2a5f8b1871384460028a97e2c61d53411a8a97e2c61d5d2d05870025f8b187434b4029aa3a2a5f88587410b47a2a5f8b1d561d0427de8a97e2c61d75410b470028a8b187410b4051a8a97e2c61d7c4108670025f8b18741068029aa797e548b187410b470028a97e2c71187411a8a97e2c61d042d02f7
  | 6, 0, 3 => 0xa2a5f9522c61d0427de8a97e2c61d041a00a7a2a5f8b1874c1042d1e8a97e2c61d0431cb47a2a5f8b187410b4169e8a97e3d8b1874109f7a2a5f8b187410b4059c00a2a5f8b187410926a2a5f8b187410b417de94a2a5f8b187410b47a2a6797e2c61d042d1c00a2a5f8b187410616a2a5f8b187575040c5e8a97e388b187410b470028a97d87410b4079a8a97e2c87587410b47
  | 6, 0, 4 => 0xa2a5f8b18741086051e8a97e2c5a904398b47a2a5f8b1873bcb4219e8a97e2c75587410de7a2a5f8b187519042d1e8a97e2c61d04394b47a2a5f8b18741086079e8a97e2c61cef2d0147a2a5f8b1eb61d0427de8a97e2c61d0d2d00a70028a97e2c61d5d3bda8a97e2c75587591047a2a5f8b1873bcb4079e8a97e558b187410b470028a8b16a410b4051a8a9f25f8b187410687
  | 6, 0, 5 => 0xa2a5f8b19761d042d1e8a97e2c61d043846870028a97e2c410860c5a8a97e3d8b1d561d0470028a97e2c61d041a1800a2a5f8b0ef2d0316a2a5f8b187410b4271e8a97e2c61d042185870028a97e2c61cb4115a8a97e2c61d1f410b47a2a5f8b21961d042d1e8aa0e2c86987410b470025f8b187410bd029a8a97e2c61cef2d0587a2a5f8b21875587411c00a2a5f5a9042d01e6
  | 6, 0, 6 => 0xa2a5f8b1eb75587411e8a97e2f8b187410b47a2a758b187410e62d1e8a97e2c61d042d06470028a97e3d61d041a1a8aa0e5f86987410b47aa28a97e2c61d042d1c00a2a5f8b1874104b6a2a5f8b187410b4131c00a2a2c649042d0146a2a5f8b21a61d5d411c00a2a5f8b187434b460028a97e2c68187411a8a97e548b1d561d047a2a5f8b187410b401de8a97e2c61d042d0347
  | 6, 0, 7 => 0xa2a5f8b18760d042d1e8a97e498b187410b47a2a5f8e62c61d042d1c00a2a5f8b16a410686a2a7597e2c61d0427de8a97e2c61d040c4277a2a5f8b1eb61cdd2d1c00a2a2c61d5d410146a2a5f8b187455042d1e8a97e2c861eb61d047a2a5f8b187410bd029e9ea2a5f8b187410b47a2a5f91a2c61ce12d1c00a025f8b187410b46a2a5f8b187410b427de8aa0e5f8b1874109c7
  | 6, 0, 8 => 0xa2a5f8b16a410b427de8a97e588b187410b47a2a5f8b1875f1041a1e8aa025f8b187410b47a7e8a97e2c61d0427de8aa265f8b187410b470028a97e2c72987411800a2a5f61d5d4101e6a2a5f8b18757504399ea7a2a5f8a187410b470028a97e2c61cb410da8aa0e5f8b1874109f7a2a7597e1d61d042d1e8a97e318b187410b470028a97e2c61d51411a8a97e2c71187410867
  | 6, 0, 9 => 0xa2a5f8b187485042d1e8a97e2c61d042d0567a2a5f8b1d561d042d1c00a2a5f61d0434c1e6a2a5f8b187410de2d1e8a97e338b187410b47a2a7a97e2c61d042d1e8a97e2c65987410b470028a97e2c61d042f5a8a97e368b187410b47a368a97e2c61d042d1e8a97e2c61d042186170028a8b1042d031051a9ea2a5f8b16a410b47a2a5f8b1e061d042d1e8a97e2c61d64410b47
  | 6, 0, 10 => 0x29697e2c61d0427da8a97e2c61cef2d0447a2a5f8b16a591042d1c00a2a6d8b187410866a2a8397e2c75587411e8a97e2c61d0438cb47a2a5f8f62c61d042d1e8a97e2c7a587410b470025f8b1874104e029a8a9d65f8b1d561d047a2a7497e2c61cef2d1c00a2a5f8b187410a760028a97d042d031079a8a97e2c86187410b470028a97e2c61c440e5a8a97e2c61d52410ef7
  | 6, 0, 11 => 0xa2a5f8b18741068051e8a97e328b187410b470028a97e2c61d0413da8a97e2c61cef2d06870028a97e2c61d42411a8a97e2c729875f1047a2a5f8b1d55a9042d1e8a97e3e8b187410b47a2a5f8b187410b4125e8a97e2c61d04218447a7e8a97e2c75587411e8a97e2c61d041a01e70028a97e2c61d04141a8a97e548b187410b47a2a5f8b187601042d1ea3a2a5f8b180410b47
  | 6, 0, 12 => 0xa2a5f8b1eb410dd2d1c00a2a5f8b1041a03160029a97e2c61cef2d1a8a97e438b187410b47a5a8a97e2c61d0427de8a97e3d8b16a410b47a2a5f8b1875750427de8a97e2c7a987410b47a2a5f93e2c591042d1e8a97e2c61d041a0587a2a5f8b1874109f171e8a97e2c61d28410b47a2a5f8b187410861a1e8a9b25f8b1874109f7a2a5f8b1eb61d042d1e8a97e2c61d0439cb47
  | 6, 0, 13 => 0xa2a5f8b22161d04191e8a97e2c61d042d03570028a97e2c61d04139a93a2a5f8b187410b47a2a7c97e2c61d0425de8a97e2c61d042d0517a7e8a9622c61d042d1e8a97e2c61d043e8b47aaa8a97e2c61d042d1e8a97e2c7ad6a410b47a2a6597e2c61d042d1e8a97e2c61d04380b470028a97e2c410b40cda8a97e548b16a410b47a2a5f8861a61d042d1e8a97e2c61d5d455047
  | 6, 0, 14 => 0xa2a5f8b18743d042d1e8a97e2c86187575047a2a5f8b187410b4129e96a2a5f8b1d561d047a8e8a96e2c61d042d1e8a97e2c61d043bc9f7a2a5f8b1d561d5d411e8a9d65f8b187410b47a6a8a97e2c61d04219e97a2a5f8b187410b47a6a8a97e2c61cef2d1e8a9f22c61d6a410b47a2a5f8b1d5410b4175e8a97e2c61d64575047a2a5f8b21b61d042d1e8a97e2c885874109f7
  | 6, 0, 15 => 0xa928a97e2c61d042d1ea3a2a5f8b1873f4b470028a97e2c61c9f111a8a9ce5f8b187410b47a2a5f8b187410b4001e8a97e3d8b1875750470028a97e2c61d0425d800a2a5f8b16a4104e6a7e8a97e2c61d042d1c00a2a5f8b1873dcb46a2a5f8b18741068185c00a2a5f8a187410b46a2a5f8b21f61d042d1e8a97e2c61d04400b47a2a8397e2c61d042d1e8a9b65f8b1874109f7
  | 6, 1, 0 => 0xa2a8397e2c5e5042d1e8a97e2c61d04218507a2a5f8b187410b403de9f97e2c61d7c410b470028a97e2c61d042b5a8a9ee5f8b187410b47a8e8a97e2c61cef2d1e8a97e2c885d561d047a2a5f8ea2c61d042d1e8a9d65f8b16a410b47a2a5f8b19961d042d1e8a97e478b187410b47a2a5f8b1be61d042d1e8a97e2c61d042d01d7a2a5f9522c61d5d411e8a97e2c61d042d0157
  | 6, 1, 1 => 0xa2a5f8b1873bcdd2d1c00a2a5f8b1b461d046a2a5f8b1d56e987411c00a2a5f8b187410aa6a2a6d97e2c75587411e8a97e2c61d041a0447a7e8a97e2c5a9042d1e8a97e2c75587410ef7a2a5f9022c61d042d1ea1a2a5f8b187410b47a2a5f8b18757528411c00a2a5f8b1c961d046a8e8a97e2c61d04219e8aa0e5f8b16a410b47a2a5f8b1eb61d5d411e8a97e2c61d042d0547
  | 6, 1, 2 => 0xa2a5f8b187575042d1e8a97e2c61cef2d04e70025f8b1872d044029a8a97e2c61d5d410357a2a5f8b187410b4171e8a97e2c61d0427c577a2a5f8b1875a904219e8a97e2c61d6a3bcb47a2a6c97e2c61d042d1c00a2a5f8b1d561c446a2a5f8ee2c61d042d1e8a97e2c61d72410b47a2a5f8b187410dd219e8a97e2c61d042d0017a2a5f9122c61d042d1e8a97e2c6f96a410b47
  | 6, 1, 3 => 0xa2a5f8b1de61d042d1c00a2a5f8b104138316a2a5f8b187410b4135e8aa0e5f8b187575047a2a5f93e2c61d04219e8a97e2161d64410b47a2a8297e2c61d042d1e8a97e2c61d0434cb470028a97e2c7a8ef2d1a8a97e4f8b1873bcb47a9e8a97e2c61d0427de8a9d65f8b187575047a2a5f8b187410ec2d1e8a97e2c61d042d0117a2a5f8b18741086139e96a2a5f8b187410b47
  | 6, 1, 4 => 0xa2a5f8b187410b4069e8a97e2c61d0427c827a2a5f93e2c61d04201e8a9d65f8b187398b47a2a5f8b1873bcb4175e96a2a5f8b16a410b47a2a5f8b187410fd2d1eaba2a5f8b187410b47a2a5f8b22161d042d1e8a97e2c5a95d410b47a6a8a97e2c61d041a1e8a97e2c61d14410b47a2a6e97e2c61d042d1e9fa2a5f8b1875750470028a97e2c795872d1800a2a5f8b187410396
  | 6, 1, 5 => 0xa2a5f8b18759d042d1c00a2a5f8b1875745860028a97e2c7956a2d1a8a97e468b1874109f7a9e8a97e2c75587411e8a97e2c61d042d0067a2a5f8b1ba61d042d1e8a9b65f8b187410b47a2a6a97e2c61d042d1e8fa2a5f8b187410b47a2a6997e2c61d042d1e8a97e2c61d043bcb47a2a5f8b18741086175e8a97e478b1875750470028a97e2c61d52411a8a97e2c735874109f7
  | 6, 1, 6 => 0xa2a7797e2c61d042d1c00a2a5f8b1874c1046a2a6d97e2c5a9042d1c00a2a5f8b187410c76a2a5f8b187410860c5e8a97e2c5a9043bcb47a2a5f8b187410b409dea3a2a5f8b187410687a2a5f8b1873bcb40c5e8a9a25f8b187410b470025f8b1874109f029a8a97e2c75587410237a2a8597e2c61d042d1c00a2a5f8b1872d04469d67297e2c61d042d1e8a97e2c8856a410b47
  | 6, 1, 7 => 0xa2a5f9522c61d04209e8a97e2c61d6a410687002a79522c61d042d1a9aa2a5f8b187410a77a2a7c97e2c61d0427de8a97e2c61d0427c0a7a428a97e2c61d042d1e8a97e468b1d561d0470028a97e2c61cef219800a2a5f8b16a2d0446a5a8a97e2c61d5d411e8a97e2c61d043746870028a97e2c61d46411a8a97e2c61d042d0477a2a5f8b187410b4121e8a97e2c61d30410e17
  | 6, 1, 8 => 0xa9e8a9522c61d042d1c00a2a5f8b187410646a2a5f93e2c61d041a1c00a2a5f8b1874104c6a2a5f8b21a61cef2d1e8a97e2c885875750470028a97e2c65d87411a99a2a5f8b187410b47a3a8a97e2c61d042d1e8a97e2c61d041a04e7a2a5f8b187410b415de8a97e1a61d04384b470028a97e2c61d0427180097e2c755874100a6a2a7597e2c5d5042d1c00a2a5f8b18747d046
  | 6, 1, 9 => 0xa2a5f8b187410b408de9ba2a5f8b187410b470028a8b1873bcb4051a8a9f25f8b1d561d0470028a97e1d61d042d1a8a97e2c61d0437cb47a2a5f8b1d561d04029e8a9b65f8b187575047a2a5f8b1874e9042d1e8a97e2c61d043849f7a2a5f8b187410da2d1e8a97e2c61d5d410ef7a2a5f8b187548ef2d1e8a97e2c869874108670028a97e2c61d0427daa7a2a5f8b187410b47
  | 6, 1, 10 => 0x28a97e2c5a90427daa7a2a5f8b16a410b47a2a5f8b187410b4049e8a97e2c73587410b470028a97d873bcb4079a8a97e2c61d042d0557a2a5f8b1873bce62d1e8a97e2c61d042d0827a2a5f8b187410b4115e8a97e2c61d042d07970028a97e2c61d5d111a8a97e2c61d041a05d7a2a5f93a2c61d042d1e8a97e2c77187410b470028a8b18741086051a95a2a5f8b187410b47
  | 6, 1, 11 => 0xa2a5f8b1b461d041a1c00a2a8386987410b46a2a5f8b1875f10427dc00a2a5f8b21861d046a2a5f8b1d561d04385e8a9d65f8b1eb61cb470028a97e2c2d0440c5800a2a5f8b1d561d046a2a5f91a2c61d042d1e8a97e2c61d042d05b7a2a5f8b187410c7051e8a9de5f8b187575047a2a5f8b187435042d1e8a97e2c7ad64410b470028a97d8741086079a8a97e2c61d04398867
  | 6, 1, 12 => 0x28a97e4661ce12d1800a2a5f8b1873bc6860028a97e2c7556a411a8a97e468b16a410b47a2a5f8b16a410b416de8a97e2c61d042d0437a2a5f8b21a61d04185e8a97e2c61d042d0537a2a7f97e2c61d042d1e8a97e2c61d042d0337a2a6497e2c61d042d1e8a97e4c8b187410b470025f8b187410b4029a8a97e2c61d041a0317a2a5f8b1873bce52d1e8a97e2c61d4a410b47
  | 6, 1, 13 => 0xa2a5f8b187410440e5e8a97e2c61d63410b47a2a5f8b187410b4065ea7a2a5f8b187575047a2a5f8b1d561d7c411e8a97e2c61d0427c1e70025f8b16a410b4029a8a9f25f8b187410b47a2a5f8b187410b407de8a97e2c61d042d00a70028a97e2c61d28411800a2a588b187410b460028a61d042d01e051a8a97e2c61d042d0047a2a7d97e2c75587411e8a97e428b187410b47
  | 6, 1, 14 => 0x28a97e2c61d040d5a8a9f25f8b16a410b47a2a5f8b16a410b4029c00a2a5f8b10427c3160028a97e2c61d04145a8a97e398b187410867a2a5f8b21a61d041a1e8a97e2c61d0427c587a2a5f8b1875a1042d1e9ba2a5f8b187575047a2a5f8b1a861d64411e8a97e2c61d0427c867a7e8a97e2c61cfa2d1e8a97e2c61d0427c147a2a5f8b16a410b40cde8a97e2c61cef2d09f7
  | 6, 1, 15 => 0xa2a5f94e2c61d042d1c0097e548b1873bcb46a2a5f8b18759104219e8a97e2c755874101e7a2a5f96e2c61d042d1c00a2a2c61d041a0146a2a6297e2c61d042d1e8a97e2c61d042d0b07a2a5f8b187410b4081e8a9c65f8b187410b47a2a5f8b187410e12d1e8a97e2c61d643bcb470028a97e2c75504175aa3a2a5f8b187410ad7a2a5f8b187410b4105c00a2a5f8b187410b46
  | 6, 2, 0 => 0x28a97e2c5e5042d1a8a97e2c88d87410b470028a97d8741068079a8a97e4b8b187410b47a2a5f8b187410dc2d1e8a97e2c61d04398687a2a5f8b18741086159e9a97e2c61d043bcb47a2a5f8b1d561d04219e8a97e508b1d561d047a2a5f8b16a5a1042d1e8a97e2c61d042d0107a2a5f8b1d561d04051e8a97e2c755873bcb47a2a5f8b187410b4015e8a97e468b187575047
  | 6, 2, 1 => 0x28a97e2c6f987411a8a97e3d8b187410867a2a5f9522c61cef2d1c00a2a5f8b1d5410316a2a7d97e2c61d042d1e8a97e2c5a904384b47a2a5f8b18754d0427de8a97e2c61d041a05a7a2a5f8f62c61cef2d1c00a2a5f8b16a410b460028a9522c5a9042d1a9fa2a5f8b1eb410b47a2a5f8b22561d042d1e8a97e2c75587410587a528a97e2c61d041a1c0097e2c61d5d4100a6
  | 6, 2, 2 => 0xa2a5f8b187410b405de8a9e65f8b187410b47a2a5f8fe2c61d042d1e8a9f25f8b187575047a2a5f8b18757504029e8a97e2c61d04390b47a2a5f8b1eb61d04219e8a97e4b8b16a410b470025f8b1042d031029a8a97e2c7ad873bcb47a8e5f8b22161d042d1e8a97e458b187410b47a2a5f8b1875f1042d1e8a97e548b1874108670028a97e4f591042d1a8aa1e5f8b187410b47
  | 6, 2, 3 => 0x28a97e2c61d5d411800a2a5f8b1873bc4e6a2a5f8b1874109f1a1e8a97e2c61d13410b47a2a5f8b187410b4079e8a97e2c61d041a0647a2a5f8b1874109f111e8a97e2c5f16a410b47a2a5f8b1873bce02d1e8aa0e5f8b1873b0b470028a97e2c649042d1a8a97e2c61d043dcb470028a97e2c6f96a411a8a97e2c6a187410b47a2a5f8b1da61d042d1e8a97e2c7a9873bcb47
  | 6, 2, 4 => 0xa2a5f8b16a410b4079e8a97e2c61d042d08070028a97e2c410b40c5a8a97e378b187410b47a2a8397e2c61cef2d1c00a2a5f8b1874104d6a2a7597e2c61d04219c00a2a5f8b187410d36a2a5f8b187410b4161e8a97e2c795875a8b47a2a7597e2c61cef2d1e8a97e2c61d042d0867a2a5f9422c61d042d1e8a97e2c61d5d410e17a2a5f8b187410b4039e8a97e2c61d042d0147
  | 6, 2, 5 => 0xa2a5f8b1d568187411e8a97e2c61d7c575047a2a5f8b16a410b4161e9da2a5f8b187410b47a2a5f8b1d561d041a1e9fa2a5f89587410b47a2a5f8b16a410b4219e9fa2a5f8b187410867a2a5f8b16a410b4051c00a2a5f8b16a575046a2a5f8b1d561d04111e8a97e2c61d644106870028a97e2c61d14411a8a97e2c61ce6384b47a7e8a97e2c61cef2d1e8aa0e5f8b187410867
  | 6, 2, 6 => 0xa2a5f8b187410b4185ea2a2a5f8b187410b47a9e8a97e2c60d042d1e8a97e2c79587410b470028a97d874104e079a8a97e548b187410687a2a5f8b18754d042d1e8a97e348b187410b47a2a5f8f62c61d041a1e8a97e2c7a9043bcb47a2a5f8b187589042d1e8a97e2c71187410b470028a8b1874104e0518009ca5f8b187410b460028a97e2c6e987411a9aa2a5f8b1874109f7
  | 6, 2, 7 => 0xa6a8a97e2c75587411e8a97e2c61d0427c4f7a2a7597e2c61d04249ea3a2a5f8b1874109f70028a9d62c61ce62d1a8a97e2c61d5d4101e7a2a5f8b16a589042d1e8a97e2c61d1f410dd7a2a7297e2c61d042d1e8a97e2c61d042d00b7a2a5f8b192410b4051e8a97e2c61d042d0027a2a5f8b187410b4249e8a97e468b187410797a2a5f8b1eb61d041a1c00a2a5f8b187410276
  | 6, 2, 8 => 0xa2a5f8b187410b4111e8a97e2c61d5d410587a2a5f8b187410d3079e8a97e2c7956a410b47a5a8a97e2c61d04219c00a2a5f8b175410b46a2a5f8b18757504219e8a9d25f8b187410b47a2a5f8b187410b404dc00a2a5f8b1042d02f6a5a8a97e2c61cef2d1ea0a2a5f8b1d561d047a2a5f8b18757504051e8a97e2c61d04364b47a2a5f8b187574ef2d1e8a97e2c61d042d01b7
  | 6, 2, 9 => 0xa2a5f8b187410b412dea3a2a5f8b1d561d047a2a7597e2c61d041a1e8a97e2c88587410867a2a5f8b1a061d042d1e8a97e2c88987410b47a2a5f8b22161cef2d1e8a97e2c61d6a4109f7a4a8a97e2c61d042d1e8a97e2c61d042d0687a2a8197e2c61d042d1c00a2a5f8b15d410316a2a5f8b187410dd27dea7a2a5f8b187400b47a2a5f8b18741068145ea5a2a5f8b187410b47
  | 6, 2, 10 => 0xa2a6697e2c61d042d1e8a97e4f8b1874109f7a2a5f8b16a410b41a1e8a9b65f8b187410867a7e8a97e2c61d041a1c00a2a5f8b187410236a2a5f8b187410b4119e8a97e2c61d043bc867a2a6d97e2c61cef2d1e8a97e2c5a9042d04470028a97e2c61d3a411a8aa0e5f8b187410687a9e8a97e2c61d042c1e8a97e2c61d0427c4e70028a97e2c61d523bda8a97e3d61d042d0687
  | 6, 2, 11 => 0xa2a5f8b187410bd2d1e8a97e2c7ad87384b47a828a97e2c61d042d1e8a97e2c61d0427c5d7a6a8a97e2c61d042d1e8a9b65f8b172410b47a2a5f8b1d561d6a411e8a97e2c72987410b470028a97e2c61c86111800a2a5f8b1cd61d046a2a5f8b187410b4021c00a2a5f8b187410826a0e8097e2c61d042d1c00a2a5f8b187410796a2a5f8b1d561d04375e8a97e2c61d51410b47
  | 6, 2, 12 => 0xa5a5f8b187410b427dc00a2a5f8b1873e8b46a6a8a97e2c5a9042d1e8a97e2c61d5d410447a2a6d8b187410b4219e8a97e2c61d042d00970028a97e2c60d042d1a8a97e4f8b1d561d047a2a5f8b187410b4071c00a2a5f8b1040c4276a2a5f8b187410b429dc00a2a5f8b1eb374b460028a97e2c61d4a411a8a97e2c61d042d02e7a2a5f8b1d561d04139e8a97e2c61d042d00d7
  | 6, 2, 13 => 0xa9e8a97e2c61cef2d1e8a97e2c61d042d0187a2a5f8b1d561d04175e96a2a5f8b187410687a2a5f8b187410b413de8a97e2c61d42410b47a8e8a97e2c61d042d1c00a2a2c61cb4110146a2a5f8b187575041a1e8a97e3c8b1874109f7a2a5f8b22861d042d1e8a97e2c61cef2d0577a2a5f8b1874109f0c5e8a97e2c61d042d0507a2a5f8b187410b400de8a97e568b187410b47
  | 6, 2, 14 => 0xa2a6397e2c61d042d1e8a9ae5f8b187410b47a2a5f8b1875a9042d1e8a9522c61d6a410b47a2a5f8b22161d041a1ea3a2a5f8b16a410b47a2a5f8b1875e5042d1e8a97e2c79d87410b47a2a5f8b1d572587411c00a2a5f8b187400b46a2a5f8b187410dd2d1ea7a2a5f8b187410867a2a5f8b187410b4089c00a2a5f8b1873bc9f60028a8b187410c7051800a2a5f61cb41101e6
  | 6, 2, 15 => 0xa2a5f8b17c591042d1e8a9b65f8b187410687a2a5f8b18741086209e8a9a65f8b187410687a2a5f93d87591042d1e8a97e2c61d042d04e7a2a5f91987410e12d1e8a97e2c61d46410e67a2a5f8b187410db2d1e8a97e2c61d043bc687a2a5f8b1d561d040c5e8a97e2c61cef2d04570028a97e2c601042d1a95a2a5f8b187410867a2a5f8b1e861d042d1e8a97e2c61d5d545047
  | 6, 3, 0 => 0x28a8b1874109f051a8a97e2c65187410b47a2a5f8b187410d72d1e8a97e468b187410867a2a7897e2c61d042d1e8a97e2c61d042185b70028a97e2c61c68111800a2a5f8b1ea410b46a2a5f93e2c61d042d1c00a2a5f8b1d561cef6a2a5f91a2c61cef2d1e8a97e2c869874109f7a2a5f8b1875f9042d1e8a97e2c5a904374b47a6a8a97e2c61d5d411c00a2a5f8b187410b06
  | 6, 3, 1 => 0x28a97d874109f079a8a97e2c61d043989f7a2a5f8b187410b4109e8a97e2c61d042d05d7a9a8a97e2c61d042d1c0097e2c61d042180a6a2a5f8b18a61d042d1e8a97e2c64987410b47a2a5f8b187410b425de8a97e2c5a9042d04e7a2a5f8b16a410db2d1e8a97e2c61d042d0527a2a5f8b18752904219c0097e2c61cef2d00a6a2a5f8b1be61d6a411e8a97e2c61d043a0b47
  | 6, 3, 2 => 0xaa68a97e2c61d042d1e8a97e358b187410b47a2a7c97e2c61cef2d1e8a97e2c61cef2d00a7a2a5f8b1c961d042d1c00a2a5f8b1873b0b4697e548b187410ef2d1e8a97e2c61d11410b47a2a5f8b21a75587411c00a2a7c8b16a410b46a2a5f8b187410b42b5e8a97e2c61d5d509047a8e8a97e2c61d5d411e8a97e4f8b16a410b4797e548b22161d042d1e8a97e2c61d042d03e7
  | 6, 3, 3 => 0x28a97e2c61cfd2d1a8a97e2c61d6a575047a2a5f8b187410b4031e8a97e3c8b187410b47a2a5f8b187410b40c5e8a97e488b187410b47a2a5f8b16a410b4175c00a2a5f8b1a861d046a2a5f8b18757504375c00a2a2c75587410146a2a5f8b1b461d042d1e8a97e2c61d042d0aa7a2a7c97e2c61d04219e8a97e2c61d042180a70028a96e2c61d042d1a8a97e2c61d042d02b7
  | 6, 3, 4 => 0x28a97e2c61d3a410687a7e8a97e2c61d042a9e8a97e2c61d5d4104e70028a97e2c61cef2d1800a7e5f8b17c410b46a9e8a97e2c61d041a1c00a2a5f755874101e6a2a5f8b1d561d04399c008b187410b40500a6
  | 7, 0, 0 => 0xa7e8a97e2c61d042d1e8aa0e5f8b187410b47a2a7597e2c61d042d1c00a2a5f8b1874104e6a2a5f8b1eb61d042d1e8a97e548b187410b47a2a5f8f62c61d042d1e8a97e2c75587410b47a2a5f8b187591042d1e8a97e2c61d042d09f70028a97e2c61d041a1800a2a5f61d042d01e6a2a5f8b187410e62d1c00a2a2c61d042d0146a2a5f8b21a61d042d1c00a2a5f8b187410866
  | 7, 0, 1 => 0x28a97e2c5a9042d1a8a97e2c61d04384b470028a97e2c61d042d1a8a9f25f8b187410b47a2a5f8b187410b4029c0097e2c61d042d00a60028a97e2c75587411a8a97e468b187410b470028a97e2c61d0427daa7a2a5f8b187410b470028a97e2c61cb4111a8a9b65f8b187410b47a2a5f8b187410ef2d1e8a97e2c88587410b47a5a8a97e2c61d042d1e8a97e2c61d5d410b47
  | 7, 0, 2 => 0xa2a5f8b187410b4175e8a97e4f8b187410b47a2a5f8b187410b4139e8a97e2c61d6a410b47a2a5f8b187410dd2d1ea3a2a5f8b187410b47a6a8a97e2c61d042d1e8a97e2c61d042d0687a2a5f8b187410b4111c00a2a5f8b1042d0316a2a5f8b187410b4161e8a97e2c61d042d0867a2a5f8b187410b4051c00a2a5f8b187575046a2a5f8b187410b4079e8a97e2c61d7c410b47
  | 7, 0, 3 => 0x28a97e2c61cef2d1a8a97e2c61d042d0317
  | 8, 0, 0 => 0xa2a5f8b187410b46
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
  | 0, 0 => 0xff3f0000001e3c3f300000066ccb2800000064cd35000000070f030000001fc030300000000ffc000000000000ff
  | 0, 1 => 0xcd96000032800c9a600003500fe18000003000381e0000030001ff8000000000001ffffff0000007fffc00000001fc00ff
  | 0, 2 => 0x1f0018000f0007c001e00030000ffffffffffc03fffe0000ff00ffff800000003f8000000ff00f1f800003f000079e0000f3
  | 0, 3 => 0x1f01ffffffffc7c07fe03ff001f01ff80000007c000003ff000001f800ff00000079e03c3001c019600cc8000c01a600cd00
  | 0, 4 => 0x1c0c0666008087030180000001c00006600800003001980002e302019900407fc38001c00001c0c0006000007ffffe03ffff
  | 0, 5 => 0xff00007f00c03803801fc00031c0c07fe00c0c00079fe003f3000007f800c0c7036599b32021ccd966600b287030199b32ca
  | 0, 6 => 0x1c0000060c000033000180008e332080103013fc3fffffff03ffffffff00ffffc381fffffffff0e07ff00c0ffc381e000000
  | 0, 7 => 0xf01800ff3f003c060003c0c1ccc16660c8287336581b32081ccd96060c3287330419b32ca1ccc10060c020733040000000
  | 0, 8 => 0xffffff87ffc33fffffe1c3cfffffe187fffffffff8601c3c0cfffe180000003fc00001c3c00e0fe00070003073f060183c0c
  | 0, 9 => 0xe33269fffffff8cc9a664cd35e3326980000038c000064cd00e0320019000d400c1a000cc3400006198304c7fff87ffc3f0f
  | 0, 10 => 0x186000000000000183020000000060003080006000300c0fffe799f3f4f7fcf9bffccf37ff33ff99ffcd78ffffe64cdff
  | 0, 11 => 0xc19660ccb287336401b30c800c19000cc32003064000000000000000cc0000300000000c81c0d8666c0b080006198302c2
  | 0, 12 => 0xcc0066000000330000000c800cc00600030803300000000000c00066003200000019800c20000006600000000000000000
  | 0, 13 => 0xffffe6003fc03f801fc00ff00fe0066003fc0336599800ca00cc007fffffc033001fc00ff00cc0066ccb280330019800ca
  | 0, 14 => 0xcd8660c0b0803361800000000cc0066c0b280006199b02c200000066c08000336019b00ca1ccc10660c3287330199802ca
  | 0, 15 => 0xcd9066003280336400330c800cd9000000000330019b30ca00c19066cc3200000019b300000cd8666c0b280336199800ca
  | 1, 0 => 0x1c000066ccb287000019b32001c000066000007000000330001c000060c080070000000000000cd9666ccb280336419b30ca
  | 1, 1 => 0x1c018600000007000019b32c21c018066ccb007330419b32081c0c0666cc8087006599b32001c00007fffffc700001ffff00
  | 1, 2 => 0x1cc19066ccb207306419b32001cc19000cc3207306400000001cc00066ccb207006199b32c21c018666cc8007006198302c2
  | 1, 3 => 0x1ccd9600000007336419b32ca1ccd8666ccb287330019b32ca1ccc0066cc8007330019800ca1ccc0000000007306599b32ca
  | 1, 4 => 0x1ccd9660c0b087336598302001ccd9660003087336580300c01ccd96060c0207336599802021ccd9600cc8007336580000ca
  | 1, 5 => 0x1ccd9666cc3287336599b02ca1ccd9666003287336599800001ccd9660ccb287336580330c81ccd9600cc0007336580000c8
  | 1, 6 => 0x1ccd967fccf2c7336599bffca1ccd9666ccbfc7336599b32ca1ccd9666ccb287336599b32c81ccd9666ccb087336599b3200
  | 1, 7 => 0x1ccf97e6ccb2c7337ff9b32ca1ccd967fffffc733659ffffca1ccd967fccbfc7336599bfefe1ccd967efcfec7336599f3ece
  | 1, 8 => 0x1cffffe6ccbfc73ffff9b32ca1cffff80003fc73fffe0000001cff9666ccbfc73f7f99b32fe1ccdf7e6ccbec73fe799b32ce
  | 1, 9 => 0x1fcd9666fff287c07ff9bff001f000066ffc007337f99bfeca1ccdf7e6fcf287f36799b3eca1fcd97e6ccf2873ffffffffff
  | 1, 10 => 0xffcf97ffccf2c73365ffb33cb1fffffe6ffffc7f37ffffffff1fcdffe6fff287f37ff9b32ca1fcdff80ffc007f37fe000000
  | 1, 11 => 0x780000000079983c2f20001e000f03c000078000000000000000f00000000000000f0ffff9e67cfb3873f6799b3ece
  | 1, 12 => 0x18678f0f08000001e3c3000000000000000000781e3c0f300018678c0bcc00001fe003f300000078003cc000000000000
  | 1, 13 => 0x1e78000000000781e3c3f300018678f0fcc000001e3c3f300000078f0c00000001e000f30000000000000000781e3c3f0
  | 1, 14 => 0x1e7e0c0b0800079f8302000001e7e00030800079e0300c00001e798304c400079fe003030001e780f0c0000079e0000f3
  | 1, 15 => 0x1e7f8f03cc00079fe302f30001e7f8003cc00079fe000000001e7e0f0bc800079e03c0f00001e780f000000079e0000f0
  | 2, 0 => 0x1e7fff0fcc00079fe3fff30001e7f8f0ffc00079fe3c3f30001e7f8f0fcc00079fe3c3f00001e7f8f0f0800079fe3c300
  | 2, 1 => 0xfffff8f0ffc0007ffe3c3f30001e7ffffffc00079ffffff30001e7fff0ffc00079fe3ffff0001e7fefcfec00079fe7cff7
  | 2, 2 => 0x1ccd9666ccbe80330019800fa00c1f000fc3e38ccfbfe7cff7ff0fe7fff0fcc70379ffbc3f31f01fff8fffcc0007ffe3fff3
  | 2, 3 => 0x1ccdf666fcbe87337d803c0f01ccdf666ccb287337d80000001c01e066fcbc07336599bf2ca1c000066fc8000337819bc0fa
  | 2, 4 => 0xcc0078003cc0330019800ca00cc000000000000001f800f300cc007e00328000001f8000000c1f7f8fcfec00079fe3f3f3
  | 2, 5 => 0x1ccd9678003cc7336599b32ca1ccd960000000700001fb32f31ccd967eccb28700001fb320000cc007f003fc033001f800fb
  | 2, 6 => 0xcde7800000000079ffbc3f30001e7f8f0fcc00079f9800000001e78000000033001fbc3ca0000007ef0c00733659fb32fb
  | 2, 7 => 0x1c000000000000337dffbf3fb0001e7fefcfcc7337d9fbf2fb00cdf07efc3ec03379ffbc3fb00cde7f8f0fcc03379f9800ca
  | 2, 8 => 0x1c01e78000000733659fbf3ca1ccd9678f0c007336599b32ca1ccd960000000700001fbf3001c000078f0c007000019b3200
  | 2, 9 => 0x1ccd967efcfec733001fbf3fb1cc1f7fefcfec7337d9fbf3fa1cc1f07efcfe070079ffbf3f31c01e7f8f0fcc70079f9b3200
  | 2, 10 => 0x1ccdf7fe003ec7337dfe3f3fb1ccdf7e6fcbe87337de03f0f81ccdf7f8f0fcc7337df9b32ca1ccdf7800000073379ffbf3fb
  | 2, 11 => 0x1cfffffefcffc7337dfffffff1ccdf7fefcfec7337dffbf3f31ccdf7fefcf287337dffbf3001ccdf7fef0fec7337dffb32fb
  | 2, 12 => 0xf1e000f03f003c6400330fc00f018000f3f003c0000000fc00f00000000000000000000001fcdfffefffec7f37fe000000
  | 2, 13 => 0x18000ff30000c1a003fc3400f01800ff0300007e003fc0000000000ff3f000000003fc000000000000000000000000000
  | 2, 14 => 0xf00000003f00307c003fcf80001e000ff3c000078003fc0000000000ff3c003064003fcc800c19000ff00003000003fcc8
  | 2, 15 => 0xf1f8000000003c7e003c0f000f1f800cc32003c7e000000000f1e000ff3f003c64003fcfc00f00000ff3f003c00003fc00
  | 3, 0 => 0xf1f800ff3f003c7e003fcfc00f1f800ff3c003c7e003fcc800f1f800ff00003c7e003c0fc00f1f800cc3f003c7e00000fc
  | 3, 1 => 0xf1ff80ff3fc03f7f803fcfe00f3f980ff3f403ffe003fcfc00f1ff80ff3f003c7e1ffffff00f1f800ffff003c7e003fcff
  | 3, 2 => 0xe3f3f999ff7f7ffffe01ffcfc1cfdf806ff3f07fc7fe03fffc00f1ff80ffff003fffe03fcff00ffff80ff3f003ffe003fcff
  | 3, 3 => 0xfc0000003f003f0019800ca00fc00000000003c0019800fc00cc00660032800000198000000f1fe60ffbf803c7f803fcfc
  | 3, 4 => 0x1cfd9600003f073f6599b32ca1cfd96000000073c0019b32fc1ccd9666ccb287000019b320000fe0066003fc03f0019800fe
  | 3, 5 => 0xf1f800ff3f00330019bfcca00cc0000ff0000000019bfc0000000000ff00073f7d99bf2fe00fde666f0bf873f6599b32fe
  | 3, 6 => 0x1c0000000000003f7f99bfefe00fdfe00ff3f003f7e19bfcfe00fdf800ff3f003f7e19800ca00fdf8000000003c7e19bfcfc
  | 3, 7 => 0x1c01e666ffbc87336599bfeca1ccd9600ff0007336599b32ca1ccd9600000007000019bfe001c000000ff0007000019b3200
  | 3, 8 => 0x1cfd9666ffbf873f0019bfefe1cf1fe66ffbf873c7e19bfefc1cf1f800ff3f073c7e19b32001cf1f800000007337d99bfefa
  | 3, 9 => 0x1cfdfe66003f873f7f983fefe1cfdfe00ff3f073f7f99bf2fa1cfdfe60f0bc873f7f99b32ca1cfdfe000000073f7e19bfefe
  | 3, 10 => 0x1cffffe6ffbfc73f7f9ffffff1cfdfe66ffbf873f7f99bfefc1cfdfe66ffb2873f7f99bfe001cfdfe66ff3f873f7f99b32fe
  | 3, 11 => 0xff00003c7e1e3fcff00f1f800ff3f003c79fe3c3ff0001e7f8f0fcc03c001e000ff1ffdffe6ffff87c00019bff00
  | 3, 12 => 0xf1f878ffff003c7e003fcfc0001e7f8fffcc00079e03fcf00001e780ff00000079fe3c3f30001e78000000000001e3ff00
  | 3, 13 => 0xf0007e003fc033001f800fb00cc006600328000001f800f300f1fff8ffffc03c7fe03fcfc00f1fff8f0fcc03c7fe000000
  | 3, 14 => 0x1cfdf7fefcffc03f79ffbc3ff0001e7fef0fcc73f659fb32ff00fc007e003fc03f001e000ff00fc0066003f803f0000000fc
  | 3, 15 => 0xfdff800000000079ffbfff30001e78000000000001fbff0000000000ff00073f7f9fbfeff00fdf87eff3fc03f7e003fcfc
  | 4, 0 => 0x1ccd967efff28700001fbff001c000078ffc007000019bfe001c000000ff00070000000000000fdfffeffffc03f7fe03fcfc
  | 4, 1 => 0x1cf1ff800000073f7f9fbfffe1cf1f87effff07337dffbfffb1ccdf7e6ffb287337de0000001c01e7fefffcc70079e000000
  | 4, 2 => 0x1cfdfff8ffffc73f7ff9bfefe1cfdff80ff3f073f7fffbf3fb1cfdfff8f0fcc73f7ff9b32ca1cfdff800000073c7fffbffff
  | 4, 3 => 0xe0f0007f003f3833001fc00fbe000007f003cf800001fc0000e0cc007f0032b800001fc0000e00000000000073f7fffbffff
  | 4, 4 => 0xe0fe0078003ff83f8019800fee0fe0000003f383f800000000e0fe0078003cf83f8019800cae0fe00000000383c001fc00ff
  | 4, 5 => 0xe0fe007ffffff83f801fc03ffe0fe007f003ff83f801fc00ffe0fe007f003f383f801fc00f3e0fe007f0032b83f801fc0000
  | 4, 6 => 0xfc00007fcc80383fe41ff30ffe0ff867fc0bff8ff9a7fccdfffffe187f0f3fffff81ffc03ffe0ffffff003ff83f861fc00ff
  | 4, 7 => 0xe000007ff0c0383ff81ffc0fffcff967fccbfff3fe59fc00fffcff9666ccb2bf3fe58000000fcfe007fccbfff33659ff32ca
  | 4, 8 => 0xfcfff7fffcfff83ff9fffc3ffe0ffe7ff003ff83ff9fe3c3f3e0ffe7800000383f801ffc3ffe0fe007f003ff80079fffc3f3
  | 4, 9 => 0xe0fff87fff3ff83ffe1fc00ffe0fff800ff3f383ffe0000000e0fe007fff3ff83f801fc00ffe0f1f87fff3f3800001fffc00
  | 4, 10 => 0xff00000000003fc0001e3c300ff000066cc803fc0000000000e0fffffffffff83fffe000000e000007fffc03f3fff9fffeff
  | 4, 11 => 0xff00007fffc03fc0001fffc00ff00007ff0c03fc0001ff3200ff00007f00003fc0001e3ff00ff000066ff803fc000003fc00
  | 4, 12 => 0xff01867ffff0bfcc9a7ffff35fffe187fffc33fc381fffff03ff01ffffffc03fc0001ffffffff00007fffc0ffc0001ffff00
  | 4, 13 => 0xff00000000003fc0781fffff0ffcd967ffff2bff3659ffff00ffcd9666ccb2bff3658000000ffcc007ffff2bff0641ffffc8
  | 4, 14 => 0xffcdf7fffffefff37de000000ff01e7fffffcffc079fffff00ff01e7f8f0fcffc079e000000ff00007ffffcffc0001ffff00
  | 4, 15 => 0xfff1fffffffffffc7fe000000fffdfe7fffffbffc7e1fffffcfff1f87fffc03ffc7e003fcfcfff1f80000003ffc001fffffc
  | 5, 0 => 0xffffe7fffffffffff9e000000ffff967fffffffffe58000000fffe007fffffffff801ffff00fffe007f003fffff800000000
  | 5, 1 => 0xffffffff00c0ffffffe03ff00ffffff80003fffffffe00000cffffff8000003fffffe000000fffff87ffffffffffe0000000
  | 5, 2 => 0xffffff80f03c3ffffff9b32caffffffe6cc803ffffff9800caffffff80cc323ffffff8302c2ffffff99334d7fffffe1c3c0c
  | 5, 3 => 0xffffff80ff3f3fffffe03fc00ffffff80003f3fffffe000000fffffffefcfefffffffe3c3f3fffffff8f0c03ffffffe000f3
  | 5, 4 => 0xffffffffffc03fffffffffcfffffffffff0fffffffffff32ffffffffff003fffffffffc0000fffffff8fffffffffff9bfefe
  | 5, 5 => 0xffffffffffffffffffffffffcfffffffffffcfffffffffffca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2b55170000000a14050000000224412000000024441400000003050300000000000000000000000000000000000000
  | 0, 1 => 0x44820000208004882000021000000000000000180a0000030000000000000000000ad545c0000002b55170000000ad545c
  | 0, 2 => 0xa0018000a0001400140003000056a2ab553fc015a8a0000a30056a2800028c015a8a0000a30050a00000280015a8a0000a3
  | 0, 3 => 0xf015d2bffd703c057402ab000f015d00aac003c057402ab000a015800aa0001405140283000c011400888000c0124008900
  | 0, 4 => 0x340c064400808d030191002023408044400800c030091000024102019000404c0200010000030080004000003d5ffe02aba3
  | 0, 5 => 0x7508055400c01c0380b500003750e07d400c0d155a9f4003a3450607d000c0cf03459122202344c864400a08d0301999124a
  | 0, 6 => 0x388810060c020c220001810088220080103011fc3d7f52ab03755ea7d400e8dd4381ffd575f750e07d400c0dd4381f500303
  | 0, 7 => 0x8aa0182b5f1722a80600c3c0c3c8c16460c828f224501a320838cc92060c228e22040993048388810060c020e22040102000
  | 0, 8 => 0xbfa95d07afc32ebfaea1c3cafbaa8182f5f172eaa0601c3c0cbaa818040a002eaa0601c3c0cb0a8000705032eaa0601c3c0c
  | 0, 9 => 0xc33269bb775f70cc9a664cd35c3326990224870c812464cd14c0322099110d608c1a024cc3441126198304c7feb87f5c3f0f
  | 0, 10 => 0x445864080a0810041183024000448260403080106008300c0fbba799f3f4f7dcf9bf74cf37cf337d99bbcd70ddbae64cdb7
  | 0, 11 => 0xcc59662ccb28e326409b30c808c19022cc32023064002208008811022cc1200302008910c8344d8664c0b081116198302c2
  | 0, 12 => 0x30cc826644328c332099910ca30cc826440308c3320910008230c8806644320c332099910ca3088006644120c22001100000
  | 0, 13 => 0x30dea2e6443acc37a8bbd54ff30dea2e6443acc332099910ca30cc826f55378c33209bd54de30cc826644328c332099910ca
  | 0, 14 => 0x34cd8664c0b08d3361912028234cd8666c4b28d336199b12ca34890466c4920c336099b10ca38cc92664c328d332199912ca
  | 0, 15 => 0x38cd9266cc328e336499b30ca38cd924488208e336499b30ca38c99066cc320e224419b304834cd8666c4b28d336199b12ca
  | 1, 0 => 0x3c891466cc920f224519b32483c891466cc920f224519b32483c891464c8900f224511222003ccd9666ccb28e336499b30ca
  | 1, 1 => 0x3ccd964488a08f336599b32ca3cc99466ccb20f224519b32483c8d1666cc928f224519b32483c89146fdd970f22451bf765c
  | 1, 2 => 0x3cc99466ccb20f326519b32c83cc99466ccb20f326511222803cc99466ccb20f336599b32ca3ccd9666ccb28f336599322c2
  | 1, 3 => 0x3ccd964488a08f336599b32ca3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca3ccd964488a08f336599b32ca
  | 1, 4 => 0x3ccd9664c8b08f336599322c23ccd9664c8b08f336599322c23ccd96468ca28f336591222823ccd964488a08f33659122282
  | 1, 5 => 0x3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca
  | 1, 6 => 0x3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca3ccd9666ccb28f336599b32ca
  | 1, 7 => 0x3ccf96e6ccb2cf336599b32ca3ccd966fddb78f33659bf76de3ccd966fddb78f33659bf76de3ccd966edcb68f336599f36ce
  | 1, 8 => 0x3cdfb6e6ccbacf37edb9b32eb3cdfb6c488a8cf37edb1222a33cdfb6e6ccbacf376d99b32ea3cdfb6e6ccbacf336599b32ca
  | 1, 9 => 0x3fcddf66eef28fe25759bbb483f895d66eed20fb37799bbaca3dcdd766ecf28fb36799b3aca3dcd9766ccf28f37edbbf76ff
  | 1, 10 => 0x7dcf97f6ccf2df73e5fdb33cb3fdfffe6eefacff377dbfffde3fcddf66eef28ff377d9bbbca3fcddf44aae08ff377d12ab82
  | 1, 11 => 0x4000007850140115799a3c2f20051e028f03c00147800280a000014028f0140014280a140f0beed9e67cfb3afbb6799f3ece
  | 1, 12 => 0x4545c778f0f49140515e3c35045014550a0c01015f8be3c0f34457a6f8d0bcd155a9fe143f34056a2f8503cd015a8b4000a3
  | 1, 13 => 0x4557e7d0a0e8d155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7d0a0e8d154795e3c3f0
  | 1, 14 => 0x4557e7f0e0f8d155f9fc383e34557e7f0e0f8d155f9fc383e34557e7d8b0ecd155f9f4283a34557e7d0a0e8d155f9f4283a3
  | 1, 15 => 0x4557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f3
  | 2, 0 => 0x4557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f34557e7f8f0fcd155f9fe3c3f3
  | 2, 1 => 0x4557e7f8f0fcd155f9fe3c3f34557e7fbf5ffd155f9fefd7ff4557e7fbf5ffd155f9fefd7ff4557e7faf4fed155f9fe7c7f7
  | 2, 2 => 0x3cddb66edcbe8c37289b950fa08d1f02afc3e31ddfbfe7cff7755fe7fcf0fcdd57f9ff3c3f34f57fff8fafcd3d5fffe3ebf3
  | 2, 3 => 0x3cddf66efcbe8f377d9b3e2f23cddf666ecba8f377d912a2a23cd9f46efcbe0f33759bbf2da3c89546efc960c37789bbd0fa
  | 2, 4 => 0x70dea2fc503cdc37a8bd910eb70dea2d40028dc37a8bf950fb70cc827e54369c22001f950584dd7f7fafcfed375fdfebf3fb
  | 2, 5 => 0x7cdfb6fcd8bcdf37edbdb32eb7cdfb6d488a8df37edbfb72fb7ccd967edcb69f22451fb725870dea2ff553fdc37a8bf950fb
  | 2, 6 => 0x75dfe7d4a0e8dd77f9ffbd3fb75dfe7fcf0fcdd77f9fdb93eb75dfe7d4a0e8dd7371dfbd3da7589457ef4d61f37edbfb72fb
  | 2, 7 => 0x7d895554a8c01f77fdffbf3fb7ddff7fefcfedf37fdbfbf2fb78dff2fefc3edd77f9ffbd3fb75dfe7fcf0fcdd77f9fdb93eb
  | 2, 8 => 0x7ddff7d4a8e8df7375dfbf3da7dcdd77cf8f49f7375ddbb3ca7dcdd754a8e09f62555fbf3587d89557cf8d41f62555dbb348
  | 2, 9 => 0x7ddff7fefcfedf77fdffbf3fb7ddff7fefcfedf777ddfbf3fa7dd9f57efcfe1f77fdffbf3fb7ddff7fcf8fcdf77fdfdbb3eb
  | 2, 10 => 0x7ddff7fefcfedf77fdffbf3fb7ddff7fefcfedf77fdffbf3fb7ddff7fcf8fcdf77fdfdbb3eb7ddff7d4a8e8df77fdffbf3fb
  | 2, 11 => 0x7ddff7fefcfedf77fdffff7ff7ddff7fefcfedf77fdffbf3fb7ddff7fefcfedf77fdffbf3fb7ddff7fefcfedf77fdffbf3fb
  | 2, 12 => 0x80f1e02bf53f223c6c0af74fc8af0b82b5f3f203c280ad54fc80f0a00000282028000ad545c7fdffffefefedff7fff52aba3
  | 2, 13 => 0x8ae1d82bff3722ac5e0affc7c8aa1582bff1722a8560affc5c8aa1582bff1722a8560affc5c8aa1582bff1722a856002a800
  | 2, 14 => 0x8af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc8af1f82bff3f22b8760affcdc8ae1d82bff3722b8760affcdc
  | 2, 15 => 0x8af1f82bff3f22bc7e0a3e8f08af1f822ee3a22bc7e002a8a08af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc
  | 3, 0 => 0x8af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc
  | 3, 1 => 0x8af7faabff3fe2bd7e8affcfe8af3f8abff3f62bc7e0affcfc8af1f82bff3f22bc7e0affcfc8af1f82bff3f22bc7e0affcfc
  | 3, 2 => 0xcbf3f9bbff7f6ebe7e0bffcfcbaf9f82fff3f23fc7f4affffc8ff1fd2bffff22bdfeaaffcff8af7faabff3fe2bdfeaaffcff
  | 3, 3 => 0xb0fca26f553fac3f2899910eab0fca2440028ac3e281bd54fcb0ec826f5537ac2a001bd545c8ef5fe6bffbfa3bd7f9affefe
  | 3, 4 => 0xbcfdb66fddbfaf3f6d99b32eabcfdb64488a8af3e6d1bf76fcbced966fddb7af2a451bf765cb0fea2ef553fec3f289bd54fe
  | 3, 5 => 0xbaf9f86fff3f2ebb769bffcdebaedda6fff37aeaa561bffc5cbaa9586fff172f3f7d9bff6feb4fde66ff5bfaf3f6d9bf76fe
  | 3, 6 => 0xbea95c44aa802fbf7f9bffefebefdfe6fffbfaebf7e9bffcfebafdfa6fff3faebf7e99bb8eabafdfa44aa28aebe7e1bffcfc
  | 3, 7 => 0xbefdfe6fffbfafbb779bffedebeedde6fffb7afbb7799bbacabeedde44aaa0afaa571bffe5cbea95c6fff972faa5719bba48
  | 3, 8 => 0xbefdfe6fffbfafbf7f9bffefebefdfe6fffbfafbe7f1bffefcbef9fc6fffbf2fbe7f19bbae8bef9fc44aaa82fbf7f9bffefe
  | 3, 9 => 0xbefdfe6fffbfafbf7f9bffefebefdfe6fffbfafbf7f9bbfafabefdfe6cfabcafbf7f99bbaeabefdfe44aaa8afbf7f9bffefe
  | 3, 10 => 0xbefffeefffbfefbf7f9bffefebefdfe6fffbfafbf7f9bffefebefdfe6fffbfafbf7f9bffefebefdfe6fffbfafbf7f9bffefe
  | 3, 11 => 0xcfa15d7bffd732bdfebeffcffcaf7fafbff3ff17df9fefd7ffc5f7e7fbf5fff03da8bed54ffbffdff6fffffafea575bfff5c
  | 3, 12 => 0xcff1fd7bffff33fc7f5effffccff7fffbfffff3fdfffefffffcff7fffbfffff3fdfffe3ebf3cff7ffd0aae8f3e8575efff5c
  | 3, 13 => 0xf0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54ffcff7fffbfffff3fdfffefffffcff7fff8fafcf3fdfff42aba3
  | 3, 14 => 0xfdfff7fffdfffd7ff9fffd7fff5ffe7fff5ffff3fedbff76fff0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54ff
  | 3, 15 => 0xffffffd4aae8fffffffffffffffffffd4aae8ffea575ffff5cffa95d7fffd73fbfffbfffefffafffaffff3ffebffebfffcff
  | 4, 0 => 0xffeddf7ffff7bfea575ffff5cffa95d7fffd73fea575ffff5cffa95d7fffd73fea57552ab00fffffffffffffffffffffffff
  | 4, 1 => 0xffffffd4aae8ffff7fdfffffefff9fd7fffff3fffffffffffffffffffffffffffffff52aba3fffffffffffffffffff52aba3
  | 4, 2 => 0xfffffffffffffffffffffffffffffffffffffffffffffbfbfbfffffffcfafcfffffffdbbbebffffffd4aae8fffffffffffff
  | 4, 3 => 0xf0f8a07f553f3c3fa8bfd54fff0fea2ff553ffc3fa8bfd54fff0ec827f5537bc2a001fd545cf0a8005400003ffffffffffff
  | 4, 4 => 0xf0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54fff0fea2fc503cfc3fa8bd910ebf0fea2d40028fc3fa8bfd54ff
  | 4, 5 => 0xf0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54fff0fea2ff553ffc3fa8bfd54ff
  | 4, 6 => 0xfca9147fdd973e3fecbff74fff4ffa6ffd5bffcffbaffdddfffafebaff5f3ffd7fa9ffd57fff0fea2ff553ffc3fa8bfd54ff
  | 4, 7 => 0xf5a9457ff5d73c3ff8bffd4fffcffb6ffddbfff3fedbff76fffcffb6f6ccbaff3fedb5222a3fcffb6ffddbfff3b659ff76de
  | 4, 8 => 0xfdfff7fffdfffd7ff9fffd7fff5ffe7fff5fffd7ff9ff3c3f3f5ffe7d4a0e8fd7ff9fffd7fff5ffe7fff5fffd7ff9fffd7ff
  | 4, 9 => 0xfafffaffff3ffebffebfffcfffafffaffff3ffebffeb52a8a3fafffaffff3ffebffebfffcfffaf9f87fff3f3eaa561fffc5c
  | 4, 10 => 0xffa95d7fffd73fea575f3eb50ffa95d76eed23fea57552ab00fffffffffffffffffff52aba3ffa95d7fffd73fbfffbfffeff
  | 4, 11 => 0xffa95d7fffd73fea575ffff5cffa95d7fffd73fea575ffff5cffa95d7fffd73fea575ffff5cffa95d7fffd73fea575ffff5c
  | 4, 12 => 0xffeddf7ffff7bfeedf7ffff7dffa95d7fffd73febd7fffff5fffa95d7fffd73fea575ffff5cffa95d7fffd73fea575ffff5c
  | 4, 13 => 0xffffffd4aae8fffe7f5fffffcffeddf7ffff7bffb77dffffdeffeddf76eef2bffb77d52ab82ffeddf7ffff7bffa775ffffdc
  | 4, 14 => 0xfffffffffffffffffff52aba3ffffffffffffffffffffffffffffffffcfafcfffffff52aba3fffffffffffffffffffffffff
  | 4, 15 => 0xfffffffffffffffffff52aba3fffdff7fffffbffe7f5fffffcfff9fd7fffff3ffe7f5fffffcfff9fd54aae83ffe7f5fffffc
  | 5, 0 => 0xfffffffffffffffffff52aba3fffffffffffffffffff52aba3ffffffffffffffffffffffffffffffffffffffffffff52aba3
  | 5, 1 => 0xffffffd4aae8fffffff52aba3ffffffd4aae8fffffff52aba3ffffffd4aae8fffffff52aba3fffffffffffffffffff52aba3
  | 5, 2 => 0xfffffffcfafcfffffffdbbbebfffffff6eefafffffffdbbbebfffffff6eefafffffffd3abe3ffffffddbbedfffffff5ebfaf
  | 5, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefeffffffff3ebf3fffffffcfafcffffffff3ebf3
  | 5, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 684 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 684 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 684 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 684 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 2 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 3 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 35 → Z 3 i = true := span_ok z3_c1
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 35 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3 : ∀ i, 0 ≤ i → i < 35 → Z 3 i = true := z3_m0_0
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
private theorem z4_c8 : span (Z 4) 8 256 = true := by decide +kernel
private theorem z4_b8 : ∀ i, 256 ≤ i → i < 264 → Z 4 i = true := span_ok z4_c8
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 264 → Z 4 i = true := range_split z4_m2_0 z4_b8
private theorem z4 : ∀ i, 0 ≤ i → i < 264 → Z 4 i = true := z4_m3_0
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
private theorem z5_c36 : span (Z 5) 5 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1157 → Z 5 i = true := span_ok z5_c36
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1157 → Z 5 i = true := range_split z5_m1_8 z5_b36
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1157 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1157 → Z 5 i = true := z5_m5_0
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
private theorem z6_c26 : span (Z 6) 9 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 841 → Z 6 i = true := span_ok z6_c26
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 841 → Z 6 i = true := range_split z6_m0_12 z6_b26
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 841 → Z 6 i = true := range_split z6_m2_2 z6_m1_6
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 841 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 841 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 18 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 50 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18373784884163379200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373784884163379200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18373784884163379200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (28 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107136__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18373784884163379200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18373784884163379200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107136__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107136__k10

theorem PEqualNP.Outside.V_meta_107136__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338936507423554955577845980119380787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107136__k10.Seven.upper, PEqualNP.Outside.V_meta_107136__k10.Seven.lower⟩
