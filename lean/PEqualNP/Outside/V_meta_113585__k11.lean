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

namespace PEqualNP.Outside.V_meta_113585__k11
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
def goal_63 : Nat := 0xfffefefcffccf000fffefefcffccf000fffefefcffccf000fffefefcffccf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 18), (2, 34), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 18), (16, 24), (17, 19), (17, 25), (17, 49), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 34), (32, 36), (33, 35), (33, 37), (33, 41), (33, 49), (40, 41), (40, 42), (40, 44), (40, 56), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 33, 33, 40, 40, 40, 40, 48, 48, 48, 48]
def r2sG : List Nat := [18, 34, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 24, 13, 25, 41, 14, 26, 42, 15, 27, 43, 18, 24, 19, 25, 49, 22, 28, 52, 23, 29, 53, 34, 36, 35, 37, 41, 49, 41, 42, 44, 56, 49, 50, 52, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [52918964726065, 36314301998114, 36331246593065, 44010715226660, 12301459005970, 36314304025122, 7744632923148, 44071216294168, 52806978441762, 7903296692754, 36456490929193, 23231663450404, 36374265270833, 52867425111052, 7838668435753, 23137107446825, 44187179559180, 36456490080297, 52807295574546, 44123006578985, 23137545693464]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 148
  | 6 => 1279
  | 7 => 907
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb7057aa8a399a17564bd3ede13b925a805753503
  | 5, 0 => 0x63b8dbbf62d5cb6762531cc85fd9e9c25e56b7345d78440b5c7e9d965bb11fdb5a6a6e3759d9ca9159572fb95817fdfa57d4e30957bccbeb56e710eb55fd3b795399904f52fde877515079bc512e62534f29cdb14d2c9e974bb6d0324a879aa748ea7d824770f2ed46c025d145480f6443a9d8e840a01505400ca4233f37c04f3e400e993b376d603b0adc883a16e176389811ca37f2009235f994d53108df822f196c1e2c71fca527d740212721941b26a1ee7d21d296a0210bef42210111c120e001921fcacef91f44884e1f139f521d152ad11a6b5d56137abb8d136f256d102403c70f9a9b160bb96cbc07bfb5710524cb04030086590208b0e300da57b7
  | 5, 1 => 0xddfb9bfed769ce4bd5e5f376d5ae661fd523b997d46963ead29c04d4d0cb3bb1cdfde975ca3d1a8bc8c74b52c8990371c50eb80fc3158424c2b4ead5bcc6d318bc4f8156bb8392bdba319b7eb76dbfdfb72c774bb6479b20b3a94f60b0b68054af500badaf47845fabcce891ab732be0ab3f1031aa87f783a94ac580a905a175a84ab352a6bb0a37a4270f03a14c7d9aa0653c6ca04c0fcb9f1946309e340a539dabaeb9991dece4990f6395945787d2903116d289058372869a8cae84ae3cc581a55d208032deef7ea9c14b7e0612dc7c26f7ff77bed80c7659f05b7445150870e1a9f270101ca86d4cf3226c50ab036c48ad966999159966efc1f163fd1c4a
  | 5, 2 => 0xfcbe428afa49bbe8f8275b41f6a358e3f2f2f485f2f2dc26f2db0d1df29c0322f1256e4cf117c66ff0a5e246eccaca96e993e464e727e803e6e07243e6b87bebe1e1a86ee1528627df4ec131dec61852
  | 6, 0 => 0xd5989820d4965320d28bfdc0ce0e7820cb26ec30c80e6530c6e00580c42b8650be3ffc30b9658c30b845d9d0b38ebe60a9ed4870a450ed2098ce8660964386609447f5109371a2608df58de088fc13e0883171b087e210f087600ac076544d30744552d073d06f2073a1e5806fc084b06c73e9906ac1f1606aa83e806aa428206a973f706a0f18c06859ddc066cedf80584879004d91b3504acf974045dd3cc045a31c50425e61903f7a40b03cb9f6103bc4e1f03347537031c72af0300d05102c7c3f70270f0a70268e32c025da04a01d1a7a201cfc98501cb6eda01b052b501915bcb015e878b012911ec00d2cec200a0b0a5007a657e004da7b000094a57
  | 6, 1 => 0x19ffae0b19dd435619db8055198014571939724f191cdc0d1903006a18f7901a18a5700017a4fc3a177c844017616bc01756038a174baffd1744290416f4bd9116e7c4d316c82cb916c22c9d169a44a5168abb4f1642b0ca1602441e15e726611584d33a1575aca9150fef9b14ea855a14d9ca7014b67c2e147ca2171456a98c14390a6913d1216f137b045213416f15130cc59b12e25bb912a2e18d1252992811912a05117c6c9f11647fb01112dd5610d8d95310ba421110b4450410aba658108f86a7108d6dfb105be58b10583fa80f7157fb0f6bb7840f6adb3d0f1d4f220eecf1720e62efad0e38b01a0e2170140dff27980dd920b80d8c2bd40d898078
  | 6, 2 => 0x286fd64527b20afd2748a4792721941b271c0af92710a2c326eca7fb26d843e726b7adad26b77b32264d853d263971db262c23dc262903e825826ef3254a09ad250324b124f23b8224ca8ed4241148c523b3cb3f23844d1823657fba2335a38b233463e32332c8b522ff1e5d227d760222094a8b2197108520f75b5a20ee334f209e212c208757682080c8032080b2b82038b5822012dee12001fb171ffca32d1fde25e81fa9db7a1f01a0ae1ef4fbe41e647e261e19118e1de9dcf51ddcb4371d7f3d131d5b138f1d3d16731d2f53de1d28f5721cc7c1721ca181c71c67ad571c5e45b51c1389a81b69c04a1af864b31ade1e521ab036231a7543dd1a6b01df
  | 6, 3 => 0x3386b123337d025e3334e2be332e550833292e0733201ef3331535e13214d910321213ce31fe0d0531f93b9e31d6a6103174cb8a3146f4573144511730cf848730cbe07c30ca8a8030843acc3082e2d3306914e63059663c3058c0652fbb95322f08af502f085c782ee1849e2e82d8542e5ce8c32e492a822e30d4252e1e3c662df5eb342dd3b0c72d9753702d77f2592d15b2c82d06d4eb2cd4fb9f2c6fcbe02c4ad57d2c224c902c1706cb2bdc6d1a2bce28e12bc607db2ba593ef2b8e800e2b75363f2b0586a02aa7d91c2a5da1ce2a25a1182a14711329f975fa29e98c4a29b13d062962c10c293ab390293995e5291e187f28a600a22878744428752437
  | 6, 4 => 0x4022c6b93ff1b3ea3fc061a43fbde8583fa6ae2d3fa14d473f847cf53f6dc2573f4d2ac13f349da03e66698b3e65f05e3e3495853e19c86e3e1787fc3dc1e23a3d988b833d192f863d1653c73d0964093ce31c9c3c9b23ae3c998df33c42916b3c32255f3c075b133bebdee63b1828e53ae911df3ae0c0593aa243643a947d8d3a8e6cb13a3ec4f93a0d2d5f39efcfc439ddb26639d94ba639d5d0ac39506fb63882791f383c03dd381b167137334e0e372ec033372947ae36f346ac36dce18836a75b373692e3203687f2d8367ff6ad3649c63935bd609135adb6fc3575707e3574572e355a3f8f355619073460a2d134477e94344749bd343038db339ae0f8
  | 6, 5 => 0x4e11a42f4def34be4dddbd3a4dd99c784dd581524dd467a74d9404604d5425494d4ed8184d4e38404d41bcf34d0522bd4ce105324c90df3d4c41a5474bf13adc4bc1fa4c4b6a24814b61e6314b31b3d74b1234654ae52d904aba525d4ab798c44a925d2c4a923ef74a5bf59449aa6efd490a157348dc2ce348aa915d4895a3e94866a60f484a9e35481eb311475281cd4737352d46e95f6c46ade5e5466710ac45aa01d4455665ca454a8f0c45178d90447fdc734471ded443ce69ec43bb798643a44fc64398ed3f4398e7904397fdec433b7a23433984d541d0b38c419aab8e417e354b415e26f64158260c4152d3a1411f391140e4399240af250440998d92
  | 6, 6 => 0x5a9fccc95a82c9205a6d8e545a3ab9d0599f16e65983aba25979cd845948ee2a5918e547591381dd58a952bb57ada84e579e8b145766447b56d28a06569dbf215672e7af56301aa355d8b48355d024dc55ce3f8155b48776557ba2615545d1d3550abdec54d31b0054d02ab75485cacc546fa0ed5448f6175415a57f53d9e845531b27ed52e5fe1d52d83cd952c2bfe9529fba64529f7bf55295d8ff5290449e5229070d5205b3f851fdb54b51d9883e51d53b5d51c85018518c985251554ac751042cd050f19bae50c3a06450a658f450800a0a4fa8ae874fa863c04fa780704f7b00dd4f6cd6a04f4337e44f17c0474f05ade74ef65b8d4edf59054e955195
  | 6, 7 => 0x684a3f196814ae6b6806c50167d58aef679aee0e671e27a766d0fe6c664c1a9c6632b3ca662d86e86628f90d65fe35a565c3b99765a6801c6581a1616564cbee6518378f64ec3b3a64cf1649648dba39645c31c9643bdc2a6403955063cc1f806371a4396354f8426343286f630b7bff62fb132762d7517862d042456269df11615ffae861313ef861104d2d604a91e86023d3335ff46bb55ff120485fc9a70c5fbd69ea5fb4ab965fafd9e55f98a71c5f83559f5f634dc05f5e014b5f23304a5df0df425deb3b935de3bd895dc0b3195d454e925d2a777a5d017bdb5ca277bc5c923a985c6f92b05c22b63d5b8cab0a5b6021595b2f8bbf5b1c856a5abdb0d1
  | 6, 8 => 0x750a9f487458339a73ce6cb272e4e7ad72b6550f72b5b260724acee57237ac4e722597be720714e97206a3bd71df159671aeb491715b5fcd71406e98713f41d670caec66709f75877094e468707dbe046fde726c6fbb97076f9c06236f8047b06eeef0fd6ea7c7856ea524106e75901b6e67fb316e3f9ba66e2099916ddd8f946db1567c6d9f6f176d622dac6cbc1b146c6528a86c138ede6c0345aa6bf6acb06bec80e66bdd55766b564fc86b50fa1b6b00f3086aed17256ae811116ae617c06aa59c146a937e0a6a7784b66a77798b6a5b304c69eb9c1569e439ed69c853e6699eb8cf697a9e47695fe4d269032751690203f568f336c768d60ea468d38480
  | 6, 9 => 0x82e5648582b5cbb582b13dda8283249281f8d22381f7e2f181e036f78199b4cf81694c888115ff0681029ce380d625bd808bda1d8082700e804f83a1804b21bb803226f5802683fb7fd69ac67fb6138e7f960c2f7ed7a67c7e14bd517de4a6ad7d36d36a7d2293997ca64ce07c83fa2e7c696c817c3def1e7beb928d7bd443467b77141a7b54894c7b10ef017ace48c97ac4318f7a3223ef7a2ddffc79fd4a7279cbbf4879baccb279715e367920f92c79134aa078ef740f78eaae9c78c8c111788e6d497875334a7810c32377c33c6177a4ca377730f7cf771adf5076bfe6e5767f7a39766b6d2c7662980b76603bd675e3984675c9bd8f758349f8756cde63
  | 6, 10 => 0x8de242328dd4abe98db529bc8d5331338d50bbf48d1d29358ce0feb48cc53a928c6e553a8c66b7398c522fb68c22ca0a8bf26c5a8b4211188af03ffe8a27aab289e2b31789dbd34189b7e9ab899b077d89867d528921a23c88cc1a6788a54dd588659a43884b63138847cad288176d2287be881287bb583487b7621e87b277288799548b878245b7876e5c8d875c9fc48733c81786ee53f286a9da7985f987dc85e4d3c685c92b7c85b2a79685add12885a6dfa285a0a7a985972e5d8587a68e855bc94d84eb2ff984d4a58184c8785b84bd147584a4658f846abfbb845dc2508427d92283d2338383cd53da83c2ec51839bcb6a833f4fdc833ea177831ffd5a
  | 6, 11 => 0x9bfdc6b89be5e6819b74acb79b50b54e9a6f9d909a5088a299e249eb99d686b9993d5a91992f0a049868164898636bbf98594b8497eb23e5979933ce97707cc797620dce974f65e9973574c89728d2d09716d45f970ee745970528f3967d50c895f5585f9569885d956870619533171e952d84f8949861fc945f04c8945ed843944c28d993fa387993a3241d93957d8f938889679387f31393566aa3932a29bb9306338592fa257792f8097f92e3794a92c07c289294944c926bdd13923b4d4391f000429193c3f39171fda39156398190b230d7901f39418fd048e28f7d75788f6a9b5e8f48c3a58f3df72d8f1b5b5b8ee7445a8ebfe1518e24b6c48dfc2aed
  | 6, 12 => 0xa927c778a88be59ca83fa4ada7b44508a7876473a7402b2ea72b1c00a720c412a719dc19a6fe2c77a6d91a4fa6cf8c91a6c1cf20a68fadf3a688a08aa640d54ca6402e78a60e9a5ba55a74b0a54cc840a533cea9a52d92a2a42185e1a3951c9ea37fa95fa3501cc8a34e9104a34c049aa2f7c798a2959dd3a2822732a25f8e54a21e0a8aa1d009bca1c2be33a1bb5144a137312ea116c3ada0d051c2a0c89a53a05598a7a04686a9a03b1e73a01e3c459f99ae619f90bdbe9f8abb5c9f5d440c9f28829d9f1280a39eb5cfe19eaceaa39e7a808a9e687bc49e21f99c9e17cbfc9df50a849dc023059d6fc8f59ce920829cd7c86e9c79a0d59c64f7779c3e1d79
  | 6, 13 => 0xb6043ba0b5d1bd8fb5ad79c7b587f407b5058be7b4fdb552b4f3c0b6b3cd69dab3985e08b33b6ccfb2e55436b2d771ebb2ac420db1d533d4b1acf4cfb197cf92b18b9d34b17ffef1b17d5d6cb16fdd3fb1524a19b13bb3ffb11cdeb2b0cefa4ab099040ab0657eb3b04949e8b03a8612b02599dbb01037e0afdeaf70afc950deafbd5ed0af455a95af35fc04aef5f4e9aebf4213add15b64adb1b80dad84b975ad5e3b4dad0ef62bacf202e9accb79afacb904a5ac9ed1a0ac905595ac4a9aa3ac3dd80eaba6a522aba085baab6263abab326613aaef81dbaad92bafaabbbd70aa9e0b5faa9cce58aa0c4fd3aa0b27dba9f65c2ca9f38682a9d900c1a93f0c6f
  | 6, 14 => 0xc4bce472c4b75487c4914adcc48f42f4c4573584c444b9b7c3eeda54c396b020c3922af3c3880913c3735905c2d4eaadc22c862bc223ba82c1d53774c1c6e78bc184527ac17ee991c0d262bac0142c05c013db1cc003e921bfcef5f8bf818b26bf2582a5bf176e63bec9fad7be934fb4be521a44be4b7f02be251f1ebd9f050dbd62c6a2bd50df20bd336f56bd1e8435bca2df68bc4af4cebc42098bbc03baedbbf3e96cbbdbc89abbb55b86bb9df1ffbb1e73e5bb1d02e4bb0ab1c1baa33badb9f80dc2b9e5d7d3b9cd3d68b9cb3344b8ad7f39b8749894b8509e1fb8391510b80183a2b7cc6bbeb7bdb280b755253db74203acb709cdf7b6efaea4b6d8cd6f
  | 6, 15 => 0xcf14380ccefd3637cef4e31acea0ddaece5ac5afce496112ce0cb97dce0ad32cce05a239cdfd96b0cdbf8c0bccc8eefccc9b7c2ecc807bc5cc5fb16fcc5a1f5acbcd9f62cb76f57ecb6d6a53caf4afa6cac03323ca7fc677ca6ad76fc9dda500c9d7e03fc9973af8c9723bc0c92249cbc9189a62c91682c8c90bced1c8f9af64c8f46d55c8e55ee7c8d6c0e0c8c77534c861adecc83b68bac828ca87c81f4512c7f3b449c7f0881dc7b194f6c7af3e81c769850bc71c2625c719b06ec709aed7c6c0ce4ac6afe9e5c6936ca8c65fd4c7c65e3ff9c64c85a6c63b577dc60715a0c606effbc5f2776ac5a0bc33c59c8622c5769d1cc4f8b4ddc4ec75fcc4c7e97a
  | 6, 16 => 0xd9fc28ebd9c707d9d99b76ead9984439d960ce75d8d3399bd8b54c6dd8af0c8ed88dc970d8220052d801cf71d7ecf578d7b1e63cd7b0afd5d7a547b1d79e58a0d7884408d7766248d775e161d75cce08d750a20ed70c055fd6c76f17d6871de9d6306b5ad62dfe99d5f2bbd5d5620d4dd5218509d4fd6b31d4bd6e85d48eede0d463dac8d447011ad3dd6a0ad3ca4879d3988779d38e3526d38df0dcd38a77c7d31cc598d3011eefd2ed4bbbd2ce36d3d2a19f05d28e64c0d28779c3d27ce222d27b0670d25a025cd24421bfd2026a49d1d895e8d18fd6add17c0583d15bca1bd123383dd0fec72ed0747275d069b8bfd00ca78ecfd61482cf7e45bacf3c2a5f
  | 6, 17 => 0xe8194f49e7eb92a8e754bd06e74fbb2ce6c6a498e6742d63e5e9e77ee5e696c4e5d8ff68e5c296c6e5bf5f27e59f57d4e598f35be5976cd4e546899ce50916fee507d126e5004e88e45f1a38e4273571e4109370e3489015e3451700e33301d0e32e73f5e3120e08e28233c5e27abc37e25fbd7fe235a5a9e21c3aa4e1fe0030e1c8b963e1bf96cce1933521e14a12a0e11ef245e1091038e106812ce0f0fd7ae07e4a0ce0580566e017178ce0001163dff2b898dfb2d70adf580298df5374bddf31e557df23893adf0a453fde711e67ddee4a8cddb835e9dd88b0f3dd2e1100dcde9eaedcc343c3dc8c2deedc68c8a8dc404a56dc331ca6da5e0d86da45ffc3
  | 6, 18 => 0xf3fab505f3e1d4aaf3c398d9f38dfe05f373afa4f32330cff304dd57f2ef1263f2ecd598f2e9132ef296c63cf219efbff19d343af16f0b5cf1662b4cf1385405f118a607f0cc9062f0c12065f037184ef01b7901efeea7d8efeca372efbb2d48ef924ed6ef727ca4ef324156ef0e13f6eee49c29eec1b166ee181b7aee086729edd0674eed9a5f50ecf0a546ece3ed54ec993de7ec2b8227ebedbbdfebeb0905ebe02e10ebc46f2ceb856dbeeb735b7feb70c905eb6d7619ea94fe4aea74cc9cea208e79ea18acbfe9ffccc4e9f56816e9eff5dce9e5e0c2e9c195fce9bf6018e957ad7ee93c3286e908ee1ce907c449e90016eae8e2d05ee8859f11e83b3bdf
  | 6, 19 => 0xffcd5bcdffa9ec47ff982a3aff63f199ff62afe9ff325239fee8feb7fed977edfebdea76fe9f2fb7fe9d1a96fe2cbfc3fe1b79eefe08e54afdff2131fd54fe89fd49d960fd2716bcfcf7cf8afccb5bb4fc9d3e49fc606629fc5b533efc194883fbee2455fb2b683efb0411dcfac4307ffac1ce00fab7042cfab00132fa4e3850fa407ab6fa0a95c6f9c84bc8f9ba6bfdf9a5ca47f979ff51f95062c4f923d1ecf909ca1bf8dc9939f8ce71c0f8b8da71f88d4e8ff821d21ff81669e9f7759eb3f71b773df6f17fddf6b8ca74f6846db8f66d5357f5d055faf583fd83f55b3fc5f55a79e4f5170febf50128d5f48d1ed8f486daccf43b6ab1f3fdc3b5
  | 7, 0 => 0x12518a1a11f189ee11cf33d111bc967a1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220eecf1720ee46b7e0eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b1211600ab417a50a4423ee0a376628092efea2090f95ba08a9cc26089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306ac1f16068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5030a85b50298d1d7027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee00276699
  | 7, 1 => 0x2452cdc42427675d241d4e53241544ca241148c523c7684123625cbf233e2fb22335a38b228477082264100421e1a5bf21bd913e21929846216351582151742e20c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891f2268931e3fc1051e268b4a1dc4750a1d96888e1cbeb3591ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df19ffae0b19421b8b18fbccf41872376217a1d4e016f4bd9116beacff16be2ba416a993be1660a9ab162b8936157dfcbb14ba5037148099ea145da40e13d3d5aa13d2224a13b45aae137a88fd1318f67212718a341252c7fe
  | 7, 2 => 0x32dbd398328c7aad3237c4543222731331fb38f831d4a15631b123d5317830773155c7bc30f9371a30cbe07c30ad98653058c06530426352302f7f702ff722cb2f7ab1342e5ce8c32e33539c2dd3b0c72da2f9af2d9753702d15b2c82cec9af42c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a25a1182a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727b687b82783a867271c0af92710a2c326e9630d26e78aef269d98d625f1c52f25d677f72597ea112527789824fc49b024de895924ca8ed42484a3232458c755
  | 7, 3 => 0x46aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e423d6f454203767241d1bbf641b38e97416bc30e40cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43ef8d7bc3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2b78583aca590b3907abd038ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e33692e3203635668a35ee7aef35a0434c35847f2a354283933499b06f33efb1fa33cfe40333c0338b33ab47e9337bd49d33201ef3
  | 7, 4 => 0x56e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0054ba759953d9c15753c9293d53a382e35283cb5c51f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc506dc042505828d05040efe95004196a4fed32064f7b00dd4eaf84f14e0334ef4e0075444def34be4dbd02604cf333df4ce293504c8f8b814c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4baae61a4a9d762e4a5318cb4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb47b89e9c4769b00846e95f6c46e268c9
  | 7, 5 => 0x698ccbd569312ed568d38480672bcafc6645b3a5662d86e86628f90d65fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a62a9da60626c9aee6222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ecc520e5ea5d7675e6e6bde5e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675bde174d5b1c856a5acdc93c5ac0007d5a9fccc95a2630c359fe078c58f343c758c48c98584e7c465800af9357eef7d65795b1c4
  | 7, 6 => 0x7b10ef017ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7782676947825282077c869c377bc7acf77a4d5ec7778a69a7733446677255e1c77161f997634d98b762b060775e3984675a50a60758f9198753e177d751d4ba073c9d6b47333f1ae7320675172b5b2607220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efad82d6e67fb316e1475e36dba8b396d9d83796d7bfd536d508f746d2c97716d15c5bb6d12018e6cbc1b146c1b06786bdd55766bd916aa6b528ff76b51130e6ae617c06a7a24be6a3592ee6a154a566a108697
  | 7, 7 => 0x8c60d3658c2ce74c8c2983ba8c283f288c0f4c408b9e55908b9539878b5ee6068b5e8acf8af4ea4189b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd58865dea0884a1a7e871cce6686e89b8e868fea9e8654e00085a4aeb38583242f856bdd2585678de28533794e851cbea0850f19b08505f60184b43a9184a986b683cd53da83b40fc98285997581e036f781c9af7b81a360e58199b4cf819149778115ff0680a0c4e6804f83a1804e352d800c08e37fb4639d7ed86a567ec4ae837e6f39f97e584d187d7db69f7d483bb77ce1ccf97cd795267cd087ee7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d97
  | 7, 8 => 0x9e0448249dcdfd5f9dc9e95c9d6fc8f59d4c0f8b9cd7c86e9cd679fa9cc9eb919cb62c479c296cd39c172ec79b13b0519afd85b69ab8b7ce9a8677eb9a5088a29a190d9099eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b98eb3ddb98c0fff498995e8e98758bd3983672d69794ee85978f8c23977fb57d9716e5d696dc2e2596d76d9f96d169f596a2744c960124e295fd810195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39306df01926bdd13922d4f2d9224dfdb904ea41b901a8c90900c538b8f8d1c798f68ffbf8ee8e5178e2d73338dc45a808d69d10f8d13ca228ca504ad
  | 7, 9 => 0xb511a1d5b4f3c0b6b43a8cbdb4368c92b3f83c3eb32ec8b4b193d19cb17d5d6cb151fdb6b0d55eebb01eb719b01037e0afa94676af455a95af2e2725aec04cbbaebe3915ae9f33ceae7dab5fadbee75dad0ef62bacfc9db3acfa5fb3abd1ce00abadfb45aba085baab4cedb1aaca9169aab824efaaa2ac27aa5c6920aa0b27dba98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea727e641a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e21acea1e0e7dda1781f09a1537116a13c7f5ea05598a79fa82ea49f58456f9f47bbb29f1e908b9e7a808a9e0dbd169e090509
  | 7, 10 => 0xc5dfd410c5c1d921c5906acac5622e4dc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c18aba8dc167c752c13b59b7c11f18b5c0913df2c09048bdc0804dacc05c9a54c0579f48c0162ac8c003e921bfbcc91cbf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b665dce9b6245d62b5eea7e8b5caf07a
  | 7, 11 => 0xd9984439d94ee17bd93dbef1d8e0665fd8d3399bd8d24cefd8b486f5d8af0c8ed878299ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5277cc3d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d2cbfd42d29d4c98d2869fc0d1fce127d1f178f1d18fd6add14559c6cffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccee2f620cec24d60ce5e7691ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca821623ca472c2aca3c7572c927175ac9202378c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6936ca8
  | 7, 12 => 0xe9e711a8e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e766eb92e6c6a498e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3c2c3b4e3b8f07de36a6108e3451700e334c597e27d7739e26bf825e235a5a9e1933521e173b94ee16a1d4de15485dbe1470e65e117b3d2e1077c27e0cf511de0655558e0301383deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb4f75d6db44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9a4faf1d9a2ad71
  | 7, 13 => 0xfbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f9ba6bfdf9b7fa5ff979ff51f978b0ddf91bc0fbf8e49492f8d00aecf7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f566c459f50128d5f48b452bf4662174f43dba5df2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf03126f1f002dfd9efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ec993de7ec8750edec2f8c84ebfb57f7ebedbbdfeafad8feeae4bbcbeaddbe6feabc4b18ea4becf7ea18acbf
  | 7, 14 => 0xffc22430ffbd0a64ff7b92f2ff63f199fd54fe89fd53b015fd2be6b5fcf7cf8afc4243fafc3620f5fbdf5e92
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555000000003333ffff0000000033333333000000000fff0fff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | 0, 2 => 0xf0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000555500005555000033330000ffff000033330000333300000fff00000fff00000f0f0000ffff
  | 0, 3 => 0xf0f0f000f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff000000ff00
  | 0, 4 => 0xaa00aa00aa00aa0055555500555555005500555555555500550055005500550033333300333333003300ff003300ff0033003300ff00ff0033003300330033
  | 0, 5 => 0xff00ff00ff00ff00ff00ff0000000000ff000000ff000000f0f0f000f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa
  | 0, 6 => 0x20202020202020201010101ffffffff010101010101010100ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff00
  | 0, 7 => 0x50505050f0f0f0f05050505050505050505050500000000033303330333033303030f0f03030f0f0303030333333333030303030f0f0f0f0303030303030303
  | 0, 8 => 0xa0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000000000555055505550555050555550505555505050f0f05050f0f05050505ffffffff0505050555555555
  | 0, 9 => 0xf000f00ff00ff000f000f000f000f000e0e0e0e0e0e0e0e0ccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa
  | 0, 10 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0000ffff00000f0f00000f0f0000
  | 0, 11 => 0x111111111111111111111111000000000fff0fff0fff0fff0fff0fff000000000fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 12 => 0x2222222200000000151515151515151511551155115511551133113311331133111155551111555511111111ffffffff11111111555555551111111133333333
  | 0, 13 => 0x3030f0f03030f0f030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa2222222222222222
  | 0, 14 => 0x3333333333330000333333330000000033330000ffff000033330000333300003300ff003300ff0033003300ff00ff0033003300330033003232323232323232
  | 0, 15 => 0x33cc33cc33cc33cc3333ffff3333ffff3333ffff000000003333cccc3333cccc33333333ffffffff33333333cccccccc333333333333ffff3333333333333333
  | 1, 0 => 0x55005500550055005050f0f05050f0f0505050505050505044cc44cc44cc44cc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff
  | 1, 1 => 0x55555555555500005555555555005500555555555050505055555555444444445555555500000000555555005555550055555050555550505555000055550000
  | 1, 2 => 0x555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff5555555555555555
  | 1, 3 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa
  | 1, 4 => 0xa000a000a000a00099999999999999998a8a8a8a8a8a8a8a88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 5 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 6 => 0xaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aa00aa00aa00
  | 1, 7 => 0xaaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0a
  | 1, 8 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00
  | 1, 9 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555
  | 1, 10 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8
  | 1, 11 => 0xaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 12 => 0xaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaa
  | 1, 13 => 0xbbbbbbbbbbbbbbbbbb33bb33bb33bb33babababababababaafafafafafafafafafaf0f0fafaf0f0faeaeaeaeaeaeaeaeaaffaaffaaffaaffaafaaafaaafaaafa
  | 1, 14 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 1, 15 => 0xcccc0c0ccccc0c0ccccc0000ffffffffcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00
  | 2, 0 => 0xcccccccc88888888cccccccc33333333cccccccc00cc00cccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333
  | 2, 1 => 0xccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0
  | 2, 2 => 0xccffccffccffccffccffccff00ff00ffccff00ffccff00ffccccffffccccffffccccffff0000ffffccccfcfcccccfcfcccccccccffffffffccccccccffccffcc
  | 2, 3 => 0xdd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcfcf0000cfcf0000cececececececececdcdcdcdcdcdcdcd
  | 2, 4 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddddddffffffffddddddddddddddddddddddddccccccccdddddddd55555555dddddddd00000000dddd5555dddd5555
  | 2, 5 => 0xececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaa
  | 2, 6 => 0xeecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00
  | 2, 7 => 0xeeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecc
  | 2, 8 => 0xeeeeeeee00000000eeeeeecceeeeeecceeeeeecceecceecceeeeeecccccccccceeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeeaeaeeeeeaeaeeeecccceeeecccc
  | 2, 9 => 0xeeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 10 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000
  | 2, 11 => 0xf0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f030f030f030f030f00ff00ff00ff00ff000fffff000fffff000f000ffffffff
  | 2, 12 => 0xf0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00000f0f0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0f
  | 2, 13 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0c0c0c0c0
  | 2, 14 => 0xf1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00fff0fcf0fcf0fcf0fcf0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0fffff0f0
  | 2, 15 => 0xf5f5f5f500000000f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f333f333f333f333f300f300f300f300f2f2f2f2f2f2f2f2
  | 3, 0 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555
  | 3, 1 => 0xfaf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaa
  | 3, 2 => 0xfafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf0faf0faf0faf0
  | 3, 3 => 0xfafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaf0fafaf0f0fafafaf0f0f0f0f0fafafaaafafafaaafafafa00fafafa00fafaf0f0fafaf0f0
  | 3, 4 => 0xfafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8
  | 3, 5 => 0xfcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafffffffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaa
  | 3, 6 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0
  | 3, 7 => 0xfeaafeaafeaafeaafdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 8 => 0xfefefefc00000000fefefafafefefafafefef0f0fefef0f0fefeeeeefefeeeeefefeaaaafefeaaaafefafefafefafefafeeefeeefeeefeeefeccfeccfeccfecc
  | 3, 9 => 0xfefefefefcfcfcfcfefefefefafafafafefefefef0f0f0f0fefefefeeeeeeeeefefefefeccccccccfefefefeaaaaaaaafefefefe00000000fefefefcfefefefc
  | 3, 10 => 0xff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefe
  | 3, 11 => 0xff00ff00ff00f000ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00
  | 3, 12 => 0xff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff0f0f0fff0f0f0fff0cff0cff0cff0cff00ffffff00ffffff00ff00ffffffffff00ff00ff00ff00
  | 3, 13 => 0xffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff555555ff555555
  | 3, 14 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaaffaaaaaa00000000
  | 3, 15 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 4, 0 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfcccffcceeccffcceeccffccccccffccccccffcccccccccccccc
  | 4, 1 => 0xfff00000fff00000ffeeffeeffeeffeeffeeeeeeffeeeeeeffeeaaaaffeeaaaaffee0000ffee0000ffccffccffccffccffccffccffccff00ffccffccff00ff00
  | 4, 2 => 0xfff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 4, 3 => 0xffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffcf0f0fffcf0f0fffafffafffafffafffafafafffafafafffaf0f0fffaf0f0fffaaaaafffaaaaa
  | 4, 4 => 0xffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffff
  | 4, 5 => 0xffff8888ffff8888ffff8888ffff0000ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff3030ffff3030ffff0f0fffff0f0fffff00ffffff00ff
  | 4, 6 => 0xffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000
  | 4, 7 => 0xffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaa
  | 4, 8 => 0xfffff0f0ff00f000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000
  | 4, 9 => 0xfffffefeffff0000fffffcfcfffffcfcfffffcfcffff0000fffffafafffffafafffffafaffff0000fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000
  | 4, 10 => 0xffffffff00000000fffffff0fffffff0ffffffccffffffccffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000
  | 4, 11 => 0xffffffffa000a000ffffffff88888888ffffffff88880000ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 12 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0
  | 4, 13 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000
  | 4, 14 => 0xffffffffffcc0000ffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 15 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x901e072d6e40024a7819e42900089a0a5a547400226859cd439226781c75b90e5
  | 5, 0, 0 => 0x26a905e06dcd9500257899e05b89e5002578995a438d9500257899e05b8a659d6268296e54d47600257902095b8d95002578c5e06890e50026b901e05b9535002267816e4383650026e89a176a90e50025789a1762d0e500257899e06e949500257899e0438ac500257899e04389c5002267696e438d950027394df35b90e5
  | 5, 0, 1 => 0x2577816e43898500257899fa5b9385002578cdfa5b90e50027a8fde05b95350026b89a086e8d950026a899e06f0d950027a929e06790e50026a905e05b95350027089a166a90e595e26781c85b90e6002578996e3647f500226781c95b90e500257899ed6890e50025789a085b949500257902055b8d95002577816e438ba5
  | 5, 0, 2 => 0x25791216438d950025792616438d95002577516e438d950027589a156a90e5002577816e3647c50025789a095b951500257912176bcd95002578dde065d0e5002578990e3645a500270921e06e4d9500257899fa63d0e500257899e066138500226781c943854500257911e06e4d950025792a056f4d9500257901e05b9495
  | 5, 0, 3 => 0x26a899e06e8d9500226781c96e56e50025778160438d95002267816e3647a5001e05b90e3641b593e26781c95b90e600257899eb5b94950027589a0a5b94750027092216438d95002579120a5b953500226781b95b947500257925e06ecd9500257899e05b9455002575b90e3643250025789a0a5b94250026b901e06e8d95
  | 5, 0, 4 => 0x257899e06710e500226781c96e90e500257899e05b94450027089a166e4d950025789a0a5b94d50026a906055b8d95002267816e4389550027394e11438d95002267816951d0e50026b902085b8d950025789a0a5b9345002268596e51d0e500226781c96f4f3500257899fa5b93750026a929e06a90e500257899f75b9385
  | 5, 0, 5 => 0x257899e03d0d9500257906056dcd95002267256e4382f500257925e06950e50025789a095b9535001e07256e4381a500257921e06890e50026e899e06e4d9500226781ba6790e500257929e06650e5002579120a6f4d95002267819e5b90a5002578b9e05b94950026e89a176310e50027394e015b8d9500257899e066d0e5
  | 5, 0, 6 => 0x257899e06892e500257905e05b93d50026a929e06f4d950026e89a0a5b95350025789a096f0d950026e899e06ecd9500226829e07256e5002265b90e364305002267816e418d9500257899e06f52b5002578dde05b93f5002207816e438d950025794e11804d950025794df25b90e50026e89a176bcd95002578996e3e4d95
  | 5, 0, 7 => 0x2578ddf65b90e5002577810e3645850027089a1667d0e50025789a166890e5002407819e5b90e50024a899e07250e500226781b86890e500226781cd5910e500257899e061549595e267816e438c860026b901e05b948595e5389a0a5b947600257899e0364815002267816e438c8500257899e06e5a2500257929e06510e5
  | 5, 0, 8 => 0x2267810e364565002578996e4389a50026a905e05b93e500226781cb5b90450025789a0a5a553500257925e06a90e5002578d1e06610e50025792a056a90e50025789a056e8d95002577816e400d9595e5392a0a6f4d9600257929e069d0e5002578dde06610e5002578996e438b3500257929e06a90a50026e91217438d95
  | 5, 0, 9 => 0x22678166438d9500226781b85b949500226781c95b87850026e89a0a6f4d95
  | 6, 0, 0 => 0x26e899e06f50e36580095e26805e05b953600257899e05b90e32d80095e317816e438c3600264899e05b8c31e180095e0a5b8f83641a600257899e05fd6e43980095e26781925b90e600257899e03fcd915180095e387816e2dc7860026e89a0a5b90e3658008996e438d90bc0d600257899e05b90e13580095e265b915438d960026e899e05a50e36580095e267816e438ce6
  | 6, 0, 1 => 0x257899e05b8d912d80095e267810e3545460025789a077816e54d80095e407816e438c3600257899e06056e43980095e267818f438c360025789a17631574398009ae267816e5210460025789a0a7596e36580095e267816e25878600257899e05b90e3b580095e4e7816e3f4d9600257899e06a96e4e180095e5389a015b8d9600257899e06e9534398009b2267816e51d0e6
  | 6, 0, 2 => 0x25792a0f7810e36580095e26781ba3f4d9600257899e05b90e31580095e26781ae5b8d9600257899fb7816e4e180095e32899e06a90e60025789a01780d915180095e267816e438e760025789a055b95343980095e267816e5050e6002267816e4e0d90358009d6267656e438d9600257899e06bdaa5b980095e268216e438d9600257899e05b90e3a9800992267819e5b90e6
  | 6, 0, 3 => 0x27389a017816e36580095e268150e36454600257899e06756e43980095e267816e4f10e6002577816e438d906980095de05b90e17c1a600257929e06a90e3f5a7a95e267816e438e2700257899e05b93d43980095de0438c31501a600257929e057d5343980095e2678184438d9600257899e068d6e439800899e06bd6e3640d6002578e1e06610e2dd80095e26781aa438466
  | 6, 0, 4 => 0x257899e06f10a36580095e265b90e3642f6002578996e4385f0bd800899fb5b90e2c00d6002578990e30c540bd80095e26781785b878600257899e0438d90ed80095e267816e24078600257899e05b94943980095e26841e0438d960025794d6e438d90d180095e26829e07416e600257899e05b90e19980095e265b90e3a427600257899e06090e0f980095de06a90e2a81a6
  | 6, 0, 5 => 0x257899f75b90e2c180095e2678d6e438d96001e05b9534381a0358009ba267818c5b90e600257781b7438d906980095e26781c05b8d9600257899e05b95349180095e2d7816e43888600257899f07816e43980095e267816e438ab600257899aa438aa0bda57899e06f56e438c0700257901e06a96e439800899e06796e43904600257899e05b92843980095e4478164438d96
  | 6, 0, 6 => 0x257899b7438d90bd80095e337816e438d9600257899e07356e43980095de06556e4381a600257899e07396e43980095e267818c43854600257781aa438540698009c2267816454d0e600257899ed5b90e30d8009aa267816e438906002267816e51d0e03580095e267816e54c29600257899e06356e43980095e297810e36450600257899e05b90e121800901e05b90e3640d6
  | 6, 0, 7 => 0x257899e06bd6e36580095e266a90e1502f600257899e06e5573658007810e364540680d600260899e05b90e30d8009ea227816e438d9600257899e05b93f30d8009ea1f7816e4389060025c899e05b90e22d80095e1755d0e3641a600270921e05910e365800899e067d6e4380d6002265b9534382f03580095e267819843890695e2c899e05b90e365c0095e267816e4e0d96
  | 6, 0, 8 => 0x275899d95b9534398008990e364540bc0d600257906055b8fd36580095e268216e54d0e600257899e04385413580095e267819e5b878695e4a899e05b947439c00899e05b8781a00d60026b899e05b90a365800899e05b90e3800d60025794dff5b90e36580095e26761aa5b90e60026b899e05b90430d80095e267816e34878600257899955b90e0bd800899e05b90e3880d6
  | 6, 0, 9 => 0x2387816e438b703580095e265b90e3644f600257911e05b8d91e180095e26781835b90e695e267816e438e201dc0095e267ed6e438b06002578c5e05b90e36580095e2677d6e438d960025789a0a7816e17d80095e267816e4388c6002578e9e05b90e36580095e267816e33c78600257899ea5b90e365800899e05b90e3300d60025789a166e56e36580092a26781aa4380d6
  | 6, 0, 10 => 0x257899e05b90e37180095e2685daf55cd9600257899e05b94743980095e407816e438d9600257899eb5b90e30d8009d6267650e364546002267816e4389603580095de05b9534381a60025789a08438d915180095e267810e3a854600257899e05b90e32580095e267818f438d9600257899fb61d6e43980095e4c781915b90e6002578dde05b90e2dd80095e267816e4d8d96
  | 6, 0, 11 => 0x2577816e4388b06980095e267816e4dcc3600257899e06f5a243980000226781c95b90e500257899e067d6e43980095e265b9534382f6002578a626781aa43980089a0a7816e54c0d600257899e05b90e2358009ea267819e5b90e6002267816e438e20218009b9e05b90e3641a600257899e05b90e35180095e26781cc6e56e600257899e05b90e3118009ae26781aa5b9046
  | 6, 0, 12 => 0x257899e05250e15180095e26781c35b90e6002577816e4910e06980095e267816e3643a600257899e05b90e3898009ba265b90e3642f60025778165438d9069800899e05c50e3640a600257899e05b90e2e5800899e05b96451d0e6002577810e36454069a75899e05b95351d0e70025789a0a5b93036580095e485b90e3642f600257899e0438d921980095e267816e3bc686
  | 6, 0, 13 => 0x266899e05b90e36580095e267816e438cc60025792a26781aa43980095e267816e54d386002578990e364540bd80095e2678174438d960025789a1655d0e36580095e537496e438906002578996e4388b0bd80095e267816e1e068600257899e05b90e18580095e267816a438d9600257899e05b90e38180095e267f16e438d9600257899e02407815180095e267816e53d0e6
  | 6, 0, 14 => 0x264899e05b90e30d80095e26815bd5b8d9600257899e06956e43980095e26781af5b953600257899e05b9481e180095e2678d0e364546002578e1e05b90e2dd80095e347816e438b7695e26845e0438d9241c009d6268516e438d960025792a26781d043980095e265b9244382f6002267816e4389003580095e26781c95b90e600257899d85b90e3658009cde05b90e3641a6
  | 6, 0, 15 => 0x26e899e06bd6e36580095e26781383645460025789a0a5b8f824180095e267816e36479600257899ed5b90e36580095e267816e4389660025789a0a5b95754d800899e05b90e36404600257899e75b8d91c580095e2684601780d96002738996e438d90bd80095e447816e438c3600257899e05b9532d180095e267c9e05b90e600257899e06f50836580095e267818e438d96
  | 6, 1, 0 => 0x257899e05b93f36580095e26829e05b953600257899e06bcd91518009c257899e06e4d960026795e26781bd3658009d6265b90e36431600257899e0705af5b980095de05b90e1181a60025789a165a50e365800899e05b90e30c8b6002578996e414d90bd80095e267816e4e50e6002575b90e2402f06980095e267816e4383d6002578e1ef7816e43980095e4a7816c438d96
  | 6, 1, 1 => 0x257899e06ed6936580095e267816e4386a600257899e06fd6e439800899e05b90e3480d60025789a095b90a36580095e267816e4d478600257899e05b90a35580095e265b90e1182f60026b899e05b90436580095e4a781b3438d960025789976438d90ad80095e267cde05b8786002267816e30c7803580089de05b90e3640c6002267810e3885403580095e2686a117810e6
  | 6, 1, 2 => 0x2267816e438fe36580095e265b90e36472600257929e05b90a36580095e415b8fd3642f600257899e05b93e1e180095e267ed0e2c054600257899e05b95327d80095e44781aa5b90e6002578996e438d9089800899e06796e4380d60026a899e05b8d91e18009c226781b9590d9600257899f17816e43980095e2682969438d9600257899e06a56e43980095e407816e54d0e6
  | 6, 1, 3 => 0x25789a197810e36580095e267816e438376002447816e438d903580095de054d0e1501a600257899e06016e43980095e268296e54d3060025794e4a781aa4398009ea1f7816e3647860021f7816e438d900180095e487819f5b90e600257906268156e36580095e26781785b90e6002267816e438cf035800899e05b9103640d600257899e05b90e24180095e2678198364786
  | 6, 1, 4 => 0x257899e067d0e151a5792a267819e5b90e70025789953438540bd80095e26835e05b90e60026a899e05b93e439a5791226781bd438d9700257899e05b8c01e1800899e06a96e1e00d6002577816e438d9145a5789a017816e36490700257899eb5b90e36580095e2678147438546002267816e410d901580095e267816e4b078600257901e05b8fd36580095e407810e364546
  | 6, 1, 5 => 0x257781b95b8d9069a7a95e267cde05b90e70025789a1c7810e36580095e26781a2438a96002577816e4383e06980095e267816e30c78600257899e0438e21518009c226781b8438d9600257899e05b8d921180095e267816e4dcd960025f899e05b90e3658009d6267756e438d9600257899fa5b90e2bd80095e26781b743890600257899e04710e36580095e26781825b8786
  | 6, 1, 6 => 0x257899e06796e43980095de05b90e364756002267816e4386803580095e267d96e438c36002578996e4383e0bd800899e0438901500d600257781a25b90e06980095e4a899e06550e60025792a055b90e36580095e268296e40cd9600257899e0438cc15180095e267816e438d260025789a1755d0e24180095de05b91436416600257899e01e06815180095e2687957438d96
  | 6, 1, 7 => 0x27089a165910e36580095e267816e438cf600257899e046d0e36580095e5389a0a5b9536002577816e438d904580095e267816e440d9600257899e05b90e125800992267810e30c54600257899e05b8a417d80095e267816e438bf60026a899e05b90e30d80095e267816f438d96002578e1e0438b715180095e267816e43cd9600257899b95b8d90bda5791e267816e438d97
  | 6, 1, 8 => 0x257895e05b90e36580095e268296e424d960027a87de05b90e30d80095e267817d5b90e6002267816e438d91f5800899e05b9484380d600257899e04389615180095de05b90e36413600257911e05b90e36580095e267816e438d3600257899f47816e43980095e2678198438c360026b899e05b95341180095e26781bd5b949600257925e05b90e36580095e266896e4382f6
  | 6, 1, 9 => 0x25789a0a7815315180095e537496e3647860026d899e05b90e36580095e117810e3641a600257899e05b94343980095e26781d05b878600257899e05b8d90a980095e267816e4b4d9600257899e05b90e18180095e267816e438ca6002577810e1504606980095de06f4f33641a6002577816e438d916d80095e417fde05b8d9600257899e05b90e1b180095e26781aa5b8786
  | 6, 1, 10 => 0x2267cde05b90e03580095e487816e438906002578990e150460bd80095e267816e364236002578a9e05b8d91e180095e266f4f33642f600257899e05b90e0a180095e26781965b90e60026b899e0410d9151800899e05b8d91e00d600277899e05b90e36580095e537cdd25b90e600263899e05b90e30d800899e05b9532900d60026b899e05b8d91ed80095de05b8fd364126
  | 6, 1, 11 => 0x257899e04389015180095e267816e438e86002579121755d0e3658009d62676569438d9600257899e06f55d36580095e26781aa6610e6002267816e438d9009800986267816e438d96002267816e4d50e0358009a2267816e438d9600257899e05b9530818009aa26781aa5b90e60026e899e05b90e24180095e2e7816e438c3600257899e05b95143980095e268450e3642f6
  | 6, 1, 12 => 0x25789a0a5b9353e180095e4485de0438d960026b899e05b94743980095e26781885b90e600257929e06a9914398009ae407816e438d960022678198438d903580095e268156e410d9600257906267816e52580095de05b90a3641a6002267816e4f90e03580095e267816e54d076002578596e438d90698009ea1f781aa5b90e600257899e05b90e1a180095d6e364780bc1a6
  | 6, 1, 13 => 0x270899e0438d915d80095e387816e438996002267816e438c003580095e265b90a3642f6002267816e4b10e03580095e26781bd3648260025778169438d906980095e267816e4384360025789a086e90e36580095e268296e36480600257929e06f4fd36580095e2680de05b8d9600273899e05b90e24180095e267816e5210e600257935e05b90e36580095e537496e438c06
  | 6, 1, 14 => 0x257805e05b8d906980095e26781be5b90e6002267816e438c301d80095e267816e36478600257899e05b87817d80095e537496e438c3600257899e05b95329180095e265a50e3642f600257899e030c7815180095e267816e4810e6002577816e438d506980095e267816e5090e600226781825b90e03580095e267811d3644a600257899e06e59f5b980095e387816e4e90e6
  | 6, 1, 15 => 0x257899e06790e15180095e267816e31c78600257899e06696e4398009d6267816e51d0e600257899e05b90c36580095e265b90e3542f600257899e05b93b43980095e267816e43894600257899e0438d215180095e267cde05b90e6002267816e438c303580095e447816e54d0e600257781ba438d9069800996267816e438d96002577815f438d903d80095e26781aa2a8786
  | 6, 2, 0 => 0x257909e05b93a43980095e417816e3f4906002267816e438df03580095e267810e33c54600257899e05ad0e36580095e055b90e3641a6002578996e438d908580095e267816e48d0e600257899ba438d90bd80095e267816e5190e600257899e05b90e23d80095e267816e4386260026e911e05b90e36580095e268056e3642f600257899f65b90e36580095e267816e4d50e6
  | 6, 2, 1 => 0x2577816e438e5069a5792a26829e06f4d970026e89a175b90e36580095e2678198438d9695e267816e4e0d9241c0095d6e438c30bc1a600257911e0438d9151a57899e05b90e30c07795e267816e438d9095c0095e267816e4f90e6002267816e54c7803580095e267816e4384060025789a0a5b8f830d80095e267810e36439600257899e06dcd91e18009aa267816e438d96
  | 6, 2, 2 => 0x257899e05b90e30180095e265e56e36478600226781aa5b90e03580095e4a78191438d9600257899e05b92c43980095e267816e2c878600257899e0739ba43980095e2685d5736478600257899e05b8ee36580095e53749aa5b90e60025789a0c7816e43980095e26781955b87860027a87de05b90e3658009ba2678164438d9600257899e05b91843980095e26781aa1e0546
  | 6, 2, 3 => 0x2578b9e05b90e365a7595e267816e438e2700257901e05b90a36580095de06316e4381a695e26829e05b95351dc0095e26781825b90e60025789a0a6f55736580095e26781b74f90e6002537496e438d903580095de06a90e068176002579295f438d90bd800899e07416e4380d60027a95e4a781aa439800899e0364781500d60026a899e06dd0e36580095e267816e364646
  | 6, 2, 4 => 0x27078164438d906980095e267810e3646e600257899e06916e43980095e267816e438d1600257899e043868151800899e05910e36403600257899e05b90e2e180095e266316e4382f6002576a96e4382f069800976267816e438d9695e26781aa5b90e01dc0095e267815b36478600257899e05b90e30d80095e268599f5b90e695e267ed6e438b0241c0095e26829aa5b8f86
  | 6, 2, 5 => 0x257899e06256e43980095e4a899e04383e600257899e05b9531e180095e267816e5250460026a905e05b90e36580095e267816e438df6002577816e438b70518005b90e3642f0680d600257899e06e56e241800899d95b90e36401600257899e05b93443980095e26829e06e8d9600257899e05e96e36580095e267816e448d96002268296e3e0d903580095e26861e05b90e6
  | 6, 2, 6 => 0x257899e06bd8c5b98009d5d95b90e3641a6002578216e438d906980095e267d5e05b90e695e267816e438e2241c0095e4a899e06890e60026e899e05b8d91e180095e267816e43826600257905e05b8d91f980095e40781ba438d9600257921e05b8d91e180095e4a899e06e4d960027089964438d90bd80095e26781b7438c3600257899e05210e151a5792e267819e5b90e7
  | 6, 2, 7 => 0x25a899e0438d914980095e267cde0438546002267810e30c5403580095e267816e49078600257899e05b93143980095e267816e4389360025794dd25b90e36580095e26781d05b90e60026a899e05b95343980095e26780d91e0546002577816e438e605580095e2685d57438c3600257899e054ca415180095e26799e05b8d9600257899e06a96e43980095e267816e22c786
  | 6, 2, 8 => 0x257899e04d50e1518009ea1f7816e54d0e600257899e05b90e39180095e2a7816e438d960027a7816e438d9071800899e06a90e2a80d6002578996e438e70bd80095e267816e4e0b760025789a117810e2418009ea3f7816e438d96002267816e438d903580095e26781a55a50e6002267816e4385f03580095e267819854d0e600257899e06f4f324180095e26781c25b90e6
  | 6, 2, 9 => 0x273899f37816e43980095e267816e4388e60026a899e0438d915180095e26780f3364386002577816e5650e365800966265b90e3642e600257899e06ddaa4398009ce267816e364786002578996e438c50bda578e1e05b90e2dc90700271899e06796e439800899e05b90e3840d600257899e064d6e439800899e074d6e438d9600257899e05b93343980095e26781b45b8d96
  | 6, 2, 10 => 0x257899fd5b90e36580095e26781995b90e6002575b90e3642f069a57899e05b90e36407700257899e05b94e43980095e267816e438db6002578f6268296e36580095e268296e3e0d9600257899e04f90e15180095e267816e5350e6002577816e2407806980095de05b9494381a6002267816e5610e36580095e267816e4386b600257899755b90e3658009d6267796e438d96
  | 6, 2, 11 => 0x257899e072d6e43980095e267816e42890600226781955b90e03580095e267810e30054600257899e05b878119800899e06a90e1500d60027089a165b90e36580095e268596e43890600257899e05b94928d80095e267812c43854600257899e05b92543980095e265b8901e02f6002578996e5250e0bd80095e2685daa55d0e60027a87de0438d9151800899e06dd0e3640d6
  | 6, 2, 12 => 0x2578996e54c2f0a58009ae26781ba410d9600270899e05a50e36580095e267816943890695e4a899e06a99e439c0095de05b9383641a600257899e06996e43980095e4a89a16438d960026e899e05b90e30d80095e38899e06610e600257899e06090e151800899e05b90e3645c60025790de05b90e36580089a1755d0e3640d600257899fb5b93043980095e487816e438c36
  | 6, 2, 13 => 0x257899e05f96e43980095e265b9383642f600257899e0438b81518007816e438e20680d60025789a17438d917580095e267816e438d9600257899e05b90e17d80095de06bd6e3641a600257899e06a90e2f1a7595e268296e54cd9700270899e067d6443980095e267950e3644e600257899e06896443980095de05b90e36410600257899e0438c315180095e26781aa4389d6
  | 6, 2, 14 => 0x26a905e05b8fd3658009ce267816e438c3600257902085b90e36580095e26781ba4389060025789a0a6b16e36580095e267816e438c7600257899af5b8d90bd80095e26805e05b890600257899e062d6e43980095e267ed6e4389b600257899e05b90e38580095e2678185438c3600257899e06296e43980095e26801e05b8d9600257899e06a90e2a980095e4a7810e364596
  | 6, 2, 15 => 0x25789a0d805e05b9800921e05b90e3640d60025789a0a7816e52580095e268156e43890600257899e05b94b439800899e05b9534380d600257899e06dd0e3658009ba26781aa5b90e6002577ed6e438b00698009ce267816e438d1600257921e06a96e43980095e537496e54d0e600257905e05b93e3f580095e267edd55b90e600257899e054c781518008996e438e20bc0d6
  | 6, 3, 0 => 0x25789a0a5b9533e180095e267816e1e03e600257899e05b90e2c980095de05b90e3101a60025789a1755d0e36580095e537490e36454600257899e07410e15180095e26781aa4380f6002577816e51d0e06980095e2686d875b90e600257899e06556e43980095e2678169438d2600257899e06a90e15180095e267816e438be600257899e05b90e35980095e2b7816e364746
  | 6, 3, 1 => 0x257925e05a50e36580095e265b9474382f6002267816e4910e0358009ce26781aa5b90e600257899e05b90e24980095e405b90e3642f600257899e05b90e0d580095e267816e438c66002267810e3645403580095de067d6e4381a6002575b9534382f069a57899e05b95343807700257899795b90e36580095e4a7815f438906002267816e4388b03580095e268116e438d96
  | 6, 3, 2 => 0x257438d91502f06980095e267816e43863600257899e056d0e36580095de05b8781a01a600257911e06f50e36580095e26828f8364546002578999f5b90e0bd80095e448296e438d9600257899fb5b9382c180095de05b90e3881a600257899e05b91e4398009ce537496e438d9600257899e06a95c43980095e26781a25b87860025e899e05b90e30d80095e417816e3f4c36
  | 6, 3, 3 => 0x2578996e1e0680bd80095e4a84de0438d9600257899e05b90e11580095e267816e438416001e05b90e2401a03580095e26781b6438d96002578996e438e20bd80095e268396e4c10e60025789a175a50e36580095de05b90e3301a600257899e05b92a43980095e26855e06a90e600257929e06a90e06980095e267816e5450a600257899e06856e43980095e26781a05b90e6
  | 6, 3, 4 => 0x25789a117cde04398009ae268216e410d9600257921e05b90e3658008996e438900bc0d600257899e05b92e30d8009aa26781bd5b8d96002578996e438cc0bd80095e265b8f83642060025789a11780d91e180095e4a899aa4382f60025789974438d90bd80095e267816e54d0e6002647816e438c30698009c2267816443890600257899e01e05411980095e267816e438916
  | 6, 3, 5 => 0x257829e05b95306980095e267816e4388b600257899e07056e4398009d6268556e438d9600257899e06a16e439800992265b90e30c2f600257899ec7816e54d80095e26781945b90e6002578e16e438b70bd8009ba267816e438d9600257899e95b90e21d80095e41781aa5b8fd600257899e05b90e22980095e267816e438656002267816e4384603580095de05b90e2581a6
  | 6, 3, 6 => 0x275899d95b90e24180095e265b90e36473600257899e05b924439a578b6267816e438c370025789a0a7816e51d80095e268216e43890600257899e05b87819d80095e2678165438d96002579020a7816e36580095e26781b754d0e6002417816e3f4d9035800899e05b90e388c36002578996e438960bd80095e267810e36454600257899e04385f15180095e0b7816e438d96
  | 6, 3, 7 => 0x257899e87816e43980095de05b91a438d9600257911e06316e4398009ae265b9043642f600257899e06f52c3cd80095e2685d5754d0e600273899e05b90e365800899e05c10e3640d60025789a0a5b9530bd80095e268596e364786002587816e438d906580095e2678185438d9600257899e06a967439800899e05b90e3640660026b7816e410d906980095e26781b95b8c36
  | 6, 3, 8 => 0x257899e06550e15180095e2685dd7438d9600257899e05b92b4398009c22678164438cf600257899e07416e3d580095e26781ba5210e600257899e05b905365800899e05b90e3780d60026e89a1755d0e36580095e267816936478600257899e065d0e30d80095e267816e438a56002577816e4389006980095e267810e36455600257899e05b8781c1800899e054d0e1500d6
  | 6, 3, 9 => 0x25794dd75b90e36580095e267810e31854695e2d7816e438d9221c009d6267656e438d2600257899e05b90e30980095e267816e43846600257899e05b9531a180095e26781b96a96e60025789a117810e30da578b626781aa5b90e79ea5789a117810e365e57899f37816e43890700257899e05b8d51e180095e265b90e2402f600257899e06f4f330d8009aa267816e428d96
  | 6, 3, 10 => 0x257899e05b938241800899e06e16e438c3600257899e06f10e365800899e0741c95b90e6002577816e30c7806980095e417816e3f4d9600257899e06a982439800899e06e56e3640d60026b899e06e16e36580095e267816e5290e600226781c96a96e43980095e26805f37816e6002267816e4383e035800899e15b90e3640b60027a87de05b90a36580095e26781ba364786
  | 6, 3, 11 => 0x257899e06a9264398009aa4a7816e438d960025789a165b90e30d80095e26781af5b890600257899e05b90e36180095e2655d0e3641d6002578996e30c780bd80095e265b916438d960026e899e05b95343980095e2678170438d9695e4a899e06f50e30dc0095de05b90e3481a695e2678198438d9241c0095e487816e54d0e600226781a25b90e03580095e268156e364786
  | 6, 3, 12 => 0x257899e0741bd3cd80095e265b90e3482f600257899e054d0e15180095e26845e06a90e600257905e06dcfd36580095e0b7816e54d0e695e267816e438c0241c0095e26781d04990e600257929e057cd91e180095e267816e4650e600257899e05b90a30d80095e267816e438cd600257899e06f5aa3cd8009ea1f7816e438d56002577819e5b90e06980095e267810e150456
  | 6, 3, 13 => 0x226781bd3ccd903580095e267816e524a4600257899e05b92e36580095e266796e4382f6002578996e45cd90a580095e267816e4a50e600257921e0438d91518009aa268156e438d9600257899e05b90e37980095e53845d2438d9600257781725b90e36580095e267816e438d7600226781c96f56e43980095e26781ad5b8d96002577816e438cf06980095e397816e438d96
  | 6, 3, 14 => 0x257899e04388b1518009ce267816e54d0e60025778173438d905d80095e265b90e33c2f600257899e06316e1e180095de06a96e1e01a600274899e05b90e36580089a117810e3640d6002577816e44d0e3658009ba267810e36454600257899e07116e43980095e2678169438c36002267810e1504603580095e268156e4f90e60026b901e05b90436580095e267816e5490e6
  | 6, 3, 15 => 0x95e2d899e05b90e365c0095e26859aa5b90e600257899e06e90e30d80095e407816e43890600257899aa5b8780bd80095e26805e05b8c3600257899e05b90e0f9a7a95e26805e05b8d9700257899e04910e1518007816e364780680d600257899e47810e36580095e46899e06a90e60026b95e26781ba36580095e445b90e3642f600257899e0438ec11980095e267810e364536
  | 6, 4, 0 => 0x2268596e438d903580095de04690e36454600257899e05b90e25d800899e07256e438d96002265b8d91e02f03580095e26781a25b90e600273899e0438d915180095e267816e438c16002578996e438b009180095e26781b0438d9695e267816e438d9225c009c2267816436478600257899e06a96e42980095e26781c65b90e600257899e05b8d913180095e26781b95b8d96
  | 6, 4, 1 => 0x25792a267819f43980095de05b90e1a01a600257899e0438a515180095de0438901501a600257899e06c50e36580095e26781aa5a50e600226781ab5b90e035800899e05b90a3640d60025789a055b90e30d80095e267816d438d960027a891e05b90e3658009ae267816e410cc600257899e05b90e34180095e26809e05b8d960025789a085b94843980095e26781c5438d96
  | 6, 4, 2 => 0x2578996e438e80bd80095e26781a75b90e600257899e06090e21580095e4a7815f438c3695e537496e438d9241c00899e05a50e3640d60026a899e05b90436580095e417816e54cfd600257899e0719b743980095e267816e43869600257911e06bd6e36580095e2678197438d9600257899e05b90e11d80095e267816e3b478695e53899e05b947439c0095e267816e42cd96
  | 6, 4, 3 => 0x257899e05b90e2c58009aa267816e438cb600257899e05b91f43980095e26845e0438d9600257899e06e9aa43980095e267810e1504660025789a01781aa5b980095e26781bd3ccd96002577816e5210e06980095e265b90e1a02f600275899d95b8d91e180095de25b90e3641860025789a085b8d91e180095e267816e438dd6002578990e240540bda5794e26829bd5b8d97
  | 6, 4, 4 => 0x27a915e05b90e3658009ba267816e438cd600257899e05f0d91b580095e267816e5310e6002578c1e05b90e36580095de05b8d91e01a60025789a056a96e43980095de05b9532901a600226781ba438d903580095e267816e4850e600257905e03f4d915180095e265b9484382f600257899e0438d907d80089a017816e3640d6002267816e438d503580095e53805d25b8d96
  | 6, 4, 5 => 0x257929e06a95f4398009c22678164438c36002578996e364780bd80095e267816e3643c600257899e05b9533d580095e265b9532902f6002268156e438d903580095e2679de05b953600257899e05b8d91dd80095e26781bd5a0d9600257899e05b90e19d80095e2685de06890e600257899e05b9491e1800992267816e51d0e6002577cde05b90e0698007816e438c30680d6
  | 6, 4, 6 => 0x2577816e4f90e06980095e26781bd408d9600257899e05b90e179800899e05b9544380d60026a7816e438d906980095e26781ab5b90e600257899e05b90a36580095e267cd6e4382f6002265b90e30c2f0358009ae267816e41090600257899e05b8ab1e180095e26781194385460027589a065b90e36580095e268596e438d9600257899e0438aa0f980095de05b9354381a6
  | 6, 4, 7 => 0x27595e268296e54d8009aa265b90e3642f600257921e06e56e36580095e26781bb5b8d9600257899e05a50e36580095e267816e54cfa600257899e05b90e1c180095de06610e3641a6002578996e4d50e0bd80095e38781915b90e600257899e06e56e54d80095e26781a2438aa6002267816e444d9025a578b6267816e54d0e70024a7815f438d903580095e267816e3fcd96
  | 6, 4, 8 => 0x25789a095b90e36580095e267816e438d56002267818c5b90e03580095de05b90e3001a600257899e05b95340580095e267816e4383f60025789998438d90bd800781aa5b90e0680d600275899d95b90e30da5789a2478169438d97002577816e4b10e06980095e268216e438c3600257899e07155343980095e265b93e4382f600226781c95b95343980095e267816e4c90e6
  | 6, 4, 9 => 0x2578996e438c00bd800899aa5b90e0bc0d600262899e05b90e30d80095e265b92c4382f600257899e06e90e3658009c226781aa5910e60025789a017816e36580095e26829e05b948600257781825b90e06980095e26781b93645460025794e117810e36580095e267e96e438b06002267816e388780358009ea1f5b90e3642f600257899e0438540f980095e26781cc5b90e6
  | 6, 4, 10 => 0x257899fb5b8b01e180095e26869e05b90e60025789a055b90e36580095e268756e438d960025789a117815343980095e267816e49083600257901e05b94843980095e266096e4382f600257899e05b92743980095e26781cf5b90e600257899e06f5533cd80095de05b90e30c1a600257899e0438d910980095e267817b5b8d9600257899e06890e151800992267816e438966
  | 6, 4, 11 => 0x257899e05dd6e43980095e267816e5510e600275899d96a96e439800899e05b90e3643360025789a086a96e43980095e417816e428d9695e53929e06f50e365c0095e268496e438d9600257899e06a96143980095e265b90e30c2f6002267816e4389622d80095de05b9123641a600257899e05b90e38d80095e267816e4890e695e5392a0a5b90e365c0095e377816e438b66
  | 6, 4, 12 => 0x2578996e438d907980095e26815b7438d96002268216e438d903580095e267810e3acd9600257899e0438b11518009c2267819e5b90e600257899e05b9471e180095e2678198438b060025789a0a7816e4d580095e3c7816e438d9600257901e05b8d91e180095e4a7815f438d96002578a16e438d90b580095e267816e438e56002577816e54c7806980095e4a78163438d96
  | 6, 4, 13 => 0x257922165b90e36580095de0364781501a600257911e05b90e24180095e267816e54d0a600257899e06316e439a57906267819e5b90e700257781aa5b90e06980095e267816e4e0c36002578cde05b90e30d80095e4a899e06790e600257899e06a90e05d80096e267816e3647660025789a165b95343980095e267816e438bd600257899e067d6e1e180095e265b9531e02f6
  | 6, 4, 14 => 0x257899aa5b90e0bd80095e267816954d0e6002578fe267816e54d8007816e438d90680d600257899e0438d90b180095e26781ca5b90e600257899e05b90e11180095e26781af5b8c36002577496e438d903980095e267816e4905f600257899e05b8e21e18009ce26845e0438d9600257781d05b90e06980095e267816e438da600257899e05b8b91e18009ea3e7816e438d96
  | 6, 4, 15 => 0x95e267810a36454600257899e0701aa5b980095e267810e3646f600270899e05910e365800899e05b8901e00d6002267816e5250e03580095e4a7819557d0e600257899e05b8cc1e180095e268590e36454600257899d05b90e0bd80095e4a899e06a878600257899e05b95043980095e26364781502f600257899e05b90d36580095de05b90e3901a6
  | 7, 0, 0 => 0x257899e05b90e2408b70025789a157816e438d9700257929e05b90e3641a7002577816e438d90680d70025c95e267816e438d970025789a177816e54d0e700257899e05b90e30caf70025789a1f7816e36478700257899e057d0e36454700257899e05b90e36457795e267816e438d92dc90800257899fb7816e364787000008996e438d90bc0d600257899e05b95c438d97002267816e438fd3640d70026495e267816e438907
  | 7, 0, 1 => 0x257899e05b90e410907002578996e438d90bc2770025789a177810e36454700257899e05b953438aa700257899e07496e438d970025792a265b90e3642f7002578996e438d90bc0d700257899e05b90e36452700257899e07656e438907000009d6267656e438d9600257899e05b9244389070000095e268216e438d960027095e2678164438d9700257899e05b90e36468700257899e0438d924054700257899e06f56e364787
  | 7, 0, 2 => 0x257899e05b953364a4700257899e0438d92a8547002267816e438d90340a70027595e267656e438d97002577816e438f83641a700257899e06a96e438c3700257899e05b962438d970000095de05b90e3641a60027a89a1f7816e438d97002578ae267816e36478700257899e05b90e3645070026995e267816e438d97002578e2267816e43890700257899e05b957438c3700257899e0438ec36454700257899e05b948438d97
  | 7, 0, 3 => 0x257899e05b90e3641d700257899e05b90e364ad7002578996e438f83642f70026295e267816e438d97002578be267816e438d9700257899e05b95343854700257899f37816e438d97002267816e438d930c0d7002577816e438d906816700226785e05b90e3640d70000095e265b90e3642f600257899e07596e438d9700257899e05b967438d9700257899e05b90e3f4d970000095e267816e2407860000095e267816e5250e6
  | 7, 0, 4 => 0x257899e06dd0e3f4d9700257899e05b93e438d9700257899e05b90e3f0d970027095e267816e36478700257899e06f56e438c3700257899e06a96e55d0e70025789a217816e438d970025794e267816e36478700257899e0438d91504a70025789a1f7816e438c370026b95e26781bd5b8d9700257899e05b935438d9700257899e05b90e398d9700257899e05b90e364a7700257906267816e36478700257899fb7816e438c37
  | 7, 0, 5 => 0x257899e06096e438d9700257899fb781aa5b90e795e267816e438d92c0908002578996e5910e3642f700257899e05b90e364c0700226781aa5b90e3640d700257899e05b92c438d9700257899e07456e438d970025794de07496e438d9700000899e05b90e3880d60000095e26781af5b8d9600257899e0741aa5b90e7002267816e55d0e3640d7002577816e5910e3641a700257899e06a96e438f570000095e267816e4e0d96
  | 7, 0, 6 => 0x257899e05b90e364c370025794e267816e438c0700257899e06f5aa5b90e700257899e17816e438d9700257905e05b90e3f4d9700257899e05b90e364af7002267ede05b90e3640d70027a95e267816e4389070000095e267ed6e438b060025794e267496e438d970027b95e267816e438d9700257899e05b90e36488700257899e07496e54d0e70025789a1f781aa5b90e700257899e05b90e3640a700257899e05b90e3645d7
  | 7, 0, 7 => 0x257899e0438d91505270025789a117816e438d9700257899f77816e438d9700226781bd5b90e3640d70000095e407816e438d9600257906267816e438c3700257899e05b90e15046700257899e06f56e3ccd970000095de05b9534381a600257899e05b926438d97002577816e438d90bc1a700257899e0741bd5b90e70022687de05b90e3640d700257899e05b90e3880d70026f95e267816e438d970025789a0a7816e3e0d97
  | 7, 0, 8 => 0x27095e267816e438c370025795a267816e438d970000095e267819f5b90e60000095e265b9534382f6002577816e438d92901a700257899e05b953438fd70026495e267816e36478700257899e05b9533647870025794e267816e438c379ea5794e267816e438d9800257899e07490e364547002577816e438d92dc1a700257899e27816e438d970000095e267816e51d0e695e2d899e05b90e36490800257899e05b96c438d97
  | 7, 0, 9 => 0x2578996e438d92902f700257899e77816e438d970025791a267816e438d9700257899e05f16e438d970000095e267816e438e2600273899e07496e438d9700257899ee7816e438d970025895e267816e438d970000095de0438d91501a600257899e06cd6e438d97002578996e438d92dc2f700257899e05b957438d9700257899e0438d91505070025789a237816e438d9700257942267816e438d97002578996e438d90bc1a7
  | 7, 0, 10 => 0x257899e06e56e438d9700000899e05b90e2400d60025790626781aa5b90e70000095e267816e438cc600257899e07656e3647870000095e4a899e06a90e60000095e26438d91502f600257899e0438fd36454700257899e07416e438d970000095e267816e1e068600257899e05b94843904700257899e05b92f438d9700257899e05b90e364a2700257899e06a96e438d970025789a0a7816e43890700257899e05b90e3d4d97
  | 7, 0, 11 => 0x257899e067d6e5910e700257899fe7816e438d9700257899e05b90e3648370027095e26781aa5b90e7002578e2267816e3647870027595e268296e438d9700241899e05b90e3640d70025789a1f7816e438d9700257899e05b969438d970027595e2678169438d9700000992267816e438c3600257899e05b9043647870000095e387816e438b760025794e26781aa5b90e700257899e05b90e3e8d9700257899fb7816e438d97
  | 7, 0, 12 => 0x257899e05b953438c3700257899e06e96e438d970025789a1778157438d970000095e26829e05b953600257899e05b90e30ca970025792a267816e43890700270899e05b90e3640d700257899e05b90e2400d700257899e05b930438d9700257899e05b90e2dcb07002578de267816e438c3700257899e06f56e438d9700253899e05b90e3640d700257899e05b90e404d9700257899e57816e438d970000095e267816e438966
  | 7, 0, 13 => 0x95e267816e4389060026095e267816e438d97002577816e438d91e01a7002578996e438d90bc2b700257899e0438d930c54700257899e05b90e3649b700257899e05b90e420d970027d95e267816e438d97002578ae267816e438d97002577816e438d906819700257899e05b90e3dcd9700257899e05b9534990e700257899e06f50e3ccd97000009ae267816e410d960025789a067816e438d970026495e267816e438c37
  | 7, 0, 14 => 0x26e899e05b957438d9700257899e05b90e410c37002578996e438d91e02f700257899e06a96e54d0e700257906267816e438d970026795e267816e438d97002577816e438d92c01a70026b95e267816e410d9700257929e05b95f438d9700257899e05b90e3e090700257899e06a90e364aa700257899e05b95754d0e700257899e07556e438d9700257899e07656e438c3700257899e05b90e3645f70025b95e267816e364787
  | 7, 0, 15 => 0x27a95e267816e36478700257899e05b90e36400700257899fb7816e54d0e700264899e05b90e3640d70027095e267816e438d9700257899e055d0e364547002267816e54d0e3640d7002578996e438d92c02f700257899e075d6e438d9700257899e05b90e428d970025794e267816e438d97002578e2267816e438c3700257899e05b914438d9700257899e07416e54d0e700257899e05b90e3648570026495e26781aa5b90e7
  | 7, 1, 0 => 0x270899e05b964438d9700257899e05b9644389070000095e267816e438d2600257922267816e438d9700257899e0765aa5b90e700257899f87816e438d9700257899e06196e438d970025789a0e7816e438d9700257899e06556e438d9700257899e05b90e3642e70025789a1f7816e54d0e700257899e05b90e3641c700257899e06a90e3645470027695e267816e438d970000095e267816e30c786002578fe267816e438d97
  | 7, 1, 1 => 0x95e267816e438cf6002578e226781aa5b90e70026b95de05b90e3641a700226781d95b90e3640d70025792a2678164438d9700257899fb7810e36454700257899e06a96e4390470025789a017816e438d970027295e267816e438d9700257899e05b9534c10e70000095e267819e5b90e699257899e05b90e36407800257899e05b938364b0700257899e06f56e54d0e700257899e05b90e364a0700257899e05b90e364157
  | 7, 1, 2 => 0x95e26781aa5b87860025789a0a7816e36478700238899e05b90e3640d70026b95e265b90e3642f700257899f97816e438d9700257899e05b961438d9700257899e05b90e36401700257899e06f56e3f4d9700257899e06f50e3645470025789a077816e438d9700257899e57810e364547002267816e439043640d70000095e447816e438d960025789a11781d2438d9700257899e06a9915b90e70025789a1f7810e364547
  | 7, 1, 3 => 0x27595de05b90e3641a700257899e05b90e40cd9700257899e05b90e36417700257899e05b90e2dc907002578996e438d90bc2d70026495e267816e438d9700257899e05b90e2401a700257899e05b953438d9700000899e05b8d91e00d600257899e05b9534385f700257899e05b90e364a9700257899e05b90e2402f700257899e05b90e30ca37002578e2267ede05b90e7002267816e438d9034097002578de267816e438d97
  | 7, 1, 4 => 0x257899e05b924438d97002578ee267816e438d9700257899e05b8d91e00d70027095e267816e54d0e70000095e267816e43868600257899e06c96e438d970027595e265b90e3642f70000095e267810e24054600257899e05b90e3648b70025794e267816e54d0e70025794a267816e438d9700257899e05b90e3a4d9700257899e05b90e2909070027a95e267816e438c3700257906267816e54d0e700257899e05b8d91e0767
  | 7, 1, 5 => 0x25794e267810e36454700257899e05b90e410d970025789a0e7816e54d0e70000095e267816e5210e6002577816e57d0e3641a700257899e06896e438c3700257899e05b90e36429700257899e05b90e30cb6795e26781d25b90e36490800257906267816e3f4d9700257906267810e36454700257899e05b90e424d970027e95e267816e438d9700257899e07656e438d970025792a267816e364787002577816e438f33641a7
  | 7, 1, 6 => 0x95e267816e54ca4600257899e97816e438907002578a2265b90e3642f7002578996e57d0e3642f70025789a0a7816e438c370027a95e26781aa5b90e7002577816e438d92401a70027095e267810e36454700257899e05b90e36409700257899e06456e438d970025789a01781d25b8d97002578e2267816e438d97002578d6267816e438d970025a95e267816e438d97002578d2267816e438d97002578996e438f33642f7
  | 7, 1, 7 => 0x25789a175b90e3642f70025790a267816e438d970000095e267816e4d50e600257899e05b90e364467002578ca267816e438d970000095e267cde05b90e600000899e05b90e30c0d6002578996e438d92402f70027a899e05b90e3640d700257899e05b8f836478700257899e06a96e4383e70025785de05b90e3641a700257952267816e438d9700257899e05b8d91e07170000095e267816e36478600257899e05b95d438d97
  | 7, 1, 8 => 0x9ea5792a267816e438d9800257899e05b90e30c0d70025b95e267816e438d970025789a0a781aa5b90e79ea57899e05b90e3640d80000095e2678198438d960026495e267816e54d0e70000095e267816e4f90e600257899e05b90e36480700257899765b90e3642f7002577816e438d92a81a7000009aa267816e438d9600257899e05b90e36482700257929e05b90e3f4d9700257899e05b935438f8700257781735b90e3641a7
  | 7, 1, 9 => 0x257899e05b90e2c090700257899e054d0e36454700257899e05b90e364a370000095e267816e438c0600000899e06a96e4380d600226829e05b90e3640d700257899e05b9643647870000095e267816e4b10e600257899e05b90e240787002578996e438d92a82f7002267816e4450e3640d79c257899e05b90e364038000009ea1f7816e438d960026b95e267816e438cc70025792a267816e438c370025789a055b90e3f4d97
  | 7, 1, 10 => 0x257899e05b90e3e0c3700257899e05b90e3c0d9795e267816e438d930c90800257899e05b9534390470000095e267816e438c360027a95e267816e438d970027a95e1f7816e438d9700257899e05b90e24087795e267816e438d9240888002577816e438d91501a7002578996e45d0e3642f700257899e07656e54d0e70000095e26781825b90e60026495e267810e3645470026a95e267816e438d970025995e267816e438d97
  | 7, 1, 11 => 0x95e267816e54c7860025789a167816e438d9700257899e05b8d91e02f700257899e06bd6e438d97002578b6267816e4389070026395e267816e438d9700257899e07650e36454700257899e05b90e3643e70026c95e267816e438d970025792a26781aa5b90e795e4a89a0a7816e438d9800257899e05b90e3d8d9700257899e06a96e4380d7002578996e438d91502f7002578e2267816e54d0e700257899e05b938438d97
  | 7, 1, 12 => 0x257899e06f557438d970026b95e267816e438907002578e2267810e36454700257899e05b90e3641870025a95e267810e36454700257899e05b8d92dc7870025789a0a5b957438d9700257899e06896e438d9700257899e05b90e364a1700257899e05b9043f4d9700257899e04390436454700257899e05b90e364b6700257899e05b8d91e01a70024a899e05b90e3640d700257899e05b90e3647b700257899e05b90e364b47
  | 7, 1, 13 => 0x899e05b90e3640d600257899e0438d915046700257899e05b940438d970000095e537496e438d9600257781d25b90e3641a700257899e05b964438c370000095e26781d05b90e600257899e06a96e438f870000095e26780d91e054695e26781aa5b90e3649080000095e26781aa5b90e60025789a0a7816e438d9700257899e05b90e364a870025790a267816e54d0e700257899e05b911438d9700257899e05b8d9290787
  | 7, 1, 14 => 0x2759c2267816e438d970027595e267816e438907002267816e438d903408795e2687de05b90e36490800257899e05b90e36476700257899e05b90e3649f700257899d25b90e3642f70027a95e417816e438d9700227899e05b90e3640d795e267ede05b90e3649080025793a267816e438d9700257899e05b90e364597002267816e438f83640d700257899e06610e364b77002578a6267816e438d970025789a147816e438d97
  | 7, 1, 15 => 0x257899e05b90e1e068700257899e05b956438d9700257899e05b90e3642770027a95e267816e54d0e700257899e06a96e5910e79d657906267816e438d9800257899e05b90e30c2f70025792a267816e438d9700257899e05b90e36431700257899e05b90e3640d70000095d6e438d90bc1a600257899e05b90e3640770025793226781aa5b90e7002577816e438fd3641a70025789a057816e438d970000095e268296e3e0d96
  | 7, 2, 0 => 0x95e267816e4385f60025792a267815f438d970000095e267810e30c5460027a95e267810e36454700257899e05b8ef36478700257899e05b95f43890700257899e05b90e30ca4700257899e05b95e438d97002267816e5910e3640d70026c95e267816e54d0e700257899e06316e55d0e700257899e05b90e30cb7700257899e05b90e3cc907002578996e438fd3642f700257899e05b90e30c1a7002577816e438e63641a7
  | 7, 2, 1 => 0x25789a177816e43890795e41899e05b90e36490800257899e05b90e3640870025789a0a7816e54d0e70025789a1e7816e438d9700257899e06a96e4382f70025789a247816e438d970025789e267816e438d9700257899e05b90e364d5700257899e05b90e364347002578f6267816e438d9700257899e05b90e3e0d970000095e26781aa438aa60027595e267816e438d2700257899e05b90e3647170000095e267816e438d96
  | 7, 2, 2 => 0x95e4a916267816e438d98002577816e438d930c1a70000095e26781b7438d960025792a2685de0438d9700257899e07716e438d97002267816e438d90bc0d70025789a137816e438d9700257899e05b90e3c8d9795e53899e05b90e3649080026b899e05b90e410d9700257899e06a96e438b770025789a1b781aa5b90e700257899e05b8d92c07870025794e268296e438d9700257899e05b90e36416700257899e06a96e4381a7
  | 7, 2, 3 => 0x2267816e438d92900d700257956267816e438d97002578996e438d930c2f70000095e26781955b90e60025794e4a7816e438d970000095e26781aa4385460025789a0a7810e36454700257932267816e438d9700257899e05b90e2a890700257899e05b949438c37002267816e438d92dc0d70027095e26781bd438d97002267816e438d90680d700257899e07756e438d9700257899e06a96e438a4700000899e05b9534380d6
  | 7, 2, 4 => 0x257899e05b90e36420700257916267816e438d9700257899ff7816e438d970025792a267816e54d0e7002577816e55d0e3641a700257899e05b9534380d700257899e05b90e3ecd97002578a6267810e36454700000899e0438d91500d600275899e07656e438d970025789a087816e438d9700257899e05b964438d979d657899e05b953438d980000095e2685d57438d960027595e2685d6e438d9700257789e05b90e3641a7
  | 7, 2, 5 => 0x257899e05b90e30cb0700257899e05b91d438d9700257899e05b90e3642f7002577ede05b90e3641a700257899aa5b90e3642f70025792a267810e36454700257899e0438d91500d700257899e05b90e30c787002578996e55d0e3642f700257899e05b90e41cd9700257899e05b90e2405470026b95e267816e36478700257899e06316e438d9700257781aa5b90e3641a700257899e06b16e438d970025895de05b90e3641a7
  | 7, 2, 6 => 0x27a9ae267816e438d970025c95e267816e4389070025789a1f5b90e3642f700257899e05b90e364a47000009ba267816e438d9600257899fb5b90e3642f700257781bd5b90e3641a700257899e05b90e364b770025789a1b7816e438d970000095e487816e438d9600257899e05b953438f8700257899e05b90e36414700257899e05b90e3641a70025787de05b90e3641a795e267816e54d0e3649080000095e267816e54d0e6
  | 7, 2, 7 => 0x2267816e438d91e00d7000009ce267816e438d9600257899e05b8f33647870026e95e267816e438d9700257899e06a96e438b0700257899e07496e43890700257899e06a96e4387870000095e267816e4910e600257899e0438f836454700257899bd5b90e3642f700257899e05b90e364b570000095e267810e36454600257899ef7816e438d970000095e267816e4388b600257899e06bd6e55cd970027595e267816e364787
  | 7, 2, 8 => 0x257899e05b8d924078700257899e05b949438d9700257899e97816e438d9700257899fb7816e438b0700257899e06e90e410d970027a9d6267816e438d9700257899e05b955438d97002267816e438d92c00d700257921e05b964438d9700257899e06616e438d970000095de05b90e2401a600257899e05b95f36478795e38899e05b90e3649080026b95e267816e438c3700257899e06a9875b90e700257899e05b96454d0e7
  | 7, 2, 9 => 0x257906265b90e3642f7002578fa267816e438d9700257899e05b90e3640e70025789a177816e36478700257899e05b90e36403700257899e05b90e364bb70025794de05b90e3641a70000095e267816e438466002577816e4510e3641a700257899e05b90e364ae70027395e267816e438d9700257899e05910e36454700257899e06d56e438d970000095e265b90e2402f600257899e05b90e3f490700257905e05b90e3641a7
  | 7, 2, 10 => 0x257902267816e438d9700257899e05b90e364197002267816e438d90340b70027195e26781aa5b90e700257899e05b9534381a700257899e05b90e3bcd9700257899e05b90e3642b70026b95e26781aa5b90e70025794e265b90e3642f700257899e05b90e30c9670025789a0a781bd5b8d970027595e267816e438c370000095e417816e3f4d9600257899e05b9534382f700257899e05b92c438f370027095de05b90e3641a7
  | 7, 2, 11 => 0x257899e04750e36454700257899e0438d91502f700257899e05b90e3ccc370027a95e267816e428d97002578996e438d90bc2e7002267816e438e23640d70027895e267816e438d9700257899e05b90e36478700257899e05b953438a470026b899e05b90e3640d700257899e05b8d91e06d700257899e05b8d91e074700257899e05b8d92a8787002577816e438d90681570027095e265b90e3642f700257899e05b953438b77
  | 7, 2, 12 => 0x2267816e438d90340c700257899fb5b90e364b0700257899e05b90e3648770027595e26781aa5b90e700257899e0438d929054700257899e05b90e24088700257899e061d6e438d9700257899e076d6e438d9700257899e0438d92dc54700257899e06096e43890700257899e05b95f438c370025e95e267816e438d9700257899e0438d91501a700257899e05b90e364b0700257946267816e438d970000095e2678153438546
  | 7, 2, 13 => 0x2577816e438d906817700257899e05b947438d970027a95e4a7816e438d970000095e26781b95b8d96002578b6267816e438d970025789a177816e438c370026495de05b90e3641a7002578e2267816e438b77002577816e54d0e3641a70000095e267816e4383e600275899e05b90e3640d70025790626829e05b8d9700257899e05b90e3647e70027a95e267816e438d5700257899e05b8d91e054700257899e05b90e30c907
  | 7, 2, 14 => 0x257899e05b90e3641279d657899e05b90e3640d800257899e05b90e388d970027195e267816e438d9700257899e05b90e30caa70026b95e267816e438d97002267816e438f33640d700257899e05b9574389070025789a085b90e410d970026495e265b90e3642f700257899e06a96e57d0e700257899e067d6e438d97002578996e54d0e3642f70000095e26781a25b90e600257899e05b90e3640b700257899e06a96e438f37
  | 7, 2, 15 => 0x95e26845e0438d960025789a17781aa5b90e7002267816e438d92400d700257899e05b90e3642d70000095e267810e150466002577816e439043641a700257899e05b90e364cc70000095e26781bd3ccd960025792a26781aa438d9700257899e05b8d91e068700257899e05b90e3644e7002267816e57d0e3640d7002578996e438e93642f700257781d95b90e3641a700257899e06a96e4389079d65792a267816e438d98
  | 7, 3, 0 => 0x2578996e439043642f700257899e05b90e36499700257899e05b90e3640570025789a227816e438d970025789a1f7816e43890700264899e05b90e364c37002578996e438d90bc29700257899e05b95343878700257899f3781d25b90e7002578e1e05b90e364b7700257899e06e56e590d9700257899e05b90e3640c700257899fb7816e438907002578e1e05b90e3641a700257899e07496e36478700257899d95b90e3642f7
  | 7, 3, 1 => 0x95e4a899e05b90e36490895e267816e438d92400d89d65789a247816e438d9800257899e06a96e438aa700257899e06f56e43890700257899e05b90e364967002578e2265b90e3642f700257899e05b93a438d970027595e267816e438d970000095de05b8d91e01a600257899e05b953438b0700257899fa7816e438c3700257899e07796e438d9700257899e05b90e30c5470022685de05b90e3640d700257899e05b90e240837
  | 7, 3, 2 => 0x257899e06dd6e438d9795e53899e06f56e438d9800257899e0438d92c054700257899e06a99e5b90e70000095e267816e428d9600257899e05b90e3ccd9700257899e05b90e364387002267816e438d92a80d70000095e268596e438d960000095e265b8d91e02f60025789a0a7816e54cd9700257899e05b8fd36478700257899e0438d91e054700226781715b90e3640d70025792a26781bd438d9700257899e05b90e364247
  | 7, 3, 3 => 0x257899e059157438d970025789a175b957438d9700257899e05b90e3649070025789a0a5b90e3e0d9700257899e05b93e438fd700257899e05b90e3c4d970026a899e05b90e3f4d9700257899e06a96e4385470000095e2678169438d9600257899e06e16e438d9700257899e05b95351d0e7002578a2267816e438d97002578da267816e438d9700257899e05b95f438d9700257899e05b963438d9700257911e05b957438d97
  | 7, 3, 4 => 0x257899e05b90e3b0d970025794e267816e4389070025789a165b964438d9700257912267816e438d9700257899e05b90e2408570000095e26781ba438d960025789a177816e438d970025789a0a7816e410d9700257906267816e4389070000095e26805e05b8d9600257899e07496e438c37002267816e438d91500d700257899e05b968438d979ea57899e07496e438d980026b95e267816e54d0e70000095e267816e438d56
  | 7, 3, 5 => 0x27995e267816e438d9700257899e05b8d930c78700257899e05c56e438d9700257899e05cd6e438d9700257899e05b90e364bc70000095e268156e438d960026b95e267810e36454700257901e05b90e410d9700257899e05b90e3649d70027095e267816e43890700257899e06556e57d0e700257899e05b90e408d970000095de05b90e30c1a60025995e265b90e3642f70027a95de05b90e3641a700257899e05d96e438d97
  | 7, 3, 6 => 0x257899ec7816e438d9700257899e06796e438d97002577816e438d906818700257899e05b917438d9700257899e0749aa5b90e70000095e4a7815f438d9600257899e05b90e364d2700257899e05b9534e90e70027595e267816e54d0e700257899e05b90e3646d70000095e265b90e30c2f600257899e05b90e3f4c3700257899e05b90e36474700257899e0438d91504e70027a95e265b90e3642f700257899e05b90e364aa7
  | 7, 3, 7 => 0x257899e77816e36478700257899e05f16e36478700257899fa7816e438d9700257899e05b90e3645470027595e267810e3645470025789a0f7816e438d9700257899e05b9573647870000095e267818c5b90e600257899e05b953438f370000095de06a96e4381a600257829e05b90e3641a700257899e06416e438d9700226781d25b90e3640d700257899e05b90e364cf700257899e05b90e3644a70027c95e267816e438d97
  | 7, 3, 8 => 0x27095e267816e438cf700257899e0438f336454700257899e05b953438907000009c22678164438d960000095e266a96e4382f60025789a0a5b90e3642f700257899e06a96e438fd7000007816e438d90680d600257899e05b95f54d0e700257899e06a96e36478700257899e05b90e3640f7
  | 8, 0, 0 => 0x99257899e05b90e365e57899e05b953438d979c257899e05b90e365e5794e267816e438d9795e41899e05b90e365c0095e267816e43890695e26781bd5b90e365e5789a1f7816e438d9795e267ede05b90e365e57899e06a96e438d9795e267816e55d0e365e57899e05b90e364c37002578996e438d90bda57899e05b90e3f4d97002577816e438d9069a57899e07496e438d97
  | 8, 0, 1 => 0x257899e05b953439a57899e05b90e3642f795e267816e5910e365e57899e05b90e3e0d9700257899e05b90e365a5792a267816e438d9795e267816e438d9035c00899e05b90e3640d600257899e06a96e439a5789a0a7816e438d9700257899e05b90e30da7a95e267816e438d9700257899e05b8d91e1a578e2267816e438d9795e267816e43904365e57899e07656e438d97
  | 8, 0, 2 => 0x95e267816e438d9151e57899e05b90e364aa795e2685de05b90e365e57899e05b90e36490795e267816e57d0e365e57899e05b90e3ccd979d657899e05b90e365e6b95e267816e438d9795e267816e438d92c1e57899e05b90e36478700257899e0438d9151a57899e05b90e364a4795e267816e438d92dde57899e05b90e3641a7
  | 9, 0, 0 => 0x95e267816e438d96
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
  | 0, 0 => 0x718e31ccc000fffffffff0003ff81f03c0000fffffffff00000ffff003c000fffffffff0003ff800fffc000001ffffff
  | 0, 1 => 0xffc007ff003c03f000003fff0003ffffffffc000ffe0000000000007ff0000000fc0003ff00000007e0fc3c000e39c738cc
  | 0, 2 => 0xffc0000001f83f0f00f00071ce3303c300038c7330ffc007fffffc3ff00007c0f00ffc007fffffc3ff001ffffff
  | 0, 3 => 0xfffc0ffff003fc3fffe003ffff0fc0f800003c3fffffffffff0fffff80000003ff001ffffff0ffc0000000003c0001ffc000
  | 0, 4 => 0xf38e000e333fc31c638c733f00c718e31ccfc031c6000733ffffff81f03c3c3fffe003ffff0ffff800ffffc3fffe0000f0
  | 0, 5 => 0xf0ffff800ffffc3f000000000f003ff8000000000fc0003ff00003f0000ffc0000001f83f0f000000000fc3c03ce39c738cc
  | 0, 6 => 0xf00e01c0003fc3fffffffffff0c018030003fffffffffffffffc000000003fc0fffffc000f0fffffffffffc3f001ffc000
  | 0, 7 => 0xff0c0ffff003ffc300638c003ff0c000000003fffffe07c0f0fffc0ffff003ffffffe07c0f0fffc0ffff003ffff03e07c000
  | 0, 8 => 0xf38e71ce33003c039c7000c00f0000000003fc31c638c733ff0c018e31ccffff007ffc00fff0fffffffffffc31c638c733
  | 0, 9 => 0xf00007ff00003c0001ffc00000f00e7fc003c000001f83f0f0000007e0fc3c000001f8000f00f38e71ce33003c039c738cc
  | 0, 10 => 0xfffffffffffffffffc0003ff0ffffffffffffffff03fffc00ffffc007ff0003fff000000000f003ff8000003c0003e000000
  | 0, 11 => 0xff0c7180300c3fc3000000000ffffffffffffffff000000000f003ff80000003c0fc1fffff0fffc0ffffffffc0003e003ff0
  | 0, 12 => 0xf0000000003fc31c638c033ff0c718031ccffffffe00c0f0ff0c718e31ccffc3fffffffffff0c718e31ccffc3ffe07c0f0
  | 0, 13 => 0x3f0000ffc0000fc0003ff00003f000003c003ce39c700cc00f38e01ce33003ce39c738cc00f38e71ce33003ce380700c0
  | 0, 14 => 0xffffff8000003fff000000000f003ff8000003c00ffe0000000f00007ff00003c0001ffc0000f000001f000003cff80700f0
  | 0, 15 => 0xf000001ffc3ffffffffffffffffc000000003c00ffff83f0fffffffffffffffff001f83f0fffffffffffffffffffe07c0f0
  | 1, 0 => 0xf00000e300000001c0003ff00000700001cc0000000383f0f0000000e01c0fffffffffc0ff0003f07e003fffffffe07ffff
  | 1, 1 => 0xff0c718000003fc300038c000ff0c700001cc3fc3000380703ff0c000000003fc01c638c000f000718001cc3c001c6000000
  | 1, 2 => 0xfffc718e3fffffc3fffffffffff0f8e71ce333fc3ffe3fc7f3ff0c7ffff1cfffc3ffe38ffffff0c71ffffffffc31c638c733
  | 1, 3 => 0xffffff8ff1fcc03ce383f07c3fffc7ffff1cfc03c1f9c7073cffffff8e3fffc3fce3838f8ccfffc71fffffffc3c1c7c738cc
  | 1, 4 => 0x3fc31c7c0f83c00f00e71ce030000001c0380c00000000000000000000000000000007000000000000003800
  | 1, 5 => 0x380700e333fc3e0638f8c300f38e01ce300000e000038c00000000000000000e00000000
  | 1, 6 => 0x38e000000000000000000000038071ce300000001c7380cf00c71f1c1ccc03ce39c700c000f00e71c0030000001c70000
  | 1, 7 => 0x38e0000000000001c700000000000000000000e380038c000038e700e0303c3e3838c73300f38e01c030003ce39c7000c
  | 1, 8 => 0xf38e01c030003c039c7000c00f38e000e33003c001c738cc00f0000000000000e39c738c000038e71ce030000e39c70000
  | 1, 9 => 0xf380000e30003ce0000000000f000000000003c001c0380c00f000000000003c001c0000000f000000e00003c1c638c733
  | 1, 10 => 0xf38e000e30003ce39c0380c00f38e000000003ce01c738c000f00071ce03003c001c7000000f000000000003ce01c038cc
  | 1, 11 => 0xf3fe71cfff003ce39ff3fcf00f3fff1fe3f003ce3ffff8cf00f3fff1cfffc03ce39ffffff00f38e71ce33003ce39c70000
  | 1, 12 => 0xf38e71cff3c3ffe39ffffff00f38e71cfff003ce39ff3fcf00ff8e71cfffc03cfffffffff00f3fff1ce33003ce39fff8cc
  | 1, 13 => 0xfffffff1fe3f3ffffffc7c0f000f3fe71ce3f3fffe3ffff8cfffff8ffff003c03ce39ff38cff0fffff1cfffc03cff9c73ffc
  | 1, 14 => 0x700fc33fff03e07ff00000000000fc000000000000000000000000000000000000000
  | 1, 15 => 0x7e0003c000fffffffff00000000000000000000000000000007e0fc00000001f8380cf0fffffe003c0000001f80000
  | 2, 0 => 0x700e030000ffe07c0f0000000000fc3c0000000000000000007e00000000000003f00000000700e0303ff00007c0f0
  | 2, 1 => 0x7fffffc000001f83f0f0000007e00000000000003f00000000700e0300000000000000000007e00000000000003f00
  | 2, 2 => 0xf0fffffe0ffffc3fffe003ffff0ffff800fffc3ff001ffffff0ffc007fffffc000001f83fff0003ffffffffc000001ffff0f
  | 2, 3 => 0xff0c71fe31ccffc31c638ff33fffc0fffffc3ffff03fffc00ffffc0ffff003fc0003e00000000f00e7fcfc3ffc3007f8ff0f
  | 2, 4 => 0xf38e71ce330000e00003fc0ff0fffffffffffc31c7f8ff3fff0c007e0fc3ffc31c638c733ff0c000000003fc31c638c733
  | 2, 5 => 0x3807e0ff3c000001f83f0f0000007e0fc3c03ce39c73fcc00f000000fc0003ce39c738cc00f000000000003ce39c738cc
  | 2, 6 => 0x7e0fc3c000001f83f0f00f38e7fce33003c001f8000000f38e71ce33003c00000000000f38e71ce330000001ff0000
  | 2, 7 => 0x7e0fc3c03ce39c738cc00f000000000003ce39c738cc00f0000000000000e3800000000f38e7fcff30000001ff3f0f
  | 2, 8 => 0xf0000000000000e39ff3f0f0000007fcfc3c000001f83f0f00f38e7fce330000e39ff000000f38e71cff30000e39f83f0f
  | 2, 9 => 0xf0007fcfc3c03ce39ff38cc00f0007fc000003ce01f83fcf00f38e71cff3003ce00003fc000f0007e0fc3c03ce39c738cc
  | 2, 10 => 0x3cfffffffff00f38e7fcff3c03ce39f83f0f00f38e71ce33003ce38000000
  | 2, 11 => 0x3f00000000000000000000000000000fc00000e000038c00003f000003c3c3f03e00000f0ffc007fffffc000fffffffff
  | 2, 12 => 0x380000e30000003fffc00f000000000ffc00000000000000003f00000000000fc0003f000003f0000e3003fffc1ffc00f
  | 2, 13 => 0x3ff800fffc000fc0003ff00003f00000000000fc0000000000000000fc00000e000038c00000000000000000000003f00
  | 2, 14 => 0xff0ff1803ffc3c3fffe003ffff0ffff800fffc000fc0003fff0ffff07fffffc3ff001ffffff0003ffffffffc000ffe003ff0
  | 2, 15 => 0xff0c000000003fc3fc638c733ff0c718e31ccffffffe07fff0ffffff81f03c3fffffe07c0f00f000001f000003cff8073ff0
  | 3, 0 => 0x71c0000000fc1c03ffc0003f0000ffc0000fc0003ff0ff0fffffffffffc3fc638fff3ff0ff0000ffc3fc31c638c733
  | 3, 1 => 0x3f0000ffc0000fc0003ff000f38e71cff3003ce39c738cc00f000000000003ce39c738cc00f000000000003ce39c738cc
  | 3, 2 => 0x3f0000ffc003cff9c73fcc00f3fe71ce33003cfc000000000f38e71ce33003c0000000000003fe0000000000fc1c73ff0
  | 3, 3 => 0xf38e71ce33003c0000000000003fe71cffc0000ff8003ff00003f0000ffc003cff9c738cc0003fe71c0000000ff8003ff0
  | 3, 4 => 0xf3fe000000003cfc1c73ff000f38e71ce33003c001c7000000f3f0700fff003cfc0003ff000f38e71cff3003c001c03f0c
  | 3, 5 => 0x7e0fc3c000001f83f0f0000007e0fc3c000001f8000000f3ffffffffc03cff9c73ffc00f3fe000ffc003cff9c738cc
  | 3, 6 => 0x3f0000ffc0000fc0003ff00003f07e0fc3c000001f83f0f0003f00000000000fc1f83ff00003f0000ffc0000fc0003ff0
  | 3, 7 => 0xf38e7fce333fc3fc7f8ffff0003f07e0fffc000fc0003ff00000007e0fc3c000fc0003ff00000007e0fc3c000000000000
  | 3, 8 => 0x3cff9c73ffc0003fe000ffc003cff9ff3fcf00f3fe71ce33003cff9ff3ffc00f38e7fcff3c000001ff3f0f
  | 3, 9 => 0xf3f07e0fffc03cff9c73ffc00f3f0000ffc003ce39ff3fcf00f0007e0fc3c03ce39c738cc00f0000000000000ff9ff3fff
  | 3, 10 => 0x1f8000000000071c000003f000003fff0003ffffffffc000000000000000000000000003cff9ff3fff
  | 3, 11 => 0xf000000000003c00000000000f000000000003c0001f800000f000071c00003c0ffe003fff0f00000000000000001c70000
  | 3, 12 => 0xfffffffff03c3fffffe07c0f0fffc0ffff003ffff03fffc00f0f00007ff003c3ff001ffffff0f03ffffffffc3c0001ffc000
  | 3, 13 => 0x38e00000003c0e01fff8c00f00007ff00003c0001fff80c0f00007ff00003c0001ffc000ff0c71fff1ccffc31c638c733
  | 3, 14 => 0xf038e7ff00003c0001ffc00000f38e71ce33003ce39ff38cc00f38e71ce33003c00000000000f38e71ce33003c000000000
  | 3, 15 => 0x3c0001ffff000f00007ff00003c0001ffc0000ff38e7ffe3303fc001ffc0000ff38e71ce3303fc000000000
  | 4, 0 => 0xf00007e0fc3c3c00000000000f00007ff00003c0001ffc0000000007e0fc3c000001ff3f0f0000007e0fc3c000001f83f0f
  | 4, 1 => 0x3f000000003fce39ffffcf00f38e7fcff3c03ce39c738cc00038e00000003c0001ffff0f0f00007ff00003c0001ffc000
  | 4, 2 => 0xf03f07ffffc03c0001ffc0000f03f0000ffc03c00000000000f03f07ff00003c0001ffc0000003f0000ffc0000fc0003ff0
  | 4, 3 => 0xf0000000000003c0fc1ffffff0f00007ff0000000fc0003ff00ff3fe7fffff003cff9c73ffc0003fe000ffc003cff9c738cc
  | 4, 4 => 0xf003fffffffffc00ffe000000f000000000003c00000000000f003f00000003c00000000000f0038e0000003c00001ffffff
  | 4, 5 => 0xf003fff00e033c00ffe000000ff0fff8e31ccffc31c638c733ffffff81f03c3c00ffe0000f0fffffffff003fc3fffe003fff
  | 4, 6 => 0xf0f3ff8000003c3ce39c738ccf0f0000000003c00fffc70000f003ff8000003c00ffe0038c0f003ff8000003c00ffe000000
  | 4, 7 => 0xf000007e0fc3fc00000000000f003fffe00003c00ffe000000f003ff800fc03c00ffe000000f003ff8000003c3cfffc738cc
  | 4, 8 => 0xf000000000003c00fc0003ff0f000000000003c00ffe000000f003ff8000003c3cfffff3fcff003fffe0fc3fc00ffe000000
  | 4, 9 => 0xf0f3ff8000003c00ffff83ffff003ff8000003c3cfffc73ffcf0f3ff8000003c00ffe003ff0f003ff8000003c00ffe000000
  | 4, 10 => 0xfffc000000003fc0ffffffff0ff03ffffffc3fffcffffff8ccff03fffff0003fc0ffe000000ff00007ff0003fc0000000000
  | 4, 11 => 0xfffc000000003fff001c0380cfffc000000003fff1c638c733ffffff81f03c3fff03fffc00fffffff800fffffff001ffffff
  | 4, 12 => 0xfffc00000fc03fff000000000fffc000000003fffe39c738ccffff8e0000003fff001c70000fffc000000003fffe000038c0
  | 4, 13 => 0xfffff00000003fff000000000fffc000000003fffe39ff3fcffffc007e0fc3ffff000000000fffc007e00003fff000000000
  | 4, 14 => 0xfffc000000003fffe39fff8ccfffc007ff0003fff000000000fffc000000003ffffc1f83ffffffffe71cfff3ffffc0003ff0
  | 4, 15 => 0x3ffffffffc000ffffff800ffc3fffffff83f0ffffffff1ce333fffffe000000fffff07ffffc3fff001ffff0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x318630c440004944bc95000012500f014000025e929205000007a4a001400024a495b550000928004814000000494950
  | 0, 1 => 0x35400490002800f0000024aa0001b7b6f6d540006de92920500012536f25400006c0495b50000092b606c14000618c31844
  | 0, 2 => 0x42800125b7c0085001682d0a017000514a32018300028453205680013527c015a0000540f0037c0049092a80d50016d495a
  | 0, 3 => 0x33d40ac90003cc2526a00120f30940a800003c1df6dfffffff077db7edadabc1df0016d6dfa077c0049092a81d00016d4950
  | 0, 4 => 0x10b28a000c231983142284733600c718631ccd80314200062355ea4801503c142f9200024aa50aada8004a9542a9200000a0
  | 0, 5 => 0x70beda800dabdc2f9200024aa7082da800481510ab40497ff0402ad0000da8088524b683f0f201492800d83c47ca294538cc
  | 0, 6 => 0x11c00c01800022006dedbdb558800010020001dffb6b6d7fff77fe4849092a9df0b6b6d5b5570bfffb6ffffdc2fdb4dbedfa
  | 0, 7 => 0xaa0407aca001ea81006308003aa0400080000b67a9340680a09bd40d49a002a6704b407c05099c00fa5a0016670034068000
  | 0, 8 => 0x11d18e71c613047403986000c11d0084100023a83146308623ae0c018e314cead500734800baa05b7bef6d5ea810c638c313
  | 0, 9 => 0x8b41257ff25422d0015b6800033d40eed8003c88524bb0360f221492fe06c3c88500bb0000f11f28e618c23047c039c728cc
  | 0, 10 => 0xbbd5bffff6d7eef56e16d5b5abbd49feda483eef503fb6800fbbd40d6da002aef502124000ab881bfa4a4816e2003e928005
  | 0, 11 => 0xcc086100300c3302100000020fbfedfedadabfeff9212424aaf882dfa4a48172dab55b6b6a0bffc0ffffb7fef2a03edbedf5
  | 0, 12 => 0x11e2080100203b8318630c033ec0c7180318cf72a9a400c0b0ce0c610a314cb3027dedbdb75cc08718630cc730259403c070
  | 0, 13 => 0x442b60125b7c110afc0495bf0442b6000503c047cc398700cc11f38e01cc33047cc314728c811e38e31c6310478c300700c0
  | 0, 14 => 0xddeb6d01a028377a9200400a0d883ffa4a4817620db40280008f41255bf2542350494dfc9508d412501f014157adb00740f0
  | 0, 15 => 0xad55b781fd97f7ffdb56fedfadffe4849092ab6a5db56aad0addebffb7f6fd777ab6adc1ba5ddeb6d13f27c377adb407c0f0
  | 1, 0 => 0x8e00210e3044110a1c0496ff04408700211cc088524a38370f2204108e01c0ffffdbfb7c0ff663f62ec503fff7fffe07f6ff
  | 1, 1 => 0xee0c718c2188fb8318438c532ee0c700a11ccbb83142380723ee0c40080108bb801c638c311ec08718631cc7a001c6108201
  | 1, 2 => 0xee3c718e39eefb837defbdf77ee0dc638c719bb835d63bc773ee0c77aeb1cdfb833ce38d737ee0c719e73dcfb831c638c733
  | 1, 3 => 0xffef7d8ff1fcccf9c723f07c3ffdc7fefb1cfd5761f98e473cfebefb8e3defe7acaac38f19cef7c71df7bfefa5c1c755aac9
  | 1, 4 => 0x100104210330638dc0f83c11d08e718e030004209c0380c00100040080200002088010040000007002000000200403800
  | 1, 5 => 0x140004100000000410820000003382704e332a89e0671b8c311e38c11ce300008e004138c00022000008200000e00001000
  | 1, 6 => 0x10838e208401042082000000001638471ce300054619c7384c614d54f1c398c478c31c708c011d10e71c2130050411c70840
  | 1, 7 => 0x11c38e6184010470c31c7084011c2084100000428e38c338c410938e708e0305a3e38aa553611e38e21c4310474e3986100c
  | 1, 8 => 0x11f30c41c832047c83986208c11f28a410c23047c8214528c811f2084108220478e39c738c411d38e71ce130470e39c71844
  | 1, 9 => 0x11f388514e32047ce2104308811f308514a32047ca29c4388c11f28a610c23047c821c4288811f288510e22047c8e71ce399
  | 1, 10 => 0x11f38e71ce33047ce39c6388c11f38e618c23047ce31c738c811f38e71ce33047cc31c728c811f30c618822047ce29c538cc
  | 1, 11 => 0x11f3be73def7047ce7bdf3bcd11f3af71fe37047ce3fd7b8cd11f39ef1ceb3447ce39cf79dc11f38e71ce33047ce39c738cc
  | 1, 12 => 0x31f79ef1cfb3c5ffe39ef7dfe15fb8e73df7f04fde39ef3dce11ff8e71cf3b847ceffdffbdd11f3bff5eeb3447cebddff9dc
  | 1, 13 => 0xddfbef71fe3f377adb5c7c8f055fbee71de3f2efde3ff7b8cfbbd78feda403ccfde3bf738cf71ffdef1cfbbd47ef79c73eec
  | 1, 14 => 0x200004800000000000900000001092720fc326702744ebf00000090120fc000000000024000000900004800000000480900
  | 1, 15 => 0x221492ec0483c8006dedbdb55200092a4048148000000000000200907e0fc00084209f8390c52aa487e02680080001f80900
  | 2, 0 => 0x221482780f03888549523e45a221492c80d83c88500120240a220092fe06c1480024ad83f05201092f40e83495a24a9552f5
  | 2, 1 => 0x221492fe5fd7c88524bf83f0f221492fe0fc3c88524bf83f0f221492fc0f83c88524bb0360f2214007e0b428885241683f0a
  | 2, 2 => 0x72bedafe0febdcafb6b2036af70bedaa40dabc9df24bfd7fff277c005b5b7e898f24bf97fff2215b7feffd7c8856dffbff5f
  | 2, 3 => 0xee0c71fe33ccfb833c678ff33bbd49fffafc3eef503fb6a40fbbd49feda483ee2027e92920533d49eff8fc3ea8524ff8bf0f
  | 2, 4 => 0x11f38e73ce730008e40493fc0ee1df7feffdffb873cff8ff3fee1cd2fe0fcbfb871c738e73bee1c4048090abb833ceb8d737
  | 2, 5 => 0x223792fe4ff3c88da4bf83f8f221592fe4fd3c47ce79cf3fcc11f298530fe2047ce39c73ccc11f208410922047ce79c73acc
  | 2, 6 => 0x235492ff0fc3c88565bfa3f0f13f38e7fce7304fc821fc298813f38e79ce3304fc82124208811f38e75ce3300d0411ff0940
  | 2, 7 => 0x32969afe0fc3cc7ce7bd73acd31f29ae50ca34c7ce39c738cc31f2084108220c20e7a92120513f39e7fcff308d565bff3f4f
  | 2, 8 => 0x33f6084909228cf5e7bff3f4f33d79effcfd3ccf5a6bfc3f0f33f39effcef34cf0e7bff1b4531f39ef7cff34ca5e7bfa3f0f
  | 2, 9 => 0x33f79effcff3ccfde39ff3dce33f70c7fcb728cfde6bfd3fcf33f79e7bcff38cfde616d3fca33f69aff0fe3ccfde39e73cce
  | 2, 10 => 0x4012012525401000000000000001200000000cfdeffffffdf33f79effcff3ccfde7bfe3f8f33f79efdcfb3ccfde7bb6368f
  | 2, 11 => 0x4003f000048010009000000000401b0125fd40108e804979d0442b6012527c0d254aa49495f077d205b5b7e81006dedbdb55
  | 2, 12 => 0x442bc0104f38110a91e92a4a5442a40125b7c110a9000024a04403f01256d41000fc0483f004023f0104eb010d5fc124120a
  | 2, 13 => 0x442bf2925ffd510afc0497ff0442bf0125ffc110afc00036a0442bf0125ffc110af80497df0442b60125b7c110ab40483fa0
  | 2, 14 => 0xcc2bf1127ffc1d2ffea497fff74beda800dabd90ffca497fff477ff05b5ffe91df9016d6dfa442bf7b6fffd510afdedbfff5
  | 2, 15 => 0xee2e40080928bb83fc638d733ee0d719e73dcf77aff44ffff0ddeb6d01f93c377adb44fc9f08d412513f254157aff04f7ff0
  | 3, 0 => 0x5412473d254110efc9c97ffc443bf0525ffe110afc8c97ff4ee2ff7befffdfb8bfc679fff3ee2ff01a5ffcbb8b9c638e7b3
  | 3, 1 => 0x456bf0535ffc110afd0cb7ff015f3be73dff7057ceb9cf79dc15f328535a76057ce39c738cc15f208410822047ceb9c738cc
  | 3, 2 => 0x54abf8125ffc147cff9cf3fcc51f3fe71ceb3147cfe104328851f3ce71ce33147c9210420885083fe208481115afd1cf7ff0
  | 3, 3 => 0x55fbce71cf3b157e9210424a855ebfe73dffd157aff9cf7ff455ebf8535ffc157cff9cf7bdc55c3fe73d6d5152aff8cb7ff4
  | 3, 4 => 0x55fbfe618dab157eff1cf7ff855fbee73df7f157edb1cf6df855fbfa735fff157efe14d7ff855fbde73cffb157eb69cc3fac
  | 3, 5 => 0x2615b2fe5fd7c98524bf83f0f2215b2fe0fc3c180481f9495055fbfff7ffff557eff9cf7ffc55fbfe73dfff157eff9c73eec
  | 3, 6 => 0x642bf2b65ffd590afc0497ff06217f2fe0fc3d885b4bf83f0f6003f2a40481518afc1f97ff0462bf05a5ffc110afc0d97ff0
  | 3, 7 => 0x17f3ae7fde773b8ffcff9ffff663ff2fe5fffd98ffcbf97fff663ff2fe5fffd98ffc1697ffa663ed2fe0febd98f9012024aa
  | 3, 8 => 0x77fe4849092a9d7effbdf7ffd74abfeb6dffd5cfdffbff3fcf71f3fef5ceb355feff9ff7ffc37f7beffdff7c9d56dbff7f5f
  | 3, 9 => 0x77fffaff5fffddffff9ef7ffe77fff85b5ffe9dfff7bff3fef77fedaff0febddfff39e73cee77fe4849092a9dffffbff7fff
  | 3, 10 => 0x8c012536f2542280495fa890089412575e210220f49492a4aa8801b7b6f6d562004949280008800000000001dffffbff7fff
  | 3, 11 => 0x8f41257ff25423d0495b680008f41205b525423d0001fc09008f410479c21023d024b2412058f40004900002350495dfc950
  | 3, 12 => 0xdfeb6d7ff27c377adb497c0f0bfd52ffff257eef54bfb6800faf5527fff257e3df495ffedfa8f41b7fff6d563d0495ffc950
  | 3, 13 => 0x9883af24a40123d8e95fff9d08f63257ffa7423d469dfff95c8f51257ffa5623d069dffd954ef4d75fff3dcfb835d6bac733
  | 3, 14 => 0x9fc3af7ff65527f0cb5ffc9509df3af77fe7726fcebdffb9cc99f3af75ee33267ccb596a08899f38e71ce33267c821042088
  | 3, 15 => 0xa801b7a4a48163d06d5ffff508f41257ffb5423d06d5ffdb509ff3af7ffe7727fccb5ffe9d89ff38e79ce3327fc821242088
  | 4, 0 => 0xaf5492ff0fc3ebd500124240aaf41b7fff6d56bd0495ffc950ae15b7feffd7ead56dfffbf4faa15b7feafc3ea8524bf83f0f
  | 4, 1 => 0xc803f524a4802ffdeffffffdfbbf7bfffeff3ee7ceffd7bacdb883bfa4a4816bd56dfffff5faf55b7ffffd7ebd5495ffed5a
  | 4, 2 => 0xcf6bf57ffffc33dad95ffedf0cf6bf05b5ffc33da9012424a0cf43f57ff6d433d0d95ffc950cc2bf536fffc330afc0497ff0
  | 4, 3 => 0xf882480000003bdffdfffffffef7f657ffb7ebb0afdedbfff5dffbff7fffff377effddffffcdcabff36fffd367cffdd7bacc
  | 4, 4 => 0xf883ffb6f6d57e20ffe929205f883ffa4a4817e20db4928000f883f80004803e20b6a901205f883ce2084013e20920494950
  | 4, 5 => 0xf893fff4ae837e24fff92b20dfe8fffaeb5cdffa39e638c733fdebffa5f4bd7f2affe93d2f5fbd7ffeda483fe2fffe92b6af
  | 4, 6 => 0xf9f3ffe5aca37e7cf39c738ccf9f2484108223e70fffd79a45f9c3ffe5a4817e28ffed3bac5f8a3ffa4aca17e20ffed39a45
  | 4, 7 => 0xfa96dafe0fc3fea592120240afa83fffea6c17ea0fffb29205f883ffb6afc17e20ffe92b605f883ffb6a6c17e7cfffd7bacd
  | 4, 8 => 0xfcab6d36fb7c3f2afe0497ff0fcaa480009283f20ffedbdb55fc83ffa4a4817efdfffffbfcffa97fffeafc3fea5fffb2b60f
  | 4, 9 => 0xffffffedadabffafffffbfffffebfffecadabff7efffdffffdfdfbffe5adab7f2affedbfff5fcabffb6fffd7f2affe92b6a5
  | 4, 10 => 0xfffe4849092abffaffffffff5ffd7ffffffd7fffcffffffbddffc3fffff6d57ff0fffb69205ffc36d7ff2543ff0921240000
  | 4, 11 => 0xffff48594b3abfffb29e43caefffeca690d2bbfff9e73ce7bbffff6d49f93ebfff93fb6a4affffedac90dabffff9216d6dfa
  | 4, 12 => 0xfffed85b0feabfffb612436aafffe485b0b6abffff39e73ceeffffce698d2bbfffd31e72ceaffff4c69892abffff21653cea
  | 4, 13 => 0xfffff8490daabfffda16d6dfaffff6849092abffff7bff3feffffedaff0febffffb6bb436affffe487f0b6abfff921b424aa
  | 4, 14 => 0xffffffedadabfffffbdfffdfeffff6d7ffb7ebfffdb5ffedfaffff6d6da92abffffebfd7ffffffffe7bdfffbffffe16d7ffa
  | 4, 15 => 0x3ffffffffffffffffffffffffffffffffebfaffffffffdefbbfffffffb6b6affffffd7ffffebffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 639 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 639 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 15 624 = true)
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
private theorem wjoin_576_639 : ∀ i, 576 ≤ i → i < 639 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_639 : ∀ i, 384 ≤ i → i < 639 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_639
private theorem wjoin_0_639 : ∀ i, 0 ≤ i → i < 639 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_639
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 639 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_639 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 639 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 5 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := z4_b0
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
private theorem z5_c4 : span (Z 5) 20 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 148 → Z 5 i = true := span_ok z5_c4
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 148 → Z 5 i = true := range_split z5_m1_0 z5_b4
private theorem z5 : ∀ i, 0 ≤ i → i < 148 → Z 5 i = true := z5_m2_0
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
private theorem z6_c39 : span (Z 6) 31 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1279 → Z 6 i = true := span_ok z6_c39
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
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1279 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1279 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1279 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1279 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1279 → Z 6 i = true := z6_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446461486332964864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446461486332964864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446461486332964864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_113585__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (12 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_113585__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446461486332964864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446461486332964864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_113585__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_113585__k11

theorem PEqualNP.Outside.V_meta_113585__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154103924106666618568205322420224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113585__k11.Seven.upper, PEqualNP.Outside.V_meta_113585__k11.Seven.lower⟩
