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

namespace PEqualNP.Outside.V_meta_110373__k11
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
def goal_63 : Nat := 0xfffffefefffcf800fffffefefffcf800fffffefefffcf800fffffefefffcf800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (16, 18), (16, 20), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (32, 33), (32, 34), (32, 36), (32, 48), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 16, 16, 16, 16, 17, 17, 17, 17, 32, 32, 32, 32, 40, 40, 40, 40]
def r2sG : List Nat := [33, 18, 34, 11, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 24, 11, 13, 25, 41, 11, 14, 26, 42, 18, 20, 24, 48, 19, 21, 25, 49, 33, 34, 36, 48, 41, 42, 44, 56]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [10067573345057, 9968737326104, 18735320015378, 7868667466788, 44010816672780, 9968737717016, 18863614993456, 18734765511192, 7726766760225, 7868666487074, 18722436686868, 44023567354658, 44054153015344, 44053597786648, 9925956211723, 9925956802572, 11034444312587, 11034443653387, 7735522103819, 11068802609170, 18721932448276, 7868548653348, 11025467578380, 44010699885616, 7868533247012, 7868531876130, 18721915603988, 7735524463628, 11025467578379]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 508
  | 6 => 1835
  | 7 => 1002
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd9493a85
  | 4, 0 => 0xe3cef38ed7947785d6b2df56d5d9933daf59f2429c596fcb6572bc1552af168b343088782973aef506fb5ebb014a96e5
  | 5, 0 => 0x1c5a0d9c1bb3b8d21b24eab11b1d1efc1adb0af21a85aaba19c7952519be633c19a745ef197435721795978817839182174996ee1711577c16df258c1645652215caaa6215801c7a14bcbe9514064c9913dc0e9912b6d5f2122ea075110c81bc10a905291072abaa105b3d3c0fdfbf430fb098780f9a9b160e2457b00d530ccc0d2184d80d1b3ecf0c0502460bbcbba10b206bb90b1ca1610a5411670a35e76f09bf2be709b8b9b6093e109008bbb60c08282ddb07d65d6607c0a7cf074d3b480653204a0588b09705487f550524cb0404b0ea18046fbdb1038bb77303796e8f0300865902923af00245b7a70208b0e300da57b70065d7f80025200a00191b7e
  | 5, 1 => 0x3e400e993dc3838a3d152c4b3d12534b3cb17c243a91d487393a2d1338bead0938ba38d0389811ca385752f33838a92b37d452e0370def8736d0fc02354c0f59353aa89b347a71ec3365aa7632eb0e90326c67d431f33ef931caf74031bcd8622fc866542f927d0e2f196c1e2e4964322deff8082b7abd7b2b718e242a7c969e2a61d242297dd494295e078a2882f15b2882285027f19c1b27d74021278f2007275036c125fe81c325bb779d259c2a8e257edb3a24775dce23df0e8b23ab1b1c2393acae2355003722c03b032172b569217134c021353584210111c120e001921fcacef91f8eb80a1f7899361f44884e1f139f521f1176431ee1048f1cf12928
  | 5, 2 => 0x5e7c4aec5e5e7aee5e56b7345d9ff92d5d810bf85d0105745cfa93435c9a741c5b20c7135a6a6e37599af03357f2c3a557bccbeb577cd8bc56217bb755fd3b79559e1a2a55814d8255488c67540fa94b52ec5fb552ddbb3c52d94765521f259f515079bc5136d058512e625350c16c7350a9d2b6505542555018e9c94fe9295e4fa380e84f29cdb14dc4770f4d27ef454d18d20b4c0a7d254bc625bc4bb6d0324ac018ca4a72788b48ea7d82486875044828d31f4770f2ed4637c3ad4620553f44f547d444ed509544eb19f144599ffc43fddd51434fc849431ea82c4226dcdc419fd8d0408c7b5c401bf17b3ff918bb3fa0d7f33f81e15a3f7dd1b93f1829b6
  | 5, 3 => 0x7b1162ab7ac4b92d79f16b8d78b615c277fe660177bed80c76fa51f07659f05b7652dfce75f5113b75c9ca98759099ad757002177565eff675305a85751c34cc750d6c9d74451508740f3cfe73a65bbf72784c56726a278872558f15723493aa71961d8c7139ceda70101ca8700d18096fceaa236fac6ae66f9be7296f4f63e06e40e1936d8b0a1a6d5a98666c3a2ddc6bf9c1306b2997a569dda6b569873eaf688ae8a6685f2ea4678b5f736781f06566c422b2669c8a4d664be881660f2b5f6558b963650a376f6468d74264220e7c632b9d7362f7ecd762dc74a362531cc861ef5f476174c6ce6132a06c608dd80a6081fb155ff1cbad5fd9e9c25ee81a29
  | 5, 4 => 0x9c02e7819bbb1c439b567b289aa4accb9a519cc79a0efb2899fe4d2099f6a41098e9c883978b25a2978642d79737ae599735983b969387219644dc60961cac6b9613fade9610ef9095d02e2093e192749364adc8935ead83933a69fc92e2b18092b94ea0925f668f91f225b1911578899100109a905eac70905cb8508fe9e4878fc394278f50cdb08df39f5e8de3a0ef8de25d3f8c54094c8c3d17618bc644d08aecc13b8a9ca6af89b36533899d165b8957283d8905837288c2368987def6e487d90bee87bb679c869a8cae8616ff1b85b0bbc8854a8fd98456606d8389c1d7825b45ab820c3d6c81ceca12806037cf7fba8d6d7e0612dc7cb5759d7b2cee8d
  | 5, 5 => 0xbff2d8efbfe51e66bfaac3d9bf7a3732be99a0debe72e73fbd4327cabc83f5cebb984833bb17ce42baef854cbace2348ba6f542cb7d063b9b67c2e32b64c508ab5847601b4c57c58b3cc613bb2dd0d99b24baf4cb206a5c8b1fa8e92b0b68054b076a921b055122ab01de4b4af500badaefb8eecae725cceae5ba9deab732be0ab6221a3ab3f1031ab27c0bea94ac580a905a175a84ab352a8215a48a7fb1feca77b858ea6df28d4a6bb0a37a6834f7ca62e3942a50add1fa4b1a582a48ad287a4703be0a2893d22a21a05c8a17cd8b6a172eaf2a0bb1f1da0992796a093e78ca07cf55ea07ab2719f59450e9f50d3879e10bf209e044fdb9de2462a9da1d97e
  | 5, 6 => 0xe118e937e0e58669e0decc6fe0a89bfbe05f4c46dfaf5b8ddf7a13bbdf39a70fdec61852de833513dcc282c7dc4d3967db8daa81db0440bdd99bf005d82cf90ad7a8bd21d7996a11d784edecd769ce4bd5fdc9f7d5e5f376d5ddc246d5288a90d51a18d7d40d697dd302f7ead278efd3d1fb8fcccfcf1c63cef8c77cce779551ce234197cd1258f1cc0c16e3cb4bdb2acaf38a42ca346b0fc8c74b52c8b33b84c88e4fd3c780be11c751168bc65765aac5e16257c5505b79c53f153ac515e5b3c5153fa3c50eb80fc4a36d62c4777d2ec45106bcc39995afc3870074c34953acc3158424c2ed5bf0c1fac2bcc1e5ed9fc15fb63dc1131754c00fb163bff60bee
  | 5, 7 => 0xff83a14dfe9ce664fe0dc089fd68dc4efcebf0a5fcbe428afcb74de9fca74fd1fc7d9276faa65650fa839bbaf8f25d3cf8844c2ff67bb3fdf5e00c25f5a671b1f478dc3ef3a2db0af36f67e8f2f2f485f2f2dc26f2e1a475f2db0d1df2cf4580f2b0ca33f1daad20f1377f62f0b2bbacf07e4026ef84dcbdef34b2f4eef44648ee5ff21eedf6f04eedd658b8eb094e67eaa69d77ea60134eea0121c3e9c461c9e9b38133e94c8747e93ddfd0e8edf69be8605f1be7cbbdcbe7635c5ae727e803e6851416e651766ae646d759e533ff3ee50c95cde4943ca2e3ef20d7e314a647e2df7d25e25e344be20c8f57e1528627
  | 6, 0 => 0x9229f6d08fec1b208d010fd088fc13e088f75dc08896db00885999c087600ac0864c5f20846951a076544d3073d06f207034b7f06fc084b06c73e9906ac1f1606aa428206a973f70659872906103d5e05d132ca053c454504c24e3a04acf974045dd3cc045a31c5041fddb2041ed5b40413870c040f9ee503f7a40b03e63308039424b8038203d60352198903347537032c26c1030645f902e750dd02dbb6f002c7c3f70291f596028e06ff0276de4e025e50840220690c01f6967501d1a7a201cfc985019f5d2001915bcb015e878b01050fb401016d0600f342c900d3b8d000d2cec2009da5a0007a657e006e7ed50065c52e0050767f0044de7a003333de
  | 6, 1 => 0x12e4520812ab092012a64a8c125c166f12529928124660d81238fa5011647fb010f0018d10e9b9e910d8d95310c1541c10b4450410b0d6d4108d6dfb10583fa81045747f10398f910fdfbf430fce385e0f7fb1420f6adb3d0f3e842d0f25e6780f1d4f220ebc62820e7a64700e7613eb0e715a300e62efad0e38b01a0e1623980dff27980dd920b80d8c2bd40d8980780d5989820d4965320d3b0df90d1c1bd70d17f3f90ce0e7820ccb70b00cc80a0a0cb26ec30c41fd140c2638f20bed97cd0bbcbba10b3bc1bf0b3908650b38ebe60b15acf40b000fcd0af843b20a9ed4870a857b820a450ed2099efa9309643866095cae8a094735c209447f5109308a85
  | 6, 2 => 0x1b69c04a1b2ebe321b235f321af864b31ab036231a85aaba1a7543dd1a3bbaf119ffae0b19dd435619a1ae541980755219801457197777e0195fdac9191cdc0d18f7901a18dca3b618cdf4fa18a57000184038d5183b6e9417febdff17b91ff317b577ad17b3f31117a4fc3a178dd166177c844017616bc0172c9edc16e7c4d316c82cb916b44192169a44a5168abb4f1642b0ca161426621602441e15edf08215caaa6215c7d8c515a624c2158a01791575aca9152f5ae51504032d14d9ca7014b67c2e149c5354147ca2171478c2a51456a98c144353ac1440bb0013f3071713ba07fc13a0d241134dc8f613416f15133ebc01131c056e131023e8130cc59b
  | 6, 3 => 0x23d9172123c5874923ad9a9323a8f4ed239a67e32393acae23844d18235f7753233463e3232a4e3122e474b7227d76022253b8b0223f0fc42226ea7e221b509122094a8b21f09a2a21ad4121219710852164de952110e642210d76f620ee334f20aaa0c6209e212c2087576820864cb12080c80320548b492050636b2012dee1200ac8892003e0222001fb171fee675a1fea49071faaa9621fa9db7a1f84781b1f01a0ae1eac8e6b1ea91a451e647e261e61c7a21e30b3241e2da6641e19118e1de9dcf51d63c19f1d5b138f1d3d16731d25ea6d1cf240c91cf129281cab25791c7200081c6c83e91c616cc91c6133741c5e45b51c37c9811c1b380d1be83bb8
  | 6, 4 => 0x2e1e3c662df5eb342dd769772dd3b0c72d4998e92d15b2c82d06d4eb2cce854d2ca2a8022c6fcbe02c1706cb2bc607db2ba593ef2b68c1e62b51c90e2b2d316e2b1a8a432b0586a02ae09e972abb43152a9e4c0a2a5e4fbe2a5da1ce2a14711329e98c4a29b87caa29972f4c2988b0dc297dd494293ab3902938c7a729136dc028de943428bcc3b128b2c6c828a600a228752437279cba0a279b6b96275036c1271c0af926fc390b26d00eb3269c4776264d853d263971db262c23dc25eff22c25bcaa4925aaa3ba259485e125826ef32560c3fb254a09ad252f14f324f23b82247d35e924775dce24441c45243c1e89243361de242390d32418bf8f241148c5
  | 6, 5 => 0x36dce18836c3ffbe36ba137536a75b373687f2d8367ff6ad3649c6393600768435bd60913575707e3553c003355085cb353ea5f8350a92f034c87da2344a042034477e94343038db33c55c8d33b1403633a554dc339ae0f83386b12333452b7a3334e2be33292e07331d4d4f331a168c32ac1c6f329c6b2f325f99263214d910321213ce31fe0d0531f93b9e31f27f7e31e189b731d5efca3198182a31445117312ed4bf3124982130f79f5330f26b6130cf848730cbe07c30ca8a8030a56afb3093d18330843acc306914e63058c065304082692fe1f9f12fc322622fa75e402f927d0e2f86c0332f3f17542f085c782e672da42e5ce8c32e488faa2e30d425
  | 6, 6 => 0x3f4d2ac13f349da03edf0a0e3e8a38803e66698b3e5889e93e2197f13e1787fc3defaab53d988b833d6d21923d5eb52e3d5e68a43d36f8e03d192f863d0964093d03bb063d0139a53ce827fd3ce31c9c3cd2fbdf3cc863823ca6a8643c9b23ae3c998df33c8c569c3c8c24ef3c56390a3c42916b3c32255f3bebdee63b9222443b4da7f03b3a45413b1828e53ae911df3ae7d0a73ad5297c3ad0183e3aa80e653a3ec4f93a3566e03a14cbfd39efcfc439c3d618399c0a6d3983696c396315143957f20f39506fb63908b1e038a0cef33899336d3882791f38518c2f383c03dd381b167137d9a93537b7b63c37866f113763829b37334e0e372dd58e372947ae
  | 6, 7 => 0x4827a5e4481eb31148092e6f47e41fba47a1e32f4768e364476695b34737352d4736f6234705726646b58931469df156466710ac4656d15945e570f145c0774645728613456a0da94566d901455665ca454a8f0c45178d90450e5f3c44f547d44471ded44461a85d444ca6ac4419090044011c5c43ce69ec43bb798643a44fc6438696ef437d7be6435bf6eb433b7a234337495742f869cc42dd0bfc429088b342781aab4243662042266d554209a8fe41e9a8c4419aab8e417e354b4158260c4156b50b411f3911411328b240e4399240dc38dd40bd5bb540bba6ab40a70fbb40998d923ff325563fc061a43fa6ae2d3f8552203f6dc2573f6d5bb43f658c07
  | 6, 8 => 0x51d53b5d51c8501851c3ae41518c9852516633be51554ac75103d4a450f3d63550f19bae50d2440450bd7cb650a658f4509c294e5096d81650800a0a4fa8ae874fa780704fa25b594f845e224f7b00dd4f7339c94f73099e4f6cd6a04f6ba8b54f4d4ca74f32cd1d4ef6351e4edf59054ed554144e5e34974e11a42f4dddbd3a4dd581524d9404604d6d785c4d5425494d4ed8184ce105324cbbd8de4c41a5474c1e72c64bc75c214b8ffcad4b86fea84b6b3cc54b6a24814b68b6144b1234654aef72714ae52d904a923ef74a5bf5944a3793cc4a079a6349d4a19249aa6efd499de2bf491d449549109226490a157348dc2ce34897442c4866a60f483abf19
  | 6, 9 => 0x5a9fccc95a82c9205a7fbe6f5a6ee2675a6d8e545a45250c599f16e6598f40cb5979cd845948ee2a592ce1b1592bda1e591381dd5849a2f057e6e1e557e0689457ada84e579e8b145782090f577fa7ce57701574573a40b356d28a0656bf066156b8adc2569dbf215672e7af564bdec556301aa355d8b48355d3cf2355d024dc55b48776557ba261556992af5545d1d35521783a550abdec54d31b0054d02ab75485cacc546e32485448f6175415a57f53f1397c53d9e845539b2a7153624b25530dcc5552f0d9d752e5fe1d52d9476552d83cd952c2bfe952bd9d575295d8ff5290449e5280ec5e5205b3f851fe055951fdb54b51e7ed3f51dc04d051d9883e
  | 6, 10 => 0x646c64876467845964506ced643ccbf9641ab2e06403955063c441aa63a95cdc6354f8426344cb6662fb132762d7517862d0424562ab791062900cb262787cae626c9aee6269df1162697a54625cb88c6216db626196a409615ffae861313ef8612d94b760ccd6ee60bdcb9f6059cd866023d333601c48fc600d4a3d5ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965fa652865f98a71c5f83559f5f634dc05f6056255f5e014b5f3efd5b5eaeb2225e9562545e5dcc0f5e1deb845deb3b935dc0b3195d61d20d5d2a777a5d26f1e35d06d9565caa90a75c22b63d5be77e025b8cab0a5b6021595b419de15b2f8bbf5b2f67305b25dbfe5b0f21b05abdb0d1
  | 6, 11 => 0x6db1567c6da0bd8b6d622dac6d5a98666d36c1c66d1f1ce36c9066906c6352d66c5fd26a6c1e5d556c0345aa6bdd55766b829f8a6b50fa1b6b1391136b0ef0bb6af087916aed17256ae811116ae617c06ae2d1656aafcc266a937e0a6a7784b669eb9c1569e439ed699eb8cf69441dab690203f568f336c768e7fe4f68e433f768d60ea468c86fd568bc4c5e6806c501679b07cd6786be7d67804c4c677550d36734e0a4672575146705a326667a2cdf664c1a9c6632b3ca662e14cb662d86e8660f2b5f65c3b99765a6801c65a589626581a1616564cbee6558b96365342028652973c36518378f6514c2c464e0059964cf16496498cad7648dba396486675a
  | 6, 12 => 0x767f7a39766b6d2c76603bd6761b0bdd76178598760d33a87609313775dda1ad75c9ca9875c9bd8f75b1bfe57573f641756cde63755d2a1e755be492750ac3d8750a9f4874c11024749da263745b56d6740cf7b8737be103734368da732380a772e4e7ad72b5b2607284512b7237ac4e722597be7207a96e7206a3bd71eaf3d271df59e571acee28718a554a715b5fcd71406e98711e8dc470d54a9770be493a7094e4687094df4c70622a80701b844b6ff6330b6fde726c6fc9baf06fbb97076f9c06236f8047b06f48816f6f0680f26eee904b6ea7c7856ea524106e75901b6e7097bf6e67fb316e67d6a26e6652de6def9f8d6ddd8f946ddd1ae26dd160f7
  | 6, 13 => 0x7f9325a67f33bddd7f0bc3167eff31c87e20f2177e14bd517de4a6ad7de025977dce46727d92c6597d36d36a7d24f7ed7d2293997cef36237ca897257ca64ce07c7ba70d7c6a5f7b7c696c817c1be95c7beb928d7bbda2687bb7e7647bb4f0b37ba42f887b86494d7af13ac27ae098ff7ac4318f7ac23f487a3223ef7a2e81887a2ddffc7a21a0327a0d9b967a0a3ac479fd4a7279d51ce979cbbf4879c8215079baccb27995a4537981b3dc791436eb79134aa078ef740f78eaae9c78e44bd178c8c11178a29d88788e6d497875334a78456df87810c32377c9e2ae77ab4a157785fd28775fc391773177ad7730f7cf771adf507713dfa7770b906e76bfe6e5
  | 6, 14 => 0x87516d7e87409c618733c817871a62ca86f4177c86ee53f286a9da7986707ac7863c4b938638587285f987dc85d58be585b2a79685add12885a6dfa285a0a7a985972e5d8587a68e857d16f8853821a18517c95784f622e584bd147584b5e4a384a4658f84941dc184878b188474fd3c8473b7e4846abfbb84632c0e845e68fa8427d92284234c9a83e6059783d2338383cd53da83b2c97183441bde833ea17782e5648582baf91f82b6320b82b5cbb582b1dc98823ef06481f8d22381e036f78189933781831c85811c92cd8115ff0681029ce380fcb35080d92cfd80c29688808bda1d8082700e804f83a1803226f5802683fb800ed15f7fd69ac67fb6138e
  | 6, 15 => 0x90b1467790571a8c904594939032fec590057e1c9000bee28fd048e28f846af88f5b1dec8f3ea2128f3df72d8f2c0d788f2031308f1b5b5b8ef934e88eee96fb8ee7445a8ebfe1518e5fd7478e13a5858e03bf888defd2ca8db529bc8d72c0518d50bbf48d1d29358cf9fc748ce0feb48cc53a928c91f6758c66b7398c22ca0a8bcca44d8b9b4e4b8b7b6bd98b6b33ab8b4211188b1eb0628af03ffe8a90f3578a59a5c48a3578b78a27aab289e2b31789b7e9ab89b3d9188921a23c88d2eac988cc1a6788a54dd588659a438847cad28844293487dc393387be881287b7621e87b277288799548b878ebd96878245b7876e5c8d87613c02875c9fc48751f4ce
  | 6, 16 => 0x99e249eb99d686b999d51c76996f2f4d9941429c993d5a91992e5bd29919bc1898d627559868164898594b849845e7359838bfd6982a4e1d97eb23e59796d86c9791d83897620dce975b2ed4974135d9973574c89728d2d09716d45f9710d803970528f3969ade58967d50c89629fe6695eac1909569885d956870619545b3bd952d84f895284da59526b554949861fc94651254945f04c8945ed843944c28d993e0a13b93a3241d938889679387f313936636a1932a29bb92f8097f92e3794a92c6568292c2a4899294944c928de85092443288923b4d439223c7119206d98e91f225b191d02bb99193c3f39187ca979171fda3913376dd90f4a3c290dff35d
  | 6, 17 => 0xa34c049aa2f7c798a2d337a6a2b4e32ba2893d22a2822732a2760509a2090fe4a1bb5144a1a00e24a14033bda138dcc6a137a7d3a137312ea116c3ada0e6adc7a0c89a53a055e729a05598a7a04686a99fc4c4d59f90bdbe9f6cb7db9f676b669f5d440c9f5933989f550afc9f15bd259f1280a39ec735319eb5cfe19eaceaa39e7a808a9e687bc49e1faa109de4668c9dc0ab519dc023059db01bae9d7d37fe9d7428089d704a089d6fc8f59d686a899d5ddd8e9d0188169cd7c86e9ccb56669c97162c9c64f7779c3e1d799be5e6819b85c9a39b6083609b50b54e9b362e0c9b0878569af2fc579af1a6d19aafbc649aa936e49a6f9d909a494d309a158922
  | 6, 18 => 0xab68eedfab6263abab40d826ab3a9b2aab31f666ab2d3a89ab19a095ab0c0567ab006b7aaaef81dbaad92bafaabbbd70aa9e0b5faa5c37d4aa0c4fd3a9f65c2ca9f38682a9d900c1a9c271cda9b0d389a9728335a910634ea88be59ca88a08e4a8860ce2a83a0b21a812846aa7a471e8a791a954a7876473a7402b2ea73a148fa719dc19a71550b8a70e1893a6fe2c77a6d91a4fa6cf8c91a688a08aa68794fea659fc6ba640d54ca6402e78a636f103a60e9a5ba5dc3431a5acfa66a55a74b0a533cea9a52d92a2a4d755d0a4cb98f5a494b431a48ad287a46cdf88a4647e00a4291e7da42185e1a3d3b762a3a2a797a36f818ca365d58ea3641a9ba34e9104
  | 6, 19 => 0xb4d0db19b4c57c58b429f758b41f1d39b4124c57b3ffa52cb38e569bb33def08b33b6ccfb2e55436b2d771ebb2bf1c7bb2ac420db2a22fb2b280d8f5b2295eb9b1eec4f9b1d533d4b1c3af1db1acf4cfb18b9d34b184f7d2b17ffef1b1702764b13bb3ffb1072594b0ea5dc2b0b3f24bb0a4597bb09e4e83b0651da6b04949e8b02b4f8bb01037e0b00776ebb0073a8eafe7dc87af8f5173aeffabe2aef5f4e9aee7049faede8f7faebf4213ae7e3bb3ae71654cae208999ade5756fadd15b64ad6b137ead66d2ccad5e3b4dad0ef62bacf202e9accb79afacc5852facaad9c6ac905595ac44923cac3dd80eabe6bf91abb268eeaba6a522aba085baab8c09a5
  | 6, 20 => 0xbfd040cabfcef5f8bf818b26bf2582a5befa3302bef7e71bbea15e51be934fb4be521a44be4b8b82be4b7f02be38daecbd9f050dbd83b7bbbd62c6a2bd50df20bd1e8435bcbad3a3bc6ef27cbc51f8d3bc4af4cebc3dd7b5bc155405bc03baedbbb55b86bb9e01f2bb678bc3bb1d02e4baf6df54bae1668cbaa96c26ba76dc02ba2380fdb9f80dc2b9e5d7d3b9740067b8d98466b8b6a6f7b8ad7f39b8991715b88b60e6b8749894b82568bab80183a2b7ed4b8fb7e9bb8ab7daa464b7d870d8b7cd23a3b755253db74203acb6f90bc9b6e20e49b6149ba4b60a8fb4b6043ba0b5ae747bb5ad79c7b5960b0eb587f407b51e363cb5058be7b4f3c0b6b4d3b8d7
  | 6, 21 => 0xc8e55ee7c8d6c0e0c8ce6585c8c0480dc88cb24ac861adecc857506ec83637e1c828ca87c81f4512c800e6b7c7f0881dc7c2dff7c7b194f6c7838ac0c71c2625c709aed7c6afe9e5c65fd4c7c65e3ff9c64db234c61e013cc606effbc5974038c5938cacc5769d1cc54c2219c548ee76c53f153ac53a2607c4f08e1ec4cb4fdac4bf4ebec4bce472c48f42f4c4573584c444b9b7c3d6bdf5c3d57869c396b020c3870074c386462ec2eedc89c2e24138c2d4eaadc290f99bc288d0d5c1e9a112c1c6e78bc19962dac183ea12c119f219c107291bc0d262bac0bf7f6dc0a3bb4bc05ef8b4c059da27c058edbcc00fb163c009e08fc003e921bffc5d1abffae932
  | 6, 22 => 0xcf86958bcf7e45bacf764727cf5833fccf3c2a5fcf257720cefd3637cefc70a2cec92872ceb1a386cea0ddaece97dc3dce7d85b8ce5ac5afce2d2e4bce0cb97dce0ad32ccdfd96b0cdcf0cb5cdbf8c0bcd991f3bcd98333acd380d04ccf8ec87ccde465accc8eefccc9b7c2ecc807bc5cc5fb16fcc3a7a0ecc36a24ccbf93cb1cbd6fda2cbc2271acba52834cb8a1c1fcb861a34cb6d6a53cb3a35afcb386321cb31c3ebcb222afccb112c55cac03323cabd5f0acaa561f7ca93750bca7fc677ca6ad76fca317b3bca1a7dbbc9ed3531c9dda500c9d7e03fc9c6a4fec9c153c6c9b252a3c9b0673cc99bd175c9973af8c9189a62c91682c8c90bced1c8f46d55
  | 6, 23 => 0xd7b0afd5d7a547b1d7884408d7806947d775e161d6e942bbd6abc5cad694bbb3d64774e7d6306b5ad62dfe99d6265c0cd61aff2cd608516dd5f2bbd5d5c70b38d5b9ce07d597b4eed5620d4dd5218509d4fd6b31d48eede0d46c1991d4686ee3d4599209d4556870d4062cb0d3dd6a0ad3ca4879d3b30d2cd3988779d3915d2ed36e291dd36b7282d3011eefd2ed4bbbd2ce36d3d2b9bc7bd2ae189fd2a19f05d29ce071d28779c3d27b0670d2534c70d2310cefd1d895e8d1d6cf94d1a36cc6d17c0583d1348cf6d123383dd0fec72ed0ef8261d0dd1eb3d069b8bfd04720a3d046bf35d031ba1ed01d21abd0169b68cfd61482cfb71f4dcfb5886bcf9b9ebc
  | 6, 24 => 0xe0580566e03dd0ede0015e6edfe354ecdfb2d70adf6a42e2df5a1cf0df580298df3a4f4ddf31e557df1f2740df0a453fdea7ffaede83eaa5ddee4a8cddecb329dde681ddddb835e9dd88b0f3dd7a362cdd793310dd2e1100dce21ef4dce13289dcde9eaedc8c2deedc8148d5dc711ea0dc68c8a8dc404a56dc331ca6dbd7834adbd5f4c0dac11fb9da59cc34da54d56cda45ffc3da35f109da23c0eeda14e222d9fc28ebd9ebb406d9984439d960ce75d95670aed8f6c28dd8e4a7ffd8da3da0d8d3399bd8b54c6dd8af0c8ed8a27722d8997d34d88dc970d884918bd86e62a1d8567adcd84718c9d83b1d0cd801cf71d7ecf578d7d8b0b6d7b29005d7b1e63c
  | 6, 25 => 0xe945fffbe908ee1ce8e2d05ee8ac5fd4e8643945e7eb92a8e7aa6fc9e7934fefe7879311e77744a5e7635c5ae754bd06e74fbb2ce71ebad3e6dc491ce6b9c008e6a3e1f4e689cb6ce6636686e613638ae5d07049e5c296c6e598f35be58a4e1ae564be65e546899ce533ff3ee50916fee507d126e5004e88e47030dae4109370e3c75c06e3a619cfe39f8ad2e367f5e0e33301d0e328c856e31fc00be3120e08e2fafe00e2e12118e2babcede29091b2e28b9622e25fbd7fe257233ae2524ca5e235a5a9e22e762ae21c3aa4e20aa6f5e1f565bfe1df2c8ee1c8b963e1933521e14a12a0e11ef245e1091038e1077c27e106812ce0dc7398e0c5837de05f02c2
  | 6, 26 => 0xf0e30667f0defd91f0d72f73f0cc9062f0c12065f07894a5f037184ef02f1c02f026f925f019a1fbefeea7d8efeca372efcc3f19efbb2d48efb9b847ef9df425ef924ed6ef49e57aef34b2f4eef44648eec7a330eec62f2ceec1b166ee9e71f1ee9607f2ee69d441ee4a5c47ee3f258fee16c4b0ee086729edaed38ded9a5f50ed65362eed4fa638ed186046ecf0a546ece57c22ece3ed54ecbe23ccec993de7ec6e3cd0ec5b95a5ec2b8227ebedbbdfebe02e10ebc46f2ceba9efd5eb856dbeeb763bedeb735b7feb6d7619eb485ef3eb418217eb2e5504eae10b50ea94fe4aea715d8cea208e79ea08e548e9ffccc4e9eff5dce9bf6018e98dd766e982bcb2
  | 6, 27 => 0xfa2bfcc5fa11661efa0a95c6fa03a8adf9e45b5af9ba6bfdf979ff51f94e87f4f8ce71c0f821d21ff7e8d76ff7d68dbef7d3b196f7759eb3f74b6dc7f71b9671f71b773df719df12f6f17fddf6d32e34f6846db8f6561caff639a125f61e1f9cf61e05bff60fd4b0f60545d0f5deb57bf582fd0ff55a79e4f5392904f52c5680f5170febf503743ff50128d5f4fd2ad1f48d1ed8f486daccf4336173f4289207f3fdc3b5f3dafe7ff3c398d9f397c0b6f38dfe05f38566fef373afa4f32330cff2ef1263f2ecd598f2cf4580f2a9ca3cf2a62dacf2a2b254f219efbff202efb8f1e91563f1c8d2f0f16f0b5cf159a589f123be55f118a607f109a748f0e90fb2
  | 6, 28 => 0xffef6679ffe9bb3bffe1985effbed04cff982a3aff6cf4caff63f199ff62afe9ff549f7cff446b4cfee8feb7fed977edfebdea76fe80ce65fe424507fe3526a8fe1b79eefe08e54afddea7e5fdc28486fd54fe89fd0636a6fcf7cf8afcebf0a5fce9afccfccb5bb4fcbd4fc5fc9d3e49fc606629fc58d23efc545ee9fc24eccafc194883fbe3193ffb7326b3fb696c14fb3bb51ffb30db26fb266cfffb0411dcfab00132fa4e3850fa407ab6
  | 7, 0 => 0x107e9cd91073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e9c72eb0e7f7e710e6bec110e239eb20df434990d8bff020d4d711c0cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f7073a15cb072cc772071e3dd906fc084b06edc88306ac1f16068b88000675dea206726a3205fd5b9805c16e280580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a45032f5274027df79d024753ff0238f22e01ffb6250143c50100fce9f100d2cec200bf5a2e00a9b6ee009da5a000472e2600276699
  | 7, 1 => 0x2050636b20426ff6203d2ca4203c839220349f492012dee12003e0221fe5ed231fd30aa21face0891e50d50c1e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1d2c03951cbeb3591ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3bbaf119ffae0b19421b8b18fbccf418b7c2af189b616718723762184038d517a1d4e016beacff16be2ba416a993be1660a9ab1614266215ecfb50157dfcbb14ba503714b33fef148099ea145da40e13d2224a13b45aae137a88fd1318f672127bddfb12718a3412518a1a11f189ee11cf33d111bc967a1162bb26112e3d68110e5d161109cf3b10ba07d310a735d61095f667108d6dfb
  | 7, 2 => 0x2d15b2c82cec9af42cc816092c90bb082c7a8afd2b832bec2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29c0cf4729a703d029999734293ab390293923462901c84528f9ea3a28de943428d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a8672777f9d2272b7689271c0af926e9630d269d98d6265444e025f1c52f25c8794d2597ea112527789824fc49b024de89592458c7552452cdc4243361de2427675d241d4e53241544ca241148c523625cbf233e2fb22286e154228477082264100421bd913e216e0155216351582151742e20c46e7420aaa0c6209774912061d50f
  | 7, 3 => 0x3e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d31d5783ce5522f3c87552c3c7b566a3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73ad5297c3aca590b3aa8c51f38ed93633899336d3882791f3800e7bd37f376e33728610b3726a6e335ee7aef35a0434c35847f2a3553c0033542839334ee3c5033cfe40333c0338b33ab47e9337bd49d331a168c32f0feb832dbd398328c7aad3237c45432300179322273133221249f31fb38f831e189b731d5efca31d4a15631b123d5317830773155c7bc30cbe07c30ad98653058c06530426352302f7f7030062a9b2ff722cb2f7ab1342f3f17542e672da42e5ce8c32e33539c2dd3b0c72da2f9af
  | 7, 4 => 0x4f7b00dd4eaf84f14e0334ef4e0075444dbd02604cf333df4ce293504cc2f0fc4cbbd8de4c7f67984c6f61cd4c2c42b44c06b8254baae61a4b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c490ff18948f3301948a89de648509f2348476cbe47cd49bb47b89e9c4783ed2a4769b00846e268c946aad186468a39f04650251245dd3277455ae285453eb0fa45315ed0450e5f3c443626984421c37643839dd5437ad2c4435117054318d0d442d74538425fb333425f623e423d6f4541d1bbf641b38e97416bc30e40cf7f4240cad1fc405b27603faa0f863f904bf93f594dd23f3fdaf63f1629953f08f0b43e3740d1
  | 7, 5 => 0x600317915fa7d13f5f634dc05f4553865ee98ae25ea5d7675e099f4d5df407db5d583a295d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c3e91185bfab1675b419de15acdc93c5ac0007d5a9fccc95a2630c3598f40cb598009fc592c740558f343c758c48c98584e7c465795b1c4577ec43256e5014556b6aa0b56a42bcf566162e9565c8c945637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753c9293d52d4c1bf5283cb5c51faf40951f3fa1b51940cc751554ac75153fc53513ad29950ce331750ce27db50c8629350b4682e5096d816507949fc506dc042505828d05040efe95004196a4fed3206
  | 7, 6 => 0x70008ce66fde726c6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36da6c4016d9d83796d7bfd536d2c97716d15c5bb6c83f5186c72d7106c1b06786bdd55766bd916aa6b528ff76b51130e6b50e7f46b39c3ea6ae617c06a7a24be6a108697698ccbd569312ed56903545568bfd64867e78b16679b07cd672bcafc6645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b5203965b1cc9d65440bea64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab7910626c9aee626b4c7a6222d9da61e3275261ae99546196a40961959945613ba4616104fc9760f571d260cdd88f608d6d446059882c6058469f603a407f
  | 7, 7 => 0x80e9279b80d92cfd80a0c4e6804f83a1804e352d800c08e37f29db1a7ed86a567ec4ae837e6f39f97e584d187e20f2177df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d97826769478247a4177c869c377bc7acf77a4d5ec7778a69a7733446677161f9976cdc7387652ad377634d98b75c9ca9875a50a60758f9198753e177d73c9d6b4734110bf7333f1ae72b5b2607220167d720dae277202970771c0409971819a92717442d67147ddb07094e468709395f4704d82d8
  | 7, 8 => 0x94bb31c0945f04c893dd017f93d864889387f3139306df019274261d922d4f2d9224dfdb904ea41b901a8c90900c538b8f8d1c798f2ae6e28ee8e5178dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8c1022408c0f4c408bbdd7668b5ee6068b5e8acf8af4ea4189b7e9ab899b077d89917c1f898ed1d7896d46be88a54dd58865dea0884a1a7e87d0b47b871cce66871a62ca868fea9e8654e00085a4aeb38583242f856bdd2585644ca0854f24588533794e851cbea08517c957850f19b084b43a9184a986b684941f5883cd53da83bb97e083b40fc983843cdf831a15d582859975823ef064823479d081e036f781c9af7b8191497781752d298115ff06
  | 7, 9 => 0xa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea1108747a0fedbeda05598a79fb13b5a9fa82ea49f58456f9f47bbb29f15bd259e7a808a9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d4c0f8b9cd7c86e9cd679fa9cc9eb919cb62c479ca69ca49c172ec79b13b0519afd85b69acb4d9c9ab8b7ce9a8677eb9a7eca5399eeea2499e249eb99cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff498995e8e98758bd3983672d69831b2f19796d86c9794ee85978f8c23977fb57d97457b5b9716e5d696d76d9f96a2744c960124e295ffd66e95fd810195a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9
  | 7, 10 => 0xb645ef01b6149ba4b5eea7e8b5ae747bb5183c56b511a1d5b4f3c0b6b43a8cbdb4368c92b41f1d39b3f83c3eb38e569bb32ec8b4b193d19cb151fdb6b0d55eebb01eb719b01037e0afa94676af969bdaaf2e2725aec04cbbaebe3915ae9f33ceae7dab5fadeb8e97adbee75dad8192d2ad78ba00ad0ef62bacfc9db3acfa5fb3ac25c72dabd1ce00abadfb45aba085baab280454ab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6e9585ba659fc6ba611b154a5bbe715a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa3ad0387a39ebac3a33b3f73a2daddbea2c412e4
  | 7, 11 => 0xc5475b0fc53ce369c4cc410ec4421c25c40e18f6c3f5a761c3d6bdf5c3c4d2fec32c5e84c3210f03c2605d6dc216fef1c200fca8c1eac250c1d46443c18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc058edbcc0579f48c003e921bfd79ce2bf8b44f0bf70b8b3bf569422bf1e0518be855e35be713df6be38daecbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba72233dba259ff4b9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7cd23a3b7760c77b7604e59b756617ab74b3e38b74203acb6c4d658b665dce9
  | 7, 12 => 0xd5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d3c8b82fd3915d2ed37a265ed3460116d2cbfd42d29d4c98d29ce071d2869fc0d24ada9dd1fce127d1f178f1d14559c6d04b8feecffc5625cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60cea4683ace5e7691ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cd5739facd44cd80cc576b08cbc63ce5cba5222acb9fab22cb685021cb54035dcb222afccb157577cafe545ccafd6bbdcaf3b50fcaae8294ca821623ca472c2aca3c7572ca317b3bc927175ac9202378c85a12cdc8261d77c7dc267fc74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c54ce7a6c54bd80d
  | 7, 13 => 0xe4a979f7e4716d0fe3b8f07de36a6108e344a98ee334c597e2fe9ca0e2dc33e5e27d7739e26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485dbe1470e65e117b3d2e1077c27e0015e6edf5125cddeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcb6c5f8dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dafbf2fedab80af6da86b7b4da3cd856da1fed82d9a4faf1d9a2ad71d9984439d95670aed94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed70322bed6abde67d62ae13dd608516dd6046ff9d5ca0780
  | 7, 14 => 0xf48b452bf36c26d6f2f22f37f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1e91563f1ca359af101ad9ef0e60ae7f0cdc61bf0c12065f050fcfcf03126f1f019a1fbf002dfd9efea776eefe7f471efb9b847efa6e514ef9df425ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edc85178ed80b709ed66da21ec993de7ec8750edebfb57f7ebedbbdfebdb381beae4bbcbeaddbe6feac18f0aeabc4b18e9c00856e9bd5441e942fe6fe909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e7934fefe766eb92e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e556502ce4bbaa12
  | 7, 15 => 0xffe9bb3bffbd0a64ff9b4bc7ff7b92f2ff63f199feae405dfea9ff6bfe80ce65fd54fe89fd53b015fd2be6b5fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fb30db26fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8f01c31f8e49492f8d00aecf7d55f41f78bea83f76d0a1af6e14eaef6a2d07af672b767f65560c0f62e76c6f61e05bff566c459f5013eedf50128d5
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285450e5f3c437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333ffff0000000033333333000000000fff0fff000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa0000000055555555
  | 0, 2 => 0x33330000333300000fff00000fff00000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f00000a0a00000a0a0000050500000505000000ff00ff00ff
  | 0, 3 => 0xcccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000ffff00005555000055550000333333333333000033330000ffff
  | 0, 4 => 0xffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000fafa0000fafa0000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc
  | 0, 5 => 0x33003300ff00ff0033003300330033000f0f0f000f0f0f000f00ff000f00ff000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 6 => 0xcc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa00555555005555550055005500ff00ff00550055005500550033333300333333003300ff003300ff
  | 0, 7 => 0xff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff000000ff000000f0f0f000f0f0f000f000f000f000f000cccccc00cccccc
  | 0, 8 => 0x30333330303333303030f0f03030f0f0303030333333333030303030f0f0f0f030303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff00
  | 0, 9 => 0x707070707070707055505550555055505055555050555550505050555555555050505050f0f0f0f050505050707070705050505050505050333033303330333
  | 0, 10 => 0xccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0000ffff00000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff000f000f000f000f00
  | 0, 12 => 0xfff0fff000000000fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 13 => 0x15151515151515151313131313131313115511551155115511115555111155551111111155555555111111113333333311111111111111110fff0fff0fff0fff
  | 0, 14 => 0x33003300330033003030f0f03030f0f030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222aaaaaaaa2222222222222222
  | 0, 15 => 0x33333333ffffffff33333333cccccccc3333333333333333333333330000000033330000ffff000033330000333300003300ff003300ff0033003300ff00ff00
  | 1, 0 => 0x3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333ffff000000003333cccc3333cccc
  | 1, 1 => 0x55005500ff00ff00550055005500550050505050f0f0f0f050505050505050504c4c4c4c4c4c4c4c44444444cccccccc44444444444444443f3f3f3f3f3f3f3f
  | 1, 2 => 0x5555555555ff55ff5555555555555555555555555555000055555555550055005555555544444444555555550000000055550000ffff00005555000055550000
  | 1, 3 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777
  | 1, 4 => 0x8888000088880000880088008800880080808080808080807777777777777777707070707070707066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 5 => 0xa000a000a000a00099999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888aaaa8888aaaa88888888888888888888888800000000
  | 1, 6 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000
  | 1, 7 => 0xaaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00aa00aa00
  | 1, 8 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa000000000000
  | 1, 9 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa0000aaaa
  | 1, 10 => 0xaaaaaaaabbbbbbbbaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88
  | 1, 11 => 0xaafaaafaaafaaafaaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaafafaaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaafafafafa
  | 1, 12 => 0xbabababababababab3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaa
  | 1, 13 => 0xc3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaa
  | 1, 14 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cc00ff00ff00cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8
  | 1, 15 => 0xccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0ccccc0000ffffffffcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0
  | 2, 0 => 0xcccccccccccc0000cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0c0c0c0ccccccccc00000000cccccc00cccccc00
  | 2, 1 => 0xccccffffccccffffccccffff0000ffffccccfcfcccccfcfcccccccccffffffffccccccccfcfcfcfccccccccccccccccccccccccccccccc00cccccccccccc8888
  | 2, 2 => 0xd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fccffccffccffccffccffccff00ff00ffccff00ffccff00ffccfcccfcccfcccfc
  | 2, 3 => 0xeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555dddd5555dddd5555dcdcdcdcdcdcdcdc
  | 2, 4 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccceccceccceccceccceaeaeaeaeaeaeaea
  | 2, 5 => 0xeeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaa
  | 2, 6 => 0xeeeeeeeeeeeeaaaaeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeaeaeeeeeaeaeeeecccceeeecccc
  | 2, 7 => 0xf00ff00ff00ff00ff000fffff000fffff000f000fffffffff000f000ff00ff00f000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeee
  | 2, 8 => 0xf0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f030f030f030f030
  | 2, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0
  | 2, 10 => 0xf0fcf0fcf0fcf0fcf0f0fffff0f0fffff0f0ffff0000fffff0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000
  | 2, 11 => 0xf555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0ff00fff0ff00ff
  | 2, 12 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555
  | 2, 13 => 0xfafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faeafaeafaeafaeafaaafaaafaaafaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaa
  | 2, 14 => 0xfafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaa
  | 2, 15 => 0xfafafafafaf0faf0fafafafafaaafaaafafafafafa00fa00fafafafaf8f8f8f8fafafafaf8f0f8f0fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8
  | 3, 0 => 0xfcf0f0f0fcf0f0f0fcecfcecfcecfcecfcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafafafaaaaa
  | 3, 1 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 3, 2 => 0xfcfcfcfcfcccfcccfcfcfcfcf8f8f8f8fcfcfcfcf0f0f0f0fcfcfcfcececececfcfcfcfcccccccccfcfcfcfc00000000fcfcfcccfcfcfcccfcfcf8f8fcfcf8f8
  | 3, 3 => 0xfefefefeaaaaaaaafefefafafefefafafefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcf8f8fcfcfcfcfcfcf0f0fcfcfcfcfcfcccccfcfcfcfcfcfc0000
  | 3, 4 => 0xff000000ff00ff00ff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefefafafafafefefefef0f0f0f0fefefefecccccccc
  | 3, 5 => 0xff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffff
  | 3, 6 => 0xff00ffffff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 7 => 0xff555555ff555555ff33ff33ff33ff33ff33ff33ff00ff00ff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00ff0f0f0fff0f0f0fff00ffffff00ffff
  | 3, 8 => 0xffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff88ff00ff88ff00ff55ff55ff55ff55ff55ff55ff00ff00
  | 3, 9 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000
  | 3, 10 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00
  | 3, 11 => 0xffccffccffccffccffccffccffccff00ffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfcccffccfccc
  | 3, 12 => 0xfff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeaaaaffeeaaaa
  | 3, 13 => 0xfffafffaff00ff00fffafafafffafafafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000
  | 3, 14 => 0xffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffcff00fffcff00fffcfcfcfffcfcfcfffcf0f0fffcf0f0fffcccccfffcccccfffafffafffafffa
  | 3, 15 => 0xffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffff
  | 4, 0 => 0xffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff0a0affff0a0affff0505ffff0505ffff00ffffff00ff
  | 4, 1 => 0xffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff8800ffff8800ffff5555ffff5555
  | 4, 2 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 4, 3 => 0xffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffff8888ffffaaaaffff8800ffffaaaaffff0000
  | 4, 4 => 0xffffccccffffccccffffccccffff0000ffffccccffccccccffffccccfcfcccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 4, 5 => 0xfffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffaaaaffffeeeeffff0000ffffeeeeccccccccffffeeeeaaaaaaaaffffeaeaffffeaea
  | 4, 6 => 0xfffff0fffffff0fffffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0f0f0f0f0fffff0f000000000
  | 4, 7 => 0xfffffafaffff0000fffffafaff00fa00fffffafafcfcf8f8fffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaafffffaaafffffaaafffff5f5fffff5f5
  | 4, 8 => 0xfffffcfcffff0000fffffcfcfcfcfcfcfffffcfcf0f0f0f0fffffcfcccccccccfffffafafffffafafffffafafffff8f8fffffafafffff0f0fffffafaffffaaaa
  | 4, 9 => 0xffffff00ffffff00ffffff00ffff0000ffffff00fff0ff00ffffff00ffccff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcfffff0f0
  | 4, 10 => 0xffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ff00ff00ffffffccffffffccffffffccff00ff00ffffffaaffffffaaffffffaaff00ff00
  | 4, 11 => 0xffffffff88008800ffffffff55555555ffffffff55550000ffffffff33333333ffffffff0f0f0f0fffffffff05050505ffffffff00ff00ffffffffff00550055
  | 4, 12 => 0xffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000
  | 4, 13 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaa
  | 4, 14 => 0xfffffffff5f5f5f5fffffffff0f0f0f0fffffffff0f0f000fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffdddddddd
  | 4, 15 => 0xffffffffff00ff00ffffffffff00f000ffffffffff00aa00ffffffffff000000fffffffffcfcfcfcfffffffffcfcf0f0fffffffffcfc0000fffffffffafafafa
  | 5, 0 => 0xfffffffffff0fff0fffffffffff0ff00fffffffffff0f0f0fffffffffff00000ffffffffffccffccffffffffffccff00ffffffffffcc0000ffffffffffaaffaa
  | 5, 1 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000ffffffffffffccccffffffffffffaaaaffffffffffff3333ffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2888f99c3
  | 4, 0, 0 => 0x2888f951429000a22468f1b5400279925b5605000a227f90d9c400288919b560500095a3e7f59c4002888f5b54290009ee476d58140025693df37b90009be266d57c4002768f9fd429256909fd6d5a35
  | 5, 0, 0 => 0x256899b5671815002266d551354065002568bdec670d55002567f5b5428b45002767f5814280150028189db5544d550027f9da437f50a5002567f5b56706f5002567f5b5428a05a22767f5b5671816002889fdfd671815001fd6c151428d550027c93dca5450a5002568d90a3542c50023679d0a3540e5002567f5b56717c5
  | 5, 0, 1 => 0x288919b5544d55002567f5b5619815002567f5b56899c5002768d1b5428d55001fd671810380c50027f9d981428275002567f5b56716b5959fd6d5664e09660027f7f581428035002888c5b56050a5a227b7f5b5671816002737f5b56716a50028884db55450a5002568fdb56718150027f9da1c7f59c50026e89db5605515
  | 5, 0, 2 => 0xa22767f5b5670d56959fd6d57c428966001fd6d58110c0e5002567f5b5480435002568e5fd6d59c50028892e125450a5002567f5b5651815002687f5d05e90a50025692dfd671815002567f5ad6718150028888db5605515002568d9e7428d55002568d9eb428d55002737f5ec6050a500288895b5544d55002568861c77d515
  | 5, 0, 3 => 0xa22768d9b56050a6002736d59c35427595a367f5b5670cc60027f9a1fd545345002567f59c6040c50026e89db5544d55002568d9e75c50a5002566d59c09c235002567f5b55993450026f899b53545f50027f7f59c6040e5002567f5d167167500288871514280150025690db56716f50027f959fd671205002748d9b56050a5
  | 5, 0, 4 => 0x28888db5544d55002797f5b5671815002889fe165450a50027f7f5a1428d55002567f5b566cd55002567f5b55f1385002566d551428c350026e89db563cd55002567f5b5544a25002737f59c3543d50026f89a1c6d5515002567f53f428d55002567f5b5544ae50027f959fd6717d50027f959fd605245002888c5b5428d55
  | 5, 0, 5 => 0x2829ba27544d55002748d9b5428d55002889fe125450a5002568f5fd6d50a50026f6d5513541850027f985fd545385002567f551354855001fd6d59c3540550027f959fd671815002567f5b56717e5002667f5b5545345002888edb5428d550025693de57290a5002567f5b56044350025693de53547d5002567f5ad670d55
  | 5, 0, 6 => 0x22f6d59c3540e500279925b5544d55002748d9b55c50a5002568d9f4670d55002568da1c79d0a5002888f2316d50a5002567f5664e03d5002568bdb56718150028695a36428d55a22768d9b5428d56002767f5ea6050a5002768d21c6d50a5002566d5664e02750028895a436d59c5002568bdec5a90a59e6567f5b5671816
  | 5, 0, 7 => 0x2566d5514289c5002889fe33428d55002567f57c4283d50026e89e1c6d5515002566d59c1242750027f7f5b3670d55002566d57c4282750027f9d9fd5dd0a5002687f5d05453450026f7f5dd654d55a2276871fd6d59c60026f91db5544d550025693dd77295150026e89db53545f50027f959fd6717f500261861b55450a5
  | 5, 0, 8 => 0x2568bdb5670d55002567f5d0671815a227f95a33428d56002568d5b5670d5500256871fd6d59b5002566d59c3541650024f7950a3540e50027f9d9fd5f90a50025691db5671815002567f59c1243d50028888db53545f59da567f5d76d58160025693de56050a5002566d59c550275002888c61c6d50a5002567f5b5670115
  | 5, 0, 9 => 0x2567f5f6609815002566d551354805959fd6d59c6618160026e7f5b5671815002737f5b5670965002748da1c6d50a5002768d1b5670d55002568bdec614d55002567f5b5671725002567f5f36d5815002567f50a354655002567f5b54e04f5002888ee1c6d50a5002768d1b564cd5500256871fd6b59c50028888e1c6d5515
  | 5, 0, 10 => 0x1fd6d59c4800e50025693d0a3542d5002767f5ef6050a50027f9cdfd670d55002757f5b56050a5002889fe175450a50025693de5428d55a22768da1c6d50a6002566a551428d55002737f5b53544350027f7f5e96050a50027c93e1c5450a5002887ddb5671815002798d9b5428d55002568e62f7b10a5002568d9e7670d55
  | 5, 0, 11 => 0x2738bdb5670d550027f9d99c354275001b55450a354285001fd6d5814900e5002567f5b56717550027f7f59c354035002888c5b5670d55002888c9b5428d55002697f5b5670d55002768d1ea428d550028891a316d4d55002767f59c354015002565450a3544059e6568d9b5428d5600276902346d50a50026f899b5654d55
  | 5, 0, 12 => 0x2567f5b56712050026f7f5b55f10150025690dfd6703d50025693da6671815002566d59c36c2750027f9d9fd6047d5002737f5ec670d55002566d546428d5500268861b55e90a5002276d551354075002567f5b56458150025690db56702750027f9da35428d55001fd6d59c3600e5001fd6d5513547e5002567f5b54284a5
  | 5, 0, 13 => 0x25690e3679d0a5002567f5b56717d5002567f5b5605245002567f59c5a83d500256671810f4275002366d50a35404500256865b55450a5002748d9b5670d5595a4f7950a3543d6002566d59c5a82750025693df3794d55002568be1c6d59c50025693636428d55002567f5b568d7c50027f959fd599385001fd6d59c6040e5
  | 5, 0, 14 => 0x27f959fd6704950027c93de5428d55a227f9d9fd6050a600256861b55990a5002768fdb56050a500256919fd6d5815002567f5b5635815002567f5b51244350027f959fd5f10a500288859b55450a50026f899dd544d55002888c6236d4d55002568bdec428965002567f5b5670d85a22768d9b5670d56002889fe36670d55
  | 5, 0, 15 => 0x2886d55135419595a366d598428d560026f899513543d50025689dda5452e5002848d9b5428d550026e89dda544d550027f9bdfd654d55001fd6d55142899500288915b5428d559ea797f5b5670d56002567f5b5671815002889fe1c5447d50027f871514280050025693e1c7950a5002567f5cb6d59c50027f9a2185450a5
  | 5, 1, 0 => 0x27f93a1c5450a50025693e1c75d5150027c93dd7544d55002567f5b55f1345002768fdb5428d55002567f5b56717f500288891b5544d55002346d50a354035002767f5ea670d550025690dfd6b59c5002567f5b56413850025679d0a35413500266861b55450a5002767f5ea64cd5595a427f5b55f10a6002787f5b5671765
  | 5, 1, 1 => 0x27f9d9fd670965002737f5b5671815a227690e366d50a60028892e1c5450a5002568d1b5671815002567f5b5691665002888cdb5428d559de567f5b56050a69da567f5f4670d560027f991fd6050a50027f9d9fd5f50a500268861b5545345002567f5ae671815002737f5ec5a90a5002768d10a3543d50027490e366d50a5
  | 5, 1, 2 => 0x2568b5fd6d59050025690dfd6d443500256861b56718150027f9d9fd354435a22568cdb5428d56002568a1fd6d59c5002567f5f06716750025693de5670d5500268861d05450a5001fd6d58142c0e50027f9d9fd6050a5002567f5b55f07d5a226f7f5b5671816002798d9b5670d55002767f5f5670d55002567f5b5671355
  | 5, 1, 3 => 0x2567f5b5671795002567f5b56717850027f9d9fd670cf50025691a3c7f5b55002889da1c6d59c5002567f59c604015002746d50a354135002888c50a3543d50027f95a437f59c50026e89d513543d59e6568d9b5670d560026f899b5544cc50027c7f5b5671815002748d9e7428d55002568bdec3547d5002889da436d50a5
  | 5, 1, 4 => 0x27f7f5e9670d55002737f5b5670d55002567f5b56050b5002567f58110c3d50027f9d9fd5fd0a50027f959fd6716a50028888d513543d5002567f5b56702350027f8ad51428d550027f9599c604275002888a9b5544d55002768d1b55dd0a5002567f5b5598695002568f1fd6d59c5002567f5b55a8435002566d58110c275
  | 5, 1, 5 => 0x26f7f5dd5453350025693de575cd55002568bdb56716a5002737f5ec614d55002567f5513d8d55002567f5b53bcd550027f99e1c5450a596a567f5b56718160026f899b5544965002568f9fd5450a50025689dda63cd55002748d90a3543d5002757f5b5670d55001fd6d5664e00e50026f8b2266d5515002889fe1c5450a5
  | 5, 1, 6 => 0x22f7b10a3540e5002567f5b5599385001fd6d59c1240e50025693dac670d55002889fe1b5450a5002568bdec6050a500288911b5544d55001fd5450a3543e50027b91db5544d55001fd6d57c4280e50025693dee7950a5001fd6d55140cd55002768d5b5428d550027f9be26544d550026e6d551354175001f86d551428d55
  | 5, 1, 7 => 0x95a367f5b5670ce60027e7f5b5670d55002889fe25544d550027691db5428d5500256925b56298150028892e23544d550027f9da34428d5500256875b5670d5500259959fd671815002567f5b5490495002567f5f37b9b5595a366d59c660d56002568d9e74289650028892e31428d55002869d236428d55002768d1b5428965
  | 5, 1, 8 => 0x26e89db5544965002567f5b5354875002568d5ec428d55002567f5ea671815002888c6126d50a5002567b10a354165002567f5b5670495959fd6d59c604326001fd6d551428ca50025689e1c769515002568bd9c3543d5002888aa1c6d55150025693df2428d55002889fe1c4285f5002567f5b55f10a5002758d9b5428d55
  | 5, 1, 9 => 0x28888db5544965002567950a3540f50027f9ba27544d55002567f5b56053650028888e126d55150028795a35428d550026f899b5545335002567f5b55ed0a50025693e33428d55002888c5b5428965a227f9d9fd670d56002567f5b5671545002567f5f4671815002567f5b56799c5002568bdec428d5500273871fd6d59c5
  | 5, 1, 10 => 0x2437f5b56700e5002568d9e7630d550027f959fd6717e5002566d50a3546250027f959fd604435002767f5ea5dd0a5002567f5b56046e5002886d50a354155002889fe23544d55002748d9b5428965002567f5da671815002567f5f56718150027f9d9fd671815002568e62f6d59c50026f8adb5544d55002889fe31428d55
  | 5, 1, 11 => 0xa227f9da36428d56002568d9e73547d50027f9d9fd64cd550027f9adfd670d55002889fe435450a50027f9d9fd428495001fd6d59c5a80e5001b56718109c0e5002738bdec428d55002566d59c480275002768d1b53547d5002567f5b568d8150028d9fdfd670d550027f9d236428d550027b7f5b5649815002767f5b55f50a5
  | 5, 1, 12 => 0x9e6767f5b5670d56002568be1c7b10a50025690dfd6d59c5002566d5513f4d55002566d58149027597a567f5b5671816002567f5ee6d59c50027f9d9fd670d55002567f5b56711d5002889fe1c6715150025690dfd6d58d5001fd671810f40e5002567f5e7671815002567f59c4803d50028e95a33428d55002567f551428bd5
  | 5, 1, 13 => 0xa16567f5ee6d50a6002568bdb5670965002567f5b56716a5002566d59c604275002889fd514281a5002888c5b53547d5002316d50a354005002568bd0a3542a5002567f5ef671815002567f5814903d5002567f5b5670db50027f9bdfd5453350026f899b560551595a3b7f5b56a90a60027f7f5af671815002567f5dd671815
  | 5, 1, 14 => 0x2768d1b56050a50027f95a2f670d550027f95a35670d55002889421c5450a5002236d551354005002568bdb53544350027f9a1fd5e90a5001fd6d50a354605002567f5514289e5002568d9f4428d550026e89db55452e5002567f59c6043d5002766d50a354145002567f5b56704e5002748d9b5630d550027989db5544d55
  | 5, 1, 15 => 0x27691db5670d5500256805fd6d59c5002667f5b55e90a50025693de54289650026f899b5544d55001fd6d54b428d55002567f5b5671315002568d9e76050a5002747f5b5671815002567f5b5659385002748d9b53547d50027f9d9fd65cd55
  | 6, 0, 0 => 0x25677d513ccd509da567f5d76d5513543d7002567f5b53f0d517d80095a1c6d5513047d6002567f5d05e90a3558009fe568bd51428d560027f959fd5450a3418009fe568cdfd428d56001fd5450a3543d039800959fd79d51428d56002567f5514450a355800959fd7ad51428d560027f95a355450a3558009be567f5b55f10a600256871b55447d09d800959fd5453c428d56
  | 6, 0, 1 => 0x95a1c7f5b55450a0c9c00959fd6d50a390d560027f939fd5450a35580095a4f7f5d7544d560025688dfd6d4d517d800959fd6d59c604c76002567f5b55e8d51f58009fe567f5815447d6002737f5b56710a35580096e567f5b56050a6002568c61c7f5b5429800959fd6d59c520d56002768c1fd6d50a355a56899fd6d59c544d570025f7f5b55450a3558009a1fd6d55131c7d6
  | 6, 0, 2 => 0x2687f5b55d951429800959fd6d5513545560027f7f5513547d039a567f5b567181354497002567f5b563151259800959fd6d57c428cc600256871fd7a951429800959fd7b16a4ed0a60026f7f5b554533405800959fd77dab544d5600256871fd5447d0f5800959fd6d5514d09660026f95a266d551355a5e959fd6d551428d57002567f5b55450a39d8007f5b5670d50380b6
  | 6, 0, 3 => 0x256805fd6d551429a56861b55450a354967002567f5b55450a381800959fd6d584544d56a226f8d9b55450a355c0095a367f5b5630d56001b55450a09c1d039800959fd75db53545f6002567f5ef5450a355800959fd6d5513a4d56002567f5b55450a379800959fd6d5514c50a6002747f5b5605514298009fdfd6bd51428d56002567f5b561581545800959fd77551428d56
  | 6, 0, 4 => 0x9da346d50a355400959fd6d59c629816002568ee1c7f5b5429800959fd6d564428d560027f959fd54534355a56921fd6d595428d57002567f5b5671814ed800959fd6d57c5450a6002567f5e75c5514298007f5b5615513540e6002567f5513547d031800959fd6d5814285060028892dfd5450a355800a224b7dd51428d56002568d9e36d50a35580095a23871fd6d5516
  | 6, 0, 5 => 0x2567f5b55450a1bd800959fd5450a388356002567f5b55890a125800959b56050a2c82760027c7f5d76d551355800959fd7690a3545f6002567f5d05450a259800959fd6d59c604f06a22767f5b560551429c00959fd6d5514b50a6002889fdfd605514298009fe567f58c544d56002566d551428d509d8009fe767f50a3545f60027f959fd4289617d80095a127f5b55447d6
  | 6, 0, 6 => 0x256869fd6d551429800959fd6d59c480d560000095a3679d0a35540095a2f7b151428d56a22568d9b567151355c00959fd6d50a3544660025693dfc5450a35580095a1c7f5b56550a6002567f5b5544961f5800959fd6d5a467181600256871fd75db55458007f5b56713b3540e60025690dfd6d50a17d800959fd791b5428d560025693d51428d5109800959fd6d59c544496
  | 6, 0, 7 => 0x27695a346d50a355800959fd6d59c544ce600256871fd6d59c17d80095a3f6d5815450a600256821b55450a2418009fe76871fd5450a6002567f5d16d59c605800959fd6050a2c83d6001fd6d59c604d50398009fe567f5514cd0a600256899b560551429800959b5544d5150276002567f5b55451e429800959fd6d4f53545f6002567f551428d50f58007f5d15450a2e00e6
  | 6, 0, 8 => 0x256811b5428d516d800959fd544d51503d6002567f5b55450a149800821fd6d5514280e6002266d551428d503980098dfd6d551428d56959fd6d551428d5255e889fe567f5815450a7002567f5f76d59c605800959fd6d59c3540b600256871fd769514298009cdfd6d56a5450a6002567f5b5670d51a1a7f95a1c7f5aa5450a70025693e367b10a355800959b563d0a354276
  | 6, 0, 9 => 0x25683db55450a355800a2256871b54285f6002566d5715450a09d800959fd6d5a25450a6002567f5b55a90a17d8009fe567f5513547d6002566d5814285f09d8009fe5685dfd5450a6002889d9fd6d59c355800a22127ddb55450a6001fd605514280e0318009fe567f5514e0a960026e7f5b55450a259a7695a36871fd6d50a7002567f5b559938429800959fd6d56b5450a6
  | 6, 0, 10 => 0x2887ddb55450a259800959fd6d59c17c506002567f5d05450a33d800979fd6d551428926002566d55142827075800959fd6d581490d56002567f5b56711c3558009fe567f50a33c5f6002567f5b55450a2cd8009fe567f5ca5450a6002567b13b428d509d80095a36871b55110a6002768d1b55290a3558007f5b55dd514280e6002567f5b55450a2a9800959fd63d0a3543d6
  | 6, 0, 11 => 0x25693dd55450a35580095a4b7f5815450a69c2567f5b55450a355c00959fd6b5815450a6002567f5b5544cf1f58000026e89db5544d55002567f5715450a0f58009d1fd6d551428d56002567f5b561551355800959fd6050a17c3d6002567f5e56d59c35580095a1c6d551428d26001b5428d517c2703980095a21871b55450a600259959fd67151355800a21fa6d551428d56
  | 6, 0, 12 => 0x2567f5ea64d513558009fe567f5514b90a6001fd428d517c3d03980095a27769513e8d56002567f5e7428d517da889da567f5b5670d5700000a22316d50a35540095a468c5fd6d4d56002567f5b54285f0698009fe6e7f551428d560027f965fd5450a35580095a496d58a544d560026f7f5b55450735580095a547f551428d56002567f5514283d075a568da266d551428d57
  | 6, 0, 13 => 0x2568c5fd6d59c355800a227f7f551428d5600256835b55450a355800a227f7dd51428d56002567f5b56715e35580095a327f5b5428d56002567f5b55450a24d800871b55450a09c0e600256879b55450a35580092dfd5450a3540e6002567f5b56057a429800959fd70951428d56002568e5fd6d551429800959fd6d59c4ecd5600256825b55450a3558007f5b55450a3300e6
  | 6, 0, 14 => 0x2567f5d159d514298009da1c7f5b55290a60026e95a276d55135580095a436d56f5450a60027f959fd54520429a567f5b56715135432700256871fd6d566429800959fd6d5514a4d56002567f5b567181355800871b55450a3040e6002567f551428d5165800a1a567f551428d56002568bdb5544d51f5800959fd6d59c3c0d56a22767f5b55450a355c00959fd74551428b86
  | 6, 0, 15 => 0xa16567f5e56d50a355c00959fd6d59c4284960025689dfd6d59c605800959fd7d19c544d560027f99dfd5450a3558000028888db5544d550027f7f5af428d517d800871fd5450a0f40e6002567f5dd428d517d80095a1c7f5e75450a600256861b55450a2a5800959fd6d56d428d56002567f5b554510355800959fd7a99c544d56001fd6d57a428d50398009fdfd605514280e6
  | 6, 1, 0 => 0x25693dfd6d59c605a568d9fd6d551428cc7002568fdb55450a355800959fd6d551428c86002567f5815450a0318009bdfd6d581545016a22568d9b56710a355c00959fd7b1854ecd56002567f5b55450a3a1800002567f5b5604435002566d5514282708d8009fe567f5625450a600256821fd6d5514298009d1fd6d5715450a60028895a316d50a35580095a266d551428d56
  | 6, 1, 1 => 0x1fd5450a3540e031800a3a567f151428d56002567f5d05453435580095a345450a3543d6002567f5b5544ea1c18009da567f5b56718169da567f5df6d59c355c000027f959fd671815002567f5b55dd51429a889edfd6d551428d57002567f5b56714e355a5e95a1c7f5b55450a7001fd6d551428da0258009cdb55450a354276002567f5b55450a345a56801fd6d59c544d57
  | 6, 1, 2 => 0x2767f5b5670d5039800959fd6d59d5450a6002567f5b55450a38d800a225688db5544d560027f9d9fd6d58142980095a147f5b55450a6002567f5b5544d51158009cdfd5450a3543d6001fd6d552428d502da568d9fd6d57a428d570027f959fd5f5514298009fe1c7f5af5450a6000009d2366d50a355400959b5428d517c27600256871fd77551429800959fd6d5514d8d56
  | 6, 1, 3 => 0x27c6d551428d509d8009a9fd6d551428d56a225690e366d551429c00959fd6d551428cc6002566d4d517c5409d800959fd428d517c3d6002567f5b555d0a355800959fd6d551258436002567f5b56719535580095a4f69951428966002567f5b55450a1ad800959fd74951428d56002567f5b52587d17d80095a367f5b5670966002567f5b567181599800849fd6d5514280e6
  | 6, 1, 4 => 0x25686151428d50f5800959fd6d57e5450a6002567f5b5545331f580095a1c6d551428c16002567f5f567151355800a227f89d51428d560027f9d9fd671513558009fe567f59c544966002889da366d50a35580095a367f5b535443600256871b55450a09d8009fdfd7a151428d560025692dfd5450a3558007f5b55450a2580e60027b959fd6d59c605800959fd6b551428d56
  | 6, 1, 5 => 0x2567f5be544d51dd800959fd795d76d4d560027c7f551428d50f580095a437f5b5671516002567f5b55e90a3558009fe567f5815450a6a22568bdb55450a355c00959fd6d59c414d560028d959fd6d59c355800959fd3545f1503d6002565450a35427005a88959fd6d599544d57002567f5b55b10a3558009a1fd6d551428c76002567f5da671513558009d2568d9b5428d56
  | 6, 1, 6 => 0x2565450a2583d09d80095a1c721b55450a60027f959fd544d510d800959fd741513547d6002567f5b5544d51b980095a366d54f428d56002737f5b561551355800a226f871b55450a6002567f5df544f3259800959fd71951428d56002568c6237f5b535580095a1c7f5514283d69da568d9fd6d59c355c009fe567f4d51f45f60027f95a367f59c3558007f5b55450a354056
  | 6, 1, 7 => 0x2567f5ee795b54298009d1fd6d50a3545f6a227695a366d50a355c00959fd6d5514bcd56002567f5b5614d517d8009da567f5b564cd560026b959fd6d59c355800a225690db55450a60027f7f551428d50fd800959b55450a1402760027f7f551428d50398009da567f5b54284960025680dfd6d50a35580095a366d59c510d56002566d50a17c2707580095a167f5b55450a6
  | 6, 1, 8 => 0x9ee568d9fd6d59c355c00959fd5450a1403d60027f959fd5450a2518009fe56871fd5447d6002567f551428d50318009bdfd6d551404d56002567f5b5670d523180095a366d58a428d56002567f55a428d50e58009a2567f5b5671816002737f5b56713b35580095a367edb5428d560027b7f5b564951355800959fd729b55447d6002567f5b5671814e18007f9b55450a3540d6
  | 6, 1, 9 => 0x2568b1fd6d5514298009fe567f59c544cf6002767f5b564d4a355800959fd725b55450a600256849fd6d5514298009da567f5b5670d560028a845fd6d5514298009fe567f551428d66002567f5b55450a1c9800a2256871b5671516002567f5b568d513558007f5b55450a33c0e6002567f5b56716a545800959fd6d5ac670d56002566d59c6055109d80095a457f5b5428d56
  | 6, 1, 10 => 0x9da567f5b56050a259c006d59c544d509c0e6959fd6d551428d520dc00959fd6d5514b87d60027f9d9fd6050a3558009d21c7f5b55450a6002567f5b567d9c545800959fd7450a2e05f6002567f5b55453829180095a1c7f5b5615516002889fdfd428d517d80095a186d551428b86002568bdb560551429800959fd5450a3543060026e7f5b5544d51f5800959fd6d5a4544a96
  | 6, 1, 11 => 0x1f76d551428d500180095a346d5775450a6002567f5b56bd9c605800959fd6d59c598d560025689dfd76951355800959fd6d551354566002567f5b5544d5065800959fd6d5514289669da567f5f66d59c355c007f5b55450a3ecd5695a477f5b567151355e88959fd6d58c544d57002567f59c605510f5800a227f871b55450a6002567f551428d51e180095a27544fa3543d6
  | 6, 1, 12 => 0x27f959fd5fd514298007f5b554501354066002797f5b55450a355800959fd6d5514807d6001fd671513543d03980095a1c7f5b56713b600256821fd6d50a17d800959fd79d9c544d5600256899b5428d517d800959fd6d59c5441a60022f6d551428d5039800959fd6d5615450a60027f7f9fd5450a355800a21f76d5513547d6002767f5b56714a3558009be567f5b5545336
  | 6, 1, 13 => 0x2767f5b560576429800959fd6d59c6056f6002566d55e544d509d8009b9fd6d5514b90a600256871fd6d59c6058009fe767f54e428d56a2276871fd6d551429c00a227f871fd5450a695a48899b55450a355c007f5a75450a3540e6002567f5b554496151a567f5b56550a354967002567f5b5671814058007f5b5605511f40e6002566d551428d5171800959fd70d51428d56
  | 6, 1, 14 => 0x27f9d9fd6710a35580095a4c7f551428d56001fd428d517c0e031800959fd6d5514a8d56002627f5b55450a3558009fdfd6cd51428d560027f959fd5450a355800002568bdb5670d55002567f5b563d0a259800959fd6d596428d56002566d551490d509da5e959fd6d59c544d5700288959b55450a069800959fd6d515428d56002567f5b5589511f5800959fd6d5774285f6
  | 6, 1, 15 => 0x2567f551490d50f5800959fd7c9b5428d56002567f5b563181545800959fd6e951428d560025690dfd6d59c429800959fd6d50a38c5f600256891fd6d551355800959b55450a124276002567f55e544d50f58009fdfd6bd9c544d56002567f5dd6715135580095a26871b55450a6002767f5b56490a355800959fd6d5815453460027f959fd6050a2c9800959fd6d551398d56
  | 6, 2, 0 => 0x25692dfd428d517d8007f5b54289617c0e6002567f5df54500355800959fd6d50a3305f6002567f5b5428d512d800959b555151428276001fd6d5514d0d5039800959fd6d551428cf6002567f5b55450a0458009fe567f55135454600268959fd6d57a429800959fd7b13b428966002566d55143cd507da889fe7c7f551428d57002566d593544d509da79959fd6d551428d57
  | 6, 2, 1 => 0x2566d551428d5059800959fd6d551428536002567f5d15450a33d8009a1fd6d50a31c5f6002567f5b5544a91a580095a1c6d50a3045f6002566d59c544d509d800959fd64d513543d6002567f5b5670d508580095a1c6d50a17c276002567f5b5605164298007f5b5631513540e60021c7f5514280e031800959b55450a3547b60027f959fd63d0a355800959fd5450a1243d6
  | 6, 2, 2 => 0x2566d551428d506180095a1c7f50a17c3d60021c6d5514280e03580095a2f6d551428d56002567f5b56716a429800959fd741815450a6002567f5b55450a341800a227f87151428d56002568cdfd6d50a355800959b5671814282760027f959fd5c55142980095a356d551428d56002567f5b5665513558009fe567f5814285f6002767f5ea5290a355800959fd6d514428d56
  | 6, 2, 3 => 0x2566d551428d519980095a27755b5544d560025687dfd6d59c355800959fd6d55142873695a367f5b554534355c00959fd6d5815447d69da5690e367f5b5429c0095a4b871fd5450a6002567f5df545063558009a2186d551428c7600256871fd6b551429800959fd6d55f5450a60027f959fd5450a075800959fd671513543d6001fd6d551428d52058007f5b5545334280e6
  | 6, 2, 4 => 0x2567f59c6050a0f58007f5d05450a3540e60025693da6544d51f58000025693de5428d55002727f5b55450a355800959e56d50a3542760027f959fd5450a25d800959fd6d551354386002567f5b554521355800966565450a354276002567f5b55450a32d800959fd69d51428d56002566d50a17c5009d80095a186d57a428d560027f7f50a3545f039800959b5670ee354276
  | 6, 2, 5 => 0x2567f59c3b8d50f5800959fd6d5514283669f656871fd6d551429c00959fd6d5725450a6002567f50a3545f0318009bdfd6d5013545f6001fd6d5513547d039800a05fd6d551428d560025693dca6995142980095a1c7f5b55e90a6001fd6d5514e0a90398009bdfd6d5513547f6959fd6d566428d5259c00959b5544fa35417600256872086d55142980095a438d9b55110a6
  | 6, 2, 6 => 0x26e7f5b5605514298009cdfd6d55142896600256935fd5450a355a567f5b55450a3546d700256849fd6d50a17da568d9fd6d5514cd0a7002567f5b5545374298009d9fd6d576428d56002567f5b557151355800959fd7950a3543d6001fd729b55450a0398009da346d551428d56002568d1b55450a259800959fd4285f1403d60025b959fd6d59c355800959fd6d551354316
  | 6, 2, 7 => 0x2567f5b54289617d800959fd6d551428df6002567f5ec5250a35580095a3679d51428d56002568bdec4ed0a3558009d1fd6d59c544d56002567f5b567142355800959fd6d5514d0d56001fd6d551428d5009800995fd6d551428d560027695a437f5b542980095a316d50a3542760026c7f5b55450a355800959b56715109c1d600288959fd6d59c6058009fe1c7f5514280e6
  | 6, 2, 8 => 0x2567f5b55a1514298009da56871fd6d59c60026f899b55450a3558009fe568d151428d56002568c5fd428d50f5a76959fd6d5a66050a7001fd6d5514b90a0398007f5b55450a354046002567f5b554538411800959ea5450a354276002567f5b563151355800a21f76d5815450a6002567f5b56718112580095a1c7f5514280c60026f871fd6d551405800959513547d0f4276
  | 6, 2, 9 => 0x25688db5544d509d800959fd6d5514284d6002567f5dd6550a355800959fd77d51354866002567f5b559938355800959fd761b5544d560027c7f5b55450a259800959fd6d5514cd0a6002567f5b56050a00d80095a476d551428d5600256871b55450a035800959fd6d49617c5460027f9cdfd5450a355800a226f89db5544d5600256861b55450a25980095a2f7b1b5428d56
  | 6, 2, 10 => 0xa22567f5b560551429c0095a1c6d5514b10a6002568a9fd6d551355800959fd5450a258016002568d9e75110a3558009fe567f50a3545f6002767f5b5428d518580095a1c6d5514289d695a117f5b56a951429c00959fd6715a3543d600276959b56050a09da889d9fd6d59c544d57001fd6d5514810a039800959fd7459c544b86002889fdfd67151355800959fd6d59c354886
  | 6, 2, 11 => 0x2567f5ba428d517d80095a177f5b55450a6959fd6d551428d5211c0095a087f5b567151600256899b567151355800959fd6d5514e0a96a22566d551428d5241c0095a237f5513543d6002567f5b55451942980095a2f7f5ec428d56001fd6d5625450a039800959fd6d516354546002567f5b564d77545800959fd74151428d56002567f5df6d59c6058009d9fd5450a354016
  | 6, 2, 12 => 0x7f5b567181039400959b56550a354276002697f5b55450a3558009fe567f4d517c546002566d544428d504d800959fd6d5812c87d600000959fd6d59c481400a21fb6d551428d56002567f5b563171545800959d76d5513542760027f95a185450a355800a02567f551428cf6001fd6d551428c70218009da567f5814283d6002567f5b5544d51f580095a437f5b551d0a6
  | 6, 2, 13 => 0x2567f5cc5450a3558009fe565450a258276002847f5b55450a355800959fd6d5755450a60027f95a1c7f5514298009fdfd5450a354036002888c5b55450a35580095a497f5b5671816a227f959fd67151355c00959fd6d59c5dd516a227b7f5b567151355c009fe7c7f551428d56002567f5b55450a261800959fd6d50a33c5f6002567f5b56047d1d1800959fd729b55450a6
  | 6, 2, 14 => 0x2567f5b55f10a355800959fd6d50a354446002567f5b563cd51f58009b9fd6d551428d56002567f5b561951355a567f5b560562428d570025689db5544fa2598007f5b55450a3600e60025676951428d509d800959fd5450a3542f6002567f595428d50f5800959b5670d517c276002738bdb55450a355800959fd75d513543d6001fd671513540e0318009fe765450a354276
  | 6, 2, 15 => 0x2566d551428db09d80095a367f5b5671816002737f5ec5450a355800002567f5b5605245002567f5b567181039800959fd670d517c3d6002567f5b5670eb35580095a077f5b55450a60027f7f551428d5099a8c95a2f6d551428d57002568bdb5428d517d800959fd6d5514b90a6959fd6d5985450a355c00959fd6d5514284c60025690db55450a09d800959fd6d59d671516
  | 6, 3, 0 => 0x2567f5b568995429800959fd7b13b3547d600256871b56715109d800959fd6d5815444360025690dfd5450a0f580095a4f699815450a6002567f5e06d551429800959fd6d5715447d60025692dfd67151355800a21f76d551428d56002567f5b5670d51258007f5b5671512580e6002567f551428cf005800959fd6d5811f45f6002567f5b5671513318009fe567f551428506
  | 6, 3, 1 => 0x27f959fd671815458009fe617f551428d560027f95a27544fa3558007f5b53547d17c0e60026e7f5b563d0a3558008d9fd6d59c3540e6002687f5b56715131d8009a2567f5b5545346001fd6d5815450a0398009a2117f5b55450a600256871b567151305800959fd6d5511f41d6002567f5b565151355800959fd6d5514810a6002567f5c05450a259800959fd6d5512f07d6
  | 6, 3, 2 => 0x256829b55450a355800959fd6d55e544966002566d551428ba09d8009fe565450a33c276002748d9b55450a35580095a297f5b55450a60025693de35450a35580095a1c7f59c5443d6002566d56a5450a09d800959fd6d5625450a6001fd6d55135443039800959fd6d58f4b90a60024f69951428d503980095a2f871b55450a6002568d944428d50f5800959fd6d59c5e8d56
  | 6, 3, 3 => 0x256605514283d09d800981fd6d551428d56002567f5b5500d51f5a567f5b567181354967002567f5b54d0d517d800959fd6d551354476a22767f5b56710a355c009fe567f551428d4600000959fd6d59c605400959fd7a9775450a6002567f5b554524259800959fd6dd51428d56002567f5df605513cd8009fdfd671513540e60027f95a1b7f55142980095a447f5b5544d56
  | 6, 3, 4 => 0x2567f5ed6d551429800959fd671513540c6002766d54a428d509d800959fd6d50a354756002568d9b56718a355800959fd6d57d5450a6002567f5b5630d517d800959b55990a354276001fd5450a354b9039800871fd6d5511f40e60028895a1c5450a0f58007f5b55290a354036002567f5b55450a309800959fd6d5a1428d56002567f5b5671813cd800959fd5a9514283d6
  | 6, 3, 5 => 0x2566d551428c1069a889da366d551428d57002566d551428d506d8009fdfd54532428d5600151428d50f427039800a227f8d951428d56002567f5b564d51259800959e75450a354276001fd6bd51428d500580095a186d5514d0d5695a266d551428d5259c00959b55450a09c1a6002567f5b556d51355800959fd6d551434d56001fd77d513ccd5039800959fd7d9b5671816
  | 6, 3, 6 => 0x2567f5b5428d528da5d959fd6d551428d57002767f54a428d50f580095a1c7f5b5545346002567f5b54cd0a17d800959fd6d5514285d60027f959fd579513558009d2366d544428d560027f7f551428d5031800959fd5990a3543d600256849fd6d59c54580095a4b8c5fd428d560026e89db55450a355800a0a6e7f551428d56002567f5b55450a36180095a047f5b5670d56
  | 6, 3, 7 => 0x27f959fd5450a125800959fd7410a3545f60025690dfd6d59c605800a2256849b55450a6002567f5b5671512598009cdfd6d5513547d6002567f5b55450a0d18009fe767f5b5670d5600256871fd6d58c545800986567f5b55453860025689db5544d5209a567f5b55450a3549b700256899b56550a355800959fd5450a0f41a60027f959fd5452435580095a346d5513547d6
  | 6, 3, 8 => 0x2567f5b56718152980095a4b88dfd544d56002797f5b567151355800959fd6d4d51f45f6002566d551428dd075a889fe568d951428d57002568d9fd6d59c3558009fe567f593544d56002567f5b54e0a917d800959fd6f1b5544d56002567f5b560551429800959fd6d5855a95160027f6bd51428d509d80095a027f5b55450a60025677551428d509d800959fd72db55450a6
  | 6, 3, 9 => 0x2567f5e56d50a2598009fe56871fd4285f600259959fd5450a259800a22236d551428d56001fd6d551428d5039800959fd6d5513548b6959fd6d551428cc259c00959fd6d59c3b89660025b7f5b5428d51798009fe56895fd544d56959fd77db554513355c00959fd729b54285f600256861d05450a355800959fd6d551354436002567f5b55452642980095a4f69951428d56
  | 6, 3, 10 => 0x2567f5b554527429800959fd6d58b544d56002567f5b56718260580095a1c7f5d05450a60027f959fd6715135580095a2a871fd6d5516002886d551428d50a5800959fd6d581428436001fd6d581428b203980095a186d5513547d60027f959fd5410a3558009d9fd6d54f428d56002889fdfc5450a355800959fd5450a3783d6002567f5b56716a4ed800959fd6d581544546
  | 6, 3, 11 => 0x2747f5e75450a355800959fd5450a354b96002566d5514f90a35580095a1c7f5b55447d6002567f5b560549429800965fd5450a3543c6002567f5b563d814298009d9fd6d59c648d569a1fd6d551428c7259e58959fd6d551428d570027c7f5b5544d51f5800959fd5450a3803d6002787f5b55d9514298007f5b55450a3640e6002567f5b55c1514298007f5b56a151428d56
  | 6, 3, 12 => 0x256885fd77d51355800959fd77d513ccd56002567f5b54b90a17d800959b5544961f42769e6567f5b567151355c007f5b5544d51500e6001fd6d5514f50a355800959fd56551428d560027f7f5b45450a3558009f1fd729b55450a60027f959fd67181429800959fd6d5514289460026e7f5b5428d517d80095a31849fd6d50a6002567f5b53b8d510da567f5b55e90a354967
  | 6, 3, 13 => 0x25689dfa6d551355a889fe567f151428d57002567f5b5671810f5a76959fd795b5428d57002567f5ec6053b4298009fe567f5e5428d56002887ddb5428d517d80095a317f5b54289660027f959fd4285f1418009fe567f59c3b8d56001fd6d58f428d5039800959fd74d51428d56002565450a3543d09d800959fd6d59c544cf6002567f5b55450a359800959fd544d51f4016
  | 6, 3, 14 => 0x2568b9b55450a3558007f5ec4ed0a3540e600276959fd6d577429800959fd6d59c604c160025688e127f5b5545800959fd7c1b5671816001fd6d5715450a0398009ba1c7f5b55450a6002567f5b55447d1418007f5b56050a17c0e6002567f5b56718109d8009d9fd7a951428d56002567f5ea5450a25980095a437f5ad5450a6002567f5b54810a17d800959fd544961f43d6
  | 6, 3, 15 => 0x9fe56859fd5450a355c00959b55450a2a82769da567f5b5670d5259c00959fd6d5b3670d56002567f551428d50cd800959fd6d59c604a96002567f5b55fd5142980095a2f6d59c544d56001fd6d5514281d0398009fe56544d51f4276002567f5b55890a17da889cdfd6d551428d57002597f551428d50058007f5b55450a354676002567f5b5545383318007f5b554545428d56
  | 6, 4, 0 => 0x25693e366d59c355800a21fd5450a354016002566d551428d5051a7f959fd5450a3543270025690dfd6d59c355800959fd6d581428a16002567f5b5428d513d800959fd6d551460966000009fe767f581429400959fd5450a3542560026f7f5b5655013558009fe568c5fd428d56002767f5b55390a35580095a237f5b554496600288871f76d551429800959b55450a2cc276
  | 6, 4, 1 => 0x2567f5b55a551429800959fd6d581428746001fd6d551428d518d800959fd759b5544d5695a417f5b55e90a355c00959fd6d581428b26002568d9b5428d5191800959fd6d5605450a6002567f5b5428d52b5800959fd6d50a3085f6002567f5ec428d51a1800959fd6d551428d56002746d551428d509d800959b561551354276002767f5b55dd4a429800959fd6ed0a354586
  | 6, 4, 2 => 0x95a4f69951428d50f5c009ba276d5513e8d56002566d59c4ecd509d8009d1fd5450a3543d600256899dd5450a355800959fd6d595428966002567f5df60951355a889f1fd6d551428d57002567f585544d50f58009be227f5b5544d56002567f5d76d55125980095a507f551428d5600283959fd54506355800959fd745514289f6002567f5b55450a365800959514283d09c1d6
  | 6, 4, 3 => 0x2567f5b563d0a3558009cdfd6d5815450a6002566d59c604d509d800959fd6d551488d5600256871f96d551429800959d15450a2e0276002889fd51428d509d8009fe76959fd6050a60027f959fd65d5135580095a346d5815450a60025689db55452e3e9800959fd6d50a17c5d6002567f5b5428d50558009fe5688dfd544d56002567f5d16a951429800959fd6d551354546
  | 6, 4, 4 => 0x256809fd6d50a17d800959fd6d551428d3600256819b5544d51e98008d1b55450a3540e6a226f7f5b560551429c009fdfd54951428d56002567f5da5450a259800959fd6713b3543d6002567f5b56050a335800959fd6f5513547d60026f899fd6d551355800959fd7c5b5544d56002567f5b56709617d800959fd6d5514d50a60027f9d9fd5450a259800959fd6d59c5a8d56
  | 6, 4, 5 => 0x2567f5ec4ed0a35580095a4f6990a3545f60027f959fd6550a35580095a287f5b55450a69da567f5d76d551355c00959fd7c1675450a6002567f59c604d50f5800a22116d551428d560027f959fd75d5135580095a086d5514281a6002567f5b55c55142980095a4f79551428d5600256821b55450a09d8009fe768d9fd428d56002567f5b56050a17d800959fd6d5513546a6
  | 6, 4, 6 => 0x2567f5b55450a32580095a186d5815450a6001fd6d50a3545f039800959b55dd51428276002567f5b5691512d580095a366d544428966002567f5b5671514cd80095a476d59c544d56002567f5d95450a355800959fd545103543d6002566d551428dc355800959fd6d5514281d6002567f5b55447d125800959fd6d4d517c436002567f5b55450a2f1800959b55450a320276
  | 6, 4, 7 => 0x27c93da65450a355800959fd6d5815050a6959fd6d5514cd0a1adc00959fd7419c544d56000009cdfd6d59c355400985fd6d551428c76a22567f5b567181545c005450a354270380c60027c7f5b5605514298009fe567f59c3545f6002567f5e15450a35580095a087f5514283d6002567f5b55e90a2a5800959fd6d5514289760025689951428d50f5800959fd6d58117c546
  | 6, 4, 8 => 0x2568bdb56710a355800959fd77cf33545f6002889da1c6d55142980095a1c7f5b5544436002567f5815450a005800002889fe1c5450a50025693e1c699514298007f5b53545f1500e69fe7695a367f50a355c00959fd5dd514283d6002186d551428d503980095a1c7f5b51f45f60027f95a437f55142980095a36871fd6d59c600282959fd5450a355800959fd6d55145d0a6
  | 6, 4, 9 => 0x2567f5ec5390a355800959fd6b951428d56002567f5b5671811f5800959b55450a330276002567f5b55451f429800959fd7a5b56050a6002567f5b55e5514298009fe568d944428d560021c7f5b55450a039800959fd6d5785450a600256428d517c3d09d800959fd729b5671516002567f5b55450a1b18009fe767f551428cf6a2256871b56a951429c00959fd6d540428d56
  | 6, 4, 10 => 0x2767f5b55290a259800959fd6d47d17c506002768d1fd6d50a3558009ce567f5b5670d56002567f5b5671812e1800959fd6d566428966002568d9e76d50a35580095a3c7f5b55450a60026f7f5b554532355800959fd7cdb5544d56001fd5450a3540e0058009fe56871fd6715160025692d51428d509d8006d5514289609c0e6002567f5b56390a355800a1a747f551428d56
  | 6, 4, 11 => 0x2567f5b56718159d8007f551428960f40e60027f959fd5a951429800959fd6d551354ac600256871fd77d513cd800959fd79d51428966002567f5b55450a08d800959b55e90a3542760027f959815450a09d8009b9fd6d59c544d56002567f551428cc0f5800959fd544f33542e6002567f5e56d4d51f5800966567f5513547d6002567f557428d50f58009a1b55450a31c276
  | 6, 4, 12 => 0x2567f5f660951355800959fd5450a3580160025687151428c10f58009cdfd6d551428d56002567f5c15450a23980095a276d581544fa6002567f5b567174355800a1e567f54e428d56001fd6d5514285003980095a1c5450a0f4276002567f5e5729b5429800959fd6d59c5452e6002889fe56871514298009bdfd77551404d56002568d1b55450a355a567f5b567198544d57
  | 6, 4, 13 => 0xa32567f5b55450a355c00959fd6d50a3545f6002567f551428d51698009fe567f566428d56002567f5b5671514818009fe567f551424d56959fd6d5514d0d5259c009fdfd7a551428d56002567f57a428d50f5a56899fd6d5815450a7002567f5b5601514298009fd51428d509c0e6002887ddb56715135580095e56871b55450a6002568d9fd79d0a3558009a1fd5450a31c3d6
  | 6, 4, 14 => 0x95a487f5b55450a355c007f5b55450a354076002565450a354270318009bdb5545013542760027f7f5af5450a25980095a157f5b55450a6002567f551428d51e58009fe567f5514281a6002567f5dd5450a25980095a317f5b53547d60027f9d9fd5290a3558009d5fd6d551428d56001fd6d5814280e02d8007f5b5671815440e6002567f551428e135580089db5544fa3540e6
  | 6, 4, 15 => 0x25690e1c7f5b5671800002567f5b5599385002567f5b56050a2d5800959fd6d4d517c54600256849b55450a09d8009da566d59c35427600256861b55450a355a7f95a1c859fd5450a7002567f5ea544d51f580095db55450a354266002567f5b55950a355800959fd6d59c589516002567f5b56054c429800959fd6d59c35403696a567f5b560551429c009fdfd5450a3545e6
  | 6, 5, 0 => 0x2567f551428d5005800959fd6d551428ab6002566d5514289609d800959fd6d58157951600278959fd6d59c60580095a1c7f5b55450a60026f959fd6d59c605800959fd6fdb55450a6a22567f5b567151355c0095a2f6d56a5450a69fe5e959fd5450a355c009bdfd545013543d6a22567f5b55410a355c00959fd6d59c480ee60027c7f5b55450a355a567f5b554533428967
  | 6, 5, 1 => 0x256871fd6d551151800959fd6d5714285f6002567f5ec6b10a355a567f5b5545382a4967002567f5b5544d508180095a50871fd5450a6002567f5b5691513c18009da567f5b56047d60026e89dfd6d551355800959fd6d5954cd0a6a22567f5b567181429c009cdfd7b13b428d5600256849fd5450a0f5800959fd6d58154524600276959fd670d50f5800959ff7f551428d56
  | 6, 5, 2 => 0x27f7f5af5450a33d80095a366d58c510d5600256871fd6d58f429800959fd6d551408d56002567f5b55450a141a8895a366d5815450a7002568e1fd6d551429800959fd6d593605516a22567f5e56d50a355c00959fd6d50a17c1d6001fd6d551490d5039800959fd5450a2583d6002888c5fd6d50a355800a22317ddb5428d56002567f5b55e90a2e18007f5b5579513540e6
  | 6, 5, 3 => 0x2567f5b5544d5229800959fd6d5815890a6001fd6d593544d50398009bdfd6d592544d56002567f5b564551355a68979fd6d551428d57002567f5b567167355800959fd75dca6d5516001fd6d55142849039800959fd5450a3548f6001fd6d951428d50318009fe565450a354276002567f5b5654d51f5a567f5b55453846cd570025693dac5450a355800959fd6d50a3245f6
  | 6, 5, 4 => 0x2567f5da544d51f5800a22237f5b5544d560028888df76d551355a6f95a367f5b5670d5700256871fd7b13b429800959fd6d59a428d560027f9d9fd544d51f58009fe567f5512587d6002567f5b56050a02d800959fd6d551150506002567f5b567181545800002567f5b55f10a500288872116d55142980095a276d5513e8d560027f959fd6d59c6058007f551428f43540e6
  | 6, 5, 5 => 0x2567f5b56718110d800959fd6d5814710a6002567f5b561551259800959fd6d551428d46002567f53b428d50a98007f5b5671513540e60025686dfd6d551429800959fd54512428d5600000959fd6d59c12565e7f5b55450a3549270025690dfd6d5511f5800871fd6d50a17c0e6002566d551428cf09d80095a527f551428d56002889d9fd6d58142980095a4f6999c544d56
  | 6, 5, 6 => 0x256875b55450a355800959fd5450a33c3d6002567f5e56d58142980095a276d58f3e8d56001fd6d59c6050a039800966567f5815450a6002568d9b5510d51f5800959fd6d59c4810a6002567f5b55450a079800959fd6d59c604ee6002567f5b568181545800959b5670d509c2160000095a2f7b10a355400959fd70151428d560028895a366d59c3558009d1fd6d551428966
  | 6, 5, 7 => 0x2567f5b5545342a5800959fd6d55148cd56002567f5b558d0a355800959fd6d59c4ec966002567f5b567192605800959fd54513354376002567f5e763151355800959fd6d5514e0b56002568d1b5428d517d8009b9fd76951428d56002567f5b56718151180095a4f795a6428d56002567f5b5354ac17d800959b555551428d56002748d9fd6d50a355800959fd6d583544d56
  | 6, 5, 8 => 0x27e7f5b55450a355800959fd6d55e544d5600278959fd6d59c355800959fd6f551428d56001fd795b5428d5039800959b55450e428d560027f95951428270758009599c544d50f4276a32737f5b55450a355e889da567f5b56050a7002597f551428d50398009cdfd6d50a3545f6001fd6d50a17c50039800959fd769514b90a60026f899b5545013558007f5b5670ee3540e6
  | 6, 5, 9 => 0x2568b2266d5514298009fe747f551428d56002567f5b5670d5161800959fd6d590428d560027f959fd61551355800959b55590a354216002567f5b56718125980095a137f5b55450a60028895a1c6d5511f5800959fd6d551490d5600256871b55450a001800959fd6d56a5447d60026895a186d551429a7c7f5b55450a3543d7002889fdfd5450a259800959b5605511f4276
  | 6, 5, 10 => 0xa22567f5d76d551355c006d5513547d09c0e6959fd6d5815450a0c9c00959fd6e5b5428d56002567f5b560524429a889da367f5b5428d5700256945fd6a951429a76959fd6d581428497002567f5b54ecd510d80095a317f5b56050a60026f959fd6d59535580095a2f5450a3543d6002567f5b5428e51418009f24f7f551428d560027f959fd544cf1f5800959fd6d581490b26
  | 6, 5, 11 => 0x2567f5b5598d51f5800959fd6d551354576a22568d9b55450a355c00959fd6d581354436002567f5b564d513558009a1fd6d57a428c76002567f5ea60551429800959fd6d5664e0a96002567f5ec6d59c6058009fdfd428d517c5e600256899b55450a259800959fd6d55e35443600256871b55450a075800959fd605511f43d6002568d21c6d551429800959fd6d551428496
  | 6, 5, 12 => 0x27c7f5b5428d517d80095a257f5b5544d56002567f551428b80c9800959fd6d587428d56002567f5b55447d069800959fd6d5545450a6002767f5b5528d51f5a76959fd6d59c628d57002317f5b5428d503980095a467f5b5544d56002567f5b56355135580095a186d50a3545f6002567f5b5679514298009fe567f59c4ecd56002567f551428f43558009ce1c7f5b55450a6
  | 6, 5, 13 => 0x1fd5450a2580e03180095a237f5b5605516002567f5b55410a355800a21fc6d551428d560026f7f5b554501331800959b55453435427695a007f5b560551429c00959fd6d551428ce600256871fd6d50a17d800959fd775514cd0a6001fd7a951428d50398009fe4a7f551428d560027f959fd671813558007f5513547d0f40e6a227f9d9fd5450a355c00959fd79d513547d6
  | 6, 5, 14 => 0x27f95a087f5514298009fe5689951428d56002567f5b55cd0a355800959fd6d551428516002567f5b5544e71f5800959fd6d551420d56002566d58c544d509d800959fd6d59c604b269da567f5df6d581429c00959fd428d517c016a225690dfd6d551429c00959fd6d50a2ac5f6002566d50a2585f09d80095a3a7f5b55450a6002567f5b56210a355800959fd6d59c544d56
  | 6, 5, 15 => 0x2567f5b55450a35d800959fd4289617c3d6002567f551428df0f58009f21c7f5b55450a6002567f5b55890a23180088dfd6d5513540e600256871fd6d45f151800959fd545343543d6002567f5b55450a049800959fd6d59e63d0a6002567f5b55450a1c5800a227f7f551428cf600256872186d551429800959fd6d59c6050a6002568bdb56155135580095a4b849fd5450a6
  | 6, 6, 0 => 0x2567f5b54285f141800959fd75db5605516002567f5b5670ee3558009fe567f5775450a60025689db562951355800959b554533428276002567f5b568151355800959fd6d5a35e8d560027f959fd6714e355800959fd631513543d6a2256871fd6d59c545c009fdfd6bd513547d6002566e151428d50918009d9fd6d5814280e60027f959fd5450a345800959fd775513547d6
  | 6, 6, 1 => 0x25674151428d509d8009fe56428d517c27600256871fd5450a00580095a398bdb55450a60025693dd769951355800959fd6d59c524d56002568bdb56713b355a88959fc6d551428d57002567f5b55450a2ed800959fd6d59c63cd56002567f5e56d50a355800959fd6d5956050a600259959fd5450a35580095a4b7f551428966002567f5b5671815d9800959fd6d5023545f6
  | 6, 6, 2 => 0xa22568d9ec6d50a355c00959b5544d51f4276002567f5da6055142980095a4e871b55450a6002567f5b567171545800959b5545382a4276002567f5b517c54141800959fd6d59c6045f6001fd6d595428d503980095a276d4fa3545f60027f9d9fd60551429800959fd6d57a428966002567f5514cd0a0f5800959fd6d50a3542d6001fd75db5544d5039a88959fd6d56a5450a7
  | 6, 6, 3 => 0x2567f5b56714d355800992567f5b56050a6002568c5fd6d50a3558009fdfd5450a2580e6002687f5b554532429a7695a367f5b56050a70027f959fd5450a331800959ca6d5514282760025690e367f5b5671800a22306d551428d56002567f5b567151075800959fd6d55e3547469f256871fd6d551429c00959fd7b19c4ecd5600256831b55450a35580095a407f5b55450a6
  | 6, 6, 4 => 0x2567f5ea5450a35580090dfd6d5514280e6002567f5b5428b21258009fe567f57e5450a6002747f5b5631513558009fe5687151428c16002568d9b560544429800959fd544d51f43d6002567f5b5544d5121800959fd6d5514e0f06002567f5514e0a90f5a567f5b55450a354327001fd76951428d5039800959fd6d566428c760027f95a1c5450a09d8007f5b5670d517c0e6
  | 6, 6, 5 => 0x2567f5b56715a355800959fd6d59c394d56002567f5f45450a3558009fe567f57a428d56002567f5ca5450a0f5800959fd5450a2580c6a26567f5b55450a355c009bdfd6d551404966002568bdfd6d59c355800959fd6d59c2588c6a22567f5e75450a355c0095a27871b5544fa6a22567f5eb5450a355c009fdfd76d51428d56002567f5b5545342e18009fe687f551428c76
  | 6, 6, 6 => 0x25688dfd6d551355800959fd6d5514281c60021c7f5b567151039800a367f7f551428d560027f95a167f55142980095a1c6d56f5450a6001fd6d551430d50298009fd51428d509c26600276959fd6d59c2598008d9b55110a3540e6000009fe767f59c355400959fd6d5513f0d56002566d5514b90a09d800959fd6d59c3fcd5695a367f5b56550a355c009b9b55450a354276
  | 6, 6, 7 => 0x2566d5511f427075800959b554520428276002567f5514b90a0f580095a3b7f5b5428d560027f991fd5450a3558009b9fd5450a3543d6002567f5b5490d517d8009da567f5b56050a60025689dfd6d58f355800959fd6d551460d560000095a437f5b567140095a346d593544d56002567f5b565d51355800959fd6b99c544d56002567f5c55450a355800959fd6d55e3545f6
  | 6, 6, 8 => 0x27f7f551428cf039800959fd74151428b86002887dd51428d50f5800959fd6d5815990a6002747f5b5544d51f58009fe6b7f551428d56002567f5b56999c605800959fd6d50a17c49600288871b55450a039800959fd77951428d560027f9bdfd545013558007f5b55a9514280e6002567f5b5545383f98006d5815450a09c0e69de567f5b55450a355c009da567f5b5354436
  | 6, 6, 9 => 0x2567f5e760551429800959fd6d59c354546002737f5b567151355800999fd6d551428c76002566d551428d5245800959fd545204283d600256871fd6d55e545800959fd6d595428d560027f95a127f5514298009fe76959fd670d56002767f5b56054a429800959fd75db5544d56002566d5625450a09d800959fd6d5933545f6002568d1b56715135580095a4f795b5428d56
  | 6, 6, 10 => 0x2567f5b55451d429a567f5e56d50a3543d700000959fd6d59c5a9400002566d59c604275a226f7f5b567151355c007f5b55990a3540e6002567f5b557551355800959b75450a354276002567f5b56716e355800959fd6d5535450a6002567f5f3795b53558009ee567f5b56050a600256871fd6d5904298009a1fd6d5514289a600256871fd6d5514918007f5815450a0f40e6
  | 6, 6, 11 => 0x1fd79d51428d503980095a4f7f5e5428d5697a567f5b560551429c00959fd7b9b55450a6002567f5da5450a3558007f5514f10a3540e6002567f5f55450a3558007f5b55450a0680e6001fd6d55142cd5039800959fd6d59c3545f6002567f5b55451b22580095a266d5514cd0a6002567f5b5428d5235800959fd589514283d60027f9d9fd5450a3558009fe567f551428966
  | 6, 6, 12 => 0x2567f5e65450a355800959fd6d58151d0a600000959fd671810f540095a1c7f5b5635516002567f5b5671813e9a7695a367f5b5428d57002566d551434d509da8895a36871b55450a70025690dfd6d55142980095a1c7f5b564d516002567f5b55451a429800959fd6d59c354136002567f551428d50b1800959fd745512e07d6002889fdfd544d51f58009fdfd5450a354006
  | 6, 6, 13 => 0x256899b5544d51f580095a3c8c5fd6d50a6002568d9b55110a3558009f1fd6d59c544d560025680151428d50ed800959fd6d551428db6002567f5b5671812d5800959fd6d5513d4d56002568d9b55250a355800959fd6d5514d0cc60027f7f5af6055142980095a186d59c544d56001fd6d551428d51058009fdfd73951428d56002567f5dd6055142980095a276d55141cd56
  | 6, 6, 14 => 0x2567f5da63d0a35580095a057f5b5544d56001fd77551428d50398009a1fd6d5514d0c76002567f5b5428bb17d800959fd6d50a354226002567f5b56714135580095a2b6d551428d5600256871fd6d59c545a568ddfd6d551428d5700256902346d551429800966567f50a3545f6002567f5b5544e81f580095a206d551428d5600256821fd6d5511f5800959fd7bd815450a6
  | 6, 6, 15 => 0x28895a1c6d551429800959fd7a5b5670d56002568bdb55450a25980095a366d59c354276001fd544d51f40e031800959fd6d56a5450a6002566d5815450a09da7b95a367f5b5428d570025c7f5b5544d51f1800959fd6d5775447d6002567f5b55e934355800959fd6715135401695a4f801b55450a355c00959fd5450a3542b6002566d59c5449609d80095a1c7f5b5545086
  | 6, 7, 0 => 0x2567f5b567d51429800959fd6d5514284e6a22747f5b55450a355c00959fd6d59c54450600256871fd795b5429800959a65450a3540f60025995a1c7f551429800959fd6d551428ba6002566d5513544309d80095a1c7f5b5670ee60027f959fd5450a33d800959fd671512583d60027c7f5e56d50a355800a22226d551428d56002568d1ea5450a355800959b53547d17c276
  | 6, 7, 1 => 0x2567f5b5544cc1f5800959fd7a90a3545f6002567f5b55990a3558009fe5667151354276002568b5fd6d5513f9800959fd3547d17c3d6002567f5b55450935580095a367f59c3543d60026795a1c6d551429800959fd605514283d6002567f5b5625814298006d551428d509c0e6000009be266d551355400959fd56151428d56002567f5b5428d50e9a567f5ec6d55a428d57
  | 6, 7, 2 => 0x9a1fd74151428c76002567f5b55450a069800959fd6d55142cd56002567f551428d5041800959fd6d50a3547660025692dfd544d51f58009d9fd6d54a428d56001fd6d5512587d039800959fd6d566545386002567f551354430f580095a366d5715110a6
  | 7, 0, 0 => 0x2566d551428d509c0e70025e959fd6d551428d570025693dfd7b151428d57959fd6d551428d52a4968002567f5f76d5513547d7002567f5b55110a3545f7959fd7b1b55450a3543d80027f959fd5450a354017002567f5b55450a354617002567f5d16d5513547d7000007f551428d50f40e6002567f5b554541428d57001fd6d551428fa3540e700000959fd79d51428d560027f95a1c7f5b55450a700268959fd6d551428967
  | 7, 0, 1 => 0x2567f5b567151354b87002567f5b56bd514289670027f9a2567f551428d57000009fdfd6bd51428d56002567f5b55451b42896700000959fd77551428d5600276959fd6d54a428d57a22567f5b55454f428d580027f959fd54538428d57002567f5b55450a35470700256871fd6d551428ee7002567f5b5428d52585f7002567f5b5671513547d7002567f5b55450a258927002567f5e96d551428d57002568d9b55450a354277
  | 7, 0, 2 => 0x2887f5f76d551428d5700256819fd6d5513547d7002567f5b55450a3545b70026d959fd6d551428d5700256871fd6d551428967a22567f5b55453b428d58002567f5b5428e53545f7002567f5b554533428d57002567f5b55450a404967002567f551428d50f4357002567f5ec6d50a3545f7002567f5b569951428d57002568d9fd5450a3543d700256871fd6d5515110a7002567f551428d50f40e7002567f5b55450a3545e7
  | 7, 0, 3 => 0x2567f5b56ad51428d57002567f5b55454c428d57002567f5b55450a3e8d5700000959fd6d5512587d600256871fd7b1b55450a7002567f5b554538354a97002567f5b5428d52c85f70027f959fd5450a418d570028e9fe567f551428d57001fd6d551428d50380b70027f959fd6bd51428d57002566d551428f3354277002567f5b560551428c77a22567f5b560551428d58002567f5b554548428d5700000959b55450a354276
  | 7, 0, 4 => 0x2567f5b55450a374d57002567f5b55450a354af70027f95a1c7f551428d570025689dfd6d5513547d7002567f5b55450a3542a7002567f5b55450a354b57002567f551428f33543d700266959fd6d551428d570025682dfd6d551428d570027f959fd5450a404d57002567f5ca6d551428d57001fd6d551428d531c0e7002566d551428d509c1f7001fd6d9b55450a3540e7959fd6d5815450a35449800000959fd5450a3543d6
  | 7, 0, 5 => 0x2566d5515290a35427700000959b55450a09c1d6002567f5b560551428f07002567f5b563d0a3e8d57002567f5b55452e428d57002567f5b55450a3e4d5700276959fd6d5513547d7000009fe567f5513547d6a22567f5b567151428d58002567f5b5605514ed0a7002567f5f96d551428d5700256871fd6d551428b270025693dfd6d5513547d7002567f5b5428d517c5470026f959fd6d59c544d57002567f5b554528428d57
  | 7, 0, 6 => 0x2567f5b558951428d5700256871fd6d5514285f7002567f5d16d5815450a7959fd6d551428d52e0968002567f5515290a3543d7002567f5b55450a354c67001fd6d5815450a3540e7002567f5b554520428d57002567f5b569551428d570025693db569951428d57000009d1fd6d551428d5600000959fd6d585544d56002567f5b5691815450a7001fd6d5514ed0a3540e7002567f5b55990a354a9795a367f5b55450a354c78
  | 7, 0, 7 => 0x2889d9fd6d551428d570025689db55450a3e8d57002567f5b55450a354b77001fd745b55450a3540e700288959fd6d55142896700000959fd74551428b8600000a227f7f551428d560025693dfd69951428d570028a959fd6d551428d57002567f5b55450a354907959fd6d5a65450a3543d8002567f5f76d5815450a700000959fd6d59c4ecd56002567f5b55450a3540b7002567f5b55450a3546870027f959fd6d59c544d57
  | 7, 0, 8 => 0x2567f5cd6d551428d57001fd6d59c5450a3540e70000095a266d551428d56002567f5b55450a17c507002567f5b5671513b8d57002567f5b567151354437002567f5b55451c428d57002566d551428d50f4277001fd7ddb55450a3540e70026f95a277f5b5544d5700274959fd6d551428d57002567f5df6d5513ccd57002567f5b55450a354c7700000959fd6d59c604d56002567f5b5671815450a7002567f5b66d551428d57
  | 7, 0, 9 => 0xa2276959fd6d551428d58002889fe567f551428d5700000959fd6d5775450a6002566d551428d52a427700268959fd6d5513547d7002567f5b567192544d57002567f5b5545383547d7002567f5b567151510d57a225693dfd6d551428d58002567f5b56990a3545f7002566d551428d5304277002567f5b86d551428d57002567f5b55454f428d57002567f5b5428d517c5e70000095a087f5b55450a6002567f5e56d551428d57
  | 7, 0, 10 => 0x27c7f5b569951428d57002567f5b554524354b27002567f5c76d551428d5700257959fd6d551428d5700000959b5428d517c2769be567f5b55450a354968002567f5b567151354967002567f5b562951428d57000007f551428d50380c6002567f551428d53043d7002567f5b55453b428d57002567f5b5428d517c5b7002567f5fb6d551428d5700256929fd6d551428d57002567f551428d50f427700256955fd6d551428d57
  | 7, 0, 11 => 0x959fd428d517c3d6002567f5b5428fa3545f79be567f5ec6d551428d58002567f5ec6d59c544d57002567f5b569151428d57002567f5b554533429017002567f5b554524428d57002567f5b55450a354a77002567f5b560551428d5700256871fd6d5a65450a7002567f5df6d551428967002567f5b55450a3c0d57002567f551428d52a43d7002567f5be6d551428d57002568c5fd6d551428d57002567f5b557951428d57
  | 7, 0, 12 => 0x2567f5f76d551428d57002567f5b55454e428d57000009a1fd6d551428c76002567f5b5545013547d70000095a1c6d551428c160025693dfd6d5815450a7002567f5b55450a3dcd57002567f551428d50380c7002567f5d16d551428d57002567f5b564d51428d570000095a1c6d5514282760000095a4b7f551428d56000007f5b55450a2580e60025689dfd6d5815450a700000959fd6d551428cc6002567f5b56bd513547d7
  | 7, 0, 13 => 0x24f7f5b55450a3540e7002567f5b55450a3f8d57002567f5bb6d551428d570000095a1c7f5514283d600256871fd6d551428fa7002567f5b55dd515290a7002567f5d46d551428d57002567f5b55450a354897002567f5b567151354b2700276959fd6d5815450a79da567f5df6d551428d5800256871fd6d5513547d700000959fd6d57a428d56000009fe567f5815450a60027f959fd77d51428d57002277f5b55450a3540e7
  | 7, 0, 14 => 0x2567f5b55450a3c8d57002567f5b5671513545f7002567f5b56710a3b8d5700000959fd5450a3540c6000009bdfd6d551404d56002567f5db6d551428d5700268959fd6d551428c77002567f5b565551428d57002567f5ec6d53b428d57002568d9fd6d551428967002767f5b55450a3540e7002567f5b55450a2580e7000009fdfd5450a3540e6002567f5b554525428d570026f959fd6d5514e0d57002567f5b567151428d57
  | 7, 0, 15 => 0x25c959fd6d5513547d700000959fd6d55142896600264959fd6d551428d57002566d551428d51f4277002567f551428d50f4397002567f5b5428d531c5f79da568d9fd6d551428d580027f95a367f551428d57002567f5b55450a3549f70027f959fd5450a3540e7002567f5b55450a414d570028d959fd6d551428d5700256819fd6d551428d57002566d551428d509c2670000095a127f5b55450a6000009da567f5b5670d56
  | 7, 1, 0 => 0x28a95a1c7f5b55450a700268959fd6d5815450a7002737f5b55453b428d57002567f551428d51f43d7002567f5b5605514e10a70025689dfd6d551428d570026b959fd6d551428d5700256861b55450a354c77002566d551428d52e02770026f959fd6d551404d57002568d9b554544428d57002567f5b55450a3cc967002567f5b56050a354b27a3a88959fd6d551428d58002567f5b56a951428d57002567f5b55450a354697
  | 7, 1, 1 => 0x25688dfd6d551428d5700288959fd6d5513547d7002567f5b55450a3540070027f959fd5450a3ccd57002687f5b55450a3540e700276959fd6d551428d57002567f5b54ed0a3545f7001fd6d5514e10a3540e7000009fe567f551428d56002567f551428d52e03d7002567f5b56b151428d57002567f5b55450a41cd570025693dfd6d551428d5700256871fd6d551428c77002567f5b55450f428d57002567f5b55450a3548c7
  | 7, 1, 2 => 0x2567f5b55450a3541d7002767f5b55454a428d57002567f5b55454a42896700000959fd6d551428cf6002568d1fd6d551428d57002567f5b56bd815450a7002567f5ce6d551428d57002567f5b559951428d57002567f5e26d551428d57002567f5b56999c544d57002567f5b55c551428d57002567f5b55450a3543c7002567f5b55450a354297002567f5b56050a3545f70027f959fd7f151428d5700280959fd6d551428d57
  | 7, 1, 3 => 0x95a2f6d551428d56002567f5e56d5a6428d57002567f5b56056f5450a7002567f5f76d50a3545f700256871fd6d5815450a70026f959b55450a354277001fd6d5af5450a3540e795a367f5b554538428d5800000959b567151354276002567f5d16d50a3545f7002567f5b560551429017002567f5d76d551428d570027b959fd6d551428d579a2567f5b55450a35408800256871fd6d5514ed0a7002567f5b55450a354a57
  | 7, 1, 4 => 0x1fd6d551428d50380a700256861fd6d551428d5700000959fd6d5815447d6002567f5df6d5513547d70021c7f5b55450a3540e70026f959fd5450a3543d70027f959fd5454a428d57002567f5cf6d551428d57002567f5b554547428d5700000959fd671513543d6002567f5b55450a354017002567f5b5671513e8d57002567f5b56710a3545f7002567f5dc6d551428d57002567f5bb6d50a3545f7001fd6d551429013540e7
  | 7, 1, 5 => 0x2567f5b55450a400d57002567f5b55450a354217002567f5b55450a30496700256871fd6d59c5450a700256871fd6d551428fe7002567f551428d50f43b700268959fd6d551428d57002567f5b55450a258277002567f5b554538428d57000007f5b5544d51f40e600256871fd7ddb55450a7002567f5b55450a354b17002567f5b55450a2583d7002567f5e754544428d5700256871fd745b55450a7002567f5b567151354b57
  | 7, 1, 6 => 0x27f959fd5450a354277002567f5b5544d51f40e700000959fd6d58c544d56002567f5b562551428d570027f959fd5450a3543d700000959fd6d50a2585f6002567f5b55450a35492700000959fd6d5514d0d5697a567f5b55450a35496895a4f7f5b55450a3543d800256939fd6d551428d57002567f5b55450a388d57002567f5b55450a2a4967002567f5b5544d51f47c795a367f5b55450a404d580027f959b55450a354277
  | 7, 1, 7 => 0x25693dfd6d50a3545f7002567f5b55450a404d5700000959fd6d5514cd0a60027f959fd5450a354a97002566d5515110a354277002567f5b55450a3543770025689dfd6d5513e8d570025689dfd6d50a3545f70027f959fd5450a354c17002567f5b55450a418d570028e959fd6d551428d57002567f5b56bd51428d57002568d9fd6d5513547d7002566d551428ee354277002567f5b55451b428d570025687dfd6d551428d57
  | 7, 1, 8 => 0x959fd74151428d5600288959fd6d5815450a7a22567f5df6d551428d58002566d551428d525827700276959fd6d50a3545f7002567f5b55450a3540a7000009fe567f50a3545f600256871fd6d5aa5450a7002567f5b55bd51428d57002567f5d76d5a6544d5700256871fd6d551428d57002567f5b567151354c7700256845fd6d551428d570025b959fd6d551428d5700256841fd6d551428d57002567f551428ee3543d7
  | 7, 1, 9 => 0x959fd729b55450a60025693e1c7f5b55450a7002567f551428d52583d7002887f5b55450a3540e7002567f5b5544f33547d7002567f5b560551428497002567b1b55450a35427700256945fd6d551428d57002567f5b5544d51f477700000959fd6d5513547d6002567f5b554542428d5700000959fd6d5514e0a960025689e1c7f5b55450a7002567f5c16d55142896700256801fd5450a3543d7002567f5515110a3543d7
  | 7, 1, 10 => 0x2567f5b55450a354867002567f55a5450a3543d7002566d551428d52c8277959fd7b1b55450a3542a8002567f5b567181544d57000009b9fd6d551428d56002567f5b55450a354887002566d5565450a354277002567f5ec5450a3543d7002568b5fd6d551428d57002567f5b56718a544d57002567f5b5671514ecd570027695a1c7f5b55450a7000009fe56871fd5450a6002567f5b55450a35450700256839fd6d551428d57
  | 7, 1, 11 => 0x2567f5d16d59c544d5700000959fd6d5514810a6002567f5b55450a2587d7002567f551428d52c83d7001fd6d5514310a3540e700000a21f76d551428d560026f959fd6d551428cc795a4f7f5b55450a3540f8002567f5da5450a3e8d57a22568d9fd6d551428d580025c959fd6d551428d57002567f5df6d5815450a7002567f5b56919c544d57002747f5b554544428d5700268959fd6d5514e10a700000959fd6d5514b90a6
  | 7, 1, 12 => 0x288959f76d551428d57002567f5b55450a2588e7002566d551428d517c27700256871fd6d55151d0a7002567f55144d0a3543d700000959fd6d5625450a600268959fd6d50a3545f70026e959fd6d551428d5700259959fd6d551428d57002567f5b55450a2e0967002567f5f76d59c544d57002567f5b54e10a3545f7002567f5b55450a354a87000007f5b5605514280e6001fd77db55450a3540e7002567f5b55454a3547d7
  | 7, 1, 13 => 0x2567f5b55450a35449700271959fd6d551428d570027f959fd5450a354b87002568d9fd6d5815450a70026895a1c7f5b55450a7002567f5b55450a3c4d57002567f5b5605514280e7002567f551428d517c3d700256871fd6d5514e10a7002567f5b55452b428d57002567f5b55450a3acd57002839fe567f551428d570027f959fd5450a3547d7959fd6d551428d531c96800000002567f5b567181500288959fd6d551428d57
  | 7, 1, 14 => 0x25b959fd6d50a3545f7002567f5b5544d53047d7002567f5b55e951428d57002567f5b55450a354a67002567f5b5429013545f7002567f5b55450a354c07002567f5b5544d51f4277002367f5b55450a3540e7002567f5b55450a3547f7002567f5b55450a354be7002567f5ea6d551428d57002567f5b5544d51f43d7002567f5b561551428d5700256821fd6d55142896700267959fd6d551428d57002567f5b56bd0a3545f7
  | 7, 1, 15 => 0x2567f5b567181428d570000095a367f5b5670d56959fd6d5815450a35496800000959fd6d5815450a6002567f5df6d551428d57002567f5b55450a354b0700256871fd6d5af5450a7002567f5b55450c428d57002567f5b5544d52a47d7002567f5b56713b428d570026f959fd6d55142896700000959fd6d59c544966002568c5fd7ddb5428d5700256871fd6d50a3545f7959fd745b55450a354328002567f5b55450a354247
  | 7, 2, 0 => 0x256811fd6d551428d57002567f5e86d551428d570025688dfd7ddb5544d57000007f5b55450a3540e69be5693dfd6d551428d58002567f5b5428d517c5070025693dfd6d59c544d5700256872117f5b55450a7002567f5b554530428d5700000959fd6d55135443600256871fd6d5514290170000095a4f69951428d56002566d5a65450a354277002567f5b560551428f370025689dfd6d59c544d5700000959fd6d4d51f45f6
  | 7, 2, 1 => 0x27f9d9fd6d551428d570027f959fd6d551428967002569461c7f5b55450a7001fd6d551428d50380970000095a1c7f5b55447d6002567f5b55450a3547c7002567f5b55450a354a47002567f5a65450a3543d70028895a276d551428d57001fe7f5b55450a3540e700276959fd6d59c544d570027f9be567f551428d5700256925fd6d551428d57002567f5b55450a354647000009fe567f59c544d56001fd6d551428f33540e7
  | 7, 2, 2 => 0x2567f551428fa3543d7002566d551428dd354277002567f5b55453a428d57002567f5b55450a3543570027b959fd6d59c544d57002567f5b5605515290a7002568b61c7f5b55450a7002568d9fd6d551428d57002567f5b55450a3543f7002567f5b55450a3540e70000095951428d50f4276002567f5b55450a3540870025690dfd6d5815450a7002566d551428fa354277002567f5da6d551428d5700000959fd77d513ccd56
  | 7, 2, 3 => 0x27f959fd5450a3b8d5700000959fd6d581428b260027f959fd6d551428cf7002567f5b55450a35477700000959fd6d551428d56002568d9fd6d544428d5700276959fd6d581428d5700288959fd6d50a3545f7002567f5b5544ea3547d7002567f5b554544428967002567f5b55450a31ca97002567f5b554543428d57001fd6d5515290a3540e7959fd77db55450a3542e8002567f5b55a9514ed0a7002567f5b55450a3b8967
  | 7, 2, 4 => 0x2567f5b55450a3541f7002567f5b5605514282770027f959fd54544428d57002567f5ec6d551428967002567f5b55450a354097002567f5f66d551428d57002567f5b5605514283d7959fd77db55450a3543d8002567f5fc6d551428d5700268959fd6d59c544d57002567f9fd6d551428d57002567f5b55450a354d27002567f5b55450a354427002567f5b5671514e0d5700256885fd6d551428d57002567f5b55450a3ccd57
  | 7, 2, 5 => 0x2567f5b560551428a970027f959fd5450a354967002566d551428d531c27700000959fd6d58f428d56002568d9fd7b1b5428d57002567f5b56c951428d57001fd6d551428d50f40e7002567f5e76d551428d57002567f5b55450a3b4d570026f7f5b55450a404d57002567f5b560551428c17002567f5f06d5815450a7002567f5b5544d52e07d70028895a1c7f5b55450a700000959fd6d5513545460025693dfd77d51428d57
  | 7, 2, 6 => 0x2566e1b55450a354277001fd6d551428d52a40e70025694dfd6d551428d57002567f551428d531c3d700000959fd6d5715450a60025693e366d551428d5700000959fd6d5814285f6002567f5df6d50a3545f70025690dfd6d551428d57002567f5b55450a2c8967002567f5b56bd9c544d57001fd6d551428d53040e700276959fd6d59c428d57001fd6d551428d509c0e79da567f5b55450a354968002567f5b56cd51428d57
  | 7, 2, 7 => 0x2567f5b55450a3542e7002568c1fd6d551428d57002567f5d56d551428d57002566d5514ed0a354277002567f5b55450a3e0d5700256811fd6d50a3545f795a367f5b55450a3543d800256871fd6d59c544d57000007f5b5428d517c0e6002567f5b567151404d570027f7f5b56bd51428d57002567f5dd6d551428d57002567f5b55454a428d5700000959fd6d5514281d600000959fd7b13b428d560027f959fd7b151428d57
  | 7, 2, 8 => 0x2567f5b5428d517c0e7a22567f5b55450a3547d800000871fd6d5514280e60027f959fd5450a354cf7002567f5514ed0a3543d7002567f5b55450a410d57002567f5b55450a2585f70028895a1c6d551428d570026f959fd6d5513547d7002567f5b55a951428d57002566d5815450a3542770027f959fd5450a354b27002879fe567f551428d57002567f5b560951428d5700256871fd77db55450a700257959b55450a354277
  | 7, 2, 9 => 0x27f959fd5450a3545f7002567f5b55450a354c17002567f5f06d551428d570000095a346d551428d569fe56871fd6d551428d589a2567f5b55450a354968002567f5b55450a3541a7002567f5b55450a354277002567ddb55450a354277959fd6d5514e10a354968002567f5b55450a31cb87002567f5b554516428d57002567f5b55450a3543d700256745b55450a354277002567f5815450a3543d7002568d9fd6d50a3545f7
  | 7, 2, 10 => 0x2567f5b55450a354bf700000959fd6d50a3545f6002567f5c86d551428d57959fd6d551428d5258928002567f5b5615514ecd570027f959fd6d5513547d7002889bdfd6d551428d570025e959fd6d551428967002567f5f75450a3543d7002568da1c7f5b55450a7002567f5b55450a354a9700256871fd6d5514280e7002567f5b563151510d57000009cdfd6d551428d56002567f5d15450a3543d7002566d59c5450a354277
  | 7, 2, 11 => 0x2567f5b55450a09c1d70000095a1c7f5b55450a6002567f5b5605675450a700288959fd6d59c544d57959fd6d55142901354968001fd6d551428d51f40e7000009f1fd6d551428d56002567f5b5544ee3547d700273959fd6d551428d5700000959fd6d4d517c546002567f5b560551428b870000095a186d551428d56002567f5b569951428967002567f5b5605514287d7002567f5b5428f33545f7002567f59c5450a3543d7
  | 7, 2, 12 => 0x27f959fd69951428d57002567f5b5544d52587d7002567f5b554534428d57002567f5c16d551428d57002567f5d16d551428b87002567f5b56550a404d57002889fdfd6d551428d57002567f5b554539428d5700000959fd5450a354016001fd6d551428d52e00e7002568d1b55454a428d5700256871fd6d551428f37002567f5b55d151428d5700000959b55450a258276002567f5b5545443547d795a1c7f5b55450a354968
  | 7, 2, 13 => 0x256889fd6d551428d57002567f5b55450a3540f7002567f5ec6d5513547d7002567f5b55450a354037002567f5b55450a354c470025693db55450a35427700000959fd6d551428506002566d55143d0a354277002567f5b55450a354b670027c959fd6d551428d57002567f5b55290a3545f7002567f5b563151428d5700000959fd5450a2583d6002567f5b55450a3e89670025689db55450a3542779da567f5b569951428d58
  | 7, 2, 14 => 0x278959fd6d5815450a7002567f5b55450a3a8d57002567f5b55450a3543970026f959fd6d5815450a70025693dfd5450a3543d700000959fd6d59c605516002567f5df6d59c544d570000095a276d5513e8d56a227f959fd6d551428d58002567f5b554520428ee7a22567f5b56d151428d580025690e1c7f5b55450a7002567f5b55e90a354c7700276959b55450a3542770025689dfd5450a3543d7000009fe565450a354276
  | 7, 2, 15 => 0x283959fd6d551428d5700256925fd6d59c544d57002567f5b55450a3547d7002567f5b554538428a970026f7f5b55450a3540e7002567f5b5544d51f4747000007f5b5671513540e6002567f5b5544d51f47a7002567f5b5544d52c87d7002566d551428d509c1d700276959fd5450a3543d700256899fd6d551428d57002567f5b55450a3542670027f959fd5450a3e8d5700256871fd6d5515290a7001fd6d551428d50380c7
  | 7, 3, 0 => 0x2567f5b5428d52a45f7002567f5b55450a25890700000959fd6d55e544d56002567f5b559d51428d57002567f5b56c551428d57002567f5b5428d53045f7002567f5b558951428967a22567f5b554544428d5800261959fd6d551428d57002567f5b5428d517c277002567f5b55450a354b870025692dfd6d551428d57002567f5b54590a3545f7002567f5b5428d517c3d7002567f551428d50f43c7001fd6d551428da3540e7
  | 7, 3, 1 => 0x2567f5b55450a35482700256871fd6d5514281a700256871fd6d5514282770025692dfd7dd51428d5700256871fd6d5514283d7002567f5b5544d51f45f79be568d9fd6d551428d58002568d9fd6d59c544d57002567f5b55450a31c96700000959fd6d551490d56a22567f5b55450a354968002567f5b5671513540e7001fd6d551428d50380d7002567f5d15450a354b87002567f5b55450a3548e70027f959fd6d5815450a7
  | 7, 3, 2 => 0x2567f5514e10a3543d7002567f5b55450a3540c700256871fd6d551428a97002567f5b560551428ee7002566d551428d509c217002567f5b554532428d570028895a366d551428d5700000959fd6d593544d5600256821fd6d551428d5700268959b55450a354277a22567f5ec6d551428d5800256871fd6d551428c17002566d5514e10a35427700000959fd6d5514284960027f7f5b55450a3540e70025689dfd77db5544d57
  | 7, 3, 3 => 0x2566d5af5450a354277002567f5b560551428967002567f5b55450a354177002567f5b55450a368d57002567f5b5671513ccd5700278959fd6d551428d570026f959fd6d551428d5700000959fd6d59c544d56001fd6d551428ee3540e7002567f5b55453b428967002567f5dd5450a404d5700268959fd5450a3543d70000095a1c7f5b54285f6002567f5b5605515110a70027f959fd5450a354c77002567f5b55dd51428d57
  | 7, 3, 4 => 0x959fd795b5428d5600000966567f551428d56002567f5ec6d5815450a7001fd6d551428d52580e7002567f5b55450a3543b700256849fd7ddb55450a700000959fd6d50a17c506002566d55142901354277002567f5b55450a354cc700000959fd6d59c3b8d56002567f5b5544d51f4707002567f5f66d59c544d57002567f5b55450a35458700000959fd6d59c6050a6001fd6d5515110a3540e7002567f551428e23543d7
  | 7, 3, 5 => 0x2567f551429013543d7002567f5b55450a3549d7002567f5b55450a354067002567f5fa6d551428d57002567f5f76d551428967002687f5b55450a354c77002567f551428d50f4377002567f5ca6d5a65450a700256871b55450a354c17002567f5b564d51528d57002567f5b55450a3540d7002567f5d16d5514289670027f959fd5453b428d5700256871b55450a354277002567f5b5699513547d7002567f5af5450a3543d7
  | 7, 3, 6 => 0x2568d9fd6d59c428d57002567f5b55450a3543270000095a317f5b5428d56002567f5b567151528d57002567f5b560551428b27002567f5b567151428967002567f5b55450a3549a700256871fd5450a3543d7002567f5b55452c428d570027f959fd6d551428d5700000959b5544d51f4276002567f5b554538428b87002567f5b56d151428d57001fd7b1b55450a3540e7002567f5b55450a2588970027f959fd60551428d57
  | 7, 3, 7 => 0x2568bdb55453b428d57002567f5b563d51428d57002567f5b5428d52e05f7002567f5b5605765450a7002567f5b567182544d57002567f5b55450a3b8d570027f959fd7dd51428d570027f959fd5454e428d57002567f5b55450a354437001fd6d551428d52c80e700000959fd7a951428d5600000959fd544d51f43d60027f959fd74551428d57002567f5b5544fa3547d7002567f5b5428d51f45f7001fd6d5525450a3540e7
  | 7, 3, 8 => 0x2567f5b55450a354967002567f5df5450a3ccd57002567f5b55452e428fa7002567f5b55450a3b0d570026e7f5b55450a3e8d57000009da567f5b56050a6002567f5b5605514285f700256871fd6d5514287d7002567f5b554534354c770000095a237f5b5544d56002567f5b564951428d5700256801fd6d551428d5700256849fd6d551428d57002567f5b554544428d570027f959fd67151428d57002567f5b554549428d57
  | 7, 3, 9 => 0x2567f5b567151354a97002568bdfd6d551428d57002567f5b55450a2588c700000959fd6d595428d56002567f5ec6d551428d570025689dfd6d55142896700000959fd75db5544d56002567f5b567151354c17001fd6d551428d517c0e7002567f5b55454d428d57002567f5b567151354277a22567f5b569951428d580025690e367f5b55450a700256871fd6d551428b87002567f5b5671513543d7002567f5ec5453b428d57
  | 7, 3, 10 => 0x26f959fd6d50a3545f700256899b55450a404d5700000959fd6d59c3545f6002567f5b55450a354a1700276959fd6d551428967002567f5d05450a354c77000009fe767f551428d56002567f5b55c5515110a7000009fe567f551428966002567f5b55450a3fcd5700259959fd5450a3543d700288959b55450a354277002567f5b556951428d57002567f5b55450a394d570025693dfd6d551428967002567f5ea5454a428d57
  | 7, 3, 11 => 0x2567f5b55450a354cf79fe567f5b55450a3543d80027f95a277f551428d57002567f5b55450a354747002567f5b55450a3547a7002567f5b5428d517c58700288959fd5450a3543d70027695a367f5b5428d57002567f5b55450a354b2700287959fd6d551428d570000095a437f5b55450a6002567f5b5544d531c7d7002567f5b554951428d57002567f5b555951428d57002567f5b55450a354c5700000959fd76951428d56
  | 7, 3, 12 => 0x2567f5b55b951428d57002809fe567f551428d57001fd6d5a65450a3540e7002567f5b55450a354cd7002567f5b55450a3545470028b959fd6d551428d57002567f5c46d551428d570027f9da567f551428d57002567f5b55d951428d57002566d551428d509c2470026f95a1c7f5b55450a7002567f5b554513428d570000095a1c7f5b5671516002567f5b5699815450a70027f95a4f7f551428d570000095a366d544428d56
  | 7, 3, 13 => 0x2567f5b560551428fa7000006d551428d509c0e6002567f5b5605513547d7002567f5b55450a354137002567f5be6d5513547d7002567f5b5579513547d7002567f5d06d551428d57000009fe567f551428cf6002567f5b55450a3545f70027f959fd6d50a3545f700000a2256871b55450a6002567f5e36d551428d57002567f5b55453b3547d700000959fd6d56a5450a600000959b5605514282760025677db55450a354277
  | 7, 3, 14 => 0x959fd6d5514281a6002567f5b5428ee3545f7959fd6d5514e10a354698002567f5b554538428967000009d9fd6d54a428d56002567f5b5544d517c547959fd6d551428d52583d800000959fd6d566428d5600000959fd605514283d6002567f5df5450a3543d7
  | 8, 0, 0 => 0x959fd6d5514e10a355e76959fd6d551428d570027f959fd5450a355a5693dfd6d551428d5795a277f5b55450a355c00959fd6d551428966959fd6d59c5450a355e567f5f76d551428d57959fd745b55450a355e567f5b560551428d57959fd6d5514ed0a355e567f5b55450a354c77002567f551428d50f5a567f5b55450a3e8d57002566d551428d509da567f5b569951428d57
  | 8, 0, 1 => 0x959fd6d551428d509de567f5b55450a3543d7959fd6d5515290a355e567f5b55450a3ccd57002567f5b55450a355a568d9fd6d551428d57959fd6d551428d5039c007f5b55450a3540e6002567f5b560551429a567f5df6d551428d57a22567f5b55450a355c00959fd6d5513547d695a1c7f5b55450a355e567f5b55450a404d57959fd6d5af5450a355e68959fd6d551428d57
  | 8, 0, 2 => 0x2567f5b55450a3545f7959fd6d551428d52c9e567f5ec6d551428d57959fd6d551428d5259e567f5b554544428d57959fd6d551428ee355e7f959fd6d551428d579be567f5b55450a355c00959fd6d59c544d56959fd6d551428d52e1e567f5b55450a3547d700256871fd6d551429800959fd6d50a3545f6959fd6d551428d52a5e567f5b55450a354c17
  | 9, 0, 0 => 0x959fd6d551428d56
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
  | 0, 0 => 0xfffffffff00ff0fc0fc100fffffffff00fffffffff00ffffc003f00fffffffff00ff003ffff0000fffffff
  | 0, 1 => 0xf00003ffff00fffffffff00ff00000000000ffc00000000003ffc00000f03f03e00f00f38e39000ff0c71c6
  | 0, 2 => 0xff000fc0fc1ff00fffffffffffffc003fff00fffffffff00ffc003f00000f00039ff00f0c00060fff003ffff
  | 0, 3 => 0xf03f03e00f00f38e3900000f38e39ff0ff0c71c6ff00fffffffff00f0c71c6ffff0fc0fc1ff00fffffff
  | 0, 4 => 0xff00fffffffff000000000f000ffc0000f000ffc000000000f3fff90000003ffc00000003ffc00000f03f03e
  | 0, 5 => 0xfff003ffff0fff0000fc1ffffffc003f0fff003ffff0fff003ffff0fff000003ffffffffffffffff0000000
  | 0, 6 => 0x3f03e00f00f38e3900f00038e39ff0ff0c71c60fff003ffff0f0f00071c6ffff0fc0fc10fff003ffff
  | 0, 7 => 0xffffffffff0f00ffc00000fff003ffff0f00000000000ff00000000000003ffc00000003ffc00000f03f03e
  | 0, 8 => 0xffff0fc0fc1ffffffc003fffff0fc0fc1ffffffc003fffff0fc0001fffffffffffff000000000f0ffffc0000
  | 0, 9 => 0xffffffc0007ff0ff0c71c6ff0ff0c71c6ff0ff0c71c6ffffffc003fffffffc0007ff0ff0c0006ffff0fc0fc1
  | 0, 10 => 0xf03f03e0000f03f03e0000f03f03e0000f00003e00f00f38e3900f00f38e3900f00f38e3900f00f00039
  | 0, 11 => 0xffffffc003fff00000000000ff0f0003900ff000000000ff0000000f000ffc0000f000ffc0000f000ffc0000
  | 0, 12 => 0xff00000000000ff0000000f000fffffc0fffffffffffff00000000000ff003ffc0fffffffffffff00003ffc0
  | 0, 13 => 0xff0ff0c01c6ffff0fc01c1ff0f00c71c6ff0ff0c71c6ff0ff0c71c6ffff0fc0fc1ff0f00c01c0fffffffffff
  | 0, 14 => 0xf0000fc00000000003ffc00000003ffc000000000fc000f00f00e3900f00f38e3900f00f38e3900f00f00e01
  | 0, 15 => 0xfffffffffffff00f03f03effff0fc0fc1ff00000000000ff000000000ff0000000f000ffc0000f000ffc0000
  | 1, 0 => 0xf000ffeffff0fffffff0000fff03effff0fc7fc7ffff0fc0ffffffffffffffff00000000000fff03f03e
  | 1, 1 => 0xf000ffc0000f000f0c00000000003ffc0000000071c00000f00703e0000f03f03e0000f007006ffffffc0fff
  | 1, 2 => 0xfffff0fffffff0ff0c71c6ff0f0000000ff00f0c0000ff00f007006ff00000000000ff0000000000f0000000
  | 1, 3 => 0xfffff0ffffff0f0f0f8e39ff0ffffffff000f0f38e39ff0ff0fffffffffffffffffff00f38e39ffffffc7fc7
  | 1, 4 => 0x38000ffffffc7fc700000007fc000f0ff07e07ffffffc71ff00f00f071f9
  | 1, 5 => 0xff0f00f81f8fffffff803f0000f03803e00f00f3803900000f38e390000003803800000000000
  | 1, 6 => 0x38e38ff0ff0f8e0600000f38e3900000038e000000000000000000000000
  | 1, 7 => 0xf38e0000000f380380f0f0f071c600f00f00e0100f00f0003900000f38e390000ffc000000000f00000
  | 1, 8 => 0xf00f0000000f00038e0000f00038038fff0f0c71c600f00f0003900f0000000000000000000
  | 1, 9 => 0xf0000000000038e3800000038e000000003803800000000000000ff0c71c600f00f0003900000f38e39
  | 1, 10 => 0xff0ff8ff900ff0f3ffff00f00f38e3900f00f0000000f0003803800f0000000000000f38e0000000f38038
  | 1, 11 => 0xf00f3fff900f00f3fe3ffff0fffffffff00fffffff00f00f3fff900fffffffff00ff0f38e3900f00f3fff9
  | 1, 12 => 0xf00f38ff9ffff0ff8fc1fffffff8e3fffffffc003f00ff0f38e390fff0f3ffff0fff003ffff00ff0f38e39
  | 1, 13 => 0xffff0fff0010000003f000000000000000000000000000000000000ffff0ff8ff9ffff0fc0fc100ff0f38e39
  | 1, 14 => 0xf0380380ffff000fc10000f00003e0000ffc00000000f00000000000000000000000000000000003f038
  | 1, 15 => 0x3f00000000038038ff000fc0fc10000f00003e00fffffffff00000000000000000000000000f03f000
  | 2, 0 => 0xf0000000000003f0000000003803800ff0fc0fc10000f00003e000000000000000f000000
  | 2, 1 => 0xff00fffffffff00fffffff0000f03fffe00fffffffff0000f03fffe0000f03f03e0000f00000000000038038
  | 2, 2 => 0xff0ff0ff1c6ffffffff03fffffffc003fffffffc003f0ffff03ffff0fff003ffff0fff003ffff0000f03fffe
  | 2, 3 => 0xf00f38e3900f00f38e3900f00f38e390000003fe00ff0ff0ff1feff0ff0c71c6ff0ff0c71c60000f03f1fe
  | 2, 4 => 0xf00f38e3900f00f38e390000ff000000000f03fe3e0000f03f03e0000f03f03e0000f03f03e00f00f3fe39
  | 2, 5 => 0xf03f03e00f00f38e3900f00f38e3900f000000000000ff3f03e0000f03f03e0000f03f03e00f0ff38e39
  | 2, 6 => 0xf00f38e390000f03fe3e00f00f3fe390000f03f03e00f00f38e390000000000000f00f3fe3900f0f03f03e
  | 2, 7 => 0xfff000003fff00fffffff00fffffffff0000ffc000000000000000000000000000000000000000f0ff3fe3f
  | 2, 8 => 0x38e00ff00ffc003f00fffffffff00000000000000000000000000003f00000000038e0000000000fc0
  | 2, 9 => 0x3f00000000038e0000ffffc003f00000000000000000000000000003f000
  | 2, 10 => 0x3fffeff00fffffffff00fffffff00000f3fff9ff00f0fffc600fffffffff0000003ffc000000000000
  | 2, 11 => 0xff0ff0c71c6ffff0ffffc1ffff0fc0fc1ffff0fc0fc1ffff0fc0fc10fff003ffff0fff003ffff0fff003ffff
  | 2, 12 => 0xf000000000003fff80000003ffc00000003ffc00000003ffc0ff0ff0fffc6ff0ff0c71c6ff0ff0c71c6
  | 2, 13 => 0xf0000000000000f3ffc00000003ffc00000003ffc000f00f3fe3900f00f38e3900f00f38e3900f00f38e39
  | 2, 14 => 0xf00f38e390000000000000f00f38e3900f0003ffc00000003ffc000f00f3fe3900f00f38e3900f00f38e39
  | 2, 15 => 0xf3ffc000f00f38e3900000f000000000003fff80000003ffc00000003ffc000f00f3fe390000003f038
  | 3, 0 => 0x3ffc00000f03fe3e0000f03f03e0000f03f03e0000f03f03e0000f00000000f00f3fff900f00f38e39
  | 3, 1 => 0x3ffc00000003ffc00000f03fe3e0000f03f03e0000f03f03e000000000000000f03ffc00000003ffc0
  | 3, 2 => 0xf03f03e0000003fff80000003ffc00000f03fe3e0000f03f03e000000000000000f03f03e0000003fff8
  | 3, 3 => 0xf00f38e3900f00f3fff900f00f38e390000f03fffe0000003fff80000003ffc00000f03f03e00000000000
  | 3, 4 => 0xffc0000000000000000000000000000f0ff3ffff0000f03fffe00f00f3fff90000003ffc00000f03f03e
  | 3, 5 => 0xf00000000000000f00000000000f00000000000000000000f00000000000f000000f00003ffff00fffffffff
  | 3, 6 => 0xff00ffc0000f0ffffffffff000ffc0000f0000000000f0000000000f000f000000f0000f00000f0ff003ffff
  | 3, 7 => 0xff0ff0c71c6ffffffc0fc1ff00ffc0000ffff0fc0fc1ffffffc003fff00ffc0000ffffffc003fff00fffffff
  | 3, 8 => 0xf000fff8e00f000ffc0000f000ffc0000f000fff8038f000ffc0000f000ffc0000ff0fffc71c6ff00ffc0000
  | 3, 9 => 0xf0f00f38e39f0000000000f0f0ffc0000f000ffc000000f00f38e3900f00f38e3900f00f38e3900f00000000
  | 3, 10 => 0xf03f03e0000f03f03e00000000000f000ffff000f000ffc0000f000ffc0000f0f0fff8e39f000ffc0000
  | 3, 11 => 0xf000ffff03ef000ffc0000f000ffc0000f000f03f03ef0000000000f000ffc0000f000ffc00000000f03f03e
  | 3, 12 => 0xf000ffc0000f000ffc00000000003ffc00000003ffc000000000000f0f0ffffe3ff000ffc000000f00f38e39
  | 3, 13 => 0xf000ffc000000f00f3fff900f00f38e39f000fffffc0f000ffc0000f000ffc0000f000003ffc0f0000000000
  | 3, 14 => 0xf000ffffffef000ffc0000f000ffc00000000f03fffe0000003ffc00000f03f03ef0f0ffffff9
  | 3, 15 => 0xfff003ffff00fffffffff00ff000000000000000000000000000000000000000000f000000000000fffffff
  | 4, 0 => 0xff0ff0c71c6ffff0fc0fc1ffff0fc0fc1ffffffc003fffffffc003f00ff0f00039fffff0c00060fff003ffff
  | 4, 1 => 0xff000000000ff0038e0000ff000000000ff000000000ff003803800ff000000000ff0000000fffff0c71c6
  | 4, 2 => 0xf00f38e3900000f0000000f00f38e3900f00f38e390000003803800f00f38e390000000000000ff0f00000
  | 4, 3 => 0xff003f00000ff000000000ff000000000ff0f38e3900ff0f0000000ff003803800ff000000000ff0000000
  | 4, 4 => 0xfff03f03e00ff00000000000f03f03e0000f03f03e0000f03f03e0000000000000fff00000000ff0000000
  | 4, 5 => 0xff000000000ff000000000ffff3fe3f00ff0f38e3900ff00000000000f03f03e00f00f38e3900ff0f3fe39
  | 4, 6 => 0xfff003ffff00ff003ffc000ff000000000ff00000000000003ffc00000003ffc00000003ffc000000000000
  | 4, 7 => 0xff000000000000f000000000003fff800f00f3fff90000003ffc000f00f38e3900ff0f38e39fffff0fffc6
  | 4, 8 => 0xff00000000000f03fffe0000003ffc00000f03f03e00ff0f3fff900ff003fff800ff003ffc000ff0f38e39
  | 4, 9 => 0xf0ffffc0000f0ff0000000f000ffc0000f000ffc0000f000ffc0000f000000000000fff03fffe00ff003ffc0
  | 4, 10 => 0xff00fffffffff000000000f0fffffffc0f000ffc0000f0ffffff03ef000ffc0000f0fffff8e39f000ffc0000
  | 4, 11 => 0xff000000000ff0ff0c71c6ff0f0000000ffff0fc0fc1ffffffc003fff0ff0c0006ffff003ffffff0f00071c6
  | 4, 12 => 0xfff00000000ff000f00000ff000000000ff000038e00ff000000000ff000000000ff000038038ff000000000
  | 4, 13 => 0xff00f03f03eff000000000ff00f000000ff000000000ff00003f000ff000000000ff000000000fff00f38e39
  | 4, 14 => 0xff0ff0fffc6ff00003ffc0ff000000000ff000000000ff000000000ff000000000fff0ff3fe3fff0ff0ff1fe
  | 4, 15 => 0xff00ffc0000ff000000000ff000f00000ff000000000ff00f03fffeff00003ffc0ff000000000fff00f3fff9
  | 5, 0 => 0xff00fffffc0ff00ffc0000ff00003ffc0ff000000000ff00ffff03eff00ffc0000ff000000000fff0fff8e39
  | 5, 1 => 0xffffffc0000ffff003ffc0ffff0000000fffff03f03effff0f38e39ffff0fc0fc1ffff0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6637c96c8006606c06c00077559249a005577c925a0055558001a0033335b6da0033001249200003349248
  | 0, 1 => 0x7000024925007777db6da00774492492004477c92480022225b6c00011711b01a00701718618000760c30c2
  | 0, 2 => 0x55000a40b413700992492d3355dd8003f3300bb4926d3300990002d110019000292200800000407330036db7
  | 0, 3 => 0x2200b12d02c11701f38e3911001b28a296607e0c71c66600b34d34c6600a04514455660ec0fc155003b49b49
  | 0, 4 => 0x7700bb6db6d770088249257044ffc92487000bb4924855003b6db694422227ffc04400226db402211f13f03e
  | 0, 5 => 0xdbb0012d930daa0000d813b99990003f0f9900249370bbb00124b70b9900000377777fffffff7777ccb6db7
  | 0, 6 => 0x211003603611b01b38e3901b00030c316e0ba0471c60e3b00165960e0b00061865daa0a40fc10faa0024da5
  | 0, 7 => 0xfff77fffff0fcc77edb6d0fbb0036db70f88002492508bb00124924422227ffc004220036d802211b13f03e
  | 0, 8 => 0xddcc0ec0b41bbcc9d8002d99ee0ec06c199dd5d8001b99cc0c800017fbbbb7ffff7f88882492578bbbb5b6da
  | 0, 9 => 0xbbcdcc80007ae0fc086186ee0de0c5146aa0fe0c30c6aa5dd58001eaa4dc480006aa0dc0800069dee0c80d81
  | 0, 10 => 0x2211d13603e2211f12d03e2211f11b03e2211d10003e11f01d30c3911d01f28a3911f01f1863911d01d00039
  | 0, 11 => 0xbbdddd8003fbb88880002599dd5d8003b88ff449249288dd4480012f044ffc9248b044ffc9248b044dd80008
  | 0, 12 => 0xbf88882492588ff4492492b466ddb6d88ffddffedb7fff888824925ccdd66edb52bbffffdb6ffbbaaaa5b6e5
  | 0, 13 => 0xee0fc0c01c6ddce0cc01c1ce0f00c61c6ee0ea0c51c4cc0f60c31c2cc6e06c07c0cc0e00c01c0bfffddb6dbf
  | 0, 14 => 0xd0440ec02404422226dfc04422225bfc044220240fc011f01f00e3911e01f28e2911f01f18e1911e00e00e01
  | 0, 15 => 0xddff7fdbfdbdd99791b91bddee0ec0fc1dd88080090188ff449249288ee0480480f044bfc9248d0447fc9248
  | 1, 0 => 0x6633d340ffedfff0ef6ff7d2550ef6276dfef0ec6fc7dfff0ec0ff7ffeebfedfedff888824925aaeeb5ad4ac
  | 1, 1 => 0xe044f7c9248e004e0c10404422225f7c0440220471c02211f10703e2211f11f01e2201e007006ffffdfc0fff
  | 1, 2 => 0xee3fe0d75d6ee0fe0c71c6ee0fc086186ee0ce0c5144ee09e007106ee088004104887f4492492880f4082082
  | 1, 3 => 0xefbfe0f7df7e1b4e0f1c71ff0ffbefbef990f5baaaabef0fe0e79e7ee7ff7df7deee78971c71cee6fe6c77c6
  | 1, 4 => 0x1000100100000110800800000038000ffefeec7fc744222247fc033e1ee07e07ffdffdc71ff55d23d471f9
  | 1, 5 => 0x208200cc1e11f81f8bbddddb803f2211d13803e11d01d3803911101b38a390010113803800000020020
  | 1, 6 => 0x100008000000040040000000301338e38aa2dc2b8e0611201b38e2900200238e000000002080000200010400
  | 1, 7 => 0x10601f38e0810501f382381e4b1f0e38e11e01f08e0911d01f0823911401f28a2910447fc924810401f08208
  | 1, 8 => 0x1180082082110f01f1861800f00638e1000f0153843866f0a45555411f01d1043900f0041041000800000000
  | 1, 9 => 0x11c01f28a2911b01b38e3911a00a38e211190193883911801928829118768e38e311d01d2083911801b28a29
  | 1, 10 => 0x11f61ff8ef911f31f3aebb11f01f38e3911f01f38e3911f01d38c3911f00c30c3111e01f38e2911d01f38a39
  | 1, 11 => 0x15f21f3efb913f11f3ee3f77f0bf7df7d7780bb6db6d55f03f7df7911f77ffbefb11f75fbaebb11f23f7bef9
  | 1, 12 => 0x55f21f78ff9ddee0ef8fc1bbfddfb8e3fbbdddda083f99fd5fb8e3b1ffb1f3efbf1fbb0836db719fb1f3aebb
  | 1, 13 => 0x99cc2cbf0010000203f000000000240000000001200000002009000ddfe1ff8ff9ddee0ee0fe199fe1fb8eb9
  | 1, 14 => 0x2010f1390382daaf109d892211f10903e2044f7c92482000f10900820008000000000040000000010313f038
  | 1, 15 => 0x11603f0120011513a03a55114a52b532211d11203e007777db6da00114012012000000000002000f13f008
  | 2, 0 => 0x2211c0360362200f12d02c2200a03f0242210913c03c226686e46e42211d12403e220080240242011f11b01a
  | 2, 1 => 0x7711fb7fb7f7700bb6db6d6611f37fb7e2277f7ff6fe2233f37f6fe2211f13f03e2211f13f03e2211d13e03e
  | 2, 2 => 0xee0fe0ff1c6bbddfdbf03fbbdddda403fbbdddd9203f2fbbf13fdbf2fbb8036db70fbb4036db72633f13fdbe
  | 2, 3 => 0x11f01f3ce3911f01f3ae3911f03f39e390020223fe00ee1ff1ff1feee0fe0e71e6ee1fe0d71d66613f17f1fe
  | 2, 4 => 0x31f09f38e3911f05f38e393040ff092082231f33fe3e2211f13f83e2231f13f43e2211f33f23e11f03f3fe39
  | 2, 5 => 0x2291f13f03e11f15f3ae3b11f01f38e3900f144124123251ff3f23e3211f93f03e2251f53f03e31f0ff39e39
  | 2, 6 => 0x33f1df3ee3f33b1fb3fe3f33f0bf3fe3d3391f93f83f33f09f3ce3d3380882482511f17f3fe3b22f1f53f43e
  | 2, 7 => 0x4b9922492777700bb6db6d407777db6da404477c924840002249240400000000000000000000033f1ff3fe3f
  | 2, 8 => 0x22023ae80332299124ad007777db6da00220012480000000000004000227f24040202279e4044222249fc0
  | 2, 9 => 0x44220036d804400226db404400203f9004420023cf00445555a491a440000249004022225b6c00022203f480
  | 2, 10 => 0x4633227fff67722bb7ffed7700bb6db6d55223b7ffe96622a27ffc4447777fffda4422227ffc04422227ffc0
  | 2, 11 => 0xee0fe2cf3c6ddee2efffc1ddee0ee4fc1ddee0ed2fc1ddee2ec9fc14fbb227fff74fbb0036db70fbb0036db7
  | 2, 12 => 0x50403f492484432337fff84422227ffe04432227ffd04422337ffc8ee2fe2fffc6ee0fe0e79c6ee2fe0d75c6
  | 2, 13 => 0xf2041249054623f7ffc854222a7ffc04462267ffc051f03f7fe7951f03f79e7951f01f38e3911f01f38e39
  | 2, 14 => 0x55f01f3cf395580082492151f23f7bef944f2267ffd044a2227ffc011f23f3feb911f21f3aeb911f01f38e39
  | 2, 15 => 0x55e23f7ffe955f03f7df7955c03f6db6955b23b7fff955a23b7ffe955a22a7ffe155f03f3ff395590393f939
  | 3, 0 => 0x4422627ffc06231f37fe7e6211f37f27e6211f13f03e2211f13f03e6000f34924855f23f7fff955f21f3efb9
  | 3, 1 => 0x4433627ffd24422227ffc02233f33febe2233f13f4be2211f13f03e003340124926422f37ffc86422a27ffc0
  | 3, 2 => 0x6611f37fb7e6632b37fffc6622a27ffe46631f33ff3e6611f13f93e660080249246233f37f6fe4433737fffa
  | 3, 3 => 0x77f09f3cf3d55f37f7fffb11f35f3aebb6633f37fffe6633f37fffe6633e27fff66633f13fdbe6633c036db6
  | 3, 4 => 0x804477c9248804444800008000000000077f3ff7ffff77b3fb7ffff77f2bf7fffd77a2aa7ffe57791f93f93f
  | 3, 5 => 0xf0008800000e044f7c9248d0447fc9248c04466c9240a044f58900890445f88208874444a4925807777db6da
  | 3, 6 => 0xf744ffedb6df077ffdb6daf044ffc9248f044cc80000f000aa49240f000f909008f0409f08208f0338812492
  | 3, 7 => 0xee4fe4c71c6fdeeffc9fc9fdccffc9b49ddee4ec0fc1fbddffc927ffbccffc926dbbdddd8003ff744ffedb6d
  | 3, 8 => 0xf064fff9e48f044ffe9a48f064ffd9648f054fff9278f044ffe9268f054ffd9258fe4fffcf3cefe4cffcd34c
  | 3, 9 => 0xf1f09f38e39f1808820821f0f4ffd9658f0c4ffc9248d1f47ff9e7991f45fb8e3991f01f38e3980f44490410
  | 3, 10 => 0xa255f5bf03ea211f13f03e80554492012f044ffff248f044ffed248f044ffdb248f1f4fff9e79f1c4ffe9a69
  | 3, 11 => 0xf255ffff27ef255ffff27ef244ffed26cf211f93f03ef2008824024f055ffdb25af044ffc9248e255f7ff27e
  | 3, 12 => 0xf066ffdb6c8f044ffc9248c46666fffc0c422227ffc080664492480f3f5ffffe7ff3c4ffeda6d91f55fbae3b
  | 3, 13 => 0xf5c4ffedb69d5f67fffff991f65fbaeb9f466fffffc8f466fffffc8f444ffedb48f422aa7ffc0f4008824900
  | 3, 14 => 0x88880000000f677ffffffef644ffedb6cf077ffdb6dae677f7ffffec47766fffd2a277f5bf4bef5f6ffffff9
  | 3, 15 => 0x8fbb0036db788ff77db6da88ff449249288cc448000088aa00124808899401201288f8041041088883349248
  | 4, 0 => 0xee8fe0c71c6ddff4ed2fd3ddee0ec0fc1bbffdd924bfbbdddd8003f99ff5d924bbaaffc4924968fff44b6db7
  | 4, 1 => 0x98ff4c9249288ff46bae9288ff44b2c9288ff469a69288ff55ba4ba88ff44b24b288ff559a49aeeffe4d75d6
  | 4, 2 => 0x99fc5fb8e3999cc5fa8a2999fa1f3aeb999f95f3ae3b9999593a83b99f81f38e399988082082198ff5f9a69a
  | 4, 3 => 0x88ff64bf49288ff44b649288ff649b49299ff5fbaebb99ff5fbaebb99ff5dbacbb99ff5dbacbb99ff4cb2cb3
  | 4, 4 => 0xaafff5bf4beaaffc4b64b6aaddf5bf03eaabbf13f4beaa99f13f03eaa888024024a8fff59b49aa8ffc492492
  | 4, 5 => 0xc8ff66db6d2c8ff4492492bbffffbfebfbbffdfbeebfbbffccb6cb7bb99f93f83fbbf89f3ce3d99ff7fbfebb
  | 4, 6 => 0xcfff66ffff7ccff66fffd2ccff66fffd2ccff44b6d92ccee66fffc0ccbb627ffd2ccaa227ffc0cc880024900
  | 4, 7 => 0xddff4cb6db3ddcc7fedb69ddbb7b7fffbddfa3f7fff9ddaa2a7ffe1ddf81f3cf39d9ff7ffbefbeeffe6fffd6
  | 4, 8 => 0xeeffc4b6db6eebbf37fffeeeaaa27ffe4ee99f13f93eddff7fffffbddff7fffffbddff6effff3ddff5fbefbb
  | 4, 9 => 0xf8ffffdb6daf8ffcc92492f8eeffdb6c8f8ddffdb25af8ccffc9248f8888800000eefff7ffffeeeffe6ffff6
  | 4, 10 => 0xff88bb6db6dff888824925fcfffffffdafcccffedb48faffffff6fefaccffed26cf9fffffbefbf9ccffe9a69
  | 4, 11 => 0xff88992c92dff8fe8e79e7ff8fc8a69a7ffee8ee4fe5ffdddda493fff8dc8a4927ffbb8836db7ff8b88269a7
  | 4, 12 => 0xfff88c34d35ffc89f2cb2dffc88c24925ffa88a3cf25ffa88834d25ff888a2cb25ff98993c93dff988834935
  | 4, 13 => 0xff99f93f93fff99c836937ff88f92d92dff88c824925ff88a83f925ff888836925ff88a82d925fff89f3cf3d
  | 4, 14 => 0xffafeafffe7ffaaaa7ffe5ffaaaa7ffe5ffaa8836da5ff88aa6db65ff888824925fff9ff3ff3fff9ff9ff9ff
  | 4, 15 => 0xffccffedb6dffcceeedb65ffccdfacb2dffcccca4925ffbbfb7ffffffbbea7fff7ffbbc836db7fffabf7fffd
  | 5, 0 => 0xffeefffffedffeefffffedffeeeefffe5ffeeccb6da5ffddffffb7fffddffffb7fffddccb6937fffcfffdf7d
  | 5, 1 => 0xfffffffffffffffeeffff7ffffeeffff7fffffdbfdbfffffdfbefbfffffcef6ff7ffffccb6db7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 655 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 655 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 7 648 = true)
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
private theorem wjoin_624_655 : ∀ i, 624 ≤ i → i < 655 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_655 : ∀ i, 576 ≤ i → i < 655 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_655
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_655 : ∀ i, 384 ≤ i → i < 655 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_655
private theorem wjoin_0_655 : ∀ i, 0 ≤ i → i < 655 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_655
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 655 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_655 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 655 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 12 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := z4_b0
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
private theorem z5_c15 : span (Z 5) 28 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 508 → Z 5 i = true := span_ok z5_c15
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 508 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 508 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 508 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 508 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 508 → Z 5 i = true := z5_m3_0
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
private theorem z6_c57 : span (Z 6) 11 1824 = true := by decide +kernel
private theorem z6_b57 : ∀ i, 1824 ≤ i → i < 1835 → Z 6 i = true := span_ok z6_c57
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
private theorem z6_m0_28 : ∀ i, 1792 ≤ i → i < 1835 → Z 6 i = true := range_split z6_b56 z6_b57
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
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1835 → Z 6 i = true := range_split z6_m2_6 z6_m0_28
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1835 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1835 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1835 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 10 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1002 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1002 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1002 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1002 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1002 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1002 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1002 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742969902757888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969902757888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742969902757888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110373__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110373__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446742969902757888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446742969902757888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110373__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110373__k11

theorem PEqualNP.Outside.V_meta_110373__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606327961417728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110373__k11.Seven.upper, PEqualNP.Outside.V_meta_110373__k11.Seven.lower⟩
