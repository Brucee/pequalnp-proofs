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

namespace PEqualNP.Outside.V_meta_112387__k11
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
def goal_63 : Nat := 0xfefafc0080000000fefafc0080000000fefafc0080000000fefafc0080000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 31), (15, 47), (17, 49), (19, 51), (20, 52), (21, 53), (22, 54), (23, 31), (23, 55), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (33, 49), (34, 42), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 44), (41, 43), (41, 45), (41, 57), (48, 49), (48, 52), (50, 51), (50, 54), (50, 58), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 15, 15, 17, 19, 20, 21, 22, 23, 23, 25, 26, 27, 27, 28, 29, 29, 30, 30, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 48, 48, 50, 50, 50, 56, 56, 56]
def r2sG : List Nat := [42, 43, 44, 45, 46, 31, 47, 49, 51, 52, 53, 54, 31, 55, 57, 58, 31, 59, 60, 31, 61, 31, 62, 49, 42, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 42, 44, 43, 45, 57, 49, 52, 51, 54, 58, 57, 58, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [32062386609964, 25504022535985, 25353849678879, 61701989932842, 29816505054239, 29863162158897, 29901951409962, 29812310289439, 61637564247082, 45256761158186, 25529740636468, 33084790614559, 55143775744308, 43005896630060, 33161697042218, 16618171214367, 31950918791455, 16592149949471, 43010190423084, 29816605717535, 33085075827231, 45179014687281, 33153106258996, 16707810702378]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 16
  | 5 => 204
  | 6 => 1192
  | 7 => 843
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff2bdb5df8874782cf96a543a2bf6cbc9d98cfdf8b9ed92c71e6ee29622c4ef048f64bea35535e11295fc615150f8c4f14be0ed6144298b808530edc03688dfe
  | 5, 0 => 0x48ea7d8245ac3dbc457fa444455ac04344df4a25449c4ff93f01617d3e400e993e04ca573dc192583d6a6bde3c753dcd3a959ca738efc04938a86a8e37bd7ecc30adab0230380ba02fc88cca2984259d2923f8ef28edcb5527d740212726855e2249b8ef21d9cdda21394d8b2108ad6d210111c11fcacef91f44884e1f139f521e31a12d1cc7c4571bae1b461b3539ff1aa04a2919307b3d170a0ac6162c5cd3131e5ba810cabd95104f0ba20feca4550e7033040cb873a70c66f62e0bf6c5410beb80100b7a9ac60a93148209c1d96309ae31b408e09b8308d7ab6c0818cc63076d028f06c67c250666f2420524cb04030086590208b0e30035837b003356b0
  | 5, 1 => 0x973e5d02968cfdae956e4b8b9541b73793fb258a92c9005d91336ddb8fb61fd38f4c38c78ea2524a8d278fcb8c4b3e8e8a88da658a6787a78965500f83ac1cfc8347c0847fd84fbf7fc698e97bba89477aed95b07ad05b507a1279977992fd5777607d8e767ce2347659f05b75ad4dac7477ff10745ca1da71e6ee29710433346d35a9c26b0ebebb6b0528fa698fd58165f00f7e65d6d85562531cc85fd9e9c25f7a12805f32447a5e56b7345e4816835b9dc3285a0d4d4059f2b0ab59d5364858c5ce5757bccbeb5530af5b552090cf54effa5953bf852253205efd529a437a515079bc4ffbd40a4ffaa5d14f29cdb14e8d774a4d13347f4c0db8924ab1d673
  | 5, 2 => 0xf1dc2e69f0302edaeed4b2e3eb8abd9de7fa00c7e727e803e6955069e682e345e316526be19a60a8e1866df1e1528627e11a0190df3a79bade6daadfd9aba98fd7729233d769ce4bd75bc975d4362b4dd3b38dd8d22574fece35814ccc9b4939cc8005a4cbc8e274cbb11b42cb2040c1ca241509c9d69b36c62aa338c53b1e44c50eb80fc3158424c25260f6c23c8c8cc222749dc135f600c0e79231bfb82546bc76114dbc506f0eb7173a7db5ade576b5412213b2cc4cb8b0b68054afa7c44faf500badab732be0aad3709da905a175a8ac359fa87a2733a84ab352a64771eda4846914a3681db0a2839f96a24e749f9f5419ef9ecdbb389a685414983ea256
  | 5, 3 => 0xfffbf634ffaedde9fcbe428af8874782f709db77f6d4c2b5f61be714f6059f3ff2f2f485f2f2dc26f24497c0f23f14b1
  | 6, 0 => 0xf6b3a320f3882430f2d224d0f25242b0f1fda390f1d4f220f1a6ba10e38b01a0de3c6b80dd920b80dd5442b0dbe9d660dbc8ad60db7a00a0d8980780cc0f8d90cb26ec30c2ff2a20be45d6c0be385490b9a8fd50adb2b910a8f191a09f35a89099cf1d00935e1c208cea775088fc13e081ce296081875440809d43707958bad077d926007441a2a06fc084b06aa428206a973f706a0f18c05a0c9810584448f0578b8300557130f048465f50411e61803f7a40b0358f4b0033acba00323821e02cf3d8b02c2266b0282d72b0268e32c020c917501d1a7a201cfc98501915bcb0179c445015e878b00f5e29e00f0f7d200db7f0a00d2cec20083fc0b00094a57
  | 6, 1 => 0x1d7e276b1d793c9f1d63c3d71d5b138f1d5416331d3b8dad1c3e218e1b3539ff1b1eb2831ab036231a502ac51a2642291982b53219801457197916fb195fc4ba195d11de195bbb351939724f190f85b218fe4e7e18f7901a18a5700017b7d90c17b3edb617a4fc3a17616bc0173201d61730984e172fbdb516f2b71316de8eb415fdbf6f15cf495c15bfdec715ad4233153c516f15231f5a14b67c2e14800fa21470abaf14390a6913f8877413a0a4171388ab8e1357029e1333d4701300680312f56ad912de215712cfa252125b452f1257206612529928123d76641237121511e323be11ce2b67116e904711647fb010b0d6d4108d6dfb10583fa80f83e01a
  | 6, 2 => 0x294708c5293ab390293028fc2923f8ef2914e4bf28b8edb7287524372860e3f22856925a28361d3a2822d4a22811473c2771742227651b75272cf559271c0af927175de726b7adad26a38d71269a6d5e264d853d262c23dc261b8db226077a6225a9f5f825939c4725492fda250324b124d092db23df3e7a23844d1822ff1e5d22e375f822e1492d22cbf1f522a98a432253b8b0220ed72c21e610cf215bed4a2152e59c214dd89021442ef421394d8b20f75b5a20f4f61620ed810720cce04720c3aeb620b95de6209e212c2079e9312017b6c12012dee11ffca32d1fe8adaf1fa9db7a1f87832b1ef9b1bb1ef4fbe41e94d6421e19118e1d9d3f6a1d9b67cf
  | 6, 3 => 0x36a75b37369cb653369a03a8363250b43629ec0a35bd609135a90238356243c9354ed70934ff4d9c34ecdbd434ce342b34cd8b4b34a75a7d348b321434477e943399ddb3334db63e3334e2be332e550832905c96328c0c513227d8ad321213ce31d106d031cb3db931c9766531b3fd9d315a4b08310d84d530cbe07c309ef2f4309c702a3098a7a13073fd1f305a5ddd3058c065304b8f562ff0bbd72fbb95322f7dafa62f7745ae2f6666242ec5bb312e6cbbee2e63948d2e5ce8c32dd3b0c72d6cede02d40990a2d15b2c82cd4fb9f2c7466fb2c6fcbe02c07d9562bdc6d1a2ba593ef2b41de432abb28ac2a5da1ce2a24ac5929e98c4a29b13d062986c81e
  | 6, 4 => 0x4468332d4423555643f18ef843d99d0543b69fea43a44fc643820f8f42ea2c6742cb120c41d0b38c41676f024158d7a84151da4c41422670411f39114114ea4140ff4cb940e41ea940af2504407f84da40580065403b691d3fa6ae2d3f7dbf8b3f6dc2573f4d2ac13f0f2d2f3eb96c723e34a48a3e3495853e275b273e1787fc3d973d023d6a6bde3d59fd5a3d5525143d0964093d03a79b3ca52f1e3c9b23ae3c998df33c88317d3c585c8b3c174c333c03a8f23bd2ed453b9222443b810c3b3b2fc5ef3b2b8c203b1828e53afe19303ae393553a9a58ff39efcfc439d5d0ac399f79f539424d5238b57dd038a86a8e3882791f381b16713738c8fc372947ae
  | 6, 5 => 0x50ae1bbf509e85665088518e502fe96450222280501631724fb632954f6cd6a04efc39e04ea54b154e51bb324e4335134e24dc4f4def34be4d95c9a24d5425494d4ed8184d4e38404d0522bd4cfc41ec4cf673834ce105324cc978274c90df3d4c78dc1e4c41a5474c0777b84bfdd0a44bd1eb6c4b9a13a24b6f44bd4b3cfb964b367c5a4b213aa84aee035f4ae52d904ade30344a5bf5944a1021ad49d6c2f049aa6efd491b744b490a157348f4880a48dc2ce3486b64bf4866a60f47ba6131476781d14732a8f046d93eaa46c276fb469a77254684d0d54618114d45ecefed45d1d18145492157452dd6fb4509764244bc1bd744a77b0d44a5e0ed44920245
  | 6, 6 => 0x605629eb604a91e85ff46bb55ff120485fd17b735fb4ab965f6fa21e5f4090245f32447a5f23304a5ec9a9675e4816835d9d2f0e5c8091a95c7be4695c6f92b05c2041e55b4466685abdb0d15aaf9ff45a9fccc95a82c9205a4a35135a3ab9d05978c96559103f3e58df139658c3bd3f589808915890fe33585b3212584542ad57e86c0c57936a2d5722f9d856cf1f1956934c7f56259cc655b48776558f61fb5539abf8550abdec54d31b0054cf2bb854b5fefb548d40e654800d33546fa0ed5448f617542fa957541789245415a57f53d9e84553c5a94f53b3228f5346aa8052f41fe152e5fe1d52767f475205b3f851d9883e51b63498511376e151042cd0
  | 6, 7 => 0x6c7be8976c08eb346b748c796b6be00d6b50fa1b6b324e146ad09ef86a937e0a6a77798b6a60d4496a5b304c6a4084ac6a07df22698fd581695fe4d2692d3cc6690ea34068d60ea468ad1a8c6899b2cf685a30396846f5ca68142456679aee0e671e27a766f9fad266e7f0806659dae1664c1a9c6632b3ca65acf1296581a1616564cbee6560cf9465116b2264f44b3164cf1649648dba396489caf16453d40e644cb14364392d36640bd5396403955063e127f563cc1f80637c2a996343286f63289ee862d7517862d0bb8b62d04245627534ba626a2d946191bb0f615ffae8615a6a8f614a5c6f614757af61313ef8612fbfda61104d2d609703086093b994
  | 6, 8 => 0x7a8400097a808d847a2ddffc7a205e4e7a1b73827a13881a79fd4a7279dcfad579cbbf4879baccb27903949478ef740f78eaae9c788e6d49782a92d07801950377f81dd977c33c61776f8041776634ae7730f7cf771d58a2771adf5076f3bc5276e3448f76b49a0b765303407601fb9d75f1962675db4fb375ce517a757b05b374fd45bd74cc0a5b749bc67a74650d0a73aa2f2d737d9e1e733edaf1722597be7206a3bd71fe82f271bb60ef715b5fcd7154627170caec66709fcdf170778bd670744668704b95256fa29ee66f8047b06f7596346e67fb316e5ee75d6e3f9ba66e3bd3816e0726606de88ffb6ddd1ae26dc5831e6db1567c6cd739f56cccf658
  | 6, 9 => 0x89b7e9ab89627fc48921a23c88f8e66888a54dd588a00abd8884cad28847cad287d5f9cb87c9e399878245b7875f26c0875c9fc48759805b870e083b86ee53f2863550b8862824eb861b183485a6dfa2859f545f85972e5d8587a68e8521f79c84f91ec584d4a58184c50b8584bd147584a4658f8478f1b3845f2ae78459391a83cd53da83bd106a83b994ca833ea17782e5648582c76d8082954d8881f7e2f181e036f7818f83b5818c4e23817c8ffe8115ff0681029ce3808bda1d805e6f98802683fb7f6ab2e97ebaa5a57eada4507e9d8cbd7e30c5427e26c86d7df672ba7de0f9f27d36d36a7cea5cdb7c696c817b73c0d47b370d257aecbf2a7acce332
  | 6, 10 => 0x97a60f7b9758a7fa972b49bc96ffa62d96ea78a596a3b84f9676a290965db8e5961a9013960467d69601fc7395f2c4f695efeff19569885d952d84f894e885039483fff494649efa945f04c8945ed843943bb55b9432c46193b5a37793a3241d938e4bc9938889679387f313933cded8930eec5892f8097f92e3794a9241cc57923b4d439239979a9206d98e91c45f66919d30bc919859b691644b3b9156398191544f289093fc12906b762e9054a3698fe39c3f8f42f14c8ee7445a8ebfe1518e5685c68e35e5068dd4abe98d5331338d1732e38c22ca0a8c1fe6898c1825a18b67f2148b2a03508b1bebc08b0d9f6e8af03ffe8ae92c2b8a71e7b58a3e9f42
  | 6, 11 => 0xa6fe2c77a6da3be5a6d91a4fa6cf7934a6c6e40fa6402e78a6251607a5f068aaa5eb7ddea5894032a5860be7a567be8ca52d92a2a42185e1a4105ff6a30fd076a2875fbea2839f96a2822732a258083ca236900aa210f606a1f9219fa1f436d3a1debe0ba1d60dc3a1a0e4a1a137312ea107b81fa102e272a074ef02a067309aa05598a7a04e9b4ba04686a9a0230e8b9f90bdbe9f5933989efa81329e7a808a9e7689949e687bc49dfb0e8b9ddd01de9dd25b2f9ce920829cbc28c69c79a0d59c64f7779c3e1d799c2f7d309b6f75cd9b41a0529b3834b99b1105089a9475c89a7eb7879a2c86ee99f75bf799dd6bba99b5081e993d5a9198fb09d698465a7d
  | 6, 12 => 0xb3e16058b37b4efcb3487eb5b340b565b2f9fbd7b2e55436b2d771ebb2c9f5a5b2ac420db27834beb2727b01b2107fccb1acf4cfb190acfcb18b9d34b09f589bb075012cb04949e8b043c4f8b01037e0afbdf924aecef14dae7def00ae5f5ab6ae2d2d01ae1a46bfadd15b64adc437daadb5adc4ada1eb12ad5e3b4dacf202e9acc45963acb904a5ac9c265eab954ab2ab92581bab905fe6ab857787ab6263abab3a9b2aaaf4a897aaf3f215aad92bafaacf6b57aabbbd70aa380085aa08b27ea9f65c2ca9f38682a99e78cfa93f0c6fa9115877a8b72938a843b4f2a84056b2a7ff474ca7af5e17a7876473a780d10ba76714d6a76625afa74832bda71550b8
  | 6, 13 => 0xc335ee35c2f26ad5c2d4eaadc2c92819c23c1fbfc20ef12ac1d01f48c1161de2c0fb0f87c0365962c003e921bf8cf89ebf818b26bf3f03b7bf2582a5bf176b9dbe869d58be7c7ba0be4b7f02be33f1f2be251f1ebe1a6529bdd1f6bdbd84ffc2bd41608fbd1e8435bcff705abce4059cbca2df68bc73d320bc526b07bb77577ebb2cd60fbb1e73e5bb1d02e4ba3f65f1b9e573e4b9e46027b9cb3344b93af02bb8907989b84e8d88b80a1764b7f4c097b7cc6bbeb78887c6b755253db74203acb709cdf7b6d032a5b68a4ec4b62a24beb62a1246b60eabb1b5a724e5b587f407b55163dcb52bf568b5225dc5b51eae03b4de47eeb4a9ac4fb47a33c7b41ef8a5
  | 6, 14 => 0xd1fba9c4d1f6bef8d1e14630d1d895e8d1cf1f7dd1aaa292d17e3002d1773c20d15bff66d15bca1bd123383dd069b8bfcff0f89bcf6a6ca5cf6027c4cf3c2a5fced6efc8ce18f1c9cdfd96b0cdc5c0efcdb7ea88cd7e04c3cd391f2ccc5fb16fcc5a1f5acbd0e412cb6d6a53cb5c7530caf4afa6caaf2155ca3df291ca30b0e2ca0f04f8c965b441c8fd91fbc8f46d55c8e8569ac8e55ee7c8dd7ec0c8d6c0e0c861adecc838169cc81f49fac7c2dff7c7af3e81c719b06ec6e5a80bc6afe9e5c61c3308c616102dc60afcf8c606effbc5e4b17fc5de68a4c59c8622c57a8edcc4fc671cc4f8b4ddc487868fc4573584c444b9b7c40cffeac392ef7cc33d36f0
  | 6, 15 => 0xdf1ac6fddf0a453fdec2fc49de29729cde1ec6e1de0dba0fddb835e9dd780f48dd2e1100dca9a128dc8c2deedc078996dc02d297dbd0fff0db9d19bedb94e040db8b834bdb70220adb6c606cdb039208da80909dda64f6a4da5e0d86da499a3bd9fc28ebd9cf95fed9c9a431d9b42b69d916d8a0d8af0c8ed87318dbd801cf71d7ecf578d7b0afd5d7a547b1d7884408d775e161d70c055fd6e4235ad6c76f17d6ae20bad63f1363d6169237d6028c9dd5620d4dd5218509d4fd6b31d48eede0d459d9bfd3dd6a0ad3ca4879d3bb1c89d3988779d38a77c7d312589bd3011eefd2ce36d3d2ccb566d2a19f05d25d4ff0d24421bfd2422f7ad2098f46d2026a49
  | 6, 16 => 0xed12c2baecf0a546ec793d68ec469e9cebf5631aebc46f2ceba47f2aeb735b7feb6d7619eaadadfeea915761ea58f01aea53619aea18acbfea0333f7e9f56816e8ee5800e8b6f010e87dfa50e83d2b9ce77744a5e731a210e6f02eeee6c6a498e6bd83fde65ca490e64b72b9e632b7aee5fadc58e5aaba0ee59f57d4e59f2db7e598f35be597b23ee55cd9d3e546899ce50916fee4d0671ae49fa5afe461555be41d9ecae3e3e87de3918820e38940bce3451700e3433d8ae32f9e38e321e133e3120e08e2ddd790e24d63abe21c3aa4e1f5804ee1c42e7fe1933521e1396bbce1091038e0c609b9e07e4a0ce0580566e04e7595dfbe3302df6787b1df2a9a28
  | 6, 17 => 0xf85d38cdf821d21ff813c818f80e7297f7f7cad5f7de6ad3f7a7a401f757c541f720ee6af70d7b72f6f43cdcf6cbef38f6846db8f6782336f6618055f61a9dc8f60e5294f5d7cfb1f55a79e4f50128d5f48d1ed8f486daccf441d7ecf4289207f427506cf3ba14f3f3521ca4f308f2f9f2ef1263f26d34e9f251f23cf23e2a50f219efbff1d2a76df1d18543f19d343af15b797df14485cff13b4365f1365899f120dfd1f118a607f0afaa15f054d6b3f0354225f0314a6ff0302edaefeea7d8efd04255ef990b2bef493bb6ef370ff6ef102f1cef102adceef552e2eef273bfeec1b166ee7f03c5ee3da0b9ee086729edf6860bedd0674eedc88810ed1ce0b4
  | 6, 18 => 0xffcd5bcdffc422c2ffc1b3bbffacf1c7ff63f199ff62afe9ff1950a2fed977edfec9d00ffebfab31fe94fe9dfe858f6efe4c734cfe46eaa6fe1b79eefe1216f5fe0fd99afe08e54afdff2131fd37faa6fd1cb711fcf7cf8afcd77fedfc9cb1edfc7258b5fc194883fbdff09cfbbcf22efbb00253fba30bcafad88e56fad479e1fac1ce00fab7042cfa407ab6fa3ad4a4fa1e55e0f9fd64c9f8ce71c0f8c33da4
  | 7, 0 => 0x1109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627104edd5f0f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cdc55ab0cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ab417a50a8f191a0a4423ee0a376628092efea2090f95ba089f33cb0889bb03086460ee07fa652907ca88f7072cc772071954df06fc084b06edc883068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274027df79d024753ff0232bda8020c917501f8b0d30143c50100fce9f100f5e29e00f0f7d200db7f0a00d2cec200bf5a2e00ab104000a9b6ee00276699
  | 7, 1 => 0x2458c7552452cdc42427675d241d4e53241544ca233e2fb2228477082264100421bd913e216351582151742e20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1d793c9f1d51ade61c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d5019a03eb418fbccf418cba8c418723762182129ae18195e9a16be2ba416a993be16a8496116a299131660a9ab14ba5037148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212f56ad912de215712718a3412518a1a123d766411f189ee11cf33d111bc967a1162bb26110e5d16
  | 7, 2 => 0x348b321433cfe40333c0338b33ab47e93399ddb3337bd49d32dbd398328c7aad3237c454323545cd31fb38f831c9766531b123d5317830773155c7bc310d84d530f9371a30cbe07c30ad98653073fd1f305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c6225072bf829422b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c8293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867271c0af926e9630d26c4925a269d98d625f1c52f2527789824fc49b024de895924d092db24b442f7
  | 7, 3 => 0x470a126f46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed04509764244a77b0d443626984421c37643839dd5437ad2c44318d0d442d74538425f623e422a5d5741d1bbf6416bc30e4136a7ba4131bcee4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53b2b78583aca590b39084ce838ed936338c478a83882791f3800e7bd37f376e33728610b3726a6e335f3c47c35ee7aef35a0434c35847f2a354283933499b06f
  | 7, 4 => 0x59f055ac591f854a58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d532813f151f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e509dca56507949fc506dc042505828d05040efe95004196a4fed32064f161cee4ec2265e4ea184244e0075444def34be4cf333df4ce293504cd50d014c7f67984c2c42b44c06b8254bd1eb6c4bbb63f04b238a544a3cd3554a3abaf44a1f669f4a13515249f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47cd49bb47b89e9c4769b008
  | 7, 5 => 0x6f5bd5f76f2c12466f1dcb1d6e67fb316e1475e36d2c97716c6028536bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed56899b2cf685cfb286833eab168085fc3672bcafc6645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64f44b3164de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f603a407f600333f3600317915fa7d13f5f8f9c1d5ee98ae25ea5d7675e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfab1675ade54f15acdc93c5ac0007d5a9fccc95a2630c3
  | 7, 6 => 0x84a986b68438049883cd53da83b40fc98285997581e036f781c9af7b812502fb8115ff06804e352d800c08e37fc9e4ab7ed86a567ec4ae837ebdc4967e6820437e584d187df672ba7dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf777c869c377a4d5ec7733446677161f9976b49a0b7608388a75cfafc575a50a60758f9198753e177d74cc0a5b74cbf73073c9d6b47333f1ae7220167d720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d8
  | 7, 7 => 0x99a208f7997ef51b9949cbf999330d2b98c33da398c0fff498995e8e983672d6978f8c239716e5d696d76d9f96a2744c961f70ec95fd810195efeff195267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139329d65f9306df01922d4f2d9224dfdb91865312914c0baa904ea41b901a8c90900c538b8f8d1c798e2d73338dc45a808d8a8fee8d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea418a3e9f4289fb9d2b89b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f4901c871cce6686c24e33868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a91
  | 7, 8 => 0xadb5adc4acfc9db3acfa5fb3acc109e7ac107241abd1ce00abbc5538abadfb45aba19132aad70a0aaaca9169aab824efaaa2ac27a9a272cca98c50e3a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada66b02e7a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1f436d3a1e0e7dda1537116a13c7f5ea138e8c2a08bd44aa05598a7a04e9b4b9fa82ea49f58456f9f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9cd679fa9cc9eb919cb62c479c172ec79ba29a059afd85b69ab8b7ce9a8677eb9a2c86ee9a14481b99eeea24
  | 7, 9 => 0xc300d66fc2605d6dc25502c8c216fef1c200fca8c1c7ad75c18aba8dc11f18b5c0913df2c0804dacc021465fc003e921be855e35be713df6bdc03678bdbef785bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb3bd6d4bb1d02e4baf3eb10ba963ebeba26f742b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b5225dc5b511a1d5b4b799afb43a8cbdb4368c92b3f83c3eb3df80e7b3573cd9b32ec8b4b2c3e744b190acfcb1679528b151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676aed4c7cdaec04cbbae9f33ceae7dab5fadbee75d
  | 7, 10 => 0xd5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd37a265ed3460116d29d4c98d27b6f78d1fce127d1f6bef8d1f178f1d14559c6d0fa61ccd0bfbff8cff0f89bcfcea77fcfab6502cf3c2a5fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070cd10d5fecc35c40ccc3398d0cba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca063748c9b9ab2ec927175ac9202378c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc5e4b17fc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc532d206c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec335ee35c32c5e84c3210f03
  | 7, 11 => 0xe8e3d4aae8937318e6c6a498e6a496e0e65e2186e64adac5e5e68811e5c8a6d5e5bf0f32e5a9966ae4bbaa12e47e11c5e4716d0fe3b8f07de3451700e334c597e30e0f1fe27d7739e26f020fe26bf825e1c42e7fe1933521e16a1d4de15485dbe1470e65e1077c27e08f6067df1ac6fddeee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb8b834bdb399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780
  | 7, 12 => 0xfbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f799c4cdf78bea83f76d0a1af6a2d07af69b10b1f6782336f672b767f62e76c6f5ef3d0af50128d5f48b452bf4459945f365d986f2efe03bf2bf0bd8f2b3260af2aa8548f283dbbcf226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedc85178edb739eced80b709ed750da2ed66da21ec8750edebfb57f7eae4bbcbeaddbe6fea18acbfe9e711a8e97bcb6ae909a3aee8f85e2a
  | 7, 13 => 0xffc22430ffbd0a64ff7b92f2ff63f199fda0718afd53b015fcf7cf8afcd77fedfc3620f5fbdf5e92fbd1083d
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffff000000000000ff00ff00
  | 0, 2 => 0xffff0000aaaa0000ffff000000000000ff000000ff000000fafa0000fafa0000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000555500005555
  | 0, 3 => 0xffff5555ffff0000ffff3333ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000cccc
  | 0, 4 => 0xcc00cc00cc00cc00aa00aa00aa00aa005500550055005500333333003333330033003300330033000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 5 => 0xff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff000000ff000000fc00fc00fc00fc00f000f000f000f0
  | 0, 6 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff
  | 0, 7 => 0x505ffff0505ffff0505050555555555050505050505050503ff03ff33ff33ff03ff03ff03ff03ff0303030333333333030303030303030300ffffff00ffffff
  | 0, 8 => 0xf0f0f000f0f0f000f0f00000f0f00000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0505ffff5555ffff
  | 0, 9 => 0xf0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00000000
  | 0, 10 => 0xff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f
  | 0, 11 => 0x33330000333300003330333033303330332233223322332233003300330033003030303030303030222222222222222211111111111111110fff0fff0fff0fff
  | 0, 12 => 0x333333333333ffff3333333333333333333333333333000033333333330033003333333330303030333333332222222233333333000000003333330033333300
  | 0, 13 => 0x3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f3333333333ff33ff
  | 0, 14 => 0x505050505050505044444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f
  | 0, 15 => 0x55555555505050505555555544444444555555550000000055555500555555005555505055555050555544445555444455550000555500005500550055005500
  | 1, 0 => 0x55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff555555555555555555555555555500005555555555005500
  | 1, 1 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff
  | 1, 2 => 0x8888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a
  | 1, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888888888888888
  | 1, 4 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa0aaa0aaa0aaa0aaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5
  | 1, 5 => 0xaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa0000a0a00000aaaa000088880000aaaa000000000000aaa0aaa0aaa0aaa0
  | 1, 6 => 0xaaaa8888aaaa8888aaaa8888aaaa0000aaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0a
  | 1, 7 => 0xaaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000
  | 1, 8 => 0xaaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88
  | 1, 9 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000
  | 1, 10 => 0xaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 11 => 0xaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaabbbbbbbb
  | 1, 12 => 0xbabababababababaafafafafafafafafaaffaaffaaffaaffaaff0000aaff0000aafaaafaaafaaafaaafa0000aafa0000aaaaffffaaaaffffaaaaffffaaaaaaaa
  | 1, 13 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 1, 14 => 0xcc00fc00cc00fc00cc00cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc000000cc00cc00c000c000cc00cc0088008800cc00cc0000000000
  | 1, 15 => 0xcc88cc88cc00cc00cc88cc8888888888cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00ff00cc00ff00
  | 2, 0 => 0xcccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0cc00ccc0cc00cc88cc88cc88cc88
  | 2, 1 => 0xcccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0c0ccccc0c0c
  | 2, 2 => 0xccccccccc000c000cccccccc88888888cccccccc88880000cccccccc88008800cccccccc80808080cccccccc33333333cccccccc00000000ccccccc0ccccccc0
  | 2, 3 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000
  | 2, 4 => 0xccccccccddddddddcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 5 => 0xccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccfcfcccccfcfcccccccffccccccffccccccccffffffff
  | 2, 6 => 0xeaeaeaeaaaaaaaaae0e0e0e0e0e0e0e0dddddddddddddddddcdcdcdcdcdcdcdccfcfcfcfcfcfcfcfccffccffccffccffccffccffccccccccccffccccccffcccc
  | 2, 7 => 0xeeee0000eeee0000eecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ececececececececececececcccccccceaeaeaeaeaeaeaea
  | 2, 8 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaa
  | 2, 9 => 0xf0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f050f050f050f050f00ff00ff00ff00ff000f000f000f000f000f00000000000
  | 2, 10 => 0xf0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f03030f0f03030f0f00f0ff0f00f0f
  | 2, 11 => 0xf0f0f0f0c000c000f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f0a000a000f0f0f0f080808080f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0
  | 2, 12 => 0xf0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000
  | 2, 13 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0
  | 2, 14 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f0fff0fff0fff0fff0faf0faf0faf0faf0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0f0fff0f0f0fff0f0f0f0ffffffff
  | 2, 15 => 0xfaf0faf0faf0faf0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 3, 0 => 0xfafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaf0f000000000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000f0f00000fafa0000aaaa0000
  | 3, 1 => 0xfc00fc00fc00fc00fc00fc00f000f000fc00fc00cc00cc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 3, 2 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0fcf000000000fcccfcccfcccfcccfcccfccccccccccc
  | 3, 3 => 0xfefe0000fefe0000fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfccccc
  | 3, 4 => 0xff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefe00000000
  | 3, 5 => 0xff00ff00c000c000ff00ff00aa00aa00ff00ff00aa000000ff00ff00a000a000ff00ff0088008800ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00
  | 3, 6 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000
  | 3, 7 => 0xff00ff00ff55ff55ff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 8 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33ff33ff00ff33ff00ff0fff0fff0fff0fff03ff03ff03ff03ff00ffffff00ffffff00ff00ffffffff
  | 3, 9 => 0xffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 3, 10 => 0xffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccccccffccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaa
  | 3, 11 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff00000fff00000ffeeffeeffeeffeeffccffccffccffcc
  | 3, 12 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0ff00ff00
  | 3, 13 => 0xffff0000eeee0000ffff0000cccc0000ffff0000cc000000ffff0000c0c00000ffff0000aaaa0000ffff0000aa000000ffff0000a0a00000ffff000088880000
  | 3, 14 => 0xffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000f0000000
  | 3, 15 => 0xffff0505ffff0505ffff00ffffff00ffffff0000ffffffffffff0000ffff5555ffff0000ffff3333ffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000
  | 4, 0 => 0xffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff5500ffff5500ffff3333ffff3333ffff0f0fffff0f0f
  | 4, 1 => 0xffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaa
  | 4, 2 => 0xfffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000
  | 4, 3 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffafafffffafafffff0f0fffff0f0
  | 4, 4 => 0xffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaaffffffaa00000000
  | 4, 5 => 0xffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffff
  | 4, 6 => 0xfffffffff000f000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 7 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 4, 8 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x871563d0ad48716b3d0ad48716b2b4734899563d08d4898f42b454489980524f44899563d0ad4558f42b40b4899562b47348998d53cad48716b3d08d4870f42b44d4899553d0ad45acf42b40d4899543d0ad48998d6016b4
  | 5, 0, 0 => 0x1bb5ad232b40d50021f5acf42b40b5002266ed563d0ad50021c68d6b48c825002266ed805ac665002265acf73501b5002267e18d5ac8250022653d493d0ad5002265ad23388305002266ed6b48c4050021c7e16b3d0bf5002267e1bb48ca05002267e1bb48c905001f86a96b48cd450021c68d6b3d0d450021c7e16b350735
  | 5, 0, 1 => 0x899f06a56b48cd4600226558f4350ad500226558f43501b50022687d6b3d0ad5002267754948cad5001f86ed9a5acc75001f06a56b48cd4500226609493d0d45899e66cd6b48cd46002206ed6b48cad5001ee6c56b444d45002267e1563d0ad5001e66dd6b3506650021c6ed232b44d5002266ed5548cad5001e66cd6b48cd45
  | 5, 0, 2 => 0x2268796b3d0ad50021c68d6b3506650021c7e1563d0d45001ee6ed9a5acd450021c7e16b3d0d45001bb6016b48c0b5002267e16b350725001e65ad23350315001e66ed6747cd450022687d563d0ad5001f46a56b48cd450021c6ed6b48c8d5002266ed6b48cb25002267e1bb5ac925002267e14a48cd45002267e1bb5ac9b5
  | 5, 0, 3 => 0x2267e1233505750021c7e0f43504d5001ed6a56b48cd45002267e1553d0d45001f85acf43500d5002267e18f5acc75001ea6a56b48cd45002266ed6b48c8c5001f86b95e48cc25001f46a5233504d5001e66dd6b48cd450021c68d6b48cbf5002266ed562b4665002267e1543d0d45002266ed805ad2350022687cf42b44d5
  | 5, 0, 4 => 0x21c5ad233d0ad5002265ad23350375002266ed8048c4d5002227e16b3d0d45002267b98f5acd45001b75ad233502150021c6ed6b438ad5001f86ed5e458c25002266916b48cd45001f86ed59464ca5001f45ad23350365002266ed6b3506e5001f86356b3500b5002267e1563d08250022687d6b3d08d5002266ed82579235
  | 5, 0, 5 => 0x21c5ad232b4305002267e18d584d45002266ed80579235002266ed5648cad5002267e18d53cd450021c68d5648cd45002266ed5048cd45001f86ed6b3506b5002268514f3d0d450021c68d6b48cd45001bb5ad23350205002267e18d5acd45002267e1583d0d450021e7996b3d0d45001e66dd233504d5001bb559232b40b5
  | 5, 0, 6 => 0x2266ed80525235002266ed5748cad5002267e1563d0bf50021c68d233504d5001a35ad233500d5002267e18d3504d5002267e18a524f45002267e156350735001e66dd6b3ccd45001f86d15948cca5001f86ed6b48c875001e66b56b48cd45001f46a56448cd45002266ed9b6016b500000899563d0ad4002267756b3d0ad5
  | 5, 0, 7 => 0x22684d6b3d0d450021c7e16b3d0ad5002265acf42b40c5002266ed232b4545001e66dd6b48cd05001f8558f43500b50021c6ed6b3d0ad5002267e16b3dcd45002266ed8653d235001f46a56b48cad5001e66dd6b47cd45001f16ed59464d45001f46a56b470d45002266ed6b48ce25002267e16b3503c5001e66dd6748cd45
  | 5, 0, 8 => 0x1f86ed6b448d45001e76ed6b48cd45001e66dd6b48cad5002267e16b3e8d457e1a96256b48ca460021f8716b3d0ad5002267e1bb3b4d45002266ed9b53cad5002396ed805652350021c5acf4350ad5002267e1563d0d450021c5acf43501b5001f86ed61444c75002268756b3d0ad5002266ed5648c8d5002267e193524d45
  | 5, 0, 9 => 0x2267e1bb350745001f86ed6b48cc35002267716b48cad5001f46a56b3d0d450021c68d6b438d450021c6ed6b2b46657e1a96256b3d0d460021d6a56b48cad5002265ad563d0ad5001a95ad233501c5002267e18f584d45002266016b48c305002266b9825ad235001f16d15948cd45001f85ad23350355001ee6ed61444d45
  | 5, 0, 10 => 0x2266356b3501b5002266ed23350555001f46a56b48ccd5001f46a56b48cac50021c7e16b3d082500226559233d0ad5002267e0f43505450021c68d6b48cad5002266ed56438ad5001f46a56b48c825002267e18d5acad5001e66a56b3d0ad5002397e18d564d45002266ed825ad165001f86a56448ccd5002268516b3d0ad5
  | 5, 0, 11 => 0x2267e18d6296b50021c6ed6b48cad5001eb6b96b48cc250021c5ad23350385001e66dd6b48c825002266ed6b424d4500226559232b4305001ed6a56b3d0d45001e66b56b48cad50022663d4f48cad5001f86b9895ad235002267e16b48ca65001f86eda05ac985899f86ed8548c9d6001e66dd6b3d0d45002266ed805acf45
  | 5, 0, 12 => 0x2266ed5448cad5002268716b3d0ad5001f86ed5a48cd45000008716b3d0ad4001e66c16b48cd450021c6ed5648cad5001f86ed895ad165899f86a56b48cc86001f86ed23350525002267e16b48c8e50022687d6b2b4735001f46a56b350665
  | 6, 0, 0 => 0x2267e1bb5ac8d199800899f8559233d0d46001f86ed6b48cb702d800899f86ed6b48cc66002267e1b45ad233518008c5f86ed6b308666002267616b3d0d406d800899f86ed083504d6002267e1ae5acd419980089a0a6ed6b2b4666002267e1b15ad23351800899f86ed6b48cad600226799bb5ad232b58007e16b48cd40c00b6002266ed6b3d8d406d800899f86ed6b48cc96
  | 6, 0, 1 => 0x2267e1bb5acfe351800899f15ad233503060023d7e1a95ad233518008c5f86ed895ad236002267e1bb5acd4111800899f86ed233404d6002267e1bb5ad2322d800899f86d16b3c8d4600226875a35ad2335180089a0d6ed6b3d0ad6002267b1bb5ad23351800899f86ed6b350716002267e1bb5ad2339d800899f86ed6b4c8ad6001f85ad323503002d80087dbb5ad232b40b6
  | 6, 0, 2 => 0x2266ed6b48cd406d800899f86ed61444d4600226855bb53d23351800899f87854948cad6002267e1bb5acd41cd800899bb6754f48cad6002267e18f5ad23351a267e1bb674ec350667002267e1bb5acf4385800899f87316b48ca26002266ed6b48cd4069800899f86ed905acd46002267e16b524d41cd800899bb5ad233503f6002267e1bb5acd4189800899f86ed5648cad6
  | 6, 0, 3 => 0x241799bb5acf4351800899f86ed6b508966002267b9bb5acd419980087e1c68d6b48cd46002267e1bb56523329800899f86ed6b208666002266ed6b4c8d406d80089a1f5ad23350386002267e1bb58923351800899f85ad23394266002266ed82525233518007e1bb48cad1340b6002267e1b158523351800899f86ed6148cad6002266ed8c48c9f06d800899f86554948cd46
  | 6, 0, 4 => 0x2267e16b4c8d40c180089a1f6ed6b48cad6002267e1ae5ad23309800899f86ed6b48cdc6002267e1bb5ad2535180089a036ed6b48c796002267e1bb5ad232dd800899f863d4f48cd46002267e1bb5ad2337d800899f86ed6b3d0bf6001f878dbb5ad23351800899f86312327c306002267e1bb3e4d4135800899f85ad23350306001f87416b48ca402d800899f86a56b3d0826
  | 6, 0, 5 => 0x2267fdbb5ad23351800899f86ed6b3d0796002267a9bb5ad23351800899f86dd6b350666002266ed6b48ce4351800899f86e16b48cd4600226801bb48cd4119800899f46ed233504d6002266ed5648cd42b5800899f87316b48ca46002317adbb5ad23309800899eb6b96b48cd4600226835bb5ad07351800899bb559233501b6002267e1b35ad23351800899f86ed0e3504d6
  | 6, 0, 6 => 0x2267e1bb5ad232f1800899f86ed6b5109860022e7e1bb5ad23309800899f86ed6b434d46001f87016b3d0d402d800905e66ed6b48c8260022c7e1bb5ad231f5800899eb6ed6b3d0d46002266ed845ad232b5800899e1525233501b6001f86ed8a5ad2302d800899f855923350306002266ed6b48cad085800899f86a56448cd46002267e1bb5acbb199800899f86ed6b3d0b46
  | 6, 0, 7 => 0x2267e1b148cd4135800899f86ed232b44d600226799bb48cad1358007e1233504d0c00b6002267e16148cd40c1800899f86b98c5ad236002267b5bb5ad233518000022687d6b3d0ad5002266ed6b3d0ad06d800899f86ed6b334666899f86a55952523351c008e1e66ed6b48cd460022687dbb559232b58006ed233504d06c0b6002266ed6148cd406d800899f86ed1c3504d6
  | 6, 0, 8 => 0x899f86ed925acf4351c007e1ae5ad233500b60020a6ed6b48cad02d800899f86ed8848c9f6002266ed6b549232b5800899f87416b48ca46002267e1ba5ad23351800899bb5ad23234796002267e1bb5ad231f9800905e66dd6b48cd46002267e16b3d0ad0c1800899f86ed6b328666002267e1b448cd41358007e1bb5ad2331c0b6002267e1bb5acd41a9800899f86ed6b48cdb6
  | 6, 0, 9 => 0x22687da35acf435180089a1f7e16b350736002267e1bb5ad3d261800899f86ed4b48cd46002267e1bb5ad2f3518007e1bb5ad232340b6002267f1bb5ad23351800899f86ed6948cd46001f85ad493d0d402da38899e66ed6b48cd47002267adbb5ad23209800001f46a56b48cd4500226825bb5ad232b5800899f26ed6b48cd46002266ed8853d23351800871f86ed6b48cd46
  | 6, 0, 10 => 0x2267e18f48cd4135800899f86ed6b48c7f6002267e16b48cd40d1800899f86ed6b4f0f46001f86ed6b48cd9015800899f86ed6b48ccf6002267e16b3d0d4161800899bb5ad232b4136002267e1bb6196b48d800899f86ed6b48c7b6002265ad232b4300a9800899f86ed6b48cd76001f86ed6b3d0d402d8007e1bb5acd41700b60023d7e1a948cd4135800899f86ed6b48cc46
  | 6, 0, 11 => 0x2267c5bb5ad232ad800899bb48cd41341b6002267e1bb5acf13518000021c7e16b3d0d450022687df85acf42fd800899f87016b3d0d46002267e1bb5ace8169800899f46a56b48cd4600226879bb5ad232b5800899eb6ed6b458d46002267e1bb35073135800899f86ed5f3d0d460021c7e1bb55923351800899f86ed6b458c26002267e18f5ad07351800899f86ed8a5ad236
  | 6, 0, 12 => 0x226845bb5ad072b5800899f86a56b470d46002267e1233504d0c1800899f87814948cd46002267e1cc5acf435180089a1f68d6b48c8260022d7e1bb5ad11351800899f86ed6548cd46002267e1bb20866135800899f16ed6b3d0d46002265acf43503006d800899f86ed6b3503a6002267e1bd5ad233518007e1bb5c123350076002267e1bb5ad232c5800899f86ed6747cd46
  | 6, 0, 13 => 0x2267e1bb5ad232bd800899f86ed5448cd46002267e1ae5ad23351800899f86ed6748cd0600226829bb5ad232b580089a1c7e16b3d0d460022681dbb5ad232b580089a066ed6b48cad6002267e1323504d0c1800899f86f96b48cd460022687dbb48cad135800899f86ed232dc4d6001ee6ed6b48cd402d800899f85ad23350316001f86ed6b48c8202d800899f86ed6b48cc76
  | 6, 0, 14 => 0x2267e1bb5acd4171800899f86ed5e48cad6002267e1d85acf4209800899f86ed6b350676002267e1bb5ad232ad800899bb6096b48c986002265ad4f48cad0c1800899f87156b3505c6002267e1bb6316b459800799a968d6b48cd46002267e1bb5ad23235800899e66ed6b48c8d6001f86ed6b410d402d800899f85ad493d0d46002317e1bb5ad23309800899bb6096b48cad6
  | 6, 0, 15 => 0x2267e1bb5ad41351800899f87794948cd46002267e1bb5ad232a98007e1bb5ad232ec0b6002265ad233e0d406d8008f5f85ad2335036600226815bb5ad232b5800899f86ed8c3d09f6001f86ed6b458d402d8008cdf86a56b48cd46001f86dd6b48cd402d800899f16ed6b48c826002267e1bb5acfd35180089a216ed6b48cad6002267e1bb5acf43518008996b48c820c01b6
  | 6, 1, 0 => 0x2267e1bb558f4351800899f86ed8a48c9f6002397e1bb66d593518008bdf86a56b48cd46002267e1d15acf4351800899f86ed6148cc76001f86ed6b48ccd02d800899f86ed6b47cd06002267e1bb5ace1199800899f87356b48ca46002267e14f524f4351800002266ed805ad235002357e1bb5ad11351800899f85d523350286002267e1bb5acfc3518007f5bb5ad23350096
  | 6, 1, 1 => 0x2267e16b52504351800001e66dd6b48cd45002267e1bb5ad002b5800871f86ed233504d6002268456b41cd40c1800899f86ed5548cd46002267e1bb66d6b2b5800899f8741232904d6002267e1bb5ad4624d8007e1bb5ad233500d600226839bb5ad0735180087df85acf43500b6002267e1a95acd41cd800899f870d6b3d0d46002267e1bb6856b261800899f87096b48cd46
  | 6, 1, 2 => 0x2267e1b16756b351800899f87396b48ca4600226841bb5ad07351800899f86ed6b4c8826002267e1d55acf4351800899825ad23350306002267e1bb5e16b48d800899f8785493d0d4600241799bb5acd4199800799bb5ad23350006002266ed5e48cd406d80089a116ed6b41cb76002277e1bb5ad233518007e1bb5ad233280b6002267b9bb5ad23351800899f86ed6b48c826
  | 6, 1, 3 => 0x2266ed805ad5948d800899f85ad233502c6002267e1bb58d23351800899bb5c9233501b60022687dbb5ad23235800899f86ed8a48c4d6899f86a56b48cd4271c00899f857923350306002267e1bb61d232b5800899f86ed6b2fc666002207e1bb5ad233518007e1bb3d0d41340b6002267e1bb584f4351a267e1bb6254948cd47001f86ed6b444d400d800899f86ed6b410d46
  | 6, 1, 4 => 0x2397e1bb56519351800899f86ed6748cad6002267e1bb5ad23229800899f76ed6b48cd46002267e1bb5acd418d800899f86ed6b48cac6002267e1bb674ec2b5800899f86ed6b48cbb6002267e1bb5ac791998008d5f86ed61444d46002267e1bb5ad232cd800899f86ed6b458d46002267e1bb55923209800899f86dd6b48cd46002267c5bb5ad23329800899e66dd6b48cd46
  | 6, 1, 5 => 0x2267d1bb59123351800899bb5acad1981b6002267b9bb585233518007e1bb48c821340b6002267e1bb58523209800899f86ed2331c4d6002267e1b45ad19351800899f85ad23350296002267e1bb5ad23335800899bb5ad003501b6002267e1e152523209800899f86ed6b464ad6002266ed6b4acd4049800899f86ed6f48cd46002266ed9b5acd406d800899eb6ed6b350666
  | 6, 1, 6 => 0x2267e1bb5ac98165800899f86ed6b48cbe6002267e1bb5b523351800899f86b9233504d6002267e16b400d40c180089a0a6ed232b44d6002227e1bb5ad23351800899f86ed6b490d46002267e1a75acf4351800899f866d6b350306002267e1e152504351800899bb6096b48ca460022687df85acf43518008cdf86ed6b3c0d46002267c5bb56523351800899f87754948cd46
  | 6, 1, 7 => 0x2267e1bb5ad1f2b5800899f85acf43502b6899e66ed6b48cec2b5c00899f86ed6b498d46002267e1bb3505c135800899f86ed64470d46002267e19d63cec351800899f86ed6b48cce6002267e16b2b4660c1800899f86796b48cd46002267e1bb48c8d135800899f86ed6048cd46002267e1bb5ad1b351800899f86ed6b48cca6002267e1493d0d41358008c5f86ed233084d6
  | 6, 1, 8 => 0x1f86ed6b5189802d800899f86ed6448cad600226801bb5ad232b58008d5f86ed6b3506c6002266ed6b41cd403d800899f86ed6b454ad6002267e16b48cd40b9800899f86ed5848cd46002266ed6748cd406d80089a1f68d6b3506660022687df8558f4351800899f86ed6b48cc56002266ed9d3b0d406d800879e66ed6b48cd46002267e1bb3d0d4135800899f66ed6b48cd46
  | 6, 1, 9 => 0x2267e1bf5ad23351800899bb5ad233501d600226851bb53d23351800899f859d23350306002267e1bb5acd41a5800899bb5ad4f3d0ad6002267e19d3b0d40c1a267e1bb6156b48cad7001f86a56b3d0d402d8008d5f86ed113504d6001f86ed6b3506602d8007f5bb5ad232b40b6002266ed6b464d406d800899ef6ed6b48cd46002266ed6b48cad1598008c1f86ed6b48cc26
  | 6, 1, 10 => 0x2267e16b3d0820c1800899f16ed6b350666002265acd41983006d800899ee6ed233504d6002267e1bb48c82135800899f86ed6b48ce36002267e1bb5ad0f3518008f5f86a56448cd46002267e1bb6295e48d800899eb6ed6b48cc26001f86ed6b48ce102d800899f86d96b48cd46002267e1d65acf4351800899f85ad19350306002267e1c33d0d4135800899bb5acf42081b6
  | 6, 1, 11 => 0x2267e1ac5ad23351800899f85ad1f350306002267e1bb674d41d5800899bb591233501b6002267e1bb6252327d800899f87616b350736002266ed6b539232b5800899f86bd6b48cd4600000871a35ad2335140089a1f68d6b48cbf6002265ad233843006d800002267e18d5acd45002267e1bb410d4135800899f86ed6b48cb86002267e1d05ad00291800899bb5ad1f3501b6
  | 6, 1, 12 => 0x2317e1bb57923309800899f86ed33350436002267e1ae57923351800899f86ed9b6296b6002267e1bb48cbb13580089a186ed4f48cad6002267e1bb458d41358008e5f86ed23350536002267e1c45acd419980089a1e7e16b3d0d46002267d1bb5ad1c35180089a0a6ed6b48c8d6002267e1b748cd41358007e1bb5ad232fc0b6002267e17448cd40c1800899bb5ad23350186
  | 6, 1, 13 => 0x2267e1bb6309f199800899f46ed6b48cad6001f86ed6b48c7902d800899f86a56b3d0d46001f86ed6b48cc2011800899f86ed6b350666002267f5bb5ad232b580089a0d6ed6b48cad6002267e1bb5ad232e9800899bb6096b3d0d46899f86ed895ad232b5c00899f86ed6b518986002267e1bb5ad0e2b5800899f859123350306002267adbb6316b48d800899bb5ad233401b6
  | 6, 1, 14 => 0x2267e1bb5ad231e9800899f872d6b48cd4600226775bb5ad232b5800899f86ed6b48ce160022687df83d0d41358007e1bb5ad232b80b6002267e1bb5ad1a351800899f86ed6b484d46002267e16b48cd00c18007adbb5ad233500b6002267e1bb578f435180089a1c68d6b48cd46002267e1bb5ad23219800899f86ed233344d6002267e1bb5acd4191800899bb53d233500e6
  | 6, 1, 15 => 0x2267e16b534f4351800899f85ad233502f6002267e1bb48cd411d8008f5f46a56b48cd46002267e1bb5ad230f9800899f86ed5635066600234799bb5ad2335180089a116ed6b41c826002267e1bb48cca1358006ed6b48cad06c0b6002267e1bb59923351800899f86ed6b470ad6002267e18d5ad59351800002266ed5648cad5002267e1bb5ad23205800899f86ed6b4c0d46
  | 6, 2, 0 => 0x2267e1bb579232098008f5f86a56b470d46002266ed6b438d406d800899f878549350666002267e1b45ad232b5800905e66ed6b48cd46002267e1b15ad232b58008ddf86ed5948cd46001f85ad232b43002d800899f86ed6b48ce06002397e1b456523351800899f86ed9d5acc76002266ed825ad23209800899bb5ad233781b6002267e1b15ad113518008e5f86ed5948cad6
  | 6, 2, 1 => 0x2267d16b48cd40c1800899f86ed6b48c796002267e1bb650f43518008f5f86a56b48cad6002267e1bb5ad31351800899f85ad0e350306002267e16b3507317180087da35ad233500b6002268614f48cd40c18008c1e66ed6b48cd46002267e1bb6294948d8007e1bb350661340b6002267e1bb584d4199800899f86ed6b48cbf600226801bb48cad1358008cdf86ed6b444d46
  | 6, 2, 2 => 0x2267e18f5ad232b5800899f86ed6b48ccc6002267e1bb559232fd800899f86ed5e458d46001f86ed5948cd4009800899bb629805ad236002267e1bb5ad232c1800899bb6096b48c9f6002267d5bb5ad23351800899eb6ed6b48cd46002266ed5953d232b5800899bb5ad1c3501b6002267e1b95ad23351800899f86ed6b48cb460022687dbb5ad0e2b5800899bb5ad23350196
  | 6, 2, 3 => 0x1f16ed6b48cd402d800899f86ed6b400826002266ed6b48cad041800899b15ad233501b6002266ed6b48cad06d800899f86a56b48ccd60016b48cd40c01b02d800899f85ad1c350306002267e1bb66d6b2098007e1a95ad23350016002267e1bb5acad1cd800899f86ed6b4a8d46001f87616b3d0d402d8008e5bb565233501b6002267e1bb56d23351800899f86ed6b48cae6
  | 6, 2, 4 => 0x23d6a56b48cd406da267e1bb6256b48ca47002266ed815ad23351800899bb5ad233501e6002267e1b75acf3351800899ee6ed9d5acd46002267e18c524f4351800899f85ad232b4306002267996b48cad0c180089a116ed6b3506f6002267e1ad5ad233518008e5f8565233503060022687d6b48cf42b5800899b45ad233501b600226835bb5acef351800899f86ed673d0d46
  | 6, 2, 5 => 0x1f86ed6b48cd402d800871f86ed6b438d460022663d6b48cd406d800899f86ed9d3b08260022a7e1bb48cd4121800899bb5acf43841b6002267e1915acf4351800899f86ed6b48c8560022687da35ad23351800899f86ed6b4b8d46002267e1bb57523351800899f86a4f43504d6002267e1bb35066135800899bb5ad23384116002267e1bb51898135800899f85ad322b4306
  | 6, 2, 6 => 0x1f86ed6b4c8d402d800899bb5ad4f2b4666002267e1bb5ad19209800899f86ed835ad236002267e16b3d0d4055800899f86ed6b4f1236002267e1bb65d6b351800899f86ed233844d6002267e1bb5acd4181800899f86ed6b48cdd6002266ed6b3507306d800905bb5ad23350216001f86ed8c48c9f02d800899f86c96b48cd4600226809bb5ad23209800899f86ed6748c826
  | 6, 2, 7 => 0x2265ad233503006d800871f85ad233d0d46002267e1bb5ad23359800899f86ed6b4b4d46002267e1d85acf4351800899f85acd41cc3060022687da355923351800899bb5ac821981b6002267e1bb544d4199800899f86ed643d0d46002267e1bb5ad23201800899f86ed233504c6002267e1bb3b0d40e5800899f86ed6b3d8d46002267e1bb57d233518008a5f85ad233502b6
  | 6, 2, 8 => 0x2266ed8853d232b5800871f86ed6b48cad6002267e1bb5ad1f209800899f86ed232fc4d6002266ed6b48cad031800899f85ac82198306002265ad323503006d800899e96ed6b48cd46002266ed6b48cb706d800899f86ed9a3b0d46002267e1bb5acf4341800899bb5ad2337c1b600241799bb48cd4135800899f86dd6748cd46001f86ed5648cd402d800899f16ed6b48cd46
  | 6, 2, 9 => 0x2267e1bb631232458007e1bb5acf42b40b6002267e1bb5ad34209800899f87516b3d0d46002267e1bb5ad42261800899e26ed6b48cd46002266ed6b48cad059800899f86ed6448c826002267e1bb48c791358007e1bb585233500b6002267e1bb57123351800899f87116b48cd460022687d6b48cad0c1800899f85ad232dc3060022684dbb5ad233518007e1e1525233500b6
  | 6, 2, 10 => 0x2267e16b520f4351800899f86dd6b47cd46002267e1bb6312327d80089a186ed23350566002266ed825acd419980089a166ed4f48cd46002267e16b3d0d40d9800899f86ed232c04d6002267e1bb654e9351800899f878523350586002267e1bb5ad23351800899eb6ed233504d6002266ed6b48cd40718008e5f86ed8a565236002267e1c348cd41158008996b48ce4350306
  | 6, 2, 11 => 0x899f86ed895acf4351c0089a1e68d6b48cd46002267e5bb5ad23351800899f86ed6b3c8d46002267e1bb578d4199800899bb48cad1341b600226875bb5ad232b580089a0c6ed6b3d0d46002267e9bb5ad2335180089a186ed4f3d0d46002267e1bb5ad29351800899f86ed6b464ca6002267e1bb5ad32351800899f87416b48c8f6002267e1bb5f56b48d800899f86ed6b3ec826
  | 6, 2, 12 => 0x2267e1bb5ad2334580089a016ed6b3505f6002267e16b3d0d4171800899f86ed6b404d46002267e1b15ad2331d800899f86dd6b48cd060021c6ed6b48cd42b5800899f86ed6b3506d6002267e1232b44d0c1800899f86ed5648cd460021c6ed6b48cd406d800899f87316b3d0ad6002267e1bb5ad1131d800899d05ad232901b6002267d1bb5acf4351800869f86ed6b48cd46
  | 6, 2, 13 => 0x1f86ed233504d02d800899f86ed6148cd46002266ed8a5ad2306d80087e1c6ed6b48cad600226861bb53d23209800899f85ad2f350306002266ed6b48cd405d800899f87854948cd46002267e16b524f42b580089a1f68d233504d6001bb5acf43501b02d800899f86b96b48cad60021c7e16b48cd40c1800899f86ed6448ccd6002267e1bb56519351800899f86ed6b48cbd6
  | 6, 2, 14 => 0x2267d1bb5ad23209800002267e1563d0d450022d7e1bb5ad23309800899f86ed6848cd46002267e1bb5acfd2b5800899f86f16b48cd46002267e1b15acf4351800899f86ed6b3d0ad600226799bb5acf42b58007e16b3d0d40c00b6002267e1dd5acf4351800899f86ed6b48c846002267e1bb5ad0e209800899f86ed6b2b45c6002267e1bb5ad0c3518008e5f86ed593d0d46
  | 6, 2, 15 => 0x2266ed6b48cc706da26799bb5654f48cd47002267e1bb5ad3748d800899f86ed6b45cd46002267c5bb48cd4135800899233504d0c01b60022688df85acf43518008d5f86c56b444d46002357e1bb5ad112b58008c9f86ed6b444d46002267e1b55ad233518006ed6b53d232b40b6002267e1d83d0d4135800899f86296b48c306002267e1bb5ad412b5800899f86d16b3d0d46
  | 6, 3, 0 => 0x2316ed6b48cc206d8008e5f86ed5948c826002266b96b48cd406d800899f86ed6b48c836002267adbb57923351800899f86ed233504e6002266ed6b48cad0a9800899f86ed5e48cc260023d7e1a95acf4351800899f875d6b3d0d46001bb5ad232081b02d800899f85ad23350336002267e1bb5ad1c20980089a186ed4f48cbb6002267cdbb5ad23351800899f86a16b48cd46
  | 6, 3, 1 => 0x2266ed6b3505c06d800899f86ed6b48c7c6002267e1b45ad23209800899ee6c56b48cd46002267e18f5acf4351800899ee6ed6b48cad6002267e1b15ad232098007e16b48c820c00b6002267e1bb5acd4269800899f46ed6b48cac6002266ed6b48c8d06d800899f85ad2331c306002267e1bb59cd4199800899f85acf4350236002265ad493d0d406d800899ee6ed6b444d46
  | 6, 3, 2 => 0x2267e1bb55d23351800845bb5ad073500b6002267e1bb5ad1e351800899f86ed233504d6002307e1bb5ad232a5800899f85ad23234306002267e1bb5ad042b5800899f86ed8848c9d6002266ed6b48cd407d800899f46ed6b48ccd6002317e16b48cc20c1800899f8655493d0d46002266ed6b3d0d406d800899f85ad232bc306002268296b48cad0c1800899f87196b48c786
  | 6, 3, 3 => 0x22687dbb5acf42b58006ed825ad233500b60022685dbb53d23351800899f86ed6b3d0b76002267e1bb5ad1c3358008a1bb5ad23350166002267e1bb5e923351800899bb5ace11981b6002267e1bb6315e48d800899f86ed323504d6002267e1bb5ad162b5800899f86dd6b48cad6002356ed6b444d406d800899f85acf43503060023d7e1a95ad23209800899f85acd4170306
  | 6, 3, 4 => 0x2267e1bb48cd413d800899f86ed5148cd46002267e1df52523351800899f86ed6b208736001f86ed5e48cd402da267e1bb5ad23350247002247e1bb5ad233518008d5f85ad11350306002267e1bb6312327180089a086ed6b48cad6002266ed6b53d232b5800899f863d6b48c8260023c799bb5ad23351800905e66ed6748cd46002267e1bb5c523351800899bb5ad5648cad6
  | 6, 3, 5 => 0x2267b96b48cd40c1800899f86ed6b340666002267e16b48c820c1800899bb5ad043501b6001f46eda95ad23351800899f86ed23350496002397e1bb5652332980089a1f7e16b3d0ad67e1bb6a5895ad23351c00899f86ad6b48cd46002267e1bb5ad02351800899bb5ad23350146002267e1bb590d4199800899f86ed23350506002267e1bb5ad23265800899bb5ad232081b6
  | 6, 3, 6 => 0x2267e18d5ad23351800899f86ecf42b44d6001f87016b48cd4021800899bb5ad163501b600241799bb5ad1f351800899f85ad04350306002266dd6b48cd406d800899f85ad32208306002267b5bb5acf43518008f5f86a56b48ccd6002267e16b48cf835180089a146ed6b48cad6002267e1bb5ad23305800899f86d16b48cca6002267e1bb5acd41758007e1bb5ad233500a6
  | 6, 3, 7 => 0x2266ed825ad23351800899f85ad232ec306002266ed6b48ccd06d800799bb6a56b48cad6001f86ed6b2b46602d800899f85ad163503060021c7e1bb5acf4351800899f87416b3d0a46002267e1bb5ad143518007e1bb5ad003500b600226845bb5ad07351800899fb6ed6b48cd46001f86ed9b5acd402d8007e1f46a56b48cd46002357e1bb6696b351800899bb5ad232ec1b6
  | 6, 3, 8 => 0x2267e1ae5acf135180089a1f5acf4350ad6002267e16b3d0d403180089a186ed4f350666002267e1bb57923351800899f86ed23350546002267e1bb5ad2332180089a0f6ed6b41cd460022687d6b3d0d406d800905e66ed6b48cd06002267e18f5acd4261800899f86ed6b48cd36002267e14948cd4089800899bb6318248c9f6899f86a56b3d0d427dc00899f86d15948cd46
  | 6, 3, 9 => 0x1f86ed6748cd402d800899da6ed6b48cad6002267d1bb5acd41998007e1bb674ec3500b6002267e16b3d0d40a1800899f86ed6b514986002267e18e5ad23351800899f86ed6b4e4d46002267e16b4c8d409d800899bb67d6b48cd46002267e1bb6296b3d1800899f86ecd42684d6002267e1bb5ad23349800899bb5ad233281b6002267e16b48cd40c9800899f85ad23334306
  | 6, 3, 10 => 0x2267e1bb5acf431d800899f83d0d4134306001bb5acd41981b02d800899f86ed6b49cd46002317e1ae5ad23309800899f86ed6b3ccd46002267e1bb52d23209800899f86ed23398416002267e1bb48cd412d8007e1bb5ad193500b6002266ed7348cd404d800871f86ed6b48c826002267e16b48cca0c1800899f86ed7248cd46002266ecf43504d06d800899f86ed6b3505e6
  | 6, 3, 11 => 0x2267e1b15acd4199800899f86ed6b2b466600226799bb5acad1998007e16b350660c00b6002317e1bb5acf4309800899bb53d232b44d6002267e17c5acf4351800899f86b96b3d0d4600226829bb5acf42b5800899f86ed6b48cc06002267e16b48ca40958008e5f86ed59350666002267e1bb5ad0035180089a1d7e16b3d0d46001f86ed6b3d08202d800899f86ed9b5acd46
  | 6, 3, 12 => 0x2267e1bb66cec351800899f86ed232644d6002266ed232084d06d800899f86ed6b438bf6002267e1bb651233518007e1bb5ad1f3500b6002267e1b45acd4199800899f86ed6a48cd46002357e1bb5ad1131d800899f86ed6b3d08d6002267e1bb5ad2332d800899f86a56b3d0ad6002267e1bb5ad23225800899f16ed6b464d46001bb5ad233841b02d8007e1bb6816b48cd46
  | 6, 3, 13 => 0x2267056b48cd4055800899f86ed6b48cd86002267e1232084d0c1800899f85ad2338c306002267e1bb5e5231dd8007e1bb591233500b6002267e1bb66d4f3518008d1f86ed6b444d46002267e1bb6016b48d800899f872d6b48cad6001e66edb75ad233518008cdf86a56b3d0d46002267e1bb61d23351800899f86ed6b48c426002267e1bb5ace7199800899f86ed6b480d46
  | 6, 3, 14 => 0x2267e1bb5ad193518007e1e66dd6b48cd46002387e1bb56523351800899f86b96b48c826002267e1bb5ad2c3518008c6266ed825ad236001f86ed6b48cd002d800899f86ed6b48cb96002267e1bb5ad2329580089a026ed6b48cd46002267e1bb59d23351800899e66ed6748cd460021f871f85acf4351800899f86ed9d3b0d46002267b9bb5ad2331d8008f5f86a56b350666
  | 6, 3, 15 => 0x2267e1bb5acf4209800899f86ed773505b6002267e1bb5ad43261800899f86ed6b2085c6002266a56b3d0d406d800899f86ed9d3a8d46002266ed6b3506606d8008ddf86a56b48cd46002266ed6b5189806d800899f86ed6b35070600226845bb41cd4135800899f86ed9c3b0d46002267e1bb66d61351800905e66ed6b48cad6002267e16b524f4209800899f863d6b350666
  | 6, 4, 0 => 0x2357e1bb5ad11209800899bb5ad23384ad6002317e1bb5ad16309800899f86ed2327c3d6002267e1ae5ad16351800899bb5ad233841b6002267e16b350660c1800899ee6ed6b48caa6002267e16b518980c180089a046ed6b48cad6002267e1bb5acd4195800899f86ed9d584d46002267e1bb5ad232d5800899bb609233504d600230799bb5ad232b5800899ee6ed6b3d0d46
  | 6, 4, 1 => 0x1f86ed6b4a0d4019800899f86ed6e48cd460023c7e1a95ad23351800861bb53d233500b6002267e1bb5ad0835180089a1f68d6b438d468de267e1a95ad23351e267e1a96316b48ca47002267adbb5ad232b580089a1f6ed6b2b4666002267e1bb5d123351800899bb6016b48cd46002267e1bb5ad1f351800899f86ed6b2dc66600226799bb5ad1f3518008d5ee6ed6b444d46
  | 6, 4, 2 => 0x2267e1bb5ad1d351800899ee6ed6b48c826899e66ed6b48cea351c007d1bb5ad233500b6002267e1bb5ad34351800899bb5ad233801b6002267e1bb5acf42ed800899f86ed6448cd46001f86ed6b438d402d800899f86ed6b454d46002267e1bb64d6b351800899f85ad30350306002266ed6b53d23235800899f86dd6b3d0d46002267e1bb62d2327d800899f85ad23384306
  | 6, 4, 3 => 0x2267e16b558f43518008bdf86ed6b48cc26002267e1bb400d4135800899f85ad233502d6001f86ed6b3d4d402d800899f86ed9b3504d6002267e1bb5ad04209800899f873d6b48ca46002417996b48cd40c1800899f86ed6b3d0cd600235899f863d6b351800899f86ed6b3ecd46002267e1ad5ad232b5800899f86ed6b48cd0600226799bb5ad23341800899bb5ad232fc1b6
  | 6, 4, 4 => 0x2267e1bb5acd41a1800899f86ed6b4588260022687da35ad232b5800899f86dd6b48c826002266ed6b48cad1e5800899f86ed6b48cb66002267e1bb575232b5800899f86ed6b3d0ca6002267e1bb5d96b351800899f86ecad1984d6002267f9f85acf43518008c5f86ed6b48c886002266ed6b48c7906d800899f85ad232fc306002267c1bb5ad233518007e1bb5ad1c3500b6
  | 6, 4, 5 => 0x2266ed6b4a8d406d800871f86ed6b350666002267e16b48c790c1800899f86ed6b48cda6002267e1bb5ad3d255800899f86ed6b3fcd46001f86c56b48cd402d8007e1bb5ad232b40b6001e66ed6b48cad02d800899f87416b290666002267e16b4c4d40c1800875f86a56b48cd46002267e1bb5ad03351a267e1bb6a58a5ad23700000871bb5ad232b5400899f86ed6b4d4766
  | 6, 4, 6 => 0x2267e1d85acf42b580089a147e16b3d0d4600226831bb5ad2335180089a186ed4f48cd46002267f96b48cd40a9800899f86ed6b48cde600226705bb5ad232b5800899f86ed6b3e4d46002267e1bb5ad13351800899eb5ad23350306002267e1bb5ad10351800899f86ed6b3d0c56002267e1dc5ad23351800899f86ed6b460d46001f86d16b48cd402d800899f8565493d0d46
  | 6, 4, 7 => 0x2266ed965ad232b5800899f86ed8a5ac666002267e1bb464d41358008b9f86ed5948cd46002267d1bb5ad23351800871bb68d6b48cd46002267c5bb5ad232b580089a1c6ed6b48cad6002265ad232b43006d800899f86ed233504a6002267e1bb6356b351800899f86ed6c48cd46002267e1bb48ca5135800899f86ed6b438d460022687df85acf42098008e5f16ed5948cd46
  | 6, 4, 8 => 0x2267e1bb5ad05351800899a35ad233500c6001f86ed6b3507302d8007e1e66a56b3d0d46002267e1bb5acf5351800899f86ecf42084d6002327e1bb565233518007e18f5ad233500b6002267e1bb5ad23355800899f86ed6b2c4666002266ecd41984d06d800899f866d8d5acd46002266ed6b53d232ed800899f863d6b3b0d460022b7e1bb5acd4185800899f16d16b48cd46
  | 6, 4, 9 => 0x2265acf43501b055800899f85ad233503b6002267e16b4b8d40c1800899f85ad323d0d46002266ed233844d06d800899f86c16b48cd46002267e0d41984d0c1800899f86ed233505160021c7e1bb5ad232fd800899f86ed6b488d46002266ed6b48cdd06d800871f868d6b48cd46002267e1bb5590e3518006ed6b48cd406c0b6002267e1bb5ad1c351a267e1a96316b3d0d47
  | 6, 4, 10 => 0x2267e1bb47cd4135800899f871d6b3d0d46002266ed4f525232b5800899f86ed953b0d46002397e1bb565233518007e1bb5ac821980b6002267a1bb5ad23351800899f86ed6b31c666
  | 7, 0, 0 => 0x899f86ed6b48cd4260828002267e1e66ed6b350667002267e1bb53d233504d7002267e1bb5ad233d0ad700000899f86d16b48cd4600226829f86ed6b3d0d47002267e1bb5ad23350537002267e1d06ed6b35066700000899f86c56b48cd4600000899f86ed6b48cad600000899e66ed6b48cad6000007e16b48cd40c00b6002267e1bb5ad4c48cd47002267e1bb5ad113d0d47001f86ed6b48d073500b700231899f86ed6b48c827
  | 7, 0, 1 => 0x226861f85ad23350307002267e16b48cd40c00b7002267e1bb5ad23350487002267e1bb6a56b48c82700231899f86ed6b458d47000008f5f86a56b48cd46002267e1bb5ad3548c82700239899f86ed5948cd47002267e1bb5ad233505a7002267e1bb48cd42084d7002267e1bb6756b350667002267e1bb5ad232087d7002267e1df6ed6b48cd4700226861bb5ad233501b7002266ed6b48cd406c0b70022c899f86ed6b48cd47
  | 7, 0, 2 => 0x899bb5ad233501b6002267e1bb5ad5948cad7002417e1e66ed6b48cd4700226805f86ed6b350667002267e1bb5ad2335046700233899f86ed6b48cd4700000899f86ed6b35073600226829f86ed6b48c827002267e1bb48ce63504d700000899f863d6b48cd46002267e1bb5ad4448cd47002267e1bb5ad23444827002267e16b48cd40c0267002267e1e16ed233504d7002267e1bb68d6b48cd4700226799bb68d6b48cd47
  | 7, 0, 3 => 0x1f86ed6b48cd43080b7002266ed6b48cd406c127001f8701bb5ad233500b700000899f85ad23350306002267e1bb6996b48cd47002267e1bb5ad5e48cd47002267e1bb5ad2341cd4700226799bb5ad2341cd4700000899f86ed6b208666002267e1bb5ad46350987002267e1bb48cd427c4d7001f86ed6b48cd402c0770023d899f86a56b48cd47002266ed6b48cf43501b7002267e1bb5ad5348cd47002267e1bb5acf4350737
  | 7, 0, 4 => 0x899f86ed6b48cec350668002267e1bb48cd413443700235899f86ed9d5acd47002267e1bb5ad3d48cd47002267e1bb5ad23384d47002267e1bb5ad233509c700000899f85ad323503060000089a1f6ed6b48cad600226845f86ed6b350667002267e1bb5ad2335022700000899f86ed6b48cb76002267e1bb5ad23350a17002267e16b48cf43503070022f899f86ed6b48cd4700226811f86ed6b48cd47002267e1ca6ed6b48cd47
  | 7, 0, 5 => 0x2267e1bb5ad3848cd47002267e1bb6896b48cd470022687dbb68d6b48cd47002267e1bb5ad11350987001f86ed6b525233500b7002267e1bb5acf43bcd47002266ed6b565233501b7002267e1bb5ad232b41b7002267e1bb5acf43a4d47002267e1bb5ad4048cd47002267e1bb5ad23418d4700241899f86ed6b3d0d47002267e1bb5ad232b430700239899f86ed6b350667002267e1eb6ed6b48cd470022687df86ed6b350667
  | 7, 0, 6 => 0x2267e1bb5ad23350a37001f8741bb5ad233500b700241899f86ed6b48c82700000899f87416b48ca460022687df868d6b48cd4700242899f86ed6b48cd47002267e1bb5ad23350797002267e1bb5ad23350077002267e1bb5ad23350587002267e1bb5e56b48cd4700000899f86ed232b44d6002267e1bb5acf4350957002267e16b56523350307002267e1bb5ad23350bf7001f86ed8c5ad233500b7002267e1bb5ad232b4987
  | 7, 0, 7 => 0x2267e1bb5ad6748cd47002267e1bb48cd4134487002267e1db6ed6b48cd47002267e1cc6ed6b48cd47001f86ed9d5ad233500b7002267e1bb6756b3b0d47002267e1bb5ad3648cd47002266ed6b48cd40c01b7001f8799bb5ad233500b700238899f86ed6b48cd47002267e1d86ed6b3d0d4700000871f86ed6b48cd46002267e1bb5ad23350c270022687df86ed6b48cbf7002267e1c06ed6b48cd4700226845bb5ad2341cd47
  | 7, 0, 8 => 0x2267e1bb5ad4948cd47002267e1bb48cd4134467002267e1f16ed6b48cd4700226871f86ed6b48cd47002267e16b48cd40c01b700226895f86ed6b48cd4700000899f86ed8a5ad236002266ed6b48cd42601b700241899f86dd6b48cd4700231899f86ed6b350667002267e1bb5ad46350667002267e1bb68d233504d7002266ed6b48cd42b41b7002267e1c16ed6b48cd47000007e1bb5acf43500b6002267e1bb6216b48cad7
  | 7, 0, 9 => 0x2267e1bb5acf43500b7002267e1bb5ad3a48cd47002267e1bb5ad23350967002267e1bb6316b48cd47002267e1d86ed6b48c827002267e1bb5ad233b8d47002267e16b48cd4260307002267e1c56ed6b48cd4700226859f86ed6b48cd47002267e1bb5dd6b48cd47002267e1c86ed6b48cd4700228899f86ed6b48cd47002267e1bb5ad232b4a2700000899bb48cd41341b6002267e1bb6596b48cd47002267e16b48cd42b4307
  | 7, 0, 10 => 0x23d899f86ed6448cd47000008c5f86ed6b48cc26002267e1bb5ad1135066700000899f86b96b48cd46002267e1bb53d4948cd470000089a0a6ed6b48cad6002267e1bb5ad23400d47002267e1d06ed6b48cd47002267e1bb66d6b48cd47000007e1bb5ad232080b600000899f86ed6b48cc76002267e1bb6a56b35066700000899f848cd4134306002267e1bb48d073504d7002267e1bb6856b48cd4700226861f86ed6b3d0d47
  | 7, 0, 11 => 0x899f86ed6b3d0d46002267e1bb6756b48cd470021f7e1bb5ad233500b7002267e1bb5ad23428d4700000899f86ed6b3505c6002267e1c36ed6b48cd47002267e1bb6296b565237002267e1d16ed6b48cd47002267e1bb5ad23350767002267e1bb5ad232b466700226829f86ed6b35066700000899f86ed6b48c8d6002117e1bb5ad233500b7002267e1e66ed6b48cd47002267e1bb5ad6448cd4700000899f85ad493d0d46
  | 7, 0, 12 => 0x2266ed6b48cd406c167002267e1bb5ad233c0d47002267e1a968d6b48cd47002267e1bb675233b0d4700231899eb6ed6b48cd47000008d5f86ed6b444d46002267e1d56ed6b48cd4700231899f86ed6b48cc27002267e1bb6716b48cd47002267e1e16ed4948cd4700226835f86ed6b3d0d4700226861f86ed6b48c827002397e1bb5ad233500b7002267e1bb5ad232080b7002267e1bb5ad3b48cd47002267e1bb5ad232b4a47
  | 7, 0, 13 => 0x2267e1bb5ad233505970022b899f86ed6b35066700000899ee6ed6b48cd4600000899f86ed6b48c8260022e899f86ed6b48cd47002266ed6b48cd41981b700226861f86ed6b48cbb7002267e16b48cd40c0287002267e1bb48cd43084d7899f8799bb5ad5948cd48002267e1bb5ad233508f700239899f16ed6b48cd47002267e1bb5ad23464d4700244899f86ed6b48cd47002267e1bb6754f48cd4700226805f86ed6b48cd47
  | 7, 0, 14 => 0x2267e1bb5ad2335077700231899f86ed8c5ad2370023d899f46ed6b48cd47002267e16b48cd419830700226845f86ed6b48cd4700235899f86c56b48cd4700235899f86ed6b48cad700000899f86ed6b410d4600232899f86ed6b48cd47002266ed6b48cd42901b7002267e1bb5ad593d0d4700235899f86ed6b444d4700226861bb5ad4f48cd47002267e1bb5ad233d0827002267e1bb631233509f7002267e1bb6956b48cd47
  | 7, 0, 15 => 0x23d899f86ed6b470d470022683df86ed6b48cd4700241899f86ed6b350667002267e1bb5ad2335000700000899f86ed6b48cbb6002317e1bb5ad233500b700239899f86ed6b48cd47002267e1bb525233504d7001f86ed6b519233500b700000899f86ed6b458d4600000899f86dd6b48cd46002267e16b48cd4290307002267e1bb69d6b48cd47002267e1bb5ad2347cd470022687df86ed6b48cd47002267e1bb5ad2b48cd47
  | 7, 1, 0 => 0x2267e1bb5ad233509470022687df86ed5648cd47002267e1bb5ad232b48d7002267e1bb5ad23350117002397e1bb5ad5948cd47002267e1bb5ad5948c82700000899f86ed6b48ccd60022685df86ed6b48cd47002267e1cd6ed6b48cd47002267e1bb5ed6b48cd47002267e1d96ed6b48cd47002267e1bb6116b48cd47002267e1bb5ad233502b7002267e1bb5ad23350217002267e1bb631233504d70023e899f86ed6b48cd47
  | 7, 1, 1 => 0x1f86ed6b48d113500b7002267e1bb5ad113b0d47002267e1bb5acf4350987899f86ed6b48cd427c918002267e1e66ed233504d700000899f86ed6b48cca600235899bb5ad233501b7001f86eda95ad233500b7002267e1bb5acf4350ad7002267e1d06ed233504d7002267e1d36ed6b48cd470023b899f86ed6b48cd470000089a1f7e16b3d0d46002267e1bb5acf43501b70023d899f86ed6b48cad7002267e1bb5acf4350307
  | 7, 1, 2 => 0x2267e1bb5ad23208307002267e1bb5ad4f48cad7001f86ed6b48cd402c06700226825f86ed6b48cd47002267e1d86ed6b3506670020a7e1bb5ad233500b700000899f86ecf43504d600235899f85ad23350307002267e1ce6ed6b48cd47002267e1bb5ad5248cd47002267e1bb5ad233b0ad7002267e1bb5ad23350017002267e1bb6756b41cd47002267e1bb675233504d7002267e1d66ed6b48cd47002267e1c36ed233504d7
  | 7, 1, 3 => 0x2267e1e16ed6b48cad7002267e1a95ad4948cd4700226879f86ed6b48cd47002267e1bb5ad23394d47002267e1bb5ad23260827002267e1bb5acd41986170023d899bb5ad233501b7002267e1bb5ad23438d47002267e1bb5ad23350137002267e1bb5ad232b4827002267e16b48cd40c02a700231899f86ed6b48cd47002267e1bb5ad232081b7002267e1bb5ad4648cd47000007e1bb5acd41980b6002267e1bb5ad233509e7
  | 7, 1, 4 => 0x2267e1bb5ad2335027700226845f86ed6b41cd4700226845f86ed233504d7002267e1bb5ad23470d4700245899f86ed6b48cd47002267e1bb6a56b48cd4700226861f86ed6b350667002266ed6b48cec3501b7002267e1bb5ad3548cd470022682df86ed6b48cd47002267e1bb5acd41980b7002266ed8c6096b48cd47002267e1bb6556b48cd470023d899f85ad2335030700000899f86ed232084d6002267e1bb5ad233507d7
  | 7, 1, 5 => 0x2267f9f85ad23350307002267e16b53d23350307002266ed6b48cd42081b700239899f86ed233504d7002267e1bb5ad23350067002267e1bb6096b48cd4700226829f86ed6b48cd470022681df86ed6b48cd470022a899f86ed6b48cd4700226819f86ed6b48cd47002267e16b48cec350307002266ed6b53d23350ad70022687df86ed233504d7002267e1bb5ad23444d47002267e1bb5ad232b49f7002266ed6b53d233501b7
  | 7, 1, 6 => 0x2267e1bb5acf4350a47002267e1bb5ad232b44d7002267e1bb5ad2335041700226815f86ed6b48cd47002267e16b48cd4208307002417e1bb5ad233500b7002267e1bb5acf435066700226785bb5ad233501b700226885f86ed6b48cd47899f86ed9d5ad2335066800000899f86a56b3d0d46002267e1bb5acd41985c700000899f86ed6b350666002267e1bb5ad4d48cd4700000899f86ed6b518986002267e1c66ed6b48c827
  | 7, 1, 7 => 0x2267e1bb5ad23208667002267e16b48cd427c307001f86ed6b4a1233500b700000905e66ed6b48cd4600235899f86ed6b48cc770022b899f86ed6b48cd47002267e1d06ed6b400d47002267e1bb5ad23350737002267e1755ad23350307002266ed6b48cd427c1b7002267e1bb5ad23350757002266ed735ad233501b7002267e1e15ad2335030700226849f86ed6b48cd4700000899f86ed6b48ce16899f86eda95ad5948cd48
  | 7, 1, 8 => 0x241899f86ed6b48cd4700241899e66ed6b48cd47002267e1bb5ad2320878700000899f86ed6b48c79600235899f86ed6b3d0d47002266ed6b48cd41341b7002267e16b4c92335030700231899f86ed233504d700234899f86ed6b48cd4700229899f86ed6b48cd47002267e1bb5ad23290827002267e1bb519233504d7002267e1bb5ad2335097700000899f86ed6b48cbf6001f8761bb5ad233500b7002267e1bb5ad59350667
  | 7, 1, 9 => 0x2267e1e06ed6b48cd47002267e1bb5acd4198307002267e1bb6456b48cd4700000899bb5ad232b41b60022680df86ed6b48c82700230899f86ed6b48cd47002267e1bb6a5233504d7002267e1bb5ad233503d700236899f86ed6b48cd47002267e1bb5ad233bcd47002267e16b48cd4134307002267e1bb5ad3e48cd47002267e1bb5ad233a4d4700000899eb6ed6b48cd46002267e1bb68d6b48cad7002267e1bb6314948cd47
  | 7, 1, 10 => 0x235899f86ed6b48c82700000899f85ad232b4306002267e1bb5ad2341cad700226829f86ed233504d7002267e1bb5ad233501570022a899f86ed233504d7002267e1bb5acd42b4667002267e1bb62d6b48cd47002267e1bb5ad23350957002267e1bb5ad1141cd47002267e1bb48d113504d7002267e1bb5ad23350a97002267e1bb5acd41981b7002187e1bb5ad233500b7002267e1bb5ad233506c7002267e1bb5ad23350a77
  | 7, 1, 11 => 0x2267e1de6ed6b48cd47002267e1bb5acf43b0d47000007e1bb5ad233500b6002267e1bb48cd4134417002267e1bb5ad4248cd470000089a1f68d6b48cd46002266eda35ad233501b7899f8799bb5ad233b0d4800000899f86ecd41984d6002267e1d86ed6b48cd47002267e1bb5ad233509d7002267e1bb5ad233841b7002267e1bb5ad2848cd47002267e1bb5acd42606670023d899f86ed6b3d0d4700235899ee6ed6b48cd47
  | 7, 1, 12 => 0x2267e1bb5ad23350047002266ed6b48d073501b7002267e1d46ed6b48cd4700000899f87616b3d0d460023d899f86ed6b48c82700231899f86ed5e48cd47001f86ed6b48cd402c057002267e1bb5ad4f3d0d47002267e1bb5ad23350617002267e1bb5ad23350937002267e1a35ad23350307001fd7e1bb5ad233500b70022686df86ed6b48cd47002267e1bb5ad23350567001f86ed6b48cf43500b700226801f86ed6b48cd47
  | 7, 1, 13 => 0x2267e1bb5ad4e48cd47001f86ed6b565233500b7002267e1bb5ad23308ad7002267e1bb5ad233b0827002267e1e16ed6b3d0d47002267e16b48d0735030700239899f86ed6b464d47002266ed6b48ce13501b7002267e1bb5ad4848cd47002267e1bb5ad2335026700226861f86ed6b48cd47002267e1bb5ad23350367002267e1bb5ad233500b700000899f16ed6b48cd46002267e1bb5acf4350827000008996b48cd40c01b6
  | 7, 1, 14 => 0x2267e1bb5ad23350d07002267e1bb5ad2335038700226835f86ed6b48cd47002267e1bb5ad233d0d4700000899f86ed8c48c9f60023d899f86ed6b48ccd7002267e1bb5ad233505c700000899f86ed6b48cd46002267e1bb5acf43509f700226861f86ed4f48cd4700241899f86ed233504d7002267e1bb5ace8350667002267e1cc6ed6b48cad7002267e16b525233d0d47002267e1bb5ad4f48c827002267e1bb5ad23308987
  | 7, 1, 15 => 0x2267e1bb6c56b48cd47001f86ed6b48cd40c00b7002267e1dd6ed6b48cd47002267e1bb5ad233acd47002267e1bb5ad232b4967002357e1bb5ad23444d47002267e1bb6316b48cad7002267e1bb5acd4290667002267e1bb5ad23350127002267e1e16ed6b48c827002267e1bb5ad23350057002267e1e56ed6b48cd47002267e1bb5ad4948cad7002267e1f46ed6b48cd4700000899f86ed6b4c8d46002267f5f86ed6b48cd47
  | 7, 2, 0 => 0x226705bb5ad233501b7001f86ed6b48cd42600b70022688df86ed6b48cd47002267e16b48cd4308307002267e1d06ed6b48cad7002267e1d86ed233504d700226865f86ed6b48cd47002267e1bb5ad2327c827001f86ed6b48cd42b40b7002267e1bb5acf43504d7001f86ed6b48cd406c0b7002267e1bb6d16b48cd47002267e1bb6316b48c98700000899f86ed5648cd46002267e1e16ed6b410d47002266ed6b48cd43081b7
  | 7, 2, 1 => 0x2267e1bb5ad2335023700226855f86ed6b48cd47002267e1d26ed6b48cd4700000899f86ed6b3d0ad6002266ed6b525233501b7002267e1bb5ad23410d4700226801f86ed233504d7002267e1bb6756b48cad7899f86ed6b48cd4260938000007e1bb48cd41340b600000899f86ed6148cd460023d7e1bb6a56b48cd47002267e1d76ed6b48cd47002267e1bb5ad5948cd47002267e1e66ed6b48cad700000899f87854948cd46
  | 7, 2, 2 => 0x2267e1bb5ad2335030700226741bb5ad233501b7002267e18c5ad2335030700226861f86ed233504d7002267e1bb48cd41340b7002267e1bb5654f48cd470022687df86ed6b438d47002267e16b52523350307002267e1bb5ad23458d47002267e1bb5ad232084d700235899f86ed6b350667002267e1bb5f96b48cd47002267e1bb565233b0d47002266ed8c5ad233501b7002267e1bb63d6b48cd4700228899bb5ad233501b7
  | 7, 2, 3 => 0x899bb5acf43501b6002267e1d05ad23350307002266ed9d5ad233501b700233899f86ed6b3d0d470022687df85ad233d0d47002267e1bb5ad23350ad700226799bb5ad23350ad7002267e1e46ed6b48cd47002267e1bb5ad32350307002267e19d63d6b48cd47002267e1bb5ad23350107002267e1bb5ad233501b700226799bb5ad233501b7002267e1bb68d6b3d0d47002267e1bb5ad23308a47002267e1bb5ad3348cd47
  | 7, 2, 4 => 0x2267e1bb565233509f7002267e1bb68d6b48c82700239899f86ed6b48cad700000899f85acf4350306002267e1bb5ad073d0d47002267e1bb48cf43504d70022687df86ed6b48cad7002267e19d5ad23350307002267e1bb5ad23350a8700000899f86ed233504d6002267e1c96ed6b48cd4700226845f86ed6b48cad70023d899f86ed6b3506670022c899f86ed6b48c827002267e1e65ad23350307002267e1bb5ad23350987
  | 7, 2, 5 => 0x2267e1bb5acd4208667002267e1bb5ad4548cd47002267e1c66ed6b48cd47002267e1d06ed6b48ca47002267e1bb5ad4748cd47001f86ed6b48cd42900b7002267e1bb6216b48cd4700000899bb5ad232081b6002267e1bb5ad4f35066700000899bb5ad4f48cad6001f86ed6b48cd41980b7002267e1bb5ad3d3d0d47002267e1bb5acec35066700237899f86ed6b48cd47002267e1bb6316b48ca4700239899f86d16b48cd47
  | 7, 2, 6 => 0x2267e1bb5ad233500c7002267e1e16ed6b350667002267e1bb5ad23350027002267e1bb5ad23350b770022687dbb5ad233501b7002266ed6b4ad233501b7002267e1bb5ad23350a270023c899f86ed6b48cd4700241899f86ed6748cd47002267e1bb565233504d7002267e1bb6616b48cd47899f86eda95ad233509f800000899f85ad23208306002267e1bb5ad2341c82700226845bb5ad233501b7899f86ed6b48cec350758
  | 7, 2, 7 => 0x231899f86ed6b48cad700239899f85ad23350307002267e1bb5ad4648cad700226841f86ed6b48cd47002267e1bb5ad23350167002267e1bb5acf4350c27001f86ed6b48cd402c087002267e1bb5ad233a0d47002267e1bb5ad233502870022687df85ad2335030700226845f86ed6b48cb770000089a116ed6b41cd4600239899bb5ad233501b700226845f85ad2335030700226839f86ed6b48cd470022687dbb5ad23350ad7
  | 7, 2, 8 => 0x899f86ed5e48cd46002267e1bb4cd233504d7002267e1bb48cd413430700241899f86ed6b47cd47002267e16b48cd40c02b7001f86ed6b48cd93500b70023f899f86ed6b48cd47002267e1a95ad233d0d47002267e1bb5ad23350667002267e1bb5ad4648c987002357e1bb5ad233500b7002267e1bb5acd41985b7002267e1bb5acd41985f700000899bb6096b48cd46002267e1bb5acd427c667002266ed6b48cd406c117
  | 7, 2, 9 => 0x2267e1bb5ad23308827001f86ed6b48cd402c097002267e1d05ad23350a47002267e1bb5ad23350787002267e1bb48cd42604d7002267e1bb5ad23208797002267e1bb6a56b48cad7002267e1bb5ad493d0d47002267e1bb5f16b48cd47002267e1bb6b96b48cd47002267e1bb48cd42b44d7002267e1bb5e56b48c8270022d899f86ed6b48cd47002267e1bb48cd41341b7002267e1bb5ad23350a4700226875f86ed6b48cd47
  | 7, 2, 10 => 0x2267e1d06ed6b3d0d470021f871f86ed6b48cd4700000899f86ed6b400d46002266ed6b48cd406c137002267e1bb5ad4348cd4700000899f86ed9b5acd460022680df86ed6b48cd4700231899bb5ad233501b700226829f86ed6b48cad7002266ed6b519233501b70023d7e1bb5ad233500b7002267e1bb5ad233506f7002267e1bb5ad23444ad700241899f86ed6b48cd07002267e1bb6316b3d0d47002267e1bb5acd41984d7
  | 7, 2, 11 => 0x2266eda95ad233501b7002267e1bb6316b48c827002267e1bb5ad233500f7002267e1bb5ad23364d47002267e1bb6756b3d0d470023a899f86ed6b48cd47002267e1bb5ad233089f700235899f86ed6b48cd47001f86ed6b48cec3500b7002267e1bb5ad4948c82700231899f85ad23350307002267e1e66ed6b3d0d47002267e1bb6296b48cd4700000899f86ed6b2b4666002267e16b51923350307002267e1bb5ad23350087
  | 7, 2, 12 => 0x2267e1bb66d6b564d47002267e1bb5ad23350097002267e1d06ed6b48c82700226829bb5ad233501b700000899f86ed6748cd46002267e1bb68d6b350667002267e1a95ad23350307001f86ed6b48cd42080b7002267e1bb5ad233502a7002266ed6b48d113501b7002267e1bb5ad23350c7700000899f86ed9d3b0d46002267e1bb5acd41985a7002267e1bb5ad23350457001f86ed6b53d233500b7002267e16b48ce5350307
  | 7, 2, 13 => 0x2267e1bb5ad3f48cd470023d899f86ed6b48cd4700000899bb5acd41981b6002267e1bb6dd6b48cd47001f8785bb5ad233500b7002267e1bb5ad23208767002267e16b48d11350307002267e1bb5ad233508d7002267e1bb5ad23350037002267e1ee6ed6b48cd47002267e1e66ed6b48c827002267e1bb5acf43c0d47002317e1bb5ad23350c27002267e16b48cd40c027700000899f86ed6b464d4600226829bb5ad23350ad7
  | 7, 2, 14 => 0x241899f86ed6b48cad7002267e1bb5ad2335039700226845f86ed6b3d0d47001f86ed6b48cd427c0b700000899bb5ad233841b600000899f85acd4198306002267e1bb5ad07350667002267e1bb48cd41984d7001f86ed705ad233500b7002267e1bb5ad2335025700235899f86ed6148cd4700000899f86ed6b3d0826002267e1bb6316b48c9f7002267e1bb6756b48c827002267e1bb5ad2335088700226829f85ad23350307
  | 7, 2, 15 => 0x2267e1d85ad233d0d47002267e1bb5ad233a8d4700000899f86ed6448cd4600230899f86ed6b48cad700239899f86ed6b3d0d47002267e1bb6696b48cd47002267f9f86ed6b48cd4700226821f86ed6b48cd47002267e1bb5ad4f48cd4700226799bb5ad4f48cd47002267e1bb5ad5648cd470022687df86ed6b3d0d47002267e1bb6656b48cd47002267e1bb48cd42904d700000899f86ed6b47cd46002267e1bb5ad233b0d47
  | 7, 3, 0 => 0x2267e1bb5ad23398d470022687df86ed6b48c827002267e1bb6756b350987002267e1d86ed6b48cad700226851f86ed6b48cd47002267e1bb5ad232b49d7002267e1bb5ad23208777002267e1e16ed6b48cd4700226845f86ed6b48c827001f86ed6b48cd41340b7002267e1bb5ad6148cd4700000899f86ed6b48cd06002267e1bb5654948cd47002267e1bb5ad232b4a97002267e1e15ad4948cd47002267e1bb5ad23350827
  | 7, 3, 1 => 0x231899f86b96b48cd47002267e1bb5ad233509f700240899f86ed6b48cd47002267e1bb5acd4308667000007e1bb5ad232b40b6002267e1bb5c16b48cd47002267e1bb5cd6b48cd47002267e1bb5ad23350bb700235899f86ed233504d7002267e1bb5ad23350917002267e1bb5ad4248cad700239899f86ed6b48c827002267e1bb5ad2342cd4700229899f85ad2335030700241899bb5ad233501b7002267e1bb5d56b48cd47
  | 7, 3, 2 => 0x243899f86ed6b48cd47002267e1c76ed6b48cd47002267e1bb6256b48cd4700231899f86ed6b3d0d4700000899f86ed6b438d46002266ed6b48cd406c157002267e1bb5ad3248cd47002267e1bb5ad463d0d470000089a186ed4f48cd46002267e1bb5ad23350cd7899f86eda96316b48cd48001f8799bb6a56b48cd47002267e1bb5ad233505b7002267e1bb5ad233505f7002267e1bb48cd413445700241899f85ad23350307
  | 7, 3, 3 => 0x2267e1c56ed6b350667002267e1bb5dd6b350667002267e1cf6ed6b48cd47002267e1bb5ad233504d70023d899f86ed233504d7002267e1da6ed6b48cd47002267e1bb5ad4935066700226761bb5ad233501b7002267e1bb5fd6b48cd47001f86eda35ad233500b7002267e1bb5ad23350ca700226861f86ed6b48cad7002267e1bb5ad232b40b700000899f46ed6b48cd46002267e1bb5ad23350437002267e1a95ad23350a47
  | 7, 3, 4 => 0x239899f86ed6b48cca7002267e1bb48cec3504d7002267e1bb5ad4648c827000008e5f86ed5948cd46002267e1bb6a56b3d0d47002267e1d85ad23350307000006ed6b48cd406c0b600000899f86ed6b470d46002267e1bb6316b350667002267e1bb5ad233500e7002267e1bb6556b3d0d47
  | 8, 0, 0 => 0x8e6267e1bb5ad23351e2687df86ed6b48cd4789a117e1bb5ad23351c00899f86ed6b48c826002267e1bb5acf4351a267e1bb6756b48cd47899f8799bb5ad23351e267e1d06ed6b48cd47899f86ed8c5ad23351e267e1bb5ad4948cd47899f86ed6b48cd4309c00899f85ad23350306899f86ed6b48d07351c00899bb5ad233501b6899f86eda35ad23351c00899f86ed6b48cad6
  | 8, 0, 1 => 0x899f86ed6b48cd406de267e1bb5ad23350307899f86ed6b56523351e267e1bb5ad233d0d47002267e1bb5ad23351a26861f86ed6b48cd47899f86ed6b48cd402dc007e1bb5ad233500b6899f8761bb5ad23351e41899f86ed6b48cd47002267e1bb5acd4199a26829f86ed6b48cd47899f86ed6b48d11351e267e1bb6a56b48cd478c6267e1bb5ad23351e267e1bb5ad4648cd47
  | 8, 0, 2 => 0x2267e1bb5ad233504d7899f86ed6b48cd427de267e1e16ed6b48cd47899f86ed6b48cd4209e267e1bb5ad4f48cd47899f86ed6b48cec351e3d899f86ed6b48cd478d6267e1bb5ad23351e267e1bb5ad23350a47899f86ed6b48cd4199c00899f86ed233504d6899f86ed6b48cd4261e267e1bb5ad23350ad7
  | 9, 0, 0 => 0x899f86ed6b48cd46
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
  | 0, 0 => 0x7c3e7c00000063b9730000001b75ea000000648a150000001c468c00000003c183000000003f8000000000007f
  | 0, 1 => 0xf87880000c00f8078000030007ffffffff0007ff8000000000007fffff0000007fffff0000007fff800000007fc07f
  | 0, 2 => 0xffff80006a00ffff80000000f80000007f00e7fe80007e0007f800007c00078700007300e66680006a001999000015
  | 0, 3 => 0xffffe48a7f00ffff9c46ff00ffff83c1ff00ffff803fff00ffff80007f00ffff80007f00ffff80007c00ffff800073
  | 0, 4 => 0x1c07870039000006668035801f0199000a0003f87880068c0300788006801f000780018000ffffffffff00ffffffff80
  | 0, 5 => 0x1f07ff803f801f07ff803e001f07ff8039001f07ff8035801f07ff8000001f0000003f801c07ff003f000007f8003e00
  | 0, 6 => 0x1ff800003fff1f07ffffffff1f07ffffc07f1f07ffe4bf951f07ff9c7f8c1f07ff83ff831f07ff803fff1f07ff803f80
  | 0, 7 => 0xffffff80807fff1801648a15ff1801008001ffffff9c7f8cffffff807f80e3f8009c468ce3f8008040801fffff803fff
  | 0, 8 => 0xfff80003c183ff000003c180e0f80003c0031c000763b9731c000703810300e0069b75ea00e006834182ffffffe48a7f
  | 0, 9 => 0xfff80783ff83fff80783c1fffff80783c183fff80783c180fff80783c003fff807838103fff807834182fff807800000
  | 0, 10 => 0xe0fff803fe03ffffff83c1ffff07f803c1fcffffff83c183fff807fffffffff807fc3e7cfff807e7cb97fff8079fc78f
  | 0, 11 => 0xe300001c4680e0f8781c460ce0f8609c448ce0f8001c400c0000781c060c00e060984488e31818040204ffffff83ff83
  | 0, 12 => 0xe3f8789c46ffe3f8789c468ce3f8789c4680e3f8789c400ce3f8789c060ce3f878984488e3f878800000e3f8001c468c
  | 0, 13 => 0xe3ffff9c46ffe307871c46f3e3ffff9c468ce3f878ffffffe3f878e3b973e3f878fcce9de3f8789fc78fe3f8789c7f8c
  | 0, 14 => 0x198640a141c0181608811fff87f9fc78f1c007f1f870fffffff9c7f8cfcff871c790cfff9f99c4e8cfff87f9c478c
  | 0, 15 => 0xff1999640a14ff1999608811ff1999000000ff1800648a15ff0198648a14ff0181648a11ff0000648a00e01800648015
  | 1, 0 => 0xff19991b75eaff19997cce9dff199967cb97ff199964bf95ff1999648a7fff1999648a15ff1999648a00ff1999648015
  | 1, 1 => 0xff1fffe4bf95e01e66e4b595ffffffe48a7fffe666e48a6afff9f9e48a1dfff99fe48a17ff1fffe48a15ff19997fffff
  | 1, 2 => 0x606000000000000033100000000030062000600003060fff9f9fcce9d1ce1e1f8cc99fff99fe7cb9700e19ee74b96
  | 1, 3 => 0x660183468000660000000000000183400000000180068e31e1e0733661c060703b16300e6068371e2000606033162
  | 1, 4 => 0xe6061b716a1fe1991b4a6a00e0069b41ea00e0001b406a00e0000000000000001b40000006661b356aff1e6118b469
  | 1, 5 => 0x6669b75800000001b75ea0000001b75800000001b400000000018340000000003310000000000000000e6601b746a
  | 1, 6 => 0x6061b75e20006061b75800006060331620000001b75e20006001b75e00019991b759500e0609b758800e0069b7582
  | 1, 7 => 0xe0001b75ea00e0001b758000e0001b406a0006661b75ea0006601b75e80006601b75800006601834680000001b75e8
  | 1, 8 => 0xe66683316200e66683310000e66683006200e66680306000e666e48a1500e66680000000e6601b75ea00e6061b75ea
  | 1, 9 => 0xe6669b746a00e6669b716a00e6669b406a00e6669b400000e6669b356a00e66698346800e66698340000e666980068
  | 1, 10 => 0xe6669bf5eb00e6669b7fea00e6669b75ff00e6669b75ea00e6669b75ea00e6669b75e800e6669b75e200e6669b7580
  | 1, 11 => 0xfe669b75ff00e7fe9b75fe00e7e79b75fb00fe7e9b75ee00fe679b75eb00e7ff9b75ea00e666ffffff00e6669f77ee
  | 1, 12 => 0xe67e9f77eefffe679bf5eb1fe7ff9b7fea1f00001b7f8000e7fe9b7fea0000001b7f8000ffff9b75ff00ffff9b75ea
  | 1, 13 => 0x638000000786633972e3ff80e078f0000780603870000780000000000000603800000000600070e3fe7e9f77ee
  | 1, 14 => 0x63807f00078763807300000063b973000000638073000000638000000000600070000000030062000000000000
  | 1, 15 => 0x60663807300060603316200000063b17300060063b0731c0181638873030078e386f31c000763817300f80063807f
  | 2, 0 => 0x1c000063b9001c000000000000078663b97300078063b87300078063807300078060387000000063b87300060663b173
  | 2, 1 => 0x1c060663b9731c000063b9731c000063b9001c00006380731c078063b9701c060663b9621cf878e3b90c1c000763b903
  | 2, 2 => 0x1c07876000701c07870331621c07870331001c07870300621c07870030601c07871c468c1c07870000001c078063b973
  | 2, 3 => 0x1c078763b9001c078763b8731c078763b1731c07876380731c07876380001c07876339721c07876038701c0787603800
  | 2, 4 => 0x1c078767bb771c078763f9f31c078763bff31c078763b97f1c078763b9731c078763b9731c078763b9701c078763b962
  | 2, 5 => 0x1c07ff63bf731c07e7e3bdf31f079f63bb731f0787e3b9f31cffffe3b97f1c07ff63b97f1c07ffe3b9731c07877fffff
  | 2, 6 => 0xe7e69b75ea0007e0783c78ff1f9f67bb771c079f67bb77ffff87e3f9f31f07ffe3bff31f07ffe3b9731f078763bff3
  | 2, 7 => 0x1c00007bfd801ce7877bf97b00e666fbf5fb00e6669b75ea00e0007bc07b1c07e77bbd7b1c07e763b97300e7e6fb7dfa
  | 2, 8 => 0x7c00001ce7e7fbfdfb1ce7e7e3b9731ce7e79b75ea1ce7e78000001c07877bfdf31c078763b9731ce666fbfdea
  | 2, 9 => 0x7c3e000000000000000007807c387c0006607c347c0001987c0a7c1f0007fc01fc0000007c007c000000000000
  | 2, 10 => 0x6607c3e7c0000007c3e7c0000007c3e000000007c007c0007807c3e700006607c3e680000787c3e0c00f807fc3e03
  | 2, 11 => 0x7f86000700007f81834680007f81834000007f81800680007f80030600007f803c1830007f80000000007807c3e7c
  | 2, 12 => 0x7f87c3e000007f87c387c0007f87c347c0007f87c007c0007f87c00000007f8783c780007f86038700007f8603800
  | 2, 13 => 0x7f87cbe7d0007f87c7efc0007f87c3ffc0007f87c3e7f0007f87c3e7c0007f87c3e7c0007f87c3e700007f87c3e68
  | 2, 14 => 0xe3fff8fc7efce3fff89c468c1f07fffc3ffc0007fefc3ffc00fffffc3e7f0007ff7c3e7f0007fffc3e7c0007f87fffff
  | 2, 15 => 0xe7f87f7e7e00e666ff75fe00e6669b75ea00e0007f407e0007fe7f3f7e0007fe7c3e7cff1ff97cbe7dff1ff9648a15
  | 3, 0 => 0x7f87c3e7c0007f81b75800007f800000000e666ff7fea00e6669b75ea0000007f7f800000007c3e000000001b7580
  | 3, 1 => 0x7f807f0000007c007c00000063807300e7feff7ffe00e7fefc3e7c00e7fe9b75ea00e7fe8000000007f87f7ffc
  | 3, 2 => 0x1c078763b9731c00007fbf000007f87fbe7f0007f87c3e7c0007f86380730007f80000001c07877fb97f1c078763b973
  | 3, 3 => 0x1c00007fff8000e0007fc07f1c07ff7fbf7f1c07ff7c3e7c1c07ff63b9731c07ff0000001c07f87fbf7c1c07877fbf73
  | 3, 4 => 0xe000007fc07ce000007fc073e0e0007fc06ae007ffffc000e000007fc000e000000000001ce7ffffffff1ce7ff800000
  | 3, 5 => 0xe0f800600070e0f8001b406ae0f8001b4000e0f800180068e0f800030062e0f800003f80e0f800000000e000007fc07f
  | 3, 6 => 0xe0f8007fc000e0f8007f807fe0f8007f407ee0f8007c007ce0f8007c0000e0f8007bc07be0f800638073e0f800638000
  | 3, 7 => 0xe0f8007fca7fe0f8007fc6ffe0f8007fc1ffe0f8007fc07fe0f8007fc07fe0f8007fc07ce0f8007fc073e0f8007fc06a
  | 3, 8 => 0xe0fe067ff17ffff9997fca7fe3f878ffc6ffe3f8007fc6fffff807ffc1ffe3f800ffc0ffe0ffffffc07fe0f8007fffff
  | 3, 9 => 0xe0fe66ffc07fe0fe669b75eae0fe66800000e0f8007ff5ffe0f8007fc07fe0e666fff5eae000007ff580e0fe607ff47f
  | 3, 10 => 0xfcff877fc07ffcff8763b973fcff87000000fcf8007ff97ffc07877ff973fc00007ff900e0ff807ff87fe0fe66fff5ff
  | 3, 11 => 0xe0fff87c3e7ce0fff8000000e0f8007ffe7fe0f8007fc07fe007f87ffe7ce000007ffe00fcffe7fffdfffcff877ff97f
  | 3, 12 => 0xff000000007fff0000000000fcffff7fff7fe0fffeffffffe0fffe800000e000007fff80e0fff87ffe7fe0fff87fc07f
  | 3, 13 => 0xff00007bfd80ff000063b900ff0000638000ff0000603800ff00001b7580ff00001b4000ff0000183400ff0000033100
  | 3, 14 => 0xff00007ffe00ff00007ff900ff00007ff580ff00007fc000ff00007fbf00ff00007f7f80ff00007c3e00ff00007c0000
  | 3, 15 => 0xff18017fff81ff07ffffff80ff00007fffffff00007fff95ff00007fff8cff00007fff83ff00007fff80ff00007fff80
  | 4, 0 => 0xffe666800000ffe0007fffeaff06607fffe8ff06067fffe2ff19997fff95ff18007fff95fff878ffff8cfff807ffff83
  | 4, 1 => 0xff078763b973ff0787000000ff00007ffff3ff00007fff80ff07807ffff0ffe666ffffeaffe666ffff80ffe6669b75ea
  | 4, 2 => 0xff07f87fff80ff07f87c3e7cff07f8000000ff00007ffffcff00007fff80ffe7e7fffffbff07877ffff3ff07877fff80
  | 4, 3 => 0xfff8007ffffffff8007fff80fff8007fc07ffff800000000ff07ff7fffffff07ff000000ffe7fefffffeff07f87ffffc
  | 4, 4 => 0xffffff800000ffffff800000fffff87ffffffffff8000000ffff877fffffffff87000000fffe66fffffffffe66800000
  | 4, 5 => 0xffffff9b406affffff983468ffffff833162ffffffe48a15ffffff9c468cffffff83c183ffffff803f80ffffff80007f
  | 4, 6 => 0xfffffffc007cfffffffbfdfbffffffe3b973ffffffe3b900ffffffe38073ffffffe03870ffffff9b75eaffffff9b7580
  | 4, 7 => 0xfffffffff97ffffffffff5ffffffffffc07fffffffffc000ffffffffbf7fffffffff7ffefffffffc3e7cfffffffc3e00
  | 4, 8 => 0xfffffffffffffffffffffffcfffffffffff3ffffffffffeaffffffffff80fffffffffe7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x291020000000291020000000291020000000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 0x502800000c002803000003000000291020000000000000000000291020000000291020000000291020000000291020
  | 0, 2 => 0x7aab00005f007aab00005f007aab00005f0072aa00005e0052a800005c002a8300005300622200004a001889000015
  | 0, 3 => 0x7aab00005f007aab00005f007aab00005f007aab00005f007aab00005f007aab00005f007aab00005f007aab00005f
  | 0, 4 => 0xc05040029000504448025800a0110000a0003507880068c030050800680050004800180007aab29107f007aab29107f
  | 0, 5 => 0xf0554802f800f0554802f800f0554802f800f0554802f800f0554802f800f0554802f800e0554002f000a0550002e00
  | 0, 6 => 0xf7fff802fdf0f0554a93fa00f0554a93fa00f0554802f800f0554802f800f0554802f800f0554802f800f0554802f80
  | 0, 7 => 0x507aab00805f5008010080015008010080012f8554806f802f8554806f802180008040802180008040800f7fff802fdf
  | 0, 8 => 0x75a80782c18375800482c18070a80302c0035428072b912354280702810325a006ab51a225a006824182507aab00805f
  | 0, 9 => 0x75a80782c18375a80782c18375a80782c18375a80782c18375a80782c18375a80782c18375a80782c18375a80782c183
  | 0, 10 => 0x7aad5302ee0375faaf82c1df75d2ac82c1dc75a80782c18375a807abd1a375a807abd1a375a80782c18375a80782c183
  | 0, 11 => 0xa38050944680a2d07814460ca1d06894448ca0d02814400c82507814060c21c0609044888210180402047fad5782ef83
  | 0, 12 => 0xa3d07894468ca3d07894468ca3d07894468ca3d07894468ca3d07894468ca3d07894468ca3d07894468ca3d07894468c
  | 0, 13 => 0xa3fafb9446dfa3aad39446d3a3d07894468ca3d078bd56aca3d078bd56aca3d07894468ca3d07894468ca3d07894468c
  | 0, 14 => 0x8a1198440a14580981408811f7f87f96c78fd6787f16870fafd57c946f8cacd52c14690cabd178944e8ca7d07c94478c
  | 0, 15 => 0xda1999448a15da1999448a15da1999448a15da1999448a15da1198448a14da0991448a11da0110448a00d01889448015
  | 1, 0 => 0xda19996d9a35da1999448a15da1999448a15da1999448a15da1999448a15da1999448a15da1999448a15da1999448a15
  | 1, 1 => 0xdf1dddc4af95d51ccdc4a595da7bbb448a5fda6332448a4ada59b9448a1dda399b448a17da1999448a15da19996d9a35
  | 1, 2 => 0x426060221420404042b31200022022b1062000600293060fbd9f9d4ce9d79c9e1d0cc99ffb99fc6cb97afb19ec64b96
  | 1, 3 => 0x466039346800466010244800044039342000422039106886361e2f3366542e072bb16325a606ab71e20426062b3162
  | 1, 4 => 0x24e6263b716a2ae3323b5a6a25e226bb51ea20e2223b506a20e22212404a2080003b50200466663b356a504e6139b469
  | 1, 5 => 0x258444bb75a0258444bb75a0258444bb75a0258444bb75a0258444bb75a0258444bb75a025844492658020e6623b746a
  | 1, 6 => 0x25a646bb75e225a646bb75e225a646bb75e225a646bb75e2258644bb75e0259ccdbb75b525c464bb75a825a446bb75a2
  | 1, 7 => 0x25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25c664bb75e825c664bb75e825c664bb75e825c664bb75e8
  | 1, 8 => 0x25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e6669265ca25e6669265ca25e666bb75ea25e666bb75ea
  | 1, 9 => 0x25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea
  | 1, 10 => 0x25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea25e666bb75ea
  | 1, 11 => 0x25feefbb75ff25f6eebb75fe25eee7bb75fb25f66ebb75ee25ee67bb75eb25e666bb75ea25e666bb75ea25e666bb75ea
  | 1, 12 => 0xa7f67ebf77ee75ee67bbf5eb2fe776bb7fea2f8554bb7fa02fe776bb7fea2f8554bb7fa025feefbb75ff25feefbb75ff
  | 1, 13 => 0x5000006b90200c27866b3972298780e978f0080780693870080780402850080500693820000280691070a7f67ebf77ee
  | 1, 14 => 0x507aab6b907f502a836b9073502a836b9073502a836b9073502a836b9073502a836b9073502a836b9073502a83428053
  | 1, 15 => 0x542e876bb173542e876bb173542e876bb173502e836bb073582b836b9873532ad3eb96f3542a876b9173507aab6b907f
  | 2, 0 => 0x5c05046bb9205c050442a9005c2f876bb973582f836bb873582f836bb873582f836bb873582f836bb873542e876bb173
  | 2, 1 => 0x5c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c07846bb9705c27066bb9625c552c6bb92c5c2d076bb923
  | 2, 2 => 0x5c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f8742a9535c2f8742a9535c2f876bb973
  | 2, 3 => 0x5c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb973
  | 2, 4 => 0x5c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb9735c2f876bb973
  | 2, 5 => 0x5e2fd76bbf735d2fc7ebbdf35e2f976bbb735d2f87ebb9f35c7faf6bb97f5c7faf6bb97f5c2f876bb9735c2f876bb973
  | 2, 6 => 0x2de7e6fb7dfa0847e0793c78de3f9f6fbb77de3f9f6fbb777daf87ebf9f35f2fd7ebbff35f2fd7ebbff35f2fd7ebbff3
  | 2, 7 => 0x7d8544fbfda07cefa77bf97b75eee7fbf5fb75eee7fbf5fb70eaa37bd07b5c6fe77bbd7b5c6fe77bbd7b2de7e6fb7dfa
  | 2, 8 => 0x8000007d10207defe7fbfdfb7defe7fbfdfb7defe7fbfdfb7defe7d2eddb7dafc7fbfdf37dafc7fbfdf37de766fbfdea
  | 2, 9 => 0x8a05507d3e208a0550542e008857a87d387c8056e87d347c8a53b87d1a7c8552acfd11fc8052a87d107c8052a854005c
  | 2, 10 => 0x8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a07d07d3e708a47707d3e688a55787d3e2c8a2d537d3e23
  | 2, 11 => 0x8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f8542e5c8a57f8542e5c8a57f87d3e7c
  | 2, 12 => 0x8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c
  | 2, 13 => 0x8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c8a57f87d3e7c
  | 2, 14 => 0xabd7f8fd7efcabd7f8d46edc8f57fcfd3ffc8f57fcfd3ffc8a7ffb7d3e7f8a7ffb7d3e7f8a57f87d3e7c8a57f87d3e7c
  | 2, 15 => 0xaaf7fa7f7e7ea5f6eeff75fea5f6eeff75fea0f2aa7f507e8e77fe7f3f7e8e77fe7f3f7eda5ff97dbe7dda5ff954ae5d
  | 3, 0 => 0xafd7fcff7ffcafd7fcff7ffcafd7fcd66fdcafe776ff7feaafe776ff7feaaf8554ff7fa0af8554ff7fa0af8554ff7fa0
  | 3, 1 => 0xd07aab7f907fd07aab7f907fd07aab7f907faff7feff7ffeaff7feff7ffeaff7feff7ffeaff7fed66fdeafd7fcff7ffc
  | 3, 2 => 0xde2fd77fbf73de05547fbf20da7ffb7fbe7fda7ffb7fbe7fda7ffb7fbe7fda7ffb56ae5fdc7faf7fb97fdc7faf7fb97f
  | 3, 3 => 0xff8554ffffa0f0faab7fd07fde7fff7fbf7fde7fff7fbf7fde7fff7fbf7fde7fff56af5fde57fc7fbf7cde2fd77fbf73
  | 3, 4 => 0xf0d2a87fd07cf0aa837fd073f0e2227fd06af080007fd020f080007fd020f0800056c000ffffffffffffffffffd6efdf
  | 3, 5 => 0xf0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab56c05ff0faab56c05ff0faab7fd07f
  | 3, 6 => 0xf0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07f
  | 3, 7 => 0xf0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07ff0faab7fd07f
  | 3, 8 => 0xf4feaf7ff17ffafbbb7fda7ff3fafbffd6fff3fafbffd6fff5faafffd1fff1faabffd0fff0faab7fd07ff0faab7fd07f
  | 3, 9 => 0xf5feeffff5fff5feeffff5fff5feefd6e5dff5feeffff5fff5feeffff5fff5e666fff5eaf58444fff5a0f0feeb7ff47f
  | 3, 10 => 0xfcffaf7ff97ffcffaf7ff97ffcffaf56e95ffcffaf7ff97ffcaf877ff973fc85047ff920f8ffab7ff87ff5feeffff5ff
  | 3, 11 => 0xfafffb7ffe7ffafffb56ee5ffafffb7ffe7ffafffb7ffe7ffad7f87ffe7cfa85507ffe20fdffeffffdfffcffaf7ff97f
  | 3, 12 => 0xff8554d6ef80ff8554d6ef80feffff7fff7fffffffffffffffffffd6efdfff8554ffffa0fafffb7ffe7ffafffb7ffe7f
  | 3, 13 => 0xff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0
  | 3, 14 => 0xff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0
  | 3, 15 => 0xff8d55ffffa1ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0ff8554ffffa0
  | 4, 0 => 0xffe776d6efcaffe776ffffeaffc774ffffe8ffa756ffffe2ff9dddffffb5ff9dddffffb5ffd57cffffacffad57ffffa3
  | 4, 1 => 0xffafd7fffff3ffafd7d6efd3ffafd7fffff3ffafd7fffff3ff87d4fffff0ffe776ffffeaffe776ffffeaffe776ffffea
  | 4, 2 => 0xffd7fcfffffcffd7fcfffffcffd7fcd6efdcffd7fcfffffcffd7fcfffffcffeff7fffffbffafd7fffff3ffafd7fffff3
  | 4, 3 => 0xffffffffffffffffffffffffffffffffffffffffffd6efdfffffffffffffffffffd6efdffff7fefffffeffd7fcfffffc
  | 4, 4 => 0xffffffd6efdfffffffd6efdfffffffffffffffffffd6efdfffffffffffffffffffd6efdfffffffffffffffffffd6efdf
  | 4, 5 => 0xffffffffffffffffffffffffffffffffffffffffffd6efdfffffffd6efdfffffffd6efdfffffffd6efdfffffffd6efdf
  | 4, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 7 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 582 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 582 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 576 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_582 : ∀ i, 384 ≤ i → i < 582 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_582 : ∀ i, 0 ≤ i → i < 582 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_582
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 582 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_582 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 582 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 16 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := z4_b0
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
private theorem z5_c6 : span (Z 5) 12 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 204 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 204 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 204 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 204 → Z 5 i = true := z5_m2_0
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
private theorem z6_c37 : span (Z 6) 8 1184 = true := by decide +kernel
private theorem z6_b37 : ∀ i, 1184 ≤ i → i < 1192 → Z 6 i = true := span_ok z6_c37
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
private theorem z6_m0_18 : ∀ i, 1152 ≤ i → i < 1192 → Z 6 i = true := range_split z6_b36 z6_b37
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1192 → Z 6 i = true := range_split z6_m1_8 z6_m0_18
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1192 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1192 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 11 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 843 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 843 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 843 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 843 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 843 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 13 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18373274708889042944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373274708889042944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18373274708889042944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112387__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (31 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (31 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112387__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18373274708889042944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18373274708889042944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112387__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112387__k11

theorem PEqualNP.Outside.V_meta_112387__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096350836540102778620897608597504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112387__k11.Seven.upper, PEqualNP.Outside.V_meta_112387__k11.Seven.lower⟩
