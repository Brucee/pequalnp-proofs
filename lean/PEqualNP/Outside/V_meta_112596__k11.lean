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

namespace PEqualNP.Outside.V_meta_112596__k11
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
def goal_63 : Nat := 0xfffefff0ff800000fffefff0ff800000fffefff0ff800000fffefff0ff800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 24), (17, 25), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (32, 36), (32, 40), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 48, 48, 48, 48]
def r2sG : List Nat := [36, 37, 38, 23, 39, 24, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 24, 25, 49, 26, 50, 23, 27, 51, 28, 52, 23, 29, 53, 23, 30, 54, 36, 40, 37, 41, 49, 38, 42, 50, 39, 43, 51, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [38547653466152, 24395768082738, 20955735925783, 52871369463588, 52841572479512, 23240321279025, 24280258064663, 16699187533864, 20981722133015, 21097251739441, 24271667865623, 16574869219352, 21041297957937, 16587972227607, 24254270810136, 52927252600881, 24396221916196, 23154977223191, 21097234896690, 24395734528292, 24280040616215, 38547685385256, 38577650276146, 16574868369687, 38548140008484, 16699205228584, 16575087388696, 23296274994993, 24280258720024, 38564764525618]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 170
  | 6 => 1793
  | 7 => 1035
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff5d198cc8587c92b054bd519742a9968ae911af8151b5c680944582722d9b4f16b8ffe5
  | 5, 0 => 0x5e56b7345ce551e85a6a6e3759d3ac55585c06b357bccbeb56dabce756497cf7560e285a534029c6520dc430515079bc50820e404f29cdb14d6f59f648ea7d8248b160184755b1524500298e42c7a34d4226036f41518038409380a43fedf3153ec3baae3e400e993ca4fe983872759b34576411338cbe3030a8a5df2e6f40c32e65c1e42dd5c9a92d84fc1c2ab7d51327d74021254823792375cc6a229a036e210111c11fcacef91fc31d6c1fbdbf921f44884e1f139f521e5a4a631c462e9d1ac09aff167ce1e41524fd52114d84dc0beb6f2307143fea0524cb04030086590208b0e301fc1f6f01e0dd2801a1f4ad0192e5a300da57b7008c97ef00661143
  | 5, 1 => 0xc1c6d95ebfbb0626bee0e825bb961040babc7f27ba8a44f9b73f9058b1ee6733b0b68054af500badad2c556cac7d4273ab732be0a9788bdaa93ca430a905a175a84ab352a6a7881da6514ce3a3e250c3a0f4eb889fe8db289c81411d9b4cca0d9aca6633984950a39820d9d293f68c4d91d0d11190812dd08e52ffc48cd830478c521e5f8bcc6c4d8adb9b868ad3b3638a59bb718999052f87621c3f869a8cae83ac1cfc8360965b831d9ddf81feabd381521bf28127797080e8f4d57e472b787d0564567b8847c779c7331477abfcaf77a77d067659f05b7445150873bc9e1373a5f7226b1f54226a6472fa6879568a628247c562531cc861aacfbb5fd9e9c2
  | 5, 2 => 0xfd5d68e8fd4feee8fcd33b4ffcbe428afc6986f2fc063b9ffbbd9c39fa100f5ef7deb3a3f63127f8f5f63b52f5a8948ef4f27152f2f2f485f2f2dc26f1d41ea2f12a96ebeb9ca27de800ba5de727e803e62d5113e1b85725e1528627e10b2909e10052f6dfaa12bddb24e3f1d965cc71d769ce4bd54769fcd4fd28dbd4d987b3d43fb897d29115cccf3de1e1cb697f65c9b2ea3fc95f239fc89c5136c50eb80fc4bf1727c3158424
  | 6, 0 => 0x88fc13e0883171b087600ac0871fc6c085d279c084b23b00846951a082aa6b30809d43707e8fdfb073a1e58072c6d1f06fc084b06b688fe06aa83e806aa428206a973f706a32ec706a0f18c06945a98067c6af705f6320805c4336a05a0c9810599da48058a8db8055c00da0537700104e85dec04c8704804b2f78004acf974046db57b045dd3cc045a31c5041ed5b404031eb703f7a40b036685c0033d4fa702cf3d8b0289d6130282d72b0268e32c02620266025a327d021bc78502174cdd01e368a901d1a7a201cfc98501ccffa201c2575a01bb348101915bcb01741f6c015e878b0153c5a000f0f7d200d2cec2008406df007f68e7005fda4900094a57
  | 6, 1 => 0x114d84dc10e4d0ef10db8f9d10befd23109795471094c6c3108d6dfb108c023b107ccc2b10583fa810550f1f103ea618102b6f370fab1f5c0fa571f50f974afc0f85ffeb0f6132880f4309780f3882430f1fda390f1d4f220eb2e30e0e7799c10e67f23c0e62efad0e38b01a0de3c6b80ddef9b40dd920b80dd434d80dbe9d660db7a00a0d8980780d5989820d4d0ee80ce0e7820cd78b480cb26ec30cb103030c8aade10c5b24f60c4cfba40c2ff2a20be8a15b0be385490bc1955e0bab00b30b8e07950b7c4e350b680a400b2ab51e0aeb036d0ad328f40abbc14b0aaa7d3a0a7e2dff0a450ed209b87a7709447f510935e1c2090e501408df58de08c89c8a
  | 6, 2 => 0x1adea48c1ac90d1a1abd19731a00182819ffae0b19f39cb51995abc91982d03819801457197916fb197420b0195d11de195bbb35195ba19d1939724f190f85b219098a7918ff53d018f7901a18a5700018206c8b17e84e8417a4fc3a177c84401768039c1766b2a617616bc017442904172cb58916f4bd9116f2b71316c82cb916b599cd1682720416764e001658483c1642b0ca163fa4f015ad4233156c430115231f5a151c59cc1501900414dca63e14b67c2e1495a71414390a6913cd19661388ab8e1338aafe1317a5e31300680312e25bb9128d22c3125b452f12529928123d7664123aa32011e323be119f0514119e07e2117c6c9f11647fb01162bd6b
  | 6, 3 => 0x22ed074d228e2dfd22853c46227d7602225cc5752251ff68220ed72c22094a8b220256a921664c87215bed4a2150b51520f75b5a20ee334f20e6c00d20adb11a20ad7b24209e212c2091afb7208757682079e931202873352012dee1200fae58200e42982001fb171ffca32d1ff5872e1fe8adaf1fcfc6131fa9db7a1f87832b1f5043851f1208151f06bf6b1f01a0ae1efda8b11ef4fbe41ec549d51eb9a3c41ea40c521e87e4731e19118e1de9dcf51d9d3f6a1d9b67cf1d9998ed1d8ed4111d8d89d81d8298bc1d793c9f1d70ab011d6ac6a41d5b138f1d5416331d1fde3d1ce7d4771c53858c1c1389a81c01cdd81bf5a2961b2d6fbe1b22a9791aef955f
  | 6, 4 => 0x2cd656902c6fcbe02c1706cb2c07d9562bff0ec72bdc6d1a2bce28e12ba593ef2b9218bf2b68f07b2b1576002b023bcf2affde8e2ac2e44e2ab7d5132a95785b2a5da1ce2a10d2a929faa0ef29e98c4a29c6907529b13d062986c81e29845bdc297ec3c129504b02293ab390292ebfe9291e187f28f2dd1128a600a228752437286fe8c12856925a2806c1a427f4bb4c27f476ae27b71987277100c227651b75271c0af926d994be26b7adad26af1992266c06c0264d853d262c23dc25fc606325d5c2eb25a9f5f825939c47257bfd9a2564f847250324b124f23b822484611823c3623923b7c92e2399e48a2391042423844d182375690e2332c8b522ff1e5d
  | 6, 5 => 0x33bb875633b4777d339ae0f83387ccc5337d025e33788fd3334db63e3334e2be333277b3332e550833292e0732905c96326f47aa326b7eba32631be53242f26d323f48cf322f9710321213ce31fe0d0531f9685531f93b9e31df6b7a31d106d031c976653176c4b73174cb8a3116856b30cf848730cbe07c309c702a30843acc306914e6305a5ddd3058c0652fbb95322f53ef9a2f085c782edb52a32ec9d5e22ec5bb312e9aff9b2e8a1c342e8319972e7fe90e2e741ad82e6976b92e63948d2e61a2d32e5ce8c32e416c892e264caf2e1e3c662dd3b0c72db4485a2daa50022d7c113b2d6fecbc2d6cede02d2b4a3a2d1d0b902d15b2c82cdd53ec2cdc8257
  | 6, 6 => 0x3cd7685a3ccd23793cb0bb203ca52f1e3c9b23ae3c998df33c97f3253c510c233c43eb7d3c0eb80e3c0482f23b9b84f03b9222443b819cd73b2b8c203b1828e53b1789a53b14591c3ae911df3ad872e13a9a58ff3a1718de3a0d2d5f39d94ba639d715a539d5d0ac399f79f53882791f387ed2f3382840ff381b1671380a297437f3088337d6cd7137c085b8379efa9f374eceea37334e0e372947ae370d76eb36fb740936a75b37369a03a83697cfcc3687f2d83664b1643655524f3635d497363250b43626a5f935bdf35535bd609135a90238358c45af35561907354ed709352d5a78352b6bb534ecdbd4349c5e92347c58bc34477e94343038db33f5fd16
  | 6, 7 => 0x4618114d45ecefed45d88fcf45d1fbe345d1d18145b704b645aa01d4455c568f455665ca45492157452dd6fb450cf37c4509764244c7e1de44a77b0d4496e0af449252ed43c9bef143c9b7c643c3fab943b9e73843a44fc64398446242ea2c6742cb120c422bc20c42261df341f6af7241ea364941d4bd8141d0b38c41ac7d964195fe36417e354b417b7bfb411f391140ece2a640d5c5d340c8502f40af2504409e540e4075203a4039b11b3fe86b2d3fa6ae2d3f7734563f6dc2573f658c073f4d2ac13f3c1b323f349da03f0f2d2f3eeb2bb73ec8fb1b3eb96c723e3ed8af3e3495853e19c86e3e1787fc3ddade863d78972e3d1019ec3d0964093cf2d1dd
  | 6, 8 => 0x4efc39e04efb02ca4ed1996f4ea47abc4e93893b4e8b820a4e6752a44e51bb324e4335134e11a42f4def34be4dd467a74d9404604d931f394d69bcbb4d5425494d4ed8184d4e38404cf69ca44ce105324c973cc44c90df3d4c87c2b24c6c3c6a4c4a26764c41a5474c280b0b4bf13adc4bd88e9d4bd252364bb48a4d4b213aa84b1d9a554affe19c4afac5024ae52d904ade30344a718d064a5bf5944a423f4b49d4a19249b38f07497971f7490a157348f4880a48dc2ce3486b64bf4866a60f47abf32c47a4be29477548e04773439a476781d14732a8f047096e234707e1f4470148f846f2b3d546e501f346d93eaa46c276fb469a7725468fb7484661748a
  | 6, 9 => 0x56864f1c5672e7af5655b6385650b88256301aa3561c13c355e4d4e655d024dc55b4877655a79284557ba2615532b1b1550abdec54d6aa0e54d31b0054b5fefb54a71777549a0f155485cacc546fa0ed545d2aa3544a223b5448f6175415a57f53d9e84553d75fce53c5a94f539b0f42537e99f25379b0f85317b5c352f41fe152e5fe1d52e3fe1a52d83cd952c4823852c2bfe952aeeac65295d8ff5290449e52816c53526c6cc45257248351d9883e51c850185108dbfd51042cd050d52bc650ae1bbf50a658f4509658a950723bfc505a70ff50434ebe502fe964501ff7e94fa8ae874f9eaa684f9097724f6cd6a04f690f4e4f5a5bb44f5a11364f4337e4
  | 6, 10 => 0x5fb4ab965f98a71c5f83559f5f7c0a1b5f634dc05f23304a5f17fec25efd949a5ee713255ec9a9675eae62c05e99ad0f5e727b165e4e28745df0df425de6f3355de385605dc0b3195d9e1a625d6b6dd35d69a1635d0ada5e5c86476c5c8091a95c6f92b05c5f6f745c04c5af5b8cab0a5b6021595abdb0d15ab5643b5a9fccc95a73293c5a4a35135a2630c359d5a08d599f16e65993c50a598f40cb5979cd845978c965597009a05956c09e5948ee2a592e034459261f81591c32c05918e547591381dd590cf89558df139658ddcaff5890fe33587db037580ac76057f8396757918f26578abe42575865e756d0823d56cf1f19569dbf215694a49256934c7f
  | 6, 11 => 0x68f336c768d60ea468d384806899b2cf68966b7968719e196858d30f6846f5ca6814245667ff7b8167c16693679aee0e67907458671e27a7671deb226704624e66515f76664c1a9c6649156266477b95662d86e8661fff7e661348b065f22c616581a161657d22846564cbee6560cf946518378f65116b2264e4416864cf1649649790ec648dba39648c4e79644cb1436403955063e127f563767e4c634355b66343286f63289ee862d7517862d04245628acc2c627534ba626a2d9462172d296205dfe961cb900d61a635326191bb0f615ffae86145574c61313ef8612fbfda61104d2d60cd62da60709a75604a91e85ff654bb5ff46bb55fdfc4e75fd17b73
  | 6, 12 => 0x7251fbdf722597be7206a3bd71dac97b718c0bb17178a3a4715b5fcd715731eb71546271713f41d6711bb3c670caec6670be493a707446687071a95d703d8e667026107b701c76316ffa79d46ff1a1b26fa29ee66f8047b06eeef0fd6ebd60ee6ea8a8ef6e67fb316e4be9c46e3bd3816e0726606ddd1ae26dd388766dd068d16db1567c6d58b99b6d311e776d2c67c36d07e3fc6d047c6a6cfb25046cccf6586cbe632a6c3211666c0d15956c0bd7cf6c08eb346be2a0816bd055516bb22c416b912da86b8e682c6b50fa1b6b3c3e996ae111526a937e0a6a8d10fd6a77798b6a7500656a60d4496a5b304c6981d8ec695fe4d2692ce4c469259ef1690ea340
  | 6, 13 => 0x7bc8f4517b6ccb7a7b4643357b12a20e7aec04b37ad66d417a33a75f7a2ddffc7a1b738279fd4a7279cbbf4879baccb279aad1ef799a99557948d31f793c78257928344579134aa078ef740f78eaae9c788e6d49788d0a7c782a92d0781e44287801950377b4fdfc7791cc42776634ae7743bf36773da9087730f7cf771adf507709ed8576ed538b76e3448f76c40d0276bfe6e576a068047630cf677617859876021ace75f1962675db4fb375c9bd8f75b15e1c758f919875812e5275746cbe755bad647546f83774fd5d9b74d42de974cc0a5b74c3104074b3d2c8749fc4e3749dc19e74650d0a737d9e1e736e908172fdf4ef72e4e7ad72a458907273d006
  | 6, 14 => 0x855bc94d85378f0e8521f79c85164c9d84f91ec584d4a58184bd147584a4658f845dc2508459391a8427d922840ede8d83ffcc4e83db0d0e83cd53da83cbe81a8360965b833ea177833c451182e5648582cb632782c5e5ca82b5cbb581f8d22381f7e2f181e036f781cdeb30818c4e238188e41a81759f608115ff0681029ce380d5da4680ca8763808bda1d8088678d8082700e803226f5802683fb8025e30d7fb6138e7f9264fd7f8f50fb7f8ce1837f3b271c7e6348287dfc55fd7df672ba7df2ebf87de4a6ad7dc42c327dbe13de7da7aad77d92c6597d36d36a7cf7646b7cd835e77ca64ce07c6e8e9e7c696c817c6543ea7c0129ff7bfa956d7beb928d
  | 6, 15 => 0x8d69dee88d68c8a58d5a8a078d5331338d4421008cc53a928c6bdf208c66ad708c22ca0a8c1cc8cb8bf354c18bebacde8b7d14a98b6eadde8b67f2148b2a03508b0dc3298b0d9f6e8b05d7708af03ffe8ae92c2b8ae4a6d18ad38ec68ac8839289e2b31789e0fe6889ddf94389dd063089ca73b089b7e9ab89867d52897f8acf896921c88950959a88a54dd5888bae388847cad287cc16fc87bb583487b7621e87b2772887acb2db87a215718799548b878bda8b8768b2ca87668b7e87621c3f875f9e6c875f26c0875c9fc486ee53f2868fea9e8642b13686422742863c4b93861b183485f987dc85e4d3c685a6dfa285a0a7a985972e5d8587a68e857160bf
  | 6, 16 => 0x95da546495c4bcf29569885d955d7b6d9547e34b952d84f895002554949861fc94649efa945f04c8945ed843944b4dba93fa387993e3dbb193d0742793a3241d938889679387f313938687539383c390937c4662932a29bb92f8097f92e3794a92b72fbd929ff70d9294944c9280850392776726923d8e90923b4d43922d6dd79206d98e91f989a391e3f23191dcf4d591c45f66919d30bc918328b29169e69a91544f2891502b8d90a79bbb9093fc129075958f905071ad901f39419008da148ffae1398f9c16a08f4780bc8f42f14c8ef934e88ee7445a8ebfe1518eaf431b8ea382ca8e57380e8e24b6c48dd4abe98dcdae0c8dc931968d7d9de38d78b317
  | 6, 17 => 0xa05598a7a04e9b4ba04686a9a01af7619fcf15cb9f90bdbe9f5d440c9ed1fe9e9ec531a99e96ae629e7e13369e7a808a9e687bc49e3889469e01a8469db7bb729d972a9f9d8c520f9d2edf449d1529409d098c519cee21cd9ccb56669cc6615d9cbc28c69c64f7779c3e1d799be8edcd9be5e6819bbb73109b3834b99b0124679aff55069aa29db69a9475c89a944ef99a91fdfd9a7eb7879a6137be99b5081e9970388c993d5a91993a2a0898c82e1c9828246197f5104797ef859a97eb23e5979dde0e9758a7fa9716d45f9715888b970528f396ea78a596cdb80d96b94fc196a3b84f9697c4a8967d50c896731662962ced2c9601fc7395fd810195f2c4f6
  | 6, 18 => 0xaba085baab96558dab8563f6ab6263abab3a9b2aab32ee62aaf3f215aad92bafaacf6b57aabbbd70aa9e0b5faa4d5ccaaa00f7e4a9f65c2ca9f38682a93fe8faa93f0c6fa8f6e57ba8b72938a8860ce2a84056b2a7aa64bea7876473a76625afa7402b2ea719dc19a6fe2c77a6f02346a6d91a4fa6d4cbb2a6821a40a655c5eaa6402e78a6343ad1a5eb7ddea5e78c65a5894032a56941b2a52d92a2a46dbbb7a42d8155a42185e1a4105ff6a38efe62a37fa95fa3711472a34c049aa32dc6dda2f7c798a2845312a2822732a2593b99a258083ca2421a9da2134456a210f606a1f82dc9a1b428dca19e916aa157aa68a107b81fa0f0bfb9a088327ba06b3019
  | 6, 19 => 0xb6d711ccb62a1246b6043ba0b5c26ed5b5a724e5b587f407b53933beb4f3c0b6b4e3efdab4cd0511b4a9ac4fb47c31f3b45cd7a1b457c71bb3a3c63eb3487eb5b33b6ccfb32c20e1b2e55436b2c9f5a5b2ac420db29b5d40b2727b01b24e74b2b2107fccb1acf4cfb199ac0ab19242abb18b9d34b0fce107b0b25553b04949e8b043c4f8b042d1b4b025cf52b0246392b01037e0afc950deafbdf924af8f22b2af8e4546af533b08af5121a9af08c9d0aedb6acfaecef14dae8c9dd7ae761a3eae5f5ab6ae2a8a69adfd30f1add15b64adb1b80dada1eb12ad5e3b4dad516fecacf202e9acb904a5acac4508ac9ed1a0ac9a9a26ac7be725ac3dd80eabcfc589
  | 6, 20 => 0xbfd040cabf818b26bf2b98dbbf2582a5bf176b9dbeefb131bedff6dcbeb3ffaebeaea7cfbe960a08be934fb4be5131aabe4b7f02be3c6da9be33f1f2be251f1ebdffebbcbdd1f6bdbd539bc1bcf374e6bcec778abce07baabccebb4cbca2df68bc71a72fbc2e5b0abbfc223cbbfb204bbbd142b6bb5099a3bb1e73e5bb1d02e4bb185cc9bb14b1f9baeee8e9baed8d9bbae4a408bace3b01bab32979baab9955ba5b6c0cba5aad44ba10c070ba07fc03b9f90c8db9f2789fb9e5d7d3b9e46027b9cb3344b99d6e0db950c080b8dffdc6b8b723fbb8a1ad87b89a8db3b8509e1fb807c7bdb7ec09bbb78887c6b7730b09b7694ea4b755253db74203acb7055a36
  | 6, 21 => 0xc971b752c96dca6ec95dc851c948329bc92d85f3c8f46d55c8e55ee7c8d6c0e0c8ce6585c8c242edc861adecc83e61f9c828ca87c7f0881dc7c2dff7c7c266f6c7b194f6c7af3e81c78f3582c74b3492c71efd4dc71c2625c719b06ec71353fdc6f8458ac6e0ea3bc6b1f2e9c63d5e59c606effbc5eb77fec5e4b17fc5b23e62c54cb585c4fb1a9ec4f8b4ddc48f42f4c4573584c444b9b7c4300942c4175f9bc40d5cdcc3de076dc3c2d547c3b221dbc3acaabdc386462ec363fb6cc34afc7cc3112af3c2f26ad5c2ae613ec28568a4c26fd132c23c1fbfc21fe8aec20ef12ac1b0f6e7c184527ac155cd02c10baab8c0e79eb1c0ca83e9c003e921bfe4b16a
  | 6, 22 => 0xd3218eabd31faac6d3011eefd2ed4bbbd2d4c5f9d2ce36d3d2b9bc7bd2a68e94d2a19f05d2a043f8d28e64c0d27b0670d274ab32d24421bfd2098f46d1f6bef8d1f13f63d1d895e8d1919cf5d18e0e53d17c0583d15bca1bd12f3652d123383dd0fec72ed069b8bfd05afd06cfcf62d7cf7e45bacf62b904cf468f73cf3c2a5fcf0a2227ce7423d7cdfd96b0cdc5c0efcdc28cebcdbf8c0bcd4d26edcd1ac15ccd19dcd5ccae141fcca915a2cc702672cc679555cc5fb16fcc204b44cbdf713acbd0e412cb6d6a53cb57fdbbcb50eaf2cb3ef602cb2a7a16cb269dc3cb131a1ecaf4afa6cac03323ca9f4341ca6dc8b2ca3d6618ca0f04f8c9dda500c98d3d9a
  | 6, 23 => 0xda7b5f73da7b0b03da76f003da5e0d86da499a3bda45ffc3da14e222d9f7de8ad9c9a431d99b76ead9984439d9321240d90f7df7d90a4097d8de0368d8b9335cd8af0c8ed88dc970d884918bd801cf71d7ecf578d7badf23d7b0afd5d7ab4599d7a547b1d794942dd78b69dad778a424d775e161d775d268d6c910f4d6c76f17d6ae20bad6a5d842d694bbb3d6859cf8d64bba7dd63f1363d62dfe99d62b9a69d60d5102d5ce376ed5becfc7d59a6537d5838eb3d5620d4dd539e455d5218509d4fd6b31d4d3708ad48eede0d468a389d462ed13d459d9bfd433ae71d3dfdfebd3dd6a0ad3ca4879d3c3ff33d3be54d2d3bb1c89d3988779d38a77c7d36cc114
  | 6, 24 => 0xe2f89657e2ddd790e2da49ffe297b871e2828dbee28233c5e24d63abe235a5a9e21c3aa4e1fe0030e1dcfbcae1c42e7fe19ee6d7e1933521e190c29ee16d968be14a12a0e148ad8ce1446d3ee1091038e0fdf2c7e0e1784de0c609b9e07e4a0ce066f9aee0580566e04e7595e047c9dbe0065537e0055f76dfda73addfb2d70adf7d60e7df580298df31e557df0a453fdec2fc49de4c9931ddb835e9ddac6515dd8be815dd7c1569dd2e1100dcd025a5dcb2ea35dc8c2deedc6cf637dc68c8a8dc67e647dc404a56dc331ca6dc078996dc02d297dbf491e5dbd0fff0db8c67d2db8b834bdb6c606cdae18d5ddac1be5adab52c12da959c30da85435ada7cb18a
  | 6, 25 => 0xebeb0905ebe6bb5eebcc4ce7ebc46f2ceb6d7619eb60b92eead5e3b9ea7f032fea5e3483ea18acbfea04092de9ffccc4e9fbbe01e9f56816e9dd9ea4e924f584e8ee5800e8ecb179e8d5d039e8b1101ce8067cc0e7e1c67de7c6ab64e7a0a314e77744a5e754bd06e7535509e74fbb2ce731a210e727880ee71c239be6f60d7fe6bd83fde6adec08e68f825fe683354be6742d63e65ca490e6597bbee5d8ff68e5c42ea4e59f57d4e59f2db7e598f35be597b23ee58a3785e55cd9d3e546899ce50bb6ebe50916fee5006501e4d0671ae4c5bc9de495ef40e4604335e3cd2715e3b1303ce39f1d30e36b1f8de34cf67de3451700e3433d8ae33301d0e3120e08
  | 6, 26 => 0xf55b3fc5f55a79e4f5216e14f50dd10ff50128d5f4a05e9df497472af496cb4af48d1ed8f486daccf427506cf3f8ef5df3dafe7ff38dfe05f38193bef3521ca4f30795b6f2ef1263f2b5422df26d34e9f266f3d5f261284cf219efbff1e236d8f1d18543f1b551b6f19d343af16f0b5cf14a84b5f1365899f118a607f0f24b23f0c0b67ef0a5e05ff0346935f0036fd7f0026914eff5aa1ceff505e1efeea7d8efb8e842ef990b2bef924ed6ef493bb6ef370ff6ef2c967eef102f1cef102adceef552e2eec1b166eeacb159ee8adc09ee862914ee7f03c5ee086729edf6860bedd0674eed9ca36ded1e99b2ecfa83f3ecb5b2dcec79cb32ec28709febedbbdf
  | 6, 27 => 0xffcd5bcdffa6934fff63f199ff62afe9ff628eccfed977edfed381e8febdea76febcfa88fe72a3cafe675092fe620abefe4c734cfe40c84dfe1b79eefe13c6f6fe1216f5fe0e2edbfe08e54afdff2131fdf889b6fde689cbfdd0f259fd52a7abfcf7cf8afccb5bb4fcb0857bfc9d3e49fc606629fc194883fb0411dcfaefb676fad88e56fac1ce00fab7042cfa5df695fa5861d4fa4e3850fa407ab6f9ba6bfdf9a04856f8e35ce1f8ce71c0f88a61d5f888e775f87bb36af821d21ff813c818f80e7297f78dc3d8f7759eb3f720ee6af70d7b72f6e2eb91f6d32e34f6cbef38f69be126f6782336f6678070f64526d0f641f30df6362078f60e5294f5ee19f6
  | 6, 28 => 0xffe989c2
  | 7, 0 => 0xefed3900ee46b7e0ec4739d0eaedc2b0e7799c10e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a376628092efea209252d2c090f95ba08a9cc26089f33cb0872a064086460ee07fa652907ca88f707b7d8dc072cc772071954df06fc084b06edc883068b8800065f23a305fd5b9805963a690580a2f705314f57050d062a04d5ab2904c8704804b5c5ac04971f27048961b6041f65f1040f9ee5027df79d025ceb71024753ff0232bda8022cc5a5021bc78501f2afb10143c501010f494e00fce9f100f0f7d200d2cec200bf5a2e00a9b6ee0096d2140088895000276699
  | 7, 1 => 0x1face0891efda8b11ed490dd1e3e72911e268b4a1dc4750a1d96888e1d8ed4111d793c9f1cbeb3591c4d369a1babc2941b75ba961b27ec1c1b22a9791abf489a1ab8ea191a8c5d501a44c5b719ffae0b19a03eb418fbccf418723762182129ae17e6a14b177ca586173d3743170f6e8116f4bd9116be2ba416a993be16a299131660a9ab14ba5037148099ea145da40e1418f1d313d2224a13b45aae139547c4137a88fd1318f67212718a341252c7fe12518a1a123d766411f189ee11cf33d111bc967a119e07e211806bee1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a31064562710550f1f103ea6180f6132880f1d4f22
  | 7, 2 => 0x2bcf76f72b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a7002102a55b8a42a0b016e29a703d029999734299687c829504b02293ab390292ebfe928f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a867271c0af926e9630d26c4925a269d98d625f1c52f255e3d8d253d100a2527789824fc49b024de895924b442f72458c7552452cdc42427675d241d4e53241544ca233e2fb2232a2f9123068a01228477082264100421bdd8fa21bd913e216351582151742e20c46e7420c1c4d020bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee1200fae581fe5ed231fd30aa2
  | 7, 3 => 0x3b4b41b53b2b78583aca590b3ab4eac63a8189a33a46a2a239a0948539084ce838f8099238ed93633882791f385989453800e7bd37f376e3373fe0343728610b3726a6e336e93c0f36b9e36f3626a5f935f3e31d35ee7aef35c14f9935a0434c35847f2a3542839335092c4e34ee3c503499b06f33cfe40333c0338b33ab47e9337bd49d335c07e333476ffd332af0ac32fa1c9832dbd398328c7aad3237c454323545cd31fb38f831c9766531b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f34a92a2eec600d2eb078632e7fe90e2e5ce8c32dd3b0c72da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2be3a8ff
  | 7, 4 => 0x49f314bd49d7509b49a63be64926913c490ff18948f3301948a8625348509f2348476cbe47f8152347ce360e47cd49bb47b89e9c4769b00847262b3a46e268c946aad186468a39f0467a579345ecefed45dd3277455ae2854554486c453eb0fa45315ed04509764244a77b0d445a49b8443626984421c37643839dd5437ad2c44318d0d442d74538425f623e42401eb942261df341ea364941d1bbf6416bc30e4131bcee40cf7f42405b27603fe86b2d3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e675d813e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413d37f9163c97f3253c87552c3bca0a203bb48dc8
  | 7, 5 => 0x59f055ac598f40cb598009fc58f343c758c48c98584e7c465795b1c456e5014556d2657456b6aa0b56a42bcf566162e9561c13c355e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d53b866f5537e99f2532813f15283cb5c5208bc6f51f3fa1b51eb0d7a51cf165451940cc75153fc53513ad29951362ac950ce331750c8629350b4682e509dca56507949fc506dc042505828d05040efe95004196a4fed32064fdbfdc44f161cee4eaf84f14ea184244e2b8c134e160cb64e0075444def34be4cf333df4ce293504cd677234c94ff0a4c87c2b24c7f67984c2c42b44c06b8254b238a544a9d762e4a3abaf44a13515249f69353
  | 7, 6 => 0x6a154a566a108697698ccbd569312ed568d384806899b2cf68085fc3673363ea672bcafc6645b3a5662d86e865fdd91265ea6b2765cf800f65b1cc9d65440bea6503916164de2bae648dba396424cfef64080c666403955063e804d8635c38bf62ec02f962c48a1a62bc7e726222d9da61f8bec461e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f6018af03600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e4e28745e099f4d5df407db5d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675acdc93c5ac0007d5ab5643b5a9fccc95a96e8a95a2630c3
  | 7, 7 => 0x7ba446cd7b6ccb7a7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793c7825793b9221793b0ec879257756790f0c3278ed8fab78e5caf777c869c377a4d5ec7733446677161f997634d98b7608388a76021ace75a50a60758f91987580196f755bad64753e177d74cc0a5b73c9d6b47333f1ae72fdf4ef7246ca777235adef7220167d720dae277202970771dc8eb771c0409971b8f5937189da48717442d67147ddb070caec66709395f4704d82d86fbc80dc6f65ac886f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e180bf56e1475e36d58b99b6d2c97716c1b06786bd916aa6b528ff76b51130e6b0d6d3f6a7a24be6a4240da
  | 7, 8 => 0x8c2ce74c8c2983ba8bb3bc0f8b5ee6068b5e8acf8af4ea418a778e5189b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f4901c879233e587271649871e73af871cce6686e89b8e868fea9e865812738654e00086304c0485a4aeb3856bdd258533794e851cbea085164c9d850f19b084b43a9184a986b6841545168402cd1183cd53da83b40fc9831d3b798285997581e036f781c9af7b8115ff06804e352d800c08e37fc9e4ab7ed86a567ec4ae837eae52a37e6348287e584d187df672ba7dcd5ae67d934e117d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157baac2f9
  | 7, 9 => 0x9cc9eb919cb62c479c467e799c172ec79afd85b69ac7edde9ab8b7ce9a8677eb9a190d9099eeea2499cf20bc99a208f7997ef51b996524f79949cbf9993a2a0899330d2b98c33da398c0fff498995e8e988f9868983672d6978f8c239716e5d696d76d9f96a2744c961f70ec95fd81019526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893d864889387f313938687539319c16c9306df01928085039242e69f923d8e90922d4f2d9224dfdb9186531290ec1f3a90d6153c904ea41b901a8c90900c538b8f8d1c798f4780bc8ee8e5178ebe6fe38eab8a668e2d73338dc45a808dad65468d78b3178d69d10f8d5e72bd8ca504ad
  | 7, 10 => 0xabd1ce00abadfb45aba085baab083cc7aaca9169aab824efaaa2ac27a9578f43a9399454a9219e7ba835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea6efb4ada68f712fa66b02e7a60b22fda5e78c65a5bbe715a547fd17a52eefeda512af02a4ce7f55a49b422ba4656b12a45ad57fa33b3f73a339f39fa2c412e4a264a4c8a2421a9da228bd1ea1f82dc9a1e0e7dda1b428dca19e916aa1537116a13c7f5ea138e8c2a137a000a0da3fd3a08bd44aa06b3019a05598a7a04e9b4b9fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e70e56c9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d60278a9d3c54cf9d1529409cec116c9cd679fa
  | 7, 11 => 0xbc7ede10bc434c84bc2f2213bc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba4208b6ba26f742ba1e35fbba07fc03b9fe2550b9cdc7a0b9586fefb9285fa5b917a88ab8bf053ab8b0067bb7f033fdb7d43899b7b81514b7a9cf0ab7760c77b7604e59b74b3e38b74203acb6c4d658b65a9a98b53e2772b511a1d5b4f3c0b6b43a8cbdb4368c92b3573cd9b32ec8b4b2c3e744b1679528b151fdb6b0e3d783b0d55eebb025cf52b01eb719b01037e0afc3abccafa94676af969bdaaf2e2725aed4c7cdaec04cbbae9f33ceae8c9dd7ae7dab5fadbee75dadb7f668ad4c29b9acfc9db3acfa5fb3ac724a76
  | 7, 12 => 0xcba5222acb54035dcafd6bbdcaf3b50fcaae8294ca9f4341ca6dc8b2ca5cc39cca472c2aca3c7572ca063748c927175ac9202378c8f26b4cc86faa3fc85a12cdc8261d77c7c266f6c756012ec74e1866c74069bcc730abb0c71353fdc5e4b17fc5dfd410c5d77093c5c1d921c5622e4dc55711b9c54ce7a6c54bd80dc5475b0fc4cc410ec488a302c4421c25c40e18f6c3f5a761c3c4d2fec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc0579f48c021465fc003e921bfd79ce2be960a08be8ef1cfbe855e35be713df6bdffebbcbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74
  | 7, 13 => 0xdc2d1153dc07c560dbacb6aadbab524fdb8b834bdb44c7a0db399693dafbf2fedab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d9984439d93dbef1d8e0665fd8d24cefd8b486f5d8af0c8ed7e7565fd74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5a0e666d5917888d57aeb5ed541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd37a265ed36cc114d3460116d33c7bc4d29d4c98d295d5b1d1fce127d1f6bef8d1f178f1d1e29dcad14559c6d0028e09cfcea77fcfab6502cf764727cf48df1fcf3c2a5fcf14380ccec24d60ce5e7691ce1679b9cdffe65ccdf37e53cd974070cd10d5feccae141fcc35c40c
  | 7, 14 => 0xed66da21ec8750edec2f8c84ec2db48eec2ac04bebfb57f7ebedbbdfeae4bbcbeaddbe6fea351cafea18acbfe97bcb6ae924edcee909a3aee8f85e2ae8ecb179e8e3d4aae8937318e6cbbc2ce6a496e0e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3ce87efe3b8f07de3b4f0e8e3451700e334c597e30e0f1fe2da49ffe27d7739e26bf825e238f2e5e235a5a9e2355674e21f8cf5e1c42e7fe1933521e173b94ee16a1d4de15485dbe148ad8ce1470e65e1077c27e08f6067e0301383df033558deee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821
  | 7, 15 => 0xfbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa8d6fedfa5861d4fa42ca62fa2d8d55fa0a7bdbfa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af76898e0f6fa4ecdf6a2d07af6782336f672b767f62e76c6f50128d5f48b452bf42f49e8f30795b6f2efe03bf2bf0bd8f2b3260af2aa8548f24db3b8f226975ef2184e9af1ca359af1a5004df1365899f101ad9ef0e60ae7f0cdc61bf0ac8b34f066946ef050fcfcf002dfd9f0026914efee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edc85178edb739eced80b709ed7d2d17ed750da2
  | 7, 16 => 0xffd2a1d6ffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fe675092fe40c84dfd53b015fcf7cf8afc3620f5
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb025cf52b01037e0adbee75dabd1ce00aab824efa9399454a1f82dc99f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f0000ffff00000f0f00000f0f000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 2 => 0xffff0000ffff0000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa00005555000055550000333300003333
  | 0, 3 => 0x330033003300330033000000330000000f0f0f000f0f0f000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 4 => 0x5500ff005500ff0055005555555555005500550055005500550000005500000033ffff0033ffff0033333300333333003300ff003300ff0033003333333333
  | 0, 5 => 0xcc00cc00cc00cc00cc000000cc000000aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa000000aa00000055ffff0055ffff0055555500555555
  | 0, 6 => 0xff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc
  | 0, 7 => 0xffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff0000
  | 0, 8 => 0x505555505055555050505055555555505050505050505050333033303330333030f030f030f030f030333330303333303030303333333330303030303030303
  | 0, 9 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a07070707070707070555055505550555050f050f050f050f
  | 0, 10 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f000f00ff00ff000f000f000f000f000ccc0ccc0ccc0ccc
  | 0, 11 => 0xf0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000
  | 0, 12 => 0x115511551155115511331133113311331111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 13 => 0x330033003300330030f030f030f030f0303030303030303022aa22aa22aa22aa22222222aaaaaaaa222222222222222215151515151515151313131313131313
  | 0, 14 => 0x33333333330033003333333330303030333333332222222233333333000000003333330033333300333330303333303033332222333322223333000033330000
  | 0, 15 => 0x333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f333333333333ffff33333333333333333333333333330000
  | 1, 0 => 0x3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc333377773333777733333f3f33333f3f
  | 1, 1 => 0x5555000055550000550055005500550050f050f050f050f0505050505050505044cc44cc44cc44cc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f
  | 1, 2 => 0x55555555555500005555555555005500555555555050505055555555444444445555555500000000555555005555550055555050555550505555444455554444
  | 1, 3 => 0x55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f555555555555ffff5555555555555555
  | 1, 4 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa5555777755557777
  | 1, 5 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777777777777000000006666666666666666
  | 1, 6 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88cc88cc88cc88cc88aa88aa88aa88aa
  | 1, 7 => 0xaa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0
  | 1, 8 => 0xaaaa0000aaaa0000aaaa0000a0a00000aaaa000088880000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa55aa55aa55aa55aa00aa00aa00aa00
  | 1, 9 => 0xaaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaa
  | 1, 10 => 0xaaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000
  | 1, 11 => 0xaaaaaaaa88880000aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00
  | 1, 12 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888
  | 1, 13 => 0xaaaaaaaaffaaffaaaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 14 => 0xaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffff
  | 1, 15 => 0xbb33bb33bb33bb33babababababababaafafafafafafafafafaaafaaafaaafaaaf0faf0faf0faf0faeaeaeaeaeaeaeaeaaffaaffaaffaaffaaaaffffaaaaffff
  | 2, 0 => 0xc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbaabbaabbaabbaa
  | 2, 1 => 0xcc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0
  | 2, 2 => 0xcccc00cccccc00cccccc0000cccccccccccc0000cccc0000cccc0000c0c00000cccc000088880000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88
  | 2, 3 => 0xcccc8888cccc8888cccc8888cccc0000cccc888888888888cccc8800cccc8800cccc8080cccc8080cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0c
  | 2, 4 => 0xcccccc88cccccc88cccccc00cccccc00cccccc00cccc0000ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0c0c0c0c0ccccc000ccccc000
  | 2, 5 => 0xccccccccc0c00000cccccccc88888888cccccccc88880000cccccccc80808080cccccccc33333333cccccccc00cc00cccccccccc00000000ccccccc0ccccccc0
  | 2, 6 => 0xccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0
  | 2, 7 => 0xccccccffccccccffccccccccffffffffccccccccffccffccccccccccddddddddcccccccccfcfcfcfccccccccccccffffcccccccccccccccccccccccccccccc00
  | 2, 8 => 0xccffccffccffccffccccffffccccffffccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddcccccfcfcccccfcf
  | 2, 9 => 0xdddddddd55555555ddccddccddccddccdd55dd55dd55dd55dcdcdcdcdcdcdcdccfcfcfcfcfcfcfcfcfcccfcccfcccfcccf0fcf0fcf0fcf0fcececececececece
  | 2, 10 => 0xececececececececececececcccccccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 11 => 0xeeccaa00eeccaa00eecc0000eecc0000eeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000ee00ee00ee00ee00
  | 2, 12 => 0xeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000cccc0000eeee0000aaaa0000eecceecceecceecceecceecccccccccceecccccceecccccc
  | 2, 13 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaa
  | 2, 14 => 0xf0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeecceecceeeeeeeeeeaaeeaa
  | 2, 15 => 0xf0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0
  | 3, 0 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f080808080f0f0f0f00f0f0f0ff0f0f0f000f000f0f0f0f0f000000000
  | 3, 1 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0
  | 3, 2 => 0xf0f0ffff0000fffff0f0fff0f0f0fff0f0f0f0f0fffffffff0f0f0f0fff0fff0f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0
  | 3, 3 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f3f3f3f300000000f3f0f3f0f3f0f3f0f333f333f333f333f0fff0fff0fff0fff0fff0ff00ff00fff0f0fffff0f0ffff
  | 3, 4 => 0xfa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f5f500000000f5f0f5f0f5f0f5f0f555f555f555f555
  | 3, 5 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000
  | 3, 6 => 0xfafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000
  | 3, 7 => 0xfcccf000fcccf000fcccccccfcccccccfccc0000fccc0000fc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafaaaaaaaaa
  | 3, 8 => 0xfcfcccccccccccccfcfc0000fcfc0000fcfc0000cccc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfccccccccccc
  | 3, 9 => 0xfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0cccc0000fcfcccccfcfccccc
  | 3, 10 => 0xff00000000000000fefefefefefefefefefefefeccccccccfefefefeaaaaaaaafef0fef0fef0fef0feccfeccfeccfeccfeaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 3, 11 => 0xff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff000f00ff000f00ff0000ffff0000ffff000000ffffffffff000000ff000000
  | 3, 12 => 0xff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ff
  | 3, 13 => 0xff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00fff0ff00fff0ff00ff00ffffffffff00ff00ff00ffffff00ff00ff00ff00
  | 3, 14 => 0xff33ffffff33ffffff33ff33ff33ff33ff33ff3333333333ff33ff3300000000ff33ff00ff33ff00ff333333ff333333ff330000ff330000ff0fff0fff0fff0f
  | 3, 15 => 0xff80ff80ff80ff80ff55ffffff55ffffff55ff55ff55ff55ff55ff5555555555ff55ff5500000000ff55ff00ff55ff00ff555555ff555555ff550000ff550000
  | 4, 0 => 0xffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88
  | 4, 1 => 0xffaaffa0ffaaffa0ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaa
  | 4, 2 => 0xffaaffaaff88ff88ffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000
  | 4, 3 => 0xffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffffffaaffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0
  | 4, 4 => 0xffccfcccffccfcccffccf0c0ffccf0c0ffcceeccffcceeccffccccccffccccccffccccccccccccccffccaa88ffccaa88ffcc0000ffcc0000ffcc0000cccc0000
  | 4, 5 => 0xffccffccccccccccffccffccaa88aa88ffccffcc00000000ffccffc0ffccffc0ffccff88ffccff88ffccff00ffccff00ffccff00ff00ff00ffccff00cccc0000
  | 4, 6 => 0xffccffccffccccccffccffccffcc0000ffccffccffc0ffc0ffccffccff88ff88ffccffccff00ff00ffccffccfcccfcccffccffccf0c0f0c0ffccffcceecceecc
  | 4, 7 => 0xffeeffeeccccccccffeeffeeaaaaaaaaffee0000ffee0000ffee0000ffcc0000ffee0000ffaa0000ffccffffffccffffffccffccffccffccffccffccffccff00
  | 4, 8 => 0xfff0fcf0fff0fcf0fff0faf0fff0faf0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeeffccffccffeeffeeffaaffaa
  | 4, 9 => 0xfff0fff0fcf0fcf0fff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff0aaa0aaa0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 4, 10 => 0xfff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0fff0fff0fff00000fff0fff0ffc0ffc0fff0fff0ffa0ffa0fff0fff0ff80ff80fff0fff0ff00ff00
  | 4, 11 => 0xffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcffccffccfffcfffcccccccccfffafffafffafffafffafffaffaaffaafffafffaaaaaaaaa
  | 4, 12 => 0xffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 4, 13 => 0xffff555555555555ffff555500000000ffff3333ffff3333ffff333333333333ffff333300000000ffff0f0fffff0f0fffff00ffffff00ffffff0000ffffffff
  | 4, 14 => 0xffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff5555ffff5555
  | 4, 15 => 0xffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffff0000
  | 5, 0 => 0xfffff0f0ff00f000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffccccffffccccffffccccffff0000
  | 5, 1 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000
  | 5, 2 => 0xffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff000000000ffffffccffffffccffffffaaffffffaa
  | 5, 3 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ff
  | 5, 4 => 0xffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000
  | 5, 5 => 0xffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000
  | 5, 6 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa5a578860d4a36544e4eb4a5a6794572498e544e4eb4a5a57886044aba2a640c74aba0d641154a5a578aa044aba57454c74
  | 5, 0, 0 => 0x2968ede8641395002a599e29640eb500296886047a190500296885e8640c750029699de861d6e50029699e578e60450029699de84e4bc50029699de84e4a6500267781904e4eb5002ae99e0d641395abe9699e57884eb600296a3604641395002217a19031c0b5002aea3e066413950029695e398701750029681190454395
  | 5, 0, 1 => 0xa5a8d99e5787139600296885e831c59500296811e8641275002ae99e574e4eb50029699d903ac845002967a19031c2350029699e5780172500296885e8640d15002967a1904e4cc50029699de8640a85002aea3e1c6413950029695e217a0c750029699d764e4eb50029699de8640b45002aa99e504e4eb5002ae99e57871395
  | 5, 0, 2 => 0x2b398e574e4eb5002ae99e57454eb50029698e0d641395002ae99e4d4e4eb500296885e8640a25002968f5e864110500296811e86408350029681de864115500296a3621640eb5002967a1904e4a15002aea3e574e4eb50029699e578e42550029699e578920650029290de84e4eb50029679190454c750029699de860d725
  | 5, 0, 3 => 0x1e8641393ac185002b3a361c641395002aba22504e4eb50029699dff641725002af99e28640eb500296641393ac3d5002afa3a1c64139500296885e8640d55002a399e2a640eb50029699e578921c50029699e504e4e2500296769904e4eb5002ae99d393ac1a5002967a1903ac825abe9699e578e4c760029699d393ac615
  | 5, 0, 4 => 0x2af99e544e4eb50029699e578e60d5002b3a36574e4eb5002afa3a116413950026795e398700b5002677a1904e49c5002aea3e454e4eb5002afa3a574e4eb5002047a1904540b50029699e578e55d50029695dd8454c750029699e578e606500296811e8641235002967a17c4e4eb5abe9699e57871156002677a1903ac7d5
  | 5, 0, 5 => 0x2968f5e8640c25002afa3a4d4e4eb50029699e1c6bd625a5a5e7918c4e4eb60029698e57454eb5002968860d7a19050029699e578e61c5002aea3e24640eb50025e7918c4e4eb500296811e8641155002ae99e57890eb5a5a637a190454c760029699e57871c1500296885e8640d850029699e1f871d050029699e57871625
  | 5, 0, 6 => 0x29699de8424eb500296811e86411f50029e99e0d641395002ae95d393ac175002ae7a190454c7500296811e8454595002a099e0c641395002ae99e554e4eb50029699de86416d5a5a6798e578e4eb6002ae99e574e4c750029699e39871af50029695e047a11550029699e578aa1c5002968859031c3950029699e53871395
  | 5, 0, 7 => 0x2afa3a2f640eb50029699e39809bb5002968f5e8640af50029699e578d0eb5002aea3e39640eb5002afa52574e4eb5002ae99e578e4eb5002ae99e2a640eb500267641393ac3b5002677a1904aceb50029699e398701a5a5a8d99e398719060025f7a1904e4eb50029699e578701f50029699e578861c50029699d9043ceb5
  | 5, 0, 8 => 0x29698e574e4c750029699e397115d5002967a1393ac5f5002ae99e574e4985002968a9d8640c750029699e528e4eb500296835d8641155a5a5e951e84e4eb60026795d393ac0250025e951e84e4eb500296811e8641265a5a8d99e578e4eb6002a899e574e4eb50029699de83ac875abe9699e57811396002677a1904e4dd5
  | 5, 0, 9 => 0x29699e57705ac50029699e39871c450029698e2a640eb5002677a1393ac5d50029699d904e4a35002afa3a39640eb50029c99de86416c5002967a190454295002968f1e8640eb5002967a190464eb500266929e84e4eb500296885e8640d950029699d904e4c150029699de86156f50029699e5785d3950029699e504c0eb5
  | 5, 0, 10 => 0x2ae99e57819395a5a6798e5787139600296889e8640c75002677a1824e4eb5002968aa047a19050029699e578e5ac5002ae99e573ac7950029699e514e4eb5002b3a3639640eb5002af99e0b641395
  | 6, 0, 0 => 0x2678e61c7a19002d800a86677a19036c796002968e590438eb05d800a5a67871e87113960029699e577a1283ad800a5a947a1904e4eb60029699de8460eb165800a5a677a1875c8eb6002969e5e8640c71e5800a5a678e5e86408f60029699de86413931d80099d904e4eb0e40b6002677a1c44e4eb02d800a5a677a1905c8ab60029699de86413909d800a5a677a1904e4e16
  | 6, 0, 1 => 0x29699de84e4fb3ad800a9a677a1905b92960029699e39775903ad800a5a677a1905bc986002b3a35e8641393ad800a5a677a1904e4fe6a5a6798de86413931dc00a5a678dde8640eb60029699de8640a21e5800a5a678e5e83ac326002677a1904e4d102d800a5a677a1904e4df60029699e2f845e8641800ac6678b5e8640eb60029699e1c641390e5ab3a5a5e8e5e8640eb7
  | 6, 0, 2 => 0x29699de8640eb13d800a5a397a19031c1760029699de84e4e7165800a59e8641462601760029699de86411c3ad800a5a67869e46413960029699e39835e8641800a5a677a1904e4a060029699e2a761903ad800a5a677c1e8454eb60029699e397110e3ada96a32677a1904e4d870029699e577a1263ad800a5a67811e86413960029697a047a1904e5800a5a6795dac5d5396
  | 6, 0, 3 => 0x29699de8701903ad800a5a67871e86416260029699e247a0eb165800a59e8641233ac176a5a5e95e437a1393adc00a5a677a190514eb60029699de8641013ad800a5a6795de86b13960029699de8640eb1d5800a5a677a1393f0596002677a190588eb02d800a5a677a1901e4256002af99ddf641393ad800a5a677a190454e760029699de8641393e9800a86677a1b7641396
  | 6, 0, 4 => 0x29699e1c7a1c1641800a5a677a19046ceb6002577a1393ac1702dab3a5a8d7a1904e4eb70029699e578e5d83ad800a5a67605393ac3960029699e574e4eb0fda9699de8641393ac4770029699e39640c70e580099de8705903ac0b60029699de8641634e5800a5a8990de84e4eb60029699e0d641392f9a9699df47a1904e4eb70029699de864139371aafa5a6795de8454eb7
  | 6, 0, 5 => 0x29699de861d3931d800a59e86ed392e0176002ae99e247a1903ad800a5a677a1905bcb860029699de8641664e5800a5a6795de83ac2f6002967a1904e4eb05d800a5a57871e84e41760029699e2f7a0eb165800a5a677a1905389860029699d9048ceb0e5800a5a677a1874a4eb60029699e2c7a1903ad800a5a6795d754e4c760029699e6395d393ad800a59e8640eb1c0176
  | 6, 0, 6 => 0x29699d903ac700e5800a5a6795de84e4c760026795d393ac3902d800a5a677a1905acad60029699de860139389800a5a677a190260796a5a677a1905c8af18dc00a5a677f5e864139600296a3e39761903ad800a5a67911e84e4eb600296a3d904e4eb0fd800a5a677a1884e4eb6002677a190458eb02d800a5a67641393e42b6002677a190454c702d80099de84e4c71640b6
  | 6, 0, 7 => 0xa5a217a19031d400a5a677a1905b92e6002a699e2d7a1903ad800a5a67905e8640eb60029699de86415e3ad800a5a677a190520eb60029699d904e4eb0e5800a5a6795e1c4e43960029699e5778d393ad80099e1c641393000b6002678e5e8640eb02d800a5a677a1c44e4eb600296a52577a1393ada96a16677a1904e4c770029699d153ac390c9800a5a677c5e8640eb6
  | 6, 0, 8 => 0x2969f5e8641153ad800a5a6795e047a1396a5a678e5e8640eb1d1c00a5a677a1263ac5960029699de8749903ad800a5a67955e84e4eb60029699de8641393cd800a5a707a1904e48f60029699de864139345800a5a67871fd6413960029699de8641393d9800a5a897a17a454eb60029699e39871e8641800a5a677a1904e4bb60029699dbb4e4b80e5800a5a677a1393ac8d6
  | 6, 0, 9 => 0x296a3e047a1904e5800a5a679362f7a0eb6a5a677a1904e4eb295c00a5a677a1ac6411560029699de86b139165800a5a39640eb0e41760029699de4640eb1e5800abe6795ddf4e4eb60029699de5641393ad800a5a6795e334e4eb60029699df57a1903ad800a5a67969e84e4b86002969a9e84e4eb14d800a5a637a190454eb60029699e0d64139301800a5a577b5393ac176
  | 6, 0, 10 => 0x296a21e86413931d800a5a6795dbc4e4eb6002b3979e864139261800a6e677a1904e49360029699de8525393ad800a5a677a1902608360029695d754e4eb05d800aae887a1804e4eb600296a3a2f7a1903ad800a5a67641392e4396002677a1b86413902da969be677a1904e4eb7a5a6797a0d7a1904e5c00a5a677a190588eb60029699de8640d51e5800a5a747a1904e4eb6
  | 6, 0, 11 => 0x296871e86411505d800a5a1c7a1391641760029699e2a871e8641800a5a67825e86413960029699de8705903ad800a5a675ed393ac396001e8641153ac1702da96a3267871e8641397001e84e4eb1641702d800a59e861d393ac176002678a9e8640eb02d800a5a677a1904e4d660029699de86416e2bd800abe67845df6413960029d99de86413936d800a5a677a190494eb6
  | 6, 0, 12 => 0x29699e577a0981e5800a5a678e602640eb60029699de84e4c716580099d90454eb0e40b60029699e1c7a18a4e580099d393ac590e40b60029699d874e4eb0e5ab3abe637a1904e4eb70029699e577f5e84e5a9699e5e95dd84e4eb7002677a1904e4ef02d800aae677a180454eb60029699de86bd3931da96a36678e5904e4eb70029695de84e4eb05d800a5a677a0eb1642f6
  | 6, 0, 13 => 0x2967b1e8641393ad800a5a117a1904e41760029699de86411537d800a5a7a7a1904e4eb60029699e574e4eb0e5800a5a677a1903887960026795e397a0eb02d800a5a67871904543960029699e1c4e4590e5800a5a678e5f6640eb6002677a1904e4e002d800a5a67941cd640eb60029699de8640eb1f1800a5a677a1904e4f260029699de8641163ad800a5a677a190454c76
  | 6, 0, 14 => 0xa6e9699de8641153adc009e5e86413931c0b60029699de84e4980c9800a5a67641393ac5260029699de86d9392e1800a5a67861e86413960029699e1c64139301800a5a678e5e8640eb60029699e578e61c7a1800a5a727a1904e4eb60029699de7641393ad800a5a8d99e1c641396002967a1904e4a223d800a5a1c811e86411560029699de864139251800ace5e791904e4eb6
  | 6, 0, 15 => 0x29699e11641390e5800a5a678e1e8640eb6a5a6798e397a1903adc00a5a677a1ae4e4eb6002ae99de86413931d800a5a677a1393ac336002677a1904e4a202d800a5a67871a76413960029699e1c785904e5800a5a67811e86411560029699de8639393ad800a5a67811e84e4596002969e1e86413931d800a5a677a190580eb60029699e397a1bb2e1800a5a6795de84e4d16
  | 6, 1, 0 => 0x29699de8641682bd800a5a677a1b46413960029699de864139245800a5a67909e8640c260029699e577a1623ad800a5a677a1904e4ed60029699e57705753ad800abe9699e573ac7960029699de8640eb081800a5a677a190468986002af99ddf641153ad800a5a677a1904e5006002af99ddf4e4eb165800a5a67969e85dd3960029699de84e4fa165800a5a677a1904e4de6
  | 6, 1, 1 => 0x29699e577a1c13ad800a5a8e7a1904e4c760029699e1f7a1d03ad800a5a677a190484eb6a5a8c99de8641393adc00a59e86bd393ac1760029699e4d7a13931d800a5a677a1904b8db60029699de86e1904e5a9699de8641393ac8670029699de864139255ab3a5a5e791904e4eb7002677a1904e42502d80099de8641393c00660029699de864139399800a5a67640980e42f6
  | 6, 1, 2 => 0x29699de8640eb105800a9a67871e8641296002a9a5a6795d393ad80099de8655393ac086a5a677a19d641393adc00a5a677a1904e4cb60029699de8631353adaaea5a677a1904e4c770029699de864166455800a59e8641153ac176002967a1393ac5905d800a5a678a9e8640eb60029699e39641583ad800a5a6795dd84e498600296a21904e4eb0e5800a5a677a1904086a6
  | 6, 1, 3 => 0x29699e397a1873ad800a5a8f761904e49860029699de864139195800a72677a1904a4eb60029699e577a11531d800a5a677a18a4e4eb60029699de8641393bd800a5a677a0981e45960029699daf4e4eb0e5a9699e5e8e5e8640c770029699dfd7a190455800a5a6795e395d4eb60029699dfd7a139165800abe9699e0d64139600000aba6795d393ad6afa5a6795e39640eb7
  | 6, 1, 4 => 0x2afa39df641393ad80099de8641392600b600296811e8641153ad800a5a678e61c7a0596002ae7a1904e4eb05d800a5a677a1904e4e060029699e575cd393ad800a5a67875e8641396002af99e4d77d393ad800a5a67889e8640eb600296a05e86411531d800a5a67641153ac3960029699de8520eb165800a5a674e4eb164396002678e5e83ac5902d800a5a677a1c4454eb6
  | 6, 1, 5 => 0x29699de86416e1e5800a5a677a18c4e4e76002969e5e86413931d800a5a757a1904e4c760029699d901e4390ad800abe67929904e4eb60029699de864115345a96a16678e5e8640eb70029699de84e4d1165a9697a39885e8640eb7002967a1903ac831c1800a5a6795e1c4e4c060029699e578e5e83ad800aceaf99e574e4eb60029699de8640eb1c9800a5a67641393ac3a6
  | 6, 1, 6 => 0x29699de8641594e580099e217a1903ac0b60029699df6640eb1bd800a5a67916247a0eb60029699de86bd623ad800aba67641393ac396002aea5a6795d393ad800a5a677a1bb6412e60029699de864139289a9699e5e95e1c7a13970029699de864172309800a59e8641463e01760029699de86b5393ad800a86677a1904e4db60029699de864139325800a5a677a1ba641396
  | 6, 1, 7 => 0x29699e587a1904e5800a5a67871e86401f600296a25e8631393ad800a5a677a190450eb60029699de8588eb165800a5a678861c7a19060029699de86153931d800a5a678e59043898600296935e84e4eb05d800a5a677a1903ac7a60029699e01641393ad800a5a677a1904e4c660029699e39845e864180099de8640eb07c0b6a5a677a1904e4eb259c00a5a6795e39870eb6
  | 6, 1, 8 => 0x2677a1904e4d502d800a5a677a1904e42560029699e1b7a1904e5800abe67641393ac3c6002969cde86413931d800a5a6795de86e13960029699d904a8eb0e580099de86412e3ac0b60029699e5c7a1903ad800a5a677a13931c1a600267791904e4eb02d800a5a6795de84e4e66a5a8d99de86413931dc00a59904e4980e4176002969e6047a1904e5800a5a6794de84e4eb6
  | 6, 1, 9 => 0x296a39904e4eb0e5800a5a677d9e8640c760029695de8454eb05d800a5a6795e2a7a0eb60026795d393ac0b025800a5a67819e8640796002687a1904e4eb029800a5a67935393ac3960029699de86410a261800a5a677a1905a8eb60029699de864139315800a5a67871e86412e60029699de8704eb165a96a326795de84e4eb70029699e574e4eb0c9800a5a67871e4641396
  | 6, 1, 10 => 0x29699e1c6bd39301800a5a678e5e86bceb60029699e057a1904e5aafa5a6795e504e4eb70029699de861d39381800a5a677a11531c5960029699de8745904e5800a5a677a1905747960029699de864123261800a5a677a1904d4e760029699de8640f81e5800a9a677a1904a4eb600296a42047a1904e5800a5a888e5e8640eb60029699d9a4e4eb0c9800a5a677a19c3ac796
  | 6, 1, 11 => 0x296a366795d393ad80099e577a1392600b60029699e1c64115301800a5a677a1cd640c760029699e1c4e4c0165800a5a677a1905c8aa60029699e397a0eb165800a5a3d8e5e8640eb60029699e577a139381800a5a677a190508eb60029699de8641133ad800a5a6795d153ac3960029699de8759902bd800a5a67975e8418eb60029699de86e1392e1800aae677a1cd600eb6
  | 6, 1, 12 => 0x25e7a1904e4eb001800a866795de84e4db600296a21e86e1904e5800a59e8615393ac1760029699e5769d393ad800a5a7995de84e4c7600296a05e864115345a9699e5e7a1874e4eb7002677a1904e4e202d80099de86413d3ac0b60029699de864139261800a5a677a190510eb6002af99e57929393ad800a5a677a19026070600296a0590454eb0e5a969ba677a1904e4eb7
  | 6, 1, 13 => 0x29699e0f7a1904e5800a59e8641393ac546002ae99e397a1903ad80099de8641293ac046002967a1393ac1a05d800a5a677a19047cc760029699d390e4320ad800a5a807a190454eb60029699df6640eb07d800a5a8e7a190494eb60029699e577a139289a9699e5e95de84e4eb70029699de868d904e5800a5a677a1c9640eb6002b3979e8640eb1e5800a9a9699de86416e6
  | 6, 1, 14 => 0xa5a8c99de8641153adc00a5a397a1902601760029699e4e7a1393ad800abe6795d393ac0b60029699de86e190455800a5a677a1b84e4596002967d9e8640eb05d800a5a67615393ac3960029699de86d53931d800a5a67962577a13960029699de8640eb07d800a59e8641393ac0d60029699e217a1903ad800a5a5e885e8640eb60029699de8640d81e5800a5a677a19048cd56
  | 6, 1, 15 => 0x29699de87410631d800a5a677a1904e4d56002967a1153ac5905d800a5a678d1e8640eb60029699de86408f1e5800a5a678a9e83ac5960029699de8640eb22d800a5a677a190504eb60029699de8641613ad800a9a677a1874a4eb60029699de864139335800abe9699e578713960029699de86412e3ad800a5a674e4eb0e41a60029699de4641393ad800a5a6795de84e4256
  | 6, 2, 0 => 0x29699e3e7a1904e5800a5a678e59026039600296a3a397a1903ad800a5a677d9903ac396002ab99de8601303ad800a5a677a18c4e4c760029699e574e4eb025800a5a677a0eb1e43260029699e457a13931d800a9a6795de84a4eb60029699de8641223ad800a5a677a1904e49f600296999e8641393ad800a5a677a1903ac7660029699e4d8e5e83ad80099e1c7a1901e40b6
  | 6, 2, 1 => 0x29699e1c7a1905bd800ac267841e8641396002677a1904549802d80099de84e4981640b60029699de861d39261800a5a677a190454e060029699de84e4e0165800a5a67835e8640796002677a1905bceb02d800a5a67454eb164396002aba5a67941393ad800a5a6795d754e49860029699de86413031d800a59e8641463ac1360029699de864d393ad800a59e8735903ac176
  | 6, 2, 2 => 0x29699de8640af18d800a5a677a1904e4d76002969e5e86411531d800a5a797a13931c596002967a19047ceb05d800a5a677a1904e8eb60029699e577a139261800a5a677a1903ac2e6001e8641463ac1702d800a5a67735903ac3960029699de86402f0ada96a1e677a1904e4eb70029699e1c7a19049d800a5a6782de8641396a5a67871e86413924dc00a59e8640c71e4176
  | 6, 2, 3 => 0x29699d9031c790e5aafa5a67811e86413970029699de86416e419800a5a6795d393ac35600267641390e42b02d800a5a67959e84e4eb60029699de864115289800a5a677a1392885960029699de8619393ad800aae67941804e4eb60029699de864139389800a5a677a1904f4eb60029699de864139135800a5a1c7a190518176002a199de86411536d800a86677a13936c596
  | 6, 2, 4 => 0x29699de86413531d800a5a677a1a06413960029699e577a0eb07d800a5a676411f3ac3960029699e57885e83ad800a5a677a190518c760029699de86413b3ad800a5a677f9e8641396002677a1905b93902d800a5a67941904e4c760029699de8640eb201800a5a677a1904e4e560029699e57760eb1e5800a5a677a190528eb6a5a8ea31e8641393adc00a5a67821e8641396
  | 6, 2, 5 => 0x296a3dd8640eb1e5aae99e5e7a1904e4eb7002a899de8641393ad800a5a677a19045425600296915e84e4eb05d800a5a677a1391642560029699de8640eb0c5800a5a677a190554eb60029699e39640eb0bd800a5a678e5e8614eb60029699de86ed3930d800a59e8741063ac17600296a06217a1903ad800a5a6795e0676139600296995e8641393ada9699dfb7a1904e4eb7
  | 6, 2, 6 => 0xa5a8599de864139355c00a5a67641073ac39600296a3e06761904e5800a82677a1904e4db60029699e577a139355800a5a678e5e83ac1a6002677a1905c8af02d800a9a677a1903ac7e6002967a190454eb041800a5a8f885e8640eb60029699de86412d31da96a36678e5e8640eb7002afa5a6795d393ad800a5a6795de84b8eb60029699e57791393ad800a59e8631393ac176
  | 6, 2, 7 => 0x29699de8641673ad80099e067a1904e40b60029699df07a13931da9699e6395d904e4eb700296a21e864139261800a5a67871e86407960029699de8640eb08d800a5a677a1903ac2260029699dd0418eb0e5800a5a67835d86413960029699de8641390b5800a5a6695de84e4eb6002a699de84a4eb165800a5a67869e8641396002677a1903ac7902d800a59e8641303ac176
  | 6, 2, 8 => 0x2a399de8641393ada9a99de8641393ac747002677a1904e4f802da96a3a5e7a1904e4eb70029699d904c0eb0e5800a5a677a1903ac1e60029699e427a1902bda9699e5e935e84e4eb7abe9699e2a641153adc00a5a67641392c0396a5a6c99de8641393ade9699de8641722bcaa70029699d8c4e4eb0e5800a5a67915393ac39600296a3de4641393ad800a5a677a1903ac7b6
  | 6, 2, 9 => 0x2967a1904e42b05d800a5a677a19049ceb6a5a677a1904e4eb24dc00a5a67641390e42a60029699de8741783adaafa5a6795de84e4c770029699de86416f3ad80099de8641393ac0260029699de86e1854e5800a5a677a1903ac8160029699e247a19031d800a7a677a1904e4eb6002a199e107a1904e5800a5a677a19045ceb60029699de86bd3926180099de86415d4e40b6
  | 6, 2, 10 => 0x29699e397a190365800a5a677a1a9641396002677a1903ac8302d800a5a678bde8640c760029699de8641694e5800a5a674e5083ac396a5a6797a577a1153adc00a5a677a1904e4d26002967a1904d4eb05d800a5a6795de84e4e26002967a190518eb05d800a5a677a1905c92e600296941904e4eb05d800a59903ac790e41760029699de864115261800a5a677a139260596
  | 6, 2, 11 => 0x29699e39640eb215800a5a6789de8640eb6002ae99de864139261800a5a677e9e86413960029699de86416e4e5800a5a8f761904e4d86a5a677a1904e4e01e5c00a5a887a190488eb60029699e1c7a19020d800a59904e4f80e41760029699de83ac5907d800a5a89811e86413960029699e217a0eb165800a5a67641390e42b60029699e396415d439800a5a673ac390c82f6
  | 6, 2, 12 => 0x29699d903acb10e5800a5a677a190538eb6002b3a59e86411531d800a5a677a12e3ac596002ab99de84e4eb179800a5a6779190454eb6002969e5e864139289800a5a67791393ac596002677a1904e4d802d800a5a677a1964e4eb60029699d3931c390c9800a5a67641353ac396002b397a1c7a1904e5800a5a677a1d03ac8860029699d90518eb0e5800a5a677a1b74e4b86
  | 6, 2, 13 => 0x29699e4d7a139261800a5a677a1903ac7960029699e57871e81e5800a5a677a1904e4d460029699de8641722bd800a5a677a190498c76002af99e2f77d903ad80099e577a0eb1e40b6002967a1904e4e705d800a86677a1854e4db60029699de852ceb139800a5a677a1cd6e19060029699de864115355800a5a677a13935459600296a25e85e93931d800a59f07a1393ac176
  | 6, 2, 14 => 0x29699e397a18c3ad800a5a677a1904e49b6002968e9e8640eb05d80099de84e4eb0c80b60029699e067a1904e5800a5a67916397a0eb6002ae99de4641393ad800a5a677c1393ac396002967a17a4e4eb039800a5a8e7a1904e49860029699de86ecb81e5800a5a637a1904e4c7600296891e8640eb05d80099de86413923c0b6002b3a31e8641393ad80099de86413936c056
  | 6, 2, 15 => 0x29699e24640eb0e5800a5a67831904e4eb60029699de86415d4e5800a5a677a1904e4f86a5a6795de84e4eb24dc00a5a64871e86413960029699de86413909180099de8641393200b60029699de8641313ad800a5a6795de85bceb6abe9699de86411531dc00a5a677a1904dceb60029699e1c7a1390c9800a5a676413939c396ace9697a1c7a1904e5c00a5a677a19c4e4eb6
  | 6, 3, 0 => 0x29699de86fd903ad800abe9699e4d4e4eb60029699de864139119800a5a6785de86413960029699de8619153ad800a5a817a1904549860029699de864115389800a5a677a1393885960029695de8518eb05d8007a1904e4c705c0b60029699de862d393ad80099e0d7a1904e40b60029699de86413925d800a5a2f7a1903ac1760029699e577a115261800a5a677a1904e4906
  | 6, 3, 1 => 0x2967a1904e4f505d800a5a677a1903ac8360029699e57801393ada9699e5e7a1cd640eb70029699e2f640eb0e5800a5a677a1904e42960029699e1c640390bd800aae677a1804e4c760029699e574e4390ad800a59393ac390c817600296a39e4641393adab3a5a8c7a1904e4eb70029699d904e4eb0e1800a5a677a14a3ac5960029699de8640c70bd80099d903ac390bc0b6
  | 6, 3, 2 => 0x29699de86415f3ad800abe9699e57454eb60029699deb641393ad800a5a6795e1c761396002967a190498eb05d800a5a6795d753ac7960029699de8640ff3ad800a5a6794239640eb60026795dd84e4eb02d800ace5e7a1904e4eb6002968e5e8640f805d80099d904e4c70e40b60029699de8641393dd800a5a677a1d0640e060029699e577a16e4e5800a5a678e5e86402b6
  | 6, 3, 3 => 0x29699de84e498069800a3dd8641393ac0b600296a257a4e4eb0e5800a5a677a1a14e498600296885e86413931da9ba5a677a1904e4c77002677a0eb1e45902d800a59e8641153ac7060029699de861ceb1e5800a5a677a1903ac6660029699e57859393ad800a5a677a1904e4d86002a1a5a677a1905bd800a5a677a1854e49860029699e327a1903ad800a5a797a19047cc76
  | 6, 3, 4 => 0x267871e86413902d800aba6795d904e4eb60029699df67a190261a9698de864139454eb70029699de86413923d800a5a678a990430eb600296a39e86413935d800a5a677a1903ac2160029699e57819e84e5800abe6777d904e4c760029699d90498eb0e5800a5a8f871d86413960029699e577a0eb1e5800a59e86b1904e41760029699e1c7a079165800a5a6795de85c8af6
  | 6, 3, 5 => 0x29699e577a1393e1800a5a67845e864079600296991e8641393ada9699de8641153ac9370029699dac641390e5800a5a678e5e8640e760029699de8641713ad800a5a677a16f3ac5960029699de84e4eb0c9800a5a67799904e4eb60029699de864139339800a5a67941b8641396002a399de8641153adab3a5a5e7a1904e4eb70029699d393acba0e5800a5a678e5f07a0eb6
  | 6, 3, 6 => 0x29699de86411a3ad800a5a677a19b640eb60029699de8641433ad80099e396410e3ac0b6002ab7a1804e4eb05d800a59e8518eb1641760029699de860d393ada9699e1c7a1904e47470029699de864139321800a5a677a1393ac486002967a1903ac2f05d800a5a677a1854b8eb60029699e577a15d4e5800a5a677a115260596002677a1804e4eb00d800a5a677a1904e4ca6
  | 6, 3, 7 => 0x29699e577a0eb20d800a5a67640eb0e42f600296871904e43905d800a5a677e1e86413960029699d90454390ad800a5a674e4590e42b60029699e3987190439800a59e86413931c116002967a1904e4c705d800641393ac3905c0b60029699de87359026180099ddf641393ac0160029699e267a1903ad800a5a678d9e8640eb6002afa5a674e4eb069800a5a67835e8641396
  | 6, 3, 8 => 0x296811e86413905d800a5a677a1904e42860029699de8641403ad80099e397a19031c0b60029699de87113931d800a729699de864172600296a05e8640eb20da99a5a677a190454eb7002b397a577a1393ad800a5a887a1903ac796aba9699e57641393adc00aae67601393ac39600296a21e864139351800a5a677a1905b91560029699e467a1393ad800a5a677a16e4e4596
  | 6, 3, 9 => 0x29699e1c7a19048da9699e5e7a190518eb70029699de85c8af165800a5a67849e86413960029699df27a1903ad800a5a677a1c16b1906002af77d904e4eb05da9699e5e941904e4eb70029699e0a7a1904e5800a5a677a1af3ac7960029699e393ac390c980099de8641233ac0b60029699e577a139361800a5a6795dd84e4eb60029699de86411f261800a5a676413931c396
  | 6, 3, 10 => 0xa5a047a190455400a5a677a1d04189860029699e577a13923d800a66677a1393ac5560029699e067a19045580099de8640eb1c00b60029699e067a139165800a5a677a1905693960029699de864139269800a5a8f761904e4eb60029699e04641390e5800a5a677a1844e4eb600296a26397a17a3ad800a59e8641453ac1760029699de83ac79165800a59e8641393e0126
  | 6, 3, 11 => 0x29699de857539165800a5a677a190454f860029699de84e4f8165800a5a67871e86413960029699de8640eb1cd800a5a677a1904e4f46002b37a1904e4eb06580099de86ed392e00b60029699de86416231d800a5a677a18c4e49860029699e457a139261800a5a67871e8640706ace9697a577a1393adc00a5a6797250640eb6002677a1904e4eb02d80099e57871e84e40b6
  | 6, 3, 12 => 0x29699e597a1904e5800a5a677a1393ac5860029699de8418eb101800a6267641393ac376a5a677a1904e4eb1d1c00a5a6795ddd4e4eb60029699e397a1ac641aa199de86413936c9870029699de864130261800aba677a1903ac7960029699d904e4dc0e5800a5a677a1b2641396002677a1d9641393ad800a5a677a1905713960029699de871d903ad800a5a677a190575156
  | 6, 3, 13 => 0x2967a1c44e4eb05d800a5a677a1cb418eb60029699e396410e3ad800a5a577a13931c176002967a1902607905d800a5a677a19056d3960029699de8641391b1800a5a67665904e4eb6002af99de4641393ad800a5a6795e0d7a1396002967f5e86413905d800aba67819e8641396a5a6798e1c7a1904e5c00a5a677a1c1640c76a5a8d99e57641393adc000029699e578e61c5
  | 6, 3, 14 => 0x29699e4d7a0eb1e5800a59e8641393d8176002b3979e8641153ad800ace5e7a1393ac5960029699de4631393ada96a32677a190498eb7a5a677a1905bceb1e5c00a5a39871e86401760029699e1e641393ad800a5a677a0eb20c596a5a6797a247a1903adc00a5a6795ceb0e42f6a6a9699de8641153adc00a59904e4eb0e41760029699de8641704e58008e5e8640eb05c0b6
  | 6, 3, 15 => 0x29699de864146261800a5a677a190454d86002678e5903ac3902d800a5a677a1393605960029699dc44e4eb0e5800a5a67941904e49860029699de86410a3ad800a5a6795d3931c3960029699d90260790e5aafa5a67885e8640eb700296a39e8640eb1e5800aae678e5e8600eb60029699dfd641390e5800a5a6787e1c641396002967a1904e4d105d800a5a677a1cc418eb6
  | 6, 4, 0 => 0x2969c5e8641153adaafa5a6795e1c6413970029699de8641233ad800a5a67641393443960029699de864172381800a5a837a1904e4eb60026795d754e4eb02d800a5a677a1cb410eb60029699e39871900e5800a5a677a190580c760029699e1c641584e5800a5a677a1904d49860029699de8605393ad800a96677a190448eb60029699e39789903ad800a5a678e5e8640c76
  | 6, 4, 1 => 0x29699de86414c26180099e1c7a1904540b600267871e84e45902d800a5a67871e861d3960029699e2a6410e3ad800a5a677a1905acaf6002b299e4a7a1393ad800a5a677a1904548f60029699de84e48f165800a5a678e6047a1906a5a677a1905b9391e5c0099de861d393ac0b60029699e0e7a1904e5800a5a8f95dd84e4eb6002967a190588eb05d800a5a6795e1c5d5396
  | 6, 4, 2 => 0x29699e574e4eb189800a5a677a1904e4eb60029699e57871e84e5800abe678e5df640eb60029699df07a139261800a59e8705903ac176002ab99de86e1804e5800a5a677c1393ac5160029699e307a1903ad800a5a677a1153ac326002967a1904e4eb03d800a5a677a1903ac7060029699de8641643ad80099e577a1393ac0b60029699de86ed3929dab3a5a5e7a190454eb7
  | 6, 4, 3 => 0x29699e0d7a190455800a5a67835e84e45960029699e1c64139291a96a32677a1904e4c77a5a677a1905c8af1e5c00a5a677a1ab641396a5a6795de84e4eb1d1c00a5a6788de8640eb60029699de4641353ad800a5a677a1bb4e4b8600296a25e84e4eb181800a5a677a190478eb60029699d90588eb0e5a9699de8641393ac687a5a8599e1c7a1904e5c00a5a677a139328596
  | 6, 4, 4 => 0x29699e137a1904e5800a5a8e761904e4eb60029699e396f1903ad800a5a6795e39438eb60029699dc1640eb0e5800a5a677a1853ac7960029699de8741113ad800a59e86411531c176002967a13931c5905d800a5a678a9e8640c760029699e247a190261800a5a67935d84e4eb600267845e86413902d800a5a677a1904fceb6a5a6798de8641393adc00a5a677a1904c0e26
  | 6, 4, 5 => 0x29699e397f5e8641800a5a6795ded4e4eb60029699de8640eb1fd800a5a676411531c3960029699e2f7a190261800a5a674e4c71643960029699de8641392e5800a5a677a1904a4e060029699de8641390b1800a5a1c64139300176002968e5e8640eb05d800a5a677a0eb1e41a60029695d393ac3905d800a5a673ac590e42f60029699de86411d3ad800a5a67871dc641396
  | 6, 4, 6 => 0x29699d39260390c9800a5a677a1393ac6e600296a221c7a1904e5800a5a678e5903ac3960029699de86a1904e5800a5a677a17b4e4eb60029699de8640eb191800a5a678e5e8710eb60029699de8601303ad800a5a677a1904e4e86002969b5e8640eb1c1800a5a6795e397a0c76002887a1904e4eb02d800a5a89885e8640eb60029699de46413939d800a5a6795dd8454eb6
  | 6, 4, 7 => 0x2677a1393ac5902d800a5a677a1874e4eb6002967a1b86413905d800a5a67871e86bd396002ae99e57761393ad800a5a897a17a4e49860029699e29641393ad80099de86bd393ac0b60029699e397a190345800a5a677a19056915600296a3dd8641153ad800a5a6795d754e4eb600296a3dd84e4eb165800a5a677a1ad4e4c76a5a8599de8641233adc00a5a6795de848ceb6
  | 6, 4, 8 => 0x29699de86ed774e5800a5a677a1903ac3060029c99de86413936d800a5a2a7a1903ac1760029699de8635393ada96a16677a1904e4eb7a5a5e885e8641393adc00a5a677a5904e4eb60029699e577a1393ad800a5a67871e86411560029699e1c7a139165800a5a3d871e86413960029699de864126261800a5a6795de83ac706002677a1944e4eb02d80099de8641153ac0b6
  | 6, 4, 9 => 0x2964e4eb1643905d800a5a678a9903ac396002a699de86412931d800a5a67845e8641396002a299de8641293ad800a5a9590de84e4eb60029699e39438eb165a9699e6395de84e4eb70029699dd84e4eb069800a5a676e1904e43960029699de86416a31d800a5a677fd904e4eb60029699e1c64162301800a5a677a1905a0ad6002aea3dd8641393ada9699de8641153ac747
  | 6, 4, 10 => 0x29699de864139265800a5a677a1902602f60029699de84e4eb169800a9a677a1905b0eb60029699de86153936d800a5a578e5e83ac176001e8641392601702d800a5a897a17a4e4d560029699de8729393ad800a5a6795d894e4eb6002967a1904e4e005d800a5a677bde84e4eb60029699de8641534e5800a5a1d7a1904e4176002ae99e1c7a1904e5800a5990454eb0e4176
  | 6, 4, 11 => 0x296a21e8641393ad800a5a679361c7a13960029699e578e4eb0e580099d904e4980e40b60029699de8640eb2cd800a39e8641393ac0b6002967a1904e4a205d800a5a67641393803960029699de8630eb1e5800a5a676410e3ac1f60029699e457a0eb1e580099e4d7a1393ac0b60029699e397a0c7165800a85e86413936c176002ab99de860139261800a5a6795df04e4eb6
  | 6, 4, 12 => 0x29699de86d9392d9800a5a91885e8640eb60029699e287a1903ad800a86676413936c3960029699e007a1905c9800a5a6764139324396002969e5904e4c70e5a9699e5e95de84e4c770029699dfd64139239800a5a677a1904e4926a5a677a1a2641393adc00a5a677a1904e46760029699e3987190301800a5a8e871e86413960029699e45819e84e5800a5a677a1233ac596
  | 6, 4, 13 => 0x29699de8641343ad800a5a677a1944e4eb60029699de8641153ad800a5a6795e1c7a11560029699de84e4eb165800a5a3d7a1904e4eb6002a099de864139311800a5a677a19031c1f6a5a6797a39871e8641c00a5a67885e8640c76002967a1904e42505d800a5a677a0eb1c05960026795de8454eb02d800a5a67641392883960029699de86bd393ad800a5a677a190490eb6
  | 6, 4, 14 => 0x29699e50640eb1e5800a5a67641390e4256002977a1904e4eb059800a59e8640f81e41760029699de86ed854e5a9699e637a190454eb70029699de86412e31d800a5a677a1901e42b60029699de46413931d800a99e8641293ac176a5a677a1904e4eb2a5c00a5a81871e8641156002af99ddf64139261800a5a677a1bb454b86a5a8599e577a1393adc00a05e8641153ac0b6
  | 6, 4, 15 => 0x29699df77a1903ad80099de8615393ac0b60029699df97a1904e5800a5a397a0eb1641760029299de8641393ad800a9a67641293ac396002967a190508eb05d800aba677a1904e4eb6a5a9399de8641393adc00a5a6795ddc4e4eb6002b3979e8631393ada96a32678e5e8640eb70029699e37791903ad800a5a6795e117a13960029699e397a1b8641800a5a887a17a4e4eb6
  | 6, 5, 0 => 0x2ab99de860139389800a5a678e4eb1643960029699e1c7a139069a9699de8641393ac697002967a1904e4eb0d9a96a3667871e8641397aceaf979e8641393adc00a5a677a1904a8eb6002677a1393ac1a02d800a5a677a190518f860029699de84e4eb16d800a5a67871e8615396aba6798de8641393adc00a5a677a1904e4b26002967a1904e49805d800a59e8641443ac176
  | 6, 5, 1 => 0x29699e575d5153ad800a5a217a1903ac17600296a36678e5903ad800a5a8e7a1904e4eb6002678e5e86409802d800a5a677a1c44e4986002677d9e8640eb02daafa5a6795d90454eb70029699e397a190381a96a22857a1904e4eb700296a22577a1393ad800a5a67935e84e4eb6abe9699e5790d393adc00a5a677c1e83ac7960029699e57779393ad800a5a677a1393ac566
  | 6, 5, 2 => 0xa5a6797a397a1903adc00a59e4641393ac176002a199e397a19036d80099de8454eb1640b60029699de861d153ad800a5a798e5e8640c76a5a9299de8641393adc00a5a677a1904e4da60029699e5d7a1783ad800a5a217a1903acc760029699e1c7d9e8641800a5a678a590454eb6ace96979e8631393adc00a59e8640eb07c1760029699de8640e71e5800a5a6764139260396
  | 6, 5, 3 => 0x29699de8640eb22980099de8735903ac0b60029699d903ac3907d800a9a677a1cc640eb6002967a1904e4d505d800a5a67885903ac396a5a8599de8641153adc00a5a6795de84d0eb60029699de874d393ad800a5a6795de8454eb60029699e24819e8641800a5a678e5e8640a26002677a9904e4eb025800a5a67871e8454596002967a1904b8eb05d800ace5e7a1904d4eb6
  | 6, 5, 4 => 0xa5a677a1905bceb191c00a5a67641393543960029699e397a190095800a5a67845e86411560029699e117a13916580099de8640c71e40b60029699de8715903ad800a5a676412e3ac396002967a190519153ad800a5a677a1905889860029699e077a1904e5800a5a677a1904e4266002afa5a6795d3931d800a5a67871e873590600296a05e8641153ad800a5a6776d904e4eb6
  | 6, 5, 5 => 0xace96979e8641353adc00a5a67871e86411f6002b3979e86413939d800a5a677a1c16409860029699de8641393a9800a5a675d5393ac1a60029699e5b7a1903ad800a4a6795de84e4eb60029699ceb1e4390c9800a5a677a1ca454eb60029699de84e4320ad80099de86411f3ac0b60029699e55791393ada9b99de8641393ac937002ae99e577a1393ad800a5a677f5904e4256
  | 6, 5, 6 => 0x2967a197641393ad800a5a677a1904e4e96a5a677a1904e4c724dc00a5a677a1a14e4eb6a5a6797a2a7a1903adc00a5a677a1be640eb6002967a1904e4e205da96a36677a1904e4eb70029699de86416f31d800aba8f7a1904e4eb60029e99de86413931d800a5a6795d393ac01600296a25e85e8eb1e5a9699de8641393ac7770029699de8615393ad800a5a577a139260176
  | 6, 5, 7 => 0x29699d903ac390b9800a59e86414631c17600296a3a577a1393ad800a5a678ade8640eb60029699d900e42f0ad80099de8741063ac0b60029699de86416f2bd800a5a677a190558eb60029699de8695393ad800a5a677cde8640eb60029699d9051ceb0bd800a5a887a190454eb600296a21e84e4eb165800a5a8f915d84e4eb60029699de83acb3165800a5a677a1393ac1a6
  | 6, 5, 8 => 0x2677a1904c0eb02d800a59e8661393ac1460029699e1c7a18c4e5800a5a67881e8640eb6a5a9299e577a1393adc00a5a677a1af454eb60029699e45871e84e5800a5a6795de84e4da60029699d904e4e20e5800a5a677a1ac6407960029699e397a190261800a5a677d9e8640eb60029699e1c7a1d041980099de8631393ac0b600267915e84e4eb02d800a5a6795d39260396
  | 6, 5, 9 => 0x29699df04e4eb069800a5a8195de8454eb6001e8640eb1e41702d800a5a677a1904f0eb6a669699de86413931dc00a5a677b9e84e4eb600296a3a117a1904e5800a5a678fe1c7a19060029699e1c7a1904c1800a5a677a1153ac596002afa5a574e4eb05da9699e5e95e397a0eb70029699e4d845e84e5800a5a677a1393f44b6ace96979e86413939dc00a5a67809e86ed396
  | 6, 5, 10 => 0x29699e578e61c64180099d903ac790e40b6002ae99de8641153ad80099de8641390ac0b6002ae99de84e4eb165800a5a677a1904e4d960029699e39791903ad800a5a67641393002560029699de8709393ad800aae677a1803ac796abe9699e574e5153adc00a5a6792de84e4eb60029699de8640eb141800a5a677a1bd640eb600296871e86407905d800a5a677a1cd640eb6
  | 6, 5, 11 => 0x29699e1c640790e580099de8641463ac0b60029699de863d393ad800ace637a1904e4eb60029699e5a7a13930d800a9a677a1904a4e06002967a1905bceb05d800a5a67951e84e4eb60029699de86413938d800a5a6796e577a0eb60029699e257a1903ad80099e50641393ac0b60029699e397a190355800a5a677a1904e49e6001e8641393e01702d800a5a677a19031c796
  | 6, 5, 12 => 0x29699de8640fe1e5800a5a67871e86413560029699de8641363ad800a5a67871e86414660029699e4c7a1393ad800a5a677a1cd418eb60029699e3e8e5e8641800a59e8641152601760029699de84e4b2165800a59e84e4981641760029699e50871904e5800a5a678a9e86409860029699de864126361800a5a677a1c34e4eb6002677a1904d4eb02d800a5a677a19047ceb6
  | 6, 5, 13 => 0x29699de86c1904e5800a5a67935e8454eb60029699d905bceb0e5800a5a677a1903ac716a5a677a1904e4eb109c00a5a67831904e4c760029699de8641391ad800a5a67641173ac3960029699e59941904e5800a5a67811e86407960029699dfc7a1904e5800a5a67851e8641396a5a8d99e577a1393adc00a5a677a1b54e4eb60029699e4f7a1393ad800a5a677a1904e44c6
  | 6, 5, 14 => 0x29699de8741063ad800a59e86416e4e41760029699de8755903ad800abe6777d903ac796002967b5904e4eb055800a5a67641152603960029699de8641393b9aafa5a678e5e8640c770029699d39260590e5800a5a677a19041ceb600296a39e8641153ad800a59904e4390ac1760029699de869139231800a5a8e7a1393ac5960029699e57891d83ad800a96677a1904a4eb6
  | 6, 5, 15 => 0x29699e427a190441800a5a67871f07a13960029699e397a19038980099de86413939c0b60029699de86413934d800a5a8f891d8640eb6ace9698de8641393adc00a59e8659393ac1760029699de8631393ad800a5a677a1905353960029699e457a1393ad80099df07a1393ac0b60029699e578e5e8261800a5990518eb0e41760029699e577d9e83adaaea5a677a190454eb7
  | 6, 6, 0 => 0x29699de8615724e5800a5a677a1393ac1d600267891e8640eb02d800a5a677a1ce418eb60029699de8735873ad800a5a678e5e8640e56002b3979e86413931d800a5a678fde8640eb60029699de8641303ad800aaa677a1804e4eb6002969ede8641153ad800a5a677a19031c836002afa5a678a9903ada9aa5a677a1904e4c770029699de8641392c1800a5a67871e8641336
  | 6, 6, 1 => 0x29699dfd7a1901e5800a5a067a1904e4176002b3a15e8641393ad800a5a677a19f3ac6d60029699de86416c2bd800a5a67901e8641396002967a1903ac7905d800a5a6795de8734eb600296996397a1903ad800a5a678921c7a1906002967a1905c8af05d800a5a677a1904e42a6a5a677a1904e4eb129c00a5a817a1153ac5960029699ddb4e4eb165800a5a676416e4e4396
  | 6, 6, 2 => 0x29699de8640eb111800a5a677a1904e42b60029699de8710eb1e5800a5a67641722bc3960029699e527a1393ad800a5a677a0eb0c82f6002969c5e86413931d800a5a677a1903ac7860029699e577a0c71e5800a5a677a1d061ceb60029699de86413933d80099e2f7a1903ac0b6002afa5a6795e393ad800a5a677a139420eb6a5a6797a217a1903adc00a86677a1905b1396
  | 6, 6, 3 => 0xace96979e86413931dc00a59e8641393e0c760029699de8641463ada9699e5e791904e4eb70029699de8615153ad800a5a677a1902ec796002a199de86412e36d800a5a67941904e4eb60029699de84e4b8115800a59e86415d4e41760029699e577a11f3ad800a59e8641393e01760029699de8641722b5800a5a67640eb1e43960029699e2f871e8641800a5a8e935e84e4eb6
  | 6, 6, 4 => 0x29699e1c641390ad800a5a677a190460eb60029699de8640eb2c5800a5a8f76190498eb6002ab99e4a7a1393ad800a5a67871390e43260029699de8454eb069800a5a677a1aa641396a5a8d99de8641153adc00a5a047a1904e51560029699de84e4c70c980099d393ac390c80b60029699de8641353ad800a5a677a1903447960029699e06641390e5800a9a677a1904a4986
  | 6, 6, 5 => 0x2677a190498eb02da9699e397a1903ac93700296a261c7a17a4e5800a59e8640eb20c1760029699de864172441800a5a677a1904b4eb6ace96a15e8641393adc00a5a676415d4e43960029699e197a1904e5800a5a677a1b94e4b860029699d904e4f80e580099de86413e3ac0760029699de8649393ad800a5a677a1c4575396002ae99ddf641393ad800a25e85e9393ac0b6
  | 6, 6, 6 => 0x29699de8641333ad800a5a677c1e84e4eb60029699d9031c390bd800a5a677a190480eb60029699e1c7a190499800a5a6791de84e4eb600298a5a6795d393ad800a5a6795e398713960029699de86414c3ad800a5a887a1cd640eb60029699e504e5063ad800a5a677a1cf640eb6002967a1904e4f705d800a5a678e5e82605960029699e2e7a1903ad800a5a677d9e83ac596
  | 6, 6, 7 => 0x29699e397a1905b9aafa5a67871e86411570029699e577613931d800a5a677a1cd3ac596002b3979904e4eb0e5800a5a677a1904e4fc60029699e39640390ada969ae677a1904e4eb70029699d903ac830e5800a5a677a1904e4e760029699e157a1904e580099de86b1904e40b60029699e577a1303ad800a59e8641393601760029699e505e9393ad800a59eb641393ac176
  | 6, 6, 8 => 0x29699de86113931d800a5a677a19e640eb6002677a1903ac2f02d800a5a677a1393ac4360021c7a1904e41702d800a5a677a0c71e4596002a199de864139275800a59e86413923c1760029699d904e4d80e5800a5a677a1c2454eb60029699e3a7a1903ad800a5a677a190594af60029699de86409807d800a5a67885e86409860029695de83ac7905d800a5a67891e8640eb6
  | 6, 6, 9 => 0x296a25e85e9233ad800a5a6795e504e4eb60029695de84e4f805d800a5a6795ceb1e43960029699e2f7a1903ad800a5a67871e86402f60029699de847ceb165800a5a677a1905408960029699e577a1390ad800a5a677a1904b89860029699de8641524e5800a5a8f761904e4c760029699de464139261800a59e84e4eb0c8176002967a1904e4c723d800a5a677a1904e4d06
  | 6, 6, 10 => 0x29699d393ac390c9800a5a67921904e4eb60029699e39819e8641800a5a677a1904bceb600296835e86413905d80099e1c641390e40b6002967a19050ceb05d800a5a887a18c4e4eb60029699d904e48f0e5800a5a6795de84d4eb60029699de8641393c5800a5a677a19053d3960029699e577a1463ad80099de86413931c0b60029699e1c640c01e5800aae67871e8601396
  | 6, 6, 11 => 0x29699e397a190575800a5a7c7a1904e4eb60029699e397a1903e180099e047a1904e40b600296a25e85e9393ad800a59e876190454c7600296640eb0e42f05d800a5a677a190400796002969a5904e4eb0d5800a5a677a1904e4f560029699de86412c3ada9699de86413931c7470029699de86416f38180099de8641393ac3e60029699e357a1903ad800a5a677a1904a0eb6
  | 6, 6, 12 => 0x29d99de8601393ad800a5a57761393ac1760029699d904e4eb06d800a59904e4c70e41760029699de84e4eb15d800a5a678e5e862ceb6002a199de86416f36d800a5a677a1914e4eb60029699e037a1904e5800a5a677a190498eb60029699de8631153ad800a5a67941393acb860029699e0d641390e5800a5a67915e8454eb60029699e396410e31d800a5a678c5e8640eb6
  | 6, 6, 13 => 0x2a299de8601393ad800a5a677a1904e4ec60029699de8640cb1e5800a5a6795e247a0eb6abe9699de8641153adc00a5a88941904e4eb6002967a0eb1e45905d800a5a677a1ac6413960029699e5d7a1113ad800a5a677a1393ac1c60029a99de8640eb1d1800abe67871df6413960029699e577a13939d800a5a677a1393acba60029699de86e1901e5800a5a677a1303ac596
  | 6, 6, 14 => 0x29699de84e4eb171800abe9699e574e49860029699de8641383ad800a59e8641393d0176002afa39e8641393ad800a5a677a1904542b60029699de84e4590ad800a5a678e5e8640d86001e8641393ac1702d800a5a677a1393ac3460029699de86412331d800a5a677a1d46413960029699de864139125800a59d8641393ac0c6002ae99e457a1393ad800ace5e8e5e8640eb6
  | 6, 6, 15 => 0x29699de84d4eb16580099e577a13931c0b6002ab99de8601393ad80099de8640981e40b60029699de8518eb165800a5a677a1903807960029699e50641153ad800a5a67941393ac596002677f5e86413902d800a5a6795e2f7a0eb60029699de8640eb0bd800a59e8641153e0176002967a1393e05905d800a5a1c7a1904e41760029699ceb1e4590e5800a5a39885e8640c76
  | 6, 7, 0 => 0xa5a677a19031c706
  | 7, 0, 0 => 0x29699de86417a454eb70029699de85e9393ac5970029699de864139438c77002b3a5a678e5e8640eb700000a5a67871904e43960029699e1c7a1904e51570029699de8641393ac5e70029699de872d90454eb70029699e1c7a1903ac79700000a5a677a1904e4c760000099d904e4eb0e40b60029699de8641774e4eb7002677a1904e5153ac0b70029699e577a1393acb87002b2a5a6795de84e4eb7002a1a5a677a1904e4987
  | 7, 0, 1 => 0x29699de8641504e4987002aba5a677a1804e4eb7a5a677a190601393ac5980029699de8641393ac6a70029699de8641153ac9870029699de84e4eb2605970029699de864115410eb7a9a9699de8641393ac7980029699de8741903ac79700000a5a67811e86413960029699de8641392609370029699e4d7a1904e4eb700296a25e8641393ac177002967a1904e4eb05c0b70029ba5a677a1904e4eb70029699e5e7a1903ac797
  | 7, 0, 2 => 0x29699de84e4fd3ac5970029699de86416e4e4eb70029699de8641394a49870029699d904e4eb0e42b70029699e577a190454eb70029699e577a1393ac5970029699de8641724e4b870029699de8761904e4eb70029699e5790de84e4eb700296a2667641393ac3970029699d904e4eb0e40b70029699de8641393ac5570029699e397a1903acc270029699de877d904e4987002a1a5a677a1904b8eb700000abe6777d904e4eb6
  | 7, 0, 3 => 0xabe9699de8641393ac7980029699de8641723acaf70029699de8641153acb870029699de84e4eb2e059700000a5a677f5e8641396002677a1904e4eb02c087002afa5a6777d904e4eb7002967a1904e50e3ac1770029699de86417e4e4eb700000a59e8641393ac1760029699de8641804e4c77002b399e5e7a1904e4eb7002969b6677a1903ac7970029699de8641393ac537002a4a5a677a1904e4eb7002969e6677a1904e4987
  | 7, 0, 4 => 0x29fa5a677a1904e4eb700000a5a678e61c7a19060029699de871139438eb7002969c6677a1904e4eb70029699e067a1904e4eb7002677a1904e4eb36c0b7002967a1904e4eb05c137002677a9e8641393ac0b700000a5a67641393ac3960029699de8775904e4eb70029699de8641854e4eb70029699de864139454eb70000099e397a1903ac0b600000a5a677a1c44e4eb600000a5a6795de84e4c7600000a5a677a190260796
  | 7, 0, 5 => 0x2aba5a677a1903ac7970029699e607a1904e4eb700296a3e677a1903ac7970029699de84e4eb1644e70029699de8640eb0e42f7002a6a5a677a1d0640eb70029699de86415d4e4eb7ace9699e5e7a1904e4eb80029699de8641393e0eb70029699de8641393acb5700296a06677a1903ac7970029699e1c7a1904e4db70029699de8641393ac1a700000a5a677a1904e4d160029699de8641393acbd70029699d904e50e3ac397
  | 7, 0, 6 => 0x29699de875d904e4eb700296a3de8761904e4eb70029699e1c7a1905d539700000a5a677a1c1640eb60029699de8641293acaf7002677a1905d5393ac0b7002967a190601393ac1770029699de86413931c17700296a26678e5e8640eb70029699e397a1903ac0b70029699de8641153ac5970029699e577a1d84e4eb700000a5a677a190588eb60029699de8641684e4eb70029699de864139448eb70029699de86413931c397
  | 7, 0, 7 => 0x29699de8641393ac8f700000a5a6795d393ac3960029699e577a139454eb7a5a6797a397a1904e4eb80029699de8641393ac0870029699de8641393ac6270029699de8691904e4eb700000a5a677a190454c7600000a5a677a13931c5960029699e1c7a1bb6413970029699d90601393ac3970029699de8641393acd87002677a1bb641393ac0b70029699de86413931caf700000a5a577a1393ac1760029699de8641544e4eb7
  | 7, 0, 8 => 0x29699e1c7a1904e510700267979e8641393ac0b7002aaa5a677a1904e4eb70029699e397a190438eb70029699de8641393acdb70029699e577a1393ac1a700296a3e677a1904e4d870029699dea7a1904e4eb700296a05e864139454eb70029699de8641393acbf700267871e8641393ac0b7002b3a5a677a1904e498700000a5a67871904e4c0600000a5a678e5e8640eb600296a3e67761904e4eb7002b4a5a677a1904e4eb7
  | 7, 0, 9 => 0x29699e1c7a1d06413970029699de876190454eb70029699de8761393ac597002967a1904e4eb31c1770029699ded7a1904e4eb70029699de86d9904e4c770029699de86418c4e4eb70029699de84e4eb1645570029699e457a1904e4eb70029699e0d7a1904e4eb7002677a1d0641393ac0b70029699de874190418eb70029699e5d8e5e8640eb70029699e5e871e86413970029699de8641514e4eb7002967a1904e4eb0e4177
  | 7, 0, 10 => 0xa59e8641153ac17600000a59e84e4eb16417600000a5a678a9e8640eb60029699de8719904e4eb70029699d904e4eb31c3970029699de8641754e4eb70029699de84e4eb1645370029699e627a1904e4eb700296a32677a1904e4eb70029699d904e4eb0e417700296a56677a1904e4eb700000a5a677a1b8641396002967a1904e4eb2bc177002b3a5a67791904e4eb7002a1a5a677a1903ac7970029699de8641723ac797
  | 7, 0, 11 => 0x29699e397a190600eb70029699de86416e4e52970029699de8641574e4eb70029699de8641393acad70029699de86ed904e4eb70029699e397a1904e49870029699de86413942ceb70029699d904e4eb2bc3970029699df67a1904e4eb700296a1a677a1904e4eb70029699de867d904e4eb700296a46678e5e8640eb7002ae99de8761904e4eb70029699e027a1904e4eb700297a5a677a1904e4eb70029699de86413931cbe7
  | 7, 0, 12 => 0xa5a797a1904e4c760029699de864139440eb70029699e1c7a1904e4eb70029699de8735904e4eb70029699e577a1393acdb70029699e397a1903ac1f70029699e39885e8640eb700000a5a6795e397a0eb60000099de8641392600b600000a5a677a1904e4e060029699de877d903ac79700000a5a67641153ac39600000a5a674e4eb1643960029699de84e5153ac5970029699de8759904e4eb7a5a677a1904e4eb1e4598
  | 7, 0, 13 => 0x29699df07a1904e4eb70029699de864168454eb70029699de864115448eb7abe9699de8641393ac98800296a0667871e86413970029699de86e1906013970029699e1f7a1904e4eb70029699de8641393ac8970029699de86413931c797002969e6677a1903ac79700000a5a677a1904e4a260028199de8641393ac0b70029699e5e7a1904e4eb70029699de8641894e4eb700000a86677a1904e4db60029699de8641293ac797
  | 7, 0, 14 => 0x29699e577a1754e4eb7002aba5a67871e8641397abe9699e577a1904e4eb800000a5a677a1904e425600296a566795de84e4eb700296a26677a1904e49870029699e397a1903ac397002ab99de8641393ac0b70029699de8641392600b70029699de8641584e4eb700296a3e67871e8641397002a6a5a677a1905c8eb70029699de86413931cc070029699de8741904e4eb70028f99de8641393ac0b70029699de86413947ceb7
  | 7, 0, 15 => 0x2969b6677a1904e4eb7002967a1904e4eb05c1670029699de864139434eb70029699e1c841e86413970029699e42871e86413970029699e397a1903acaf70029699e577a1bb4e4eb70029699ddf761904e4eb7002b0a5a67871e86413970029699de874139418eb700000a9a677a1904a4eb60029699e397a1903acc770029699e2d7a1904e4eb7002a1a5a677a1904e4db70029699e397a1903ac1770029699de8739904e4eb7
  | 7, 1, 0 => 0x29699de8771904e4eb70029699e57871e84e4eb70029699de8641393ac6370029aa5a677a1903ac79700000a5a677a1904e49860029da5a677a1904e4eb7002967a1904e4eb1e417700296a26677a1904e4d570029699d904e4eb0e43270029699de8641153acdb70029699de84e4eb36c597a5a67979e8641804e4eb800000a5a678e5e83ac5960029699de8641393aca470029699de8641394c0eb7002b6a5a677a1904e4eb7
  | 7, 1, 1 => 0x29699de8641464e4eb70029699de8641393ac8c7002a1a5a677a1bb6413970029699e577a1d04e4eb700000a5a677a1903ac1f600000a5a67885e8640eb60029699d904e4eb1e439700296a06677a1904e4eb7002a6a5a677a1904e4c77002a2a5a677a1904e4eb7002967a1904e4eb3001770029699e5e95de84e4eb7002a6a5a677a1904a4eb700296a25e86417a4e4eb70029699de8641394389870029699de86ed393acb87
  | 7, 1, 2 => 0x2b3a5a677a1903ac7970029699de8641393ac0070029699e1c7a1905c939700000a5a677a1904e4d56002a199de8641393ac0b7002aba5a677a1904e4eb70029699de864175454eb70029699de85d5393ac597002677a1905c9393ac0b700000a5a677a1904b8eb600000a5a67791904e4eb60029699de864172418eb70029699d904e4eb3003970029699de8779904e4eb70029699de8641394d4eb700296a3e677a1904e4eb7
  | 7, 1, 3 => 0x2ab99de8641804e4eb70029699de8641804e498700296a22677a1904e4eb70029699e107a1904e4eb70029699de8699904e4eb70029699e427a1904e4eb7a5a67979e8641393ac1780029699de86cd904e4eb70029699de8641393ac3770029699de8641153acad70029699de86ed90454eb70029699de8641393ac1970029699de86ed393ac597002b0a5a677a1904e4eb7002a1a5a67871e8641397002969fe677a1904e4eb7
  | 7, 1, 4 => 0x29699e5e7a190454eb70029699e5e7a1393ac59700000a5a677a1904e4e26002a6a59e8641393ac177002677a1df641393ac0b7a5a677a1905e9393ac5980029699e1c7a190454eb700000a5a6795de84e49860029699e1c7a1393ac5970029699e247a1904e4eb7002ada5a677a1904e4eb7002afa5a677a1904e4c770029699de8641623acc070029699de8641393acab70029699de86413931ca270029699de8641393ac127
  | 7, 1, 5 => 0x29699e1c7a1904e5297002a6a5a67641393ac3970029699e117a1904e4eb70029699de86417d4e4eb70029699de864139418c770029699de8641393ac0170029699de874190454eb70029699de8741393ac5970029699e2f7a1904e4eb70029699df07a1393ac597002677a1904e5293ac0b700296a066795de84e4eb70029699de864129418eb70029699e457a1d84e4eb7a5a677a1904e4eb2e0a780029699e1c7a1df641397
  | 7, 1, 6 => 0x29699de8641724e4eb70000099de8640eb1e40b60029699de8641393acb77002aba5a6795de84e4eb70029699de8641392603970029699e397a1903acc0700000abe9699e574e4eb60029699de86417a4e4c77002969e667871e8641397a5a677a1904e4eb36c798002677a1904e4eb02c07700296a3e6795de84e4eb7002b1a5a678e5e8640eb7002969e2677a1904e4eb70029699e397a1903ac7970027999de8641393ac0b7
  | 7, 1, 7 => 0x29699e577a1904e4c7700000a5a677a1905bceb6a6e9699de8641393ac98800296a3a677a1904e4eb70029699de8641393e4eb70029699de8641392bc9870029699de8640eb1e4747002afa59e8641393ac17700296a4267871e86413970029699de864139498eb70029699de8641393ac1470029699de86413931c98700000a5a67871e86407960029699d904e4eb0e4357002a1a5a677a1904e4eb70029699de864139260177
  | 7, 1, 8 => 0x296a06677a1393ac5970029699de8641394c8eb7002b7a5a677a1904e4eb70029699de877d904e4eb700296a26677a1903ac797002967a1904e5063ac1770029699de8641504e4eb7002969ee677a1904e4eb700000a59e8641463ac1760029699de8640eb1e40b70029699de8711904e4eb7002afa5a67641393ac39700000a5a677a19045498600000a5a677a139260596abe9699de864139454eb80029699de8641393ac937
  | 7, 1, 9 => 0x29699e247a1d8640eb7002969e6677a1904e4eb7002969da677a1904e4eb700299a5a677a1904e4eb7002969d6677a1904e4eb7002a6a5a678e5e8640eb70029699d904e5063ac39700296a3e677a190454eb700296a3e677a1393ac5970029699de8641394a4eb70029699de86413931cb8700000a5a677a1905b9396002967a1905e9393ac1770029699de8641393ac2f700000a5a67641390e42b600296a06677a190454eb7
  | 7, 1, 10 => 0xa5a8d99e5e7a1904e4eb80029699de8640eb1e46f700000a5a677a1903ac7960029699de8641784e4eb7002a1a5a6795de84e4eb700000a5a677a1905c8af60029699dfd7a1904e49870029699e577a1724e4eb7002969a667641393ac3970029699d905e9393ac397a5a67979e8641393ac798002967a1904e4eb260177002aba5a677a190454eb7002aba5a677a1393ac5970029699de8641393ac0770029699de86c5904e4eb7
  | 7, 1, 11 => 0x29699de86415d4e50e7002967a198641393ac1770029699e57641393ac39700296a0a677a1904e4eb700000a5a677a19057539600000a5a677a1904e4f860029699de86413931c597002b3a5a67871e86413970029699de8641393ac4b7002969ce677a1904e4eb700000a5a67819e86413960029699d904e4eb260397002b399de8641393ac0b70029699de86410e3ac7970029695de8641393ac17700296a42677a1904e4eb7
  | 7, 1, 12 => 0x29699de8641392607970029699d904e4eb2e0397002677a1904f9393ac0b70029699e117a1df64139700000ace5e7a1904e4eb60029699e577a1394a4eb7002a6a5a677a1904e4e0700000a5a677a1903ac8360029aa5a677a1904e4eb7002a1a5a677a1905c93970029699de8641393ac8570029699d9a641393ac397002967a1904e4eb2e01770029699e577a1df4e4eb70029699de8641393ac887002afa5a678e5e8640eb7
  | 7, 1, 13 => 0x29699e397a1905e8eb7002a1a5a677a190454eb7002a1a5a677a1393ac597002a5a5a677a1904e4eb700298a5a677a1904e4eb70029699e39871e86413970029699de864139300987a9a9699e5e7a1904e4eb80029699de864172454eb70029699de85c9393ac5970029699de8641393acae700000a5a677a1904e4d86002678e5e8641393ac0b70029699de8641803ac7970029699e397a190418eb7002969e66795de84e4eb7
  | 7, 1, 14 => 0x29699de864139430eb70029699d904e4eb1643970029699de8641624e4eb70029699de86413940ceb7a5a677a1904e4eb36c9880029699de8761904e4c7700000a5a677a1393ac326002b3a5a677a1904e4eb7002b3a5a5e7a1904e4eb70029699e397a1903ac9870000099e1c7a1904e40b60029699de8641392608e700000a5a677a1904e48f6002967a1904e4eb1641770029699d9051d393ac39700000a5a6795de83ac796
  | 7, 1, 15 => 0x28999de8641393ac0b700000a5a67640eb0e42f60029699de8641393ac7e70029699de8641393acc270029699e507a1904e4eb70029699de8640eb1e43970029699de8705904e4eb700000a59e86413931c176002969c2677a1904e498700000a5a67835e8641396002a0a5a677a1904e4eb70029699de877d90454eb70029699de877d393ac5970029699e578e5e8640eb70029699de8641393ac457002a7a5a677a1904e4eb7
  | 7, 2, 0 => 0xa5a676413931c3960029699de864139454c77002969e6677a190454eb7002969e6677a1393ac5970029699de8641393ac15700296a2667871e864139700299a5a677a1393ac5970029699de8640eb31c7970029699e1c7a1904e40b70029699de86e5904e4eb70029699de8641393acac70029699de864129454eb70029699de84e5293ac5970029699de8641393acc470029699de8640eb1e4177abe9699e5e7a1904e4eb8
  | 7, 2, 1 => 0x296a39e877d904e4eb70000099de8641393ac0b60029699de84e4eb1644b70029699e4d7a1df4e4eb70029699de86416b4e4eb700000a5a8f761904e4eb6002967a1d8641393ac17700000a5a677a0eb1e45960029699e397a1904e4eb70029699de8641393acb670029699de8641393e01770029699de86413e4e4eb70029699de8640eb2bc7970029699e397a1903acb8700000a5a6795dd84e4eb6002a6a5a677a1904e4987
  | 7, 2, 2 => 0x296a26677a19048ceb7002677a1904e4eb02c067a5a67979e8641393ac9880029699de8641393ac7470029699e1c7a1904e50e70029699de8641393acaa7a5a677a1905c9393ac7980029699dd8641393ac3970026899de8641393ac0b700296a2e677a1904e4eb70029699de8641393ac60700000a5a67871e8641396002677a1904e50e3ac0b7002969aa677a1904e4eb70029699e4a7a1904e4eb7002b3a5a6795de84e4eb7
  | 7, 2, 3 => 0x29699de8641744e4eb70029699de8641393ac2b70029699de84e4eb0e432700296a26677a1904e4eb70029699de8641393ac3c70029699de8641393ac0b7a5a6797a577a1904e4eb800000a59904e4eb0e41760029699de8641393ac057002967a1904e5153ac1770029699e2a7a1904e4eb700000a5a678e590438eb6002afa5a677a1904e4987002a1a5a677a1854e4eb7002b3a5a8f7a1904e4eb70029699e397a1903ac597
  | 7, 2, 4 => 0x29699e1c7a1906013970029699de86417a4e49870029699de86413936caf70029699de8641794e4eb7002677a190601393ac0b700000a5a677a19048ceb60029699de86b1905d53970029699e578e5e84e4eb7002a5a5a677a190454eb70029699de86413936cc770029699de864139418987abe96a3e677a1904e4eb800000a5a678e5e8640c760029699d904e5153ac397002aba5a677a1904c0eb7002967a1904e4f83ac177
  | 7, 2, 5 => 0x2969f6677a1904e4eb70029699de864139438eb70029699de864115430eb700000a5a677a1bb4e4b860029699de8641393ac6f700000a5a677a1904e4eb600000a5a6795e1c7a13960029699e57929e84e4eb700296a26677a17a4e4eb700000a5a677a1903ac706002b3a5a677a190454eb70000099e577a1393ac0b6002b3a5a677a1393ac5970029699de8641023ac7970029699e0d7a1904e4c77a5a677a1904e5293ac798
  | 7, 2, 6 => 0x29699de864139414eb70029699de86413931cad7002a699de8641394a4eb70029699de86ed904e4c77a5a67979e8641393ac5980029699de8640eb3007970029699de8641393ac1370029699e577a1904e49870029699de8641393ac0670029699e5d7a1904e4eb70029699de8641754e4c770029699e637a1904e4eb70029699e397a1d8640eb7002969a2677a1904e4eb70029699de8641393ace770029699de8641393ac3f7
  | 7, 2, 7 => 0x296a2a677a1904e4eb70029699de8641392e09870029699e1c7a1904e4177002677a1904e4eb31c0b7002677a1904e4eb05c0b70029699e1c7a1904e43970029699de878d904e4eb70029699de86ed904e4af7a5a89a16677a1904e4eb8002967a1904e4eb36c17700296a266795de84e4eb70029699de8789904e4eb7002677a1904e4eb0e40b70029699e577a1393ac0b70029699e497a1904e4eb700000a5a397a1903ac176
  | 7, 2, 8 => 0x29699e337a1904e4eb70029699e1c7a1904e4af70029699de8641804e4eb70029699e5e7a1904e4c7700000a5a6795d754e4eb6a6a9699de8641393ac798002afa5a6795d904e4eb7002967b5e8641393ac177002677a1904e4eb2bc0b700296a46677a1904e4eb70029699d904e4eb36c3970029699e1c7a1904e4c770029699e5a871e864139700000a5a678e5903ac3960029699e397a190454eb70029699e397a1393ac597
  | 7, 2, 9 => 0x296a16677a1904e4eb70029699e217a1904e4eb700000a5a6795de84e4eb6002967a1905d5393ac17700000a5a67871e864115600000a5a67871e84e45960029699de864139444eb7002969aa677a1393ac5970029699de8741904e4c770029699e1c811e8641397002969e6677a19047ceb7a5a677a1904e4eb2bcaa80000099de8641153ac0b60000099de84e4eb1640b600000a5a677a1874e4eb6002af99de877d904e4eb7
  | 7, 2, 10 => 0xa5a67979e8761904e4eb800296a3e677a190498eb70029699e2a7a190454eb700000a5a67845e86413960029699d905d5393ac3970029699de8641394b8eb70029699de8641392605970029699e5d95de84e4eb7002a6a5a677a1903ac7970029699de86b1904e4eb70029699de860139418eb7002967a1bb641393ac1770029699de86f1904e4eb70029699e577a139438eb700297a59e8641393ac1770029699de8641393ac1f7
  | 7, 2, 11 => 0x29699de8641393acc770029699e5a7a1904e4eb700000a5a887a1904e4eb6a869699de8641393ac9880029699de8641393ac1170029699de8641393ac17700296979e8641393ac1770029699de86414b4e4eb70029699de8641393ac39700296871e8641393ac1770029699dbb641393ac39700296a26677a190454eb700296a26677a1393ac5970029699de8641153ac0b70029699de84e4eb1640b70029699de86017a4e4eb7
  | 7, 2, 12 => 0xa5a677a1393ac5960029699e577a139444eb70029699e047a1904e4eb7a5a677a1904e4eb2609380029699de8705905d4eb700296a06677a1904e4c77002afa5a677a1903ac7970029ba5a677a1904e498700000a5a677a1af4e4eb60029699e5e641393ac3970029699de8641393acaf70029699e577a1804e4eb70029699e397a1903acdb70029699e1c641393ac397002967a1d0641393ac177aae9699de8641393ac598
  | 7, 2, 13 => 0x29699de86417a3ac7970029699e1c7a1904e47970029699e397a1905d4eb7002677a1904e4eb1e40b700000aba677a1904e4eb60029699de8641063ac797002a9a5a677a1904e4eb70029699de8601393acb870029699de8761904e4987002aba5a677a1904e4c770029699de864115438eb70029699de84e50e3ac59700296a3e677a1904e4c770029699dd0641393ac39700000a5a677a190454eb60029699de8641393acc37
  | 7, 2, 14 => 0xa5a67935e84e4eb60029699de8640eb2607970029699de86416f4e4eb70029699dfd7a1904e4eb70029699e577a1393ac1770029699e2f7a1df640eb70029699e1c7a1904e4c07002b3abe677a1904e4eb70029699de8641734e4eb7a5a677a1904e4eb1e47480029699e397a1bb640eb70029699e577a1393ac397002677a1904e4eb3000b700296a21e8641804e4eb70029699de86d9904e4eb700000a59e864139260176
  | 7, 2, 15 => 0x29699e39871e8640eb7002967a190519393ac1770029699e577a1393acaf70029699de8641393acbe7002aea5a677a1904e4eb7002b3a5a677a18c4e4eb70029699de864180454eb70029699de8601393ac5970029699de8721904e4eb700000a5a67641392603960029699de86413945498700000a5a8e7a1904e4eb600296a05e8641393ac1770029699e577a1393acc77a5a677a1904e5063ac8880029699e5a95de84e4eb7
  | 7, 3, 0 => 0x296a3e67641393ac3970029699e397a1d0640eb700296a06677a1904e4d1700000a5a817a190454eb6aceafa5a677a1904e4eb800000a5a6795de8454eb60029699e577a1393acc37002aba59e8641393ac17700296a0667641393ac3970029699e5e8e5e8640eb7002969fa677a1904e4eb70029699de8641393ac0c70029699e577a1903ac7970029699de8641393ac0370029699de8641393acd1700296a3de8641393ac177
  | 7, 3, 1 => 0x29699de8641393ac7970029699e398b5e8640eb70029699de8641724e4af7002a699de8641393ac0b70029699de8640eb1e46d70029699de8640eb1e47070029699de8640eb2e0797002967a1904e4eb05c127002a1a5a677a1904e4c77002aba5a67641393ac3970029699de8641724e4c7700296a02677a1904e4eb70029699de8641393ac167002677a1904e4eb02c0970029699de864139408eb70029699de8641393ac327
  | 7, 3, 2 => 0x29699de8691904e498700000a5a677a1393ac1a60029699de8641153ac1770029ca5a677a1904e4eb70029699de84e4eb1641770029699de8641393acc0700296a36677a1904e4eb700000a5a677a1854e4eb60029699de852d393ac5970029699de8641153ac3970029699de84e4eb164397002b3a5a677a1904d4eb7002a6a5a67871e86413970029699d904e4eb0e4377002677a1904e4f03ac0b7002b1a5a677a1904e4eb7
  | 7, 3, 3 => 0x29699de8640eb1e45970029699de86413936c987002677a1904e4eb02c0a70029699e1c641393acc070029699de8641393ac8e700000a5a678e5e864098600000a5a677d9e8640eb60029699de8641153acaf70029699de84e4eb2bc5970029699de8641392608f70029699de877d904e4c770029699de869d904e4eb70029699de8785904e4eb70029699e57761904e4eb70029699de8641153acc770029699de84e4eb31c597
  | 7, 3, 4 => 0x296a3e678e5e8640eb7002967a1904e4eb05c1470029699de86416c4e4eb7002b3a5a897a1904e4eb7002afa5a67871e864139700000a5a677a1cd640eb6002969c2677a1904e4eb7002a1a59e8641393ac177002969e6677a1904e4c77002967a1905c9393ac177002af99de8641393ac0b700296a06678e5e8640eb70029699de8641393ac8370029699de8641394a4c7700000a5a677a1153ac596002b3a5a677a1904e4e77
  | 7, 3, 5 => 0x29699de8641393c0eb70029699e1c7a1904e5067002aca5a677a1904e4eb70029699de86413936cb87002a6a5a677a1904e4eb7002677a1904e5063ac0b700000a5a677a19047ceb60029699de8641754e49870029699e577a1393ac797002a1a5a67641393ac3970029699e1c7a1904e42570029699de86e1904e4eb700000a5a677a19031c7960029699d905c9393ac397002aba5a678e5e8640eb70029699de8641393ac097
  | 7, 3, 6 => 0x29699de8641393ac357002967a1904e5293ac1770029699de8641393ace0700000a5a677a1d0418eb6a5a8fa32677a1904e4eb80029699e1c7a1905e93970029699de8640eb1e46a70029699de8641393ac517002677a1905e9393ac0b70029699d904e4f93ac397002967a1df641393ac1770029699de86ed904e49870029699e577a1393acc07abe96a26677a1904e4eb80029699e428e5e8640eb70029699de8641393ac107
  | 7, 3, 7 => 0x29699e617a1904e4eb70029699e5e7a1904e4987002a199de8641393acdb70029699d904e4eb0e42f700000a5a677a1904c0eb60029699e067a1d8641397002969e5e8641393acc770029699de873590600eb70029699de8641393ac0a70029699e1c7a1904e4987002969e5e8641393ac17700000a5a677a18c4e4eb60029699de8761903ac7970029699ddf641393ac39700000a5a67915e84e4eb6002677a1904e4eb2600b7
  | 7, 3, 8 => 0xabe9699e637a1904e4eb8a5a677a1904e4eb2bc7980029699de86ed904e4b870029699de8741904e49870029699e57871e86413970029699de8641393ac9d7002969e667641393ac3970029699de8641654e4eb7002afa5a677a1904e4eb700000a59e8640eb1e41760029699de8791904e4eb70026795de8641393ac0b70029699de8641392608970029699d904e5293ac3970029699de8641393aca270029699de8641393ac047
  | 7, 3, 9 => 0xa5a677a190518eb60029699de8641393ac407002677a1904e4eb2e00b7002a6a5a6795de84e4eb700000a5a67941904e4eb60029699de86bd393acc07002a1a5a678e5e8640eb700000a59e8641393e017600000a5a67640eb1e43960029699e397a1905c8eb70029699de8641153ac7970029699de84e4eb1e459700000a5a677a1904e42b6002677a195641393ac0b70029699de8641393ac257002a6a5a677a1874e4eb7
  | 7, 3, 10 => 0x29699e3964139438eb70029699de864139410eb70029699de86416f3acdb7002a0a5a677a1904e4c770029699de8731904e4eb7002969a6677a1904e4eb7002969de677a1904e4eb70029699de86417a4e4eb70029699de86417f4e4eb70029699de872d904e4eb70029699de8641153acc070029699de84e4eb3005970029699e1c7a1904e4b8700000a5a677a1904d4eb60029699de864139418eb7002b3a5a677a1904e4c77
  | 7, 3, 11 => 0x29699de8641392608c70029699e577a1904e4eb70029699e397a1904a4eb70029699e1c7a1904e4597002afa5a6795de84e4eb700296a06677a1904e498700000a5a67891e8640eb6002677a1904e4eb1640b70029699de8641874e4eb70029699de8641153ac83700000a5a677a1904e4e760029699de86413931cc470029699e397a1df640eb70029699e57641754e4eb70029699de8641393ac98700000a5a677c1e84e4eb6
  | 7, 3, 12 => 0x29699de8641393aca7700000a5a678bde8640eb60029699de86416b4e4c77002aba5a677a1904e49870029699de86413948ceb700298a5a67641393ac397002b3a59e8641393ac1770029699de8669904e4eb70029699de8641393f4eb700296a3e677a1904e49870029699e50641804e4eb70029699de8741903acaf70029699e397a1904e4c7700296a12677a1904e4eb7002969e6678e5e8640eb70029699de86413931cb67
  | 7, 3, 13 => 0x29699de8641393ac6d70029699de8641393ac7070029699de84e4eb164517002b3a5a67641393ac3970029699e1c7a1905dd3970029699de8641393acb87002b2a5a677a1904e4eb70029699de8640eb36c7970029699e577a139418eb70000099de86413931c0b60029699de8655904e4eb70029699de8661904e4eb70029699de8641393acd570029699e397a1905e0eb7002a6a5a677a190454eb7002a6a5a677a1393ac597
  | 7, 3, 14 => 0x29699de8641393ace2700296a26677a1904e4c770029699de86413931c0b70029699de8641393ac4e7002b5a5a677a1904e4eb70029699e007a1904e4eb70029699e577a1393ac9870029699de8641390e42b70029699de86dd904e4eb700000a5a677a190498eb6002967a1904e4eb05c1570029699de8641474e4eb700000a5a897a17a4e4eb60029699de8641393ace470029699e577a17a4e4eb700000a5a674e4eb0e4326
  | 7, 3, 15 => 0x29699de8641393ac0e70029699df67a1903ac7970029699de867d903ac7970029699e167a1904e4eb70029699de8641393ac597a5a67979e877d904e4eb8002afa5a677a190454eb7002afa5a677a1393ac5970029699e1c7a1d86413970029699de8641463ac1770029699e437a1904e4eb70029699de8641753ac79700000a5a677a1ac641396002968e5e8641393ac1770029699de86bd904e4eb7002677a1d8641393ac0b7
  | 7, 4, 0 => 0x29699de864115418eb7002aba5a677a1904e4e270029699de84e5063ac597a5a677a1905c9393ac6380029699de8641724e498700000aae677a1804e4eb600000a5a677a1903ac2f600000a5a1c7a1904e41760029699e39641393ac397000007a1904e4eb05c0b60029699de86ed903ac797
  | 8, 0, 0 => 0xaae9699de8641393ade96a3e677a1904e4eb7a5a8199de8641393adc00a5a677a1904e4986a5a677a1d0641393ade9699e5e7a1904e4eb7a5a67871e8641393ade9699de86ed904e4eb7a5a677a1905d5393ade9699de8641393acdb70029699e397a1903ad800a5a67641393ac396a5a677a1904e5153adc00a59e8641393ac176a5a677a1d8641393adc00a5a677a1904e4c76
  | 8, 0, 1 => 0x29699e577a1393ada9699de8641804e4eb7a5a677a1904e50e3adc00a5a677a1904e4eb6a5a8999de8641393ade9699de8641393ac0b70029699e1c7a1904e580099de8641393ac0b6a5a678e5e8641393adeb3a5a677a1904e4eb70029699de8640eb1e5a969e6677a1904e4eb7a5a677a1904e5293ade9699de877d904e4eb7a869699de8641393ade9699de8641724e4eb7
  | 8, 0, 2 => 0xa5a677a1904e4eb165e9699de8641393acb87a5a6795de8641393ade9699de8641393ac987a5a677a1905e9393ade9699de864139418eb7abe9699de8641393adea6a5a677a1904e4eb7a5a677a1904e4eb301e9699de8641393ac7970029699de8641153ad800a5a677a1393ac596a5a677a1904e4eb2bde9699de8641393acc77a5a677a1904e4eb05de9699de8641393ac397
  | 9, 0, 0 => 0xa5a677a1904e4eb6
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
  | 0, 0 => 0x1c1f1e1e1c000039cd9999a0001c6326666500003e0e1e1e3000001fe01fe00001fffffffff0001fffe0001f00000001fffff
  | 0, 1 => 0xffe0001fffff0ffe000001fe00ffe0001fffff0ffe00000001f0001fffffffff0001fffe0000000000001fffe00001fe01fe01f
  | 0, 2 => 0xffe0001fffff0ffe00000000000000001fffe000000001fe01f0fc00001e1e1c0e3800019999a01c6000066665003e00001e1e3
  | 0, 3 => 0xf03e3e0e00003f0003e0e00000fffe01fe01fe0fffe01fe01fe0fffffffe0001ffffe01fe000000ffffffffffff0ffffffe00000
  | 0, 4 => 0xffffc6320001ff1c7c63266665f1c7c63200005f001c63200000fffe3e0fffffff03e3e0e1e1e3fffe3e0e0001ff03e3e0e1e1e3
  | 0, 5 => 0xfc1c1f00001c0001c1f0000000e3839cd9999a0e3839cd9999a0e3839cc0001a000039cc00000ffffc633ffffff1c7c63266665
  | 0, 6 => 0xfffe000000000f001fffe00000f001fffe000000001fe01fe01f0001fe01fe01f0001fe000001f0fc1c1f1e1e1c0fc1c1f1e1e1c
  | 0, 7 => 0xffffffffffffffffe000000000f001fffffffe0ffffffffffffffffe0001fffe0ffffffffffffffffffffe0001ffffffffe00000
  | 0, 8 => 0xf1c6003266665f1c7c63266665f1c6003200660f03e3e0e001e3fffe01fe001e0f03e000e1e1e3f03e3e0e1e1e3f03e000e001e0
  | 0, 9 => 0xfc1c1f1e1e1c0fc001f001e000e3839cc0199a0e3839cd9999a0e3801cc01980f1fe003e007e0f1c7c63200665fffe01fe00660
  | 0, 10 => 0xfffe01f001e00fffe01cc01980fffe000000000f001fffe00000f00001fe0000000000001fffe00000000001fe00fc1c1f001e1c
  | 0, 11 => 0xf00001fffe01fffffffffffffffffffe01fe01fffffc7fe67fe5fffe3ffe1ffe3fffe01ffffffffffe01fe01fe0fffe01fe00000
  | 0, 12 => 0xf1c7c63206065f03e3e0e06063f007c63266665f0063e0e1e1e3f006060206061fffffffe01fff0001fe0001ffffffe01fffffff
  | 0, 13 => 0x1e1e00001fe001e01f00003e001e0030e3839cc1819a003839cd9999a0038380c18182f1c6063206661f03e060e061e1
  | 0, 14 => 0xf03e00001e1e0f03e3e001e003f03e380c18182f03e000000000f0003e0e1e1e0f0003e0e1e003f0383e0e18182f0003e0e00000
  | 0, 15 => 0xfffe3e0e1e1fff03fffffffffff03fc1f1e1e1cf03ffe3e7e7e7f03e3ffe1ffe3f03e3e0fffffff03e3e0e1e1e3f03e3e0e00000
  | 1, 0 => 0xfc03ff01fe03f1fe3e3e1e7e3fffffffe1e1ff0fc1c1f01e1fcfffe3e0ffffffffc03e0fe1e1cf1fe3e0e7e7e7fffe3e0e1ffe3
  | 1, 1 => 0xf001c6320000000000000666600001fe006601f0001c600660050fc1c1f06061c01c1c1f1e1e1c01c1c03060604fffe3ffe1ffe3
  | 1, 2 => 0xf1c7c63200000f1c6000066660f1c7c60066005f1c7c03060604f1c6000000000f001c63266660f001c63266005f1c1c63260604
  | 1, 3 => 0xffffc63267fe5ffffc6326667ff1c7ffffffffff1c639cd9999af1c7fe3e7e7e7f1c7c7fe67fe5f1c7c633ffffff1c7c63266665
  | 1, 4 => 0xffffc7fe67fe50e39c7cc67985f1ffc63e667e5fffffffe6667f0e3839cc6667affffc633ffffffe39c6339999af1ffc6327e7e7
  | 1, 5 => 0xe0001c1818180e00000000000000001c00000000000001818000000000180018f1fffe3e7e7e7f1fe00000000001f9f83c78786
  | 1, 6 => 0x3800000000000000198000fe0607c3878790fc001f181e180e3801cd819980fc1c1f18181c0e3839cd8181a
  | 1, 7 => 0xe0039c19981af1c638339867a0038380d9819a0001fe019801f0e3839cd9801a000038019801a
  | 1, 8 => 0x39cc000000000380000000000001c0000000000000000000000038019999a0e0001c199998f1c7c633999850000000199980
  | 1, 9 => 0xe0001c181818000039cd81800000039cd8001801c639cc66665003839cc181820e3839cc019800e3839cc0001a000039cd9999a
  | 1, 10 => 0x39cc000000e0039cd9981a000039cd9801a000039cc00000000038019801a000039cd980000e0039cd818180e0039cc00000
  | 1, 11 => 0xe3801c0000000e380001800180e39c632666650e3839cc0001a0e38000000000000039cd9999a0e0039cd99998000039cd99980
  | 1, 12 => 0xe3839cc000000e3838019999a0e3801c1999980e380001999800e3839c19981a0e3838019801a0e383800000000e3801c181818
  | 1, 13 => 0xe3839cdffffa0e383fcf9f9fb0e3839ff99ffa0e3839cdfffff0e3839cd9999a0e3839cd999800e3839cd9801a0e3839cd81818
  | 1, 14 => 0xffe39cd9999a0e3839cdffffa0e3839cdff99f0ff839cdf9f9e0e3e39cd9f9fb0ffe39cd99ffa0ffe39cd9999f0e39fffffffff
  | 1, 15 => 0xf03e3e0f9f9e30e383fcd9f99bfffe39ff99ffa0e3839cd99ffafffe01ff99fe00ff839fd99f9affffffff9999f0ffe39cdfffff
  | 2, 0 => 0xfc1c1f1e001c0001c001e001c00000000000000001c0000000000000001e0000fe3e3fcf9f9fbfe3e3e0e1e1e30e3839cd9f9fa
  | 2, 1 => 0xf03e3e0fe1e0300000001e1e00000000000000000000000000000e01c1c1e181c01c1c031e061cf03fc00fe01fc0001fe01e001f
  | 2, 2 => 0xfc1c1f00001c0001c1f1e1e1c0001c1f0000000001c00000000000001c00000000000000000000001c001e1e1c0e0001c1e1e18
  | 2, 3 => 0xe01c1f1818180e01c1f0000000e0001c1818180001c1f1818000001c1f18001801c1c1f060604003fc1f01e1e30fc1c1f001e00
  | 2, 4 => 0xe01c1f1e1e180001c1f1e1e000001c1f0000000e01c1f1e181c0001c1f1e001c0001c1f0000000001c001e001c0001c1f1e0000
  | 2, 5 => 0xfc1c000000000fc001c1818180fc001c0000000fc00001800180fc03e0e1e1e30fc1c1f00001c0fc00000000000001c1f1e1e1c
  | 2, 6 => 0xfc1c1f1e001c0fc1c1f1818180fc1c1f0000000fc1c001e1e1c0fc001c1e1e180fc00001e1e000fc1c1c1e181c0fc1c001e001c
  | 2, 7 => 0xfffc1f1e1e1f0fc1fffffffff0fc1c1f1ffffc0fc1c7f3e7e7d0fc1c1ffe1ffc0fc1c1f1fffff0fc1c1f1e1e1c0fc1c1f1e1e00
  | 2, 8 => 0xffffffffe1e1f0fffc1f1fffff0fffc1f1e1e1c0fc1c1f1ffffc0fc1c1f1ffe1f0ff9c1f1f9f9e0fc7c1f1e7e7d0fffc1f1e1ffc
  | 2, 9 => 0xffc7c632666650fc1c1f1e7e7cf1c7c633e7e650fc1c7f1e7e1dffffc1ffe1ffc0fc1c1f1e1ffcfffe01ffe1fe00ff9c1fde1f9c
  | 2, 10 => 0xfc1f9f1f9e1e0fc1c1f1e1e1c0fc1c1f1f9e1c0e39f9cdf999e0e3839cd9999a0e3839cdf999a0001f801f801effc7c7f3e7e7d
  | 2, 11 => 0x1c1f1999800001c1f0000000e3839cdf9f9a0e3839cd9999a000039cde1e000e3839cd9999a000039cc0000000000001f9f80
  | 2, 12 => 0xe39c1f0000000e3839cd9999a0001f9fc000000001c1f000000000039cc000000fc1c1f1f9f9c0fc1c1f1e1e1c0fc1c1f1e1e1c
  | 2, 13 => 0xff9c1f1e1e1c0ff839cd9999a0ff801c1818180ff80000000000fc1f9fde1e1c0fc1c1f1e1e1c0fc039cc000000e39f9fd9999a
  | 2, 14 => 0x3801fe01afffe01fffe00000000001fe000000000000000000000000000000ff9f9fdf9f9e0ff9c1f1f9f9c0ff839cdf9f9a
  | 2, 15 => 0x1fe01fe0000001fe01e001c0001fe019801a0ffffe0001fe00001fe000001f0001fe000000000000000000000001c001fe01c
  | 3, 0 => 0x1c001e001c0001c00000000000038019801a00003800000000000000180018000001fe01fe00001fe000001f0000000000000
  | 3, 1 => 0x1fe01fe0000001fe01e001c0001fe019801a0001fe00000000001c001fe01c00003801fe01a00000001fe0000001f801f801e
  | 3, 2 => 0xffe0001fffff0001fe01fffff0001fffffffff0001fe01fffff0001fe33fe67f0001fe0ffe1ff0001fe01fffff0001fe01fe01f
  | 3, 3 => 0xf03ffe0ffe1fff03e3e0e1e1e3f03e0000000000001fe01fe1fff03e3e0ffe1e3fffffffffe01ffffffffe0001f0ffffe01fffff
  | 3, 4 => 0x1ff9800e01ffc1ff81f0001fe01ff81ff1c7fe33fe67ff1c7c63266665f1c60000000000001fe01fe67ff1c7c633fe665
  | 3, 5 => 0x1fe01ff99f0001fe01fe01f0001fe01fe01f0e3839cdff99a0e3839cd9999a000039cdfe0000e3839cd9999a000039cc00000
  | 3, 6 => 0xe380000000000001ffcdfe01f0001fe01fe01f000039cc000000e39ffcd9999a0e3839cd9999a0001ffcc00000000039cc00000
  | 3, 7 => 0x1c1f1fe0000fc1c1f1e1e1c0001c1f00000000000001ffe000e39ffcdff99f0e3839cdff99a0e39fe01fe01f0e3839cd9999a
  | 3, 8 => 0xfc1c1f1e1e1c0001fff0000000001c1f0000000001fe01ffe1f0001fe01fe01f0001fe01fe01f0fc1c1f1ffe1c0fc1c1f1e1e1c
  | 3, 9 => 0xfc1c1f1ffe1c0fc1fe01fe01f0fc1c1f1e1e1c0fc00000000000001fff1fe01f0001fe01fe01f0001c1f0000000fc1fff1e1e1c
  | 3, 10 => 0xff9fffdfff9f0ff9c1f1e1e1c0ff839cd9999a0001fe01fff9f0fc1c1f1fff9c0e3839cdfff9a0fc1fff1ffe1f
  | 3, 11 => 0x1fe00000000001e1e0000000001999800000000001fe00ffe00000001f0001fffffffff0000000000000
  | 3, 12 => 0x1fe00000000001e1e000000000199980000000000000000000001fe00000000001e1e0000000001999800001fffe0001f
  | 3, 13 => 0xfffe01fe01fe0fffe01fe01fe00ffe0001fffff0ffe0001fffff00000001fffff0001fffffffff00000001fffff00000001fffe0
  | 3, 14 => 0xfffe3e0fffffff03e3e0ffffe3f03e3e0e1e1e3f03e000000000f0003e0ffffe0f03e3e0e1e1e3f0003e0e00000fffe01fffffe0
  | 3, 15 => 0x1ffff8ffffc633ffffff1c7c633fffe5f1c7c63266665f1c6000000000f001c633fffe0f1c7c63266665f001c63200000
  | 4, 0 => 0xe0039cde1e180e3839cd9999a0e3839cd9999a000039cc00000000039cc0000000003801ffffa00000001fffe00e0001c1ffff8
  | 4, 1 => 0x39cdffffa0e0039cdffff8000039cdfffe000000001fffe0000039cc000000e3839cdff99a000039cdfe01a0e3839cdf9f9a
  | 4, 2 => 0xe3801c1ffff80e380001fffe00e3839cdff99a0e383801fe01a0e3839cdf9f9a0e3801c1e1e180e3839cd9999a0e38000000000
  | 4, 3 => 0x1c001ffffc00000001fffe00ffe39cdfffff0e3839cdffffa0e3839cdfffe00e3839cd9999a0e3839cc000000e383801ffffa
  | 4, 4 => 0xfc1c1f1ffe1c0001c1f1fe01c0fc1c1f1f9f9c0fc1c1f1e1e1c0fc1c1f1e1e1c0e01c1f1999980001c1f0000000001c1f000000
  | 4, 5 => 0xfc1c1f1e1e1c0fc001c1999980fc00000000000001c1f1ffffc0e01c1f1ffff80001c1f1fffe000000001fffe00001c1f000000
  | 4, 6 => 0xfc1c1f1e1e1c0fc1c1f0000000fc1c001ffffc0fc001c1ffff80fc00001fffe00fc1c1f1ffe1c0fc1c001fe01c0fc1c1f1f9f9c
  | 4, 7 => 0xff9c1f1e1e1c0ff839cd9999a0001f9fc000000001c1f000000000039cc000000fffc1f1fffff0fc1c1f1ffffc0fc1c1f1fffe0
  | 4, 8 => 0x1fe01ffe1f0001fe01ff99f0001fe01fe01f0001fe01fe01f0001fe00000000ff9f9fdffffe0ff9c1f1ffffc0ff839cdffffa
  | 4, 9 => 0x1fe01ffe1f0001fe01ff99f0001fe01fe01f0001c001e1e1c000038019999a00000000000000001fe01fffe000000001fffe0
  | 4, 10 => 0x1fe01fffff0001fe01fffe00001fe01fe01f0001fe00000000001c001ffffc00003801ffffa00000001ffff800000001fffe0
  | 4, 11 => 0xf0000001ffffff0000000000000fc1fff1fffff0fc1c1f1ffffc0fc1c1f1e1e1c0e39ffcdfffff0e3839cdffffa0e3839cd9999a
  | 4, 12 => 0xf001fffe00000f001fe0000000f001c1f000000f00039cc00000f000000000000f001fe0000000f001c1f000000f00039cc00000
  | 4, 13 => 0xf1c7c63266665f1c6000000000f03ffffe1e1e3f03e3e0e1e1e3f03e000000000fffffffe01fe0fffffffe0001ff001fffffffff
  | 4, 14 => 0xfe3839cd9999afe38000000000f001ffff99980f001fffe00000f001ffff9801af001fffe00000fe01ffff81818f1c7fffe66665
  | 4, 15 => 0xffc1c1f1e1e1cffc0000000000f001ffffe1e00f001fffe00000f001ffffe001cf001fffe00000fe39ffff9999afe39fffe00000
  | 5, 0 => 0xf0000001fe000f001fe01fe01ff000000000000f001fffffe000f001fffe00000fff9fffff9f9effc1ffffe1e1cffc1fffe00000
  | 5, 1 => 0xf001fffffffe0f001fffe00000f0000001fffe0f000000000000ffc1ffffffe1ffe39ffffff99ff001fffffe01ff001fffe00000
  | 5, 2 => 0xfffe0001ffffffffe000000000f001ffffffffff001fffe00000f0000001fffe0f000000000000ffc1ffffffffcfe39ffffffffa
  | 5, 3 => 0xfffe000199980fffe000000000fffe38019801afffe01c181818ffffc63266665fffe3e0e1e1e3fffe01fe01fe0fffffffe0001f
  | 5, 4 => 0xfffff9fdf9f9effffc1f1e1e1cffffc1f000000fffe0001e1e00fffe000000000ffffc001e001cfffe39cd9999afffe39cc00000
  | 5, 5 => 0xfffe0001fffe0fffe000000000fffffff1ffe1fffffffcdff99ffffffe01fe01ffffffe0000000fffe0001fe000fffe000000000
  | 5, 6 => 0xfffffffffffe0fffffffffe01fffffffffe1e1cffffffff9999afffffffe00000fffffe01fffffffffc1f1ffffcfffe39cdffffa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc8d0a0a08000058c4888880000821222220000012060a0a00000009600aa0000048400000800004840000080000000000000
  | 0, 1 => 0x4940000015400494000001540024a000000017024a0000000170000dad6aaaa80000dad6aaaa800009296aaaa00000da40aa008
  | 0, 2 => 0x6de00015555706de0001555570494000155540024a00015401706c0000141414061800011111200c6000044445001e000014143
  | 0, 3 => 0x502a24080000350202408000003db4012801540392001be00aa03920496800008392001280000006dedad7fffff06dedad7fffff
  | 0, 4 => 0x634b04200001761438632222256143042000005610104200000056fe240955557503e240814143526a240800017502a360e0a0a3
  | 0, 5 => 0x2b4149600001c29014960000081e3869491111a1a2879cc8889a1a2869480001a182069480000867df04215555761c7042044445
  | 0, 6 => 0x7b6b2528000177921fffeaaaa879216d6800008424b6c415401f424bfe40aa01f424b6c400001f2fc149614141c2b41c9f0a0a1c
  | 0, 7 => 0x7fff6d695555f7fff2529555577db56d69555487b6bfffeaaabf7b6bb7beaaab77b6b6d680001f7b6b6d680001f7b6b6d680001f
  | 0, 8 => 0xa1c6003244665a184823222660a184003200660d03e240e001e3b934012e001e0903e000e141e39034120e0a1e09034000e001e0
  | 0, 9 => 0x2d80c9f0a1e082d8001b001e001e3869cc0199a1c3059cc899881c30018c01980b1b4003e007e0e1c7043200665b9a4013a00660
  | 0, 10 => 0xbdb401b801f40bdb401ac01dc0bdb4012801540b920dbfeaaaa8b92001be00aa084949296abfe08494009601fe02fc149f001e1c
  | 0, 11 => 0xbb6a01bf54ab7bdb4dbfeabfe8bdb4db68ab548bdb483be23fe0bdb413be0bfe0bdb401be01fe0bdb401be01fe0bdb401be01fe0
  | 0, 12 => 0xe147062206065d02e260a06063c006861226261c00616060e0e1c006060206061ffff6dfe01fffc6df6cd601fffbffe01bf55ff7
  | 0, 13 => 0x801412061e1e0424b7e401e01f400a36001e0031a38794c1819a103878cc9898a1038300c18182e186063206661d036060e061e1
  | 0, 14 => 0xd03e360e1e1e3d03e36081e143d03e340c1c1c3d03e240814143d034360e1e1e0d02a360e1e0a3d038360e1a1a2d020360e0a0a0
  | 0, 15 => 0xd27e360e1e1f7d03efedebebebd03eecd8b4b4bd03eb61e3e3e3d03e369e1ebe3d03e360e1e1e3d03e360e1e1e3d03e360e1e1e3
  | 1, 0 => 0x6d8a37b01fe03f1be363e1e7e3fb7f7f6e1e1ffab555b661e1fcd6fe360f5f5f7d6e0360f4b4b4d0fe360e5e5e7d4be360e1f5e3
  | 1, 1 => 0xe1018632222208084821266660424bee406601f40438600660052bc1c9706061c21c1c8f0e0e0c21c1803060604fdbe37be1ffe3
  | 1, 2 => 0xe1c7863266665e1c7863266665e1c7862066445e1c7843064645e1c7042044445e185863266660e143863266225e1c1863262624
  | 1, 3 => 0xe5d7863267765e3cf863266677e1c7def6eeeede1c75ce4ccccde1c796366e6e5e1c786b666ee5e1c7863266665e1c7863266665
  | 1, 4 => 0xfdf787be67fe55c73878c67985f1f7863e667e5fbefef7a6667f9aaceb5a6667ae7df863377777e719863333332e1df863276767
  | 1, 5 => 0xe0049c1818180e00010101010080049c08080804000081818000200484180018f1ffb63e7e7e7f1ff24285454731f9b03c78786
  | 1, 6 => 0x20820011001200007840880080000100198000ce064fc3878792f8049f181e181e3049cd819982f4149e18181c1e2869c98181a
  | 1, 7 => 0x41000011110000001084888800e0879c19981aa38c78739867a1238784d9819a424b7c419801f1a2879499801a020878419801a
  | 1, 8 => 0x182079cc888881820794888008182069c8808081820210800000061878c59999a0e1059c599998655314a5999850410108599980
  | 1, 9 => 0x1e2069c9818181c2079cd898881a2079cd8889818e679ccccccd183879cc9898a1c3079cc899881a2879cc8889a182079cc88888
  | 1, 10 => 0x1c3079cd999881e2879cd9989a1a2879cd9889a1a2879cd9889a1a2879499801a182079cd988881e2079cd898981e2079cd89898
  | 1, 11 => 0x1e3869c99191a1e3869499111a1e38a31b333321e3869491111a1e382109111121e3879cd9999a1e3079cd999981c3079cd99988
  | 1, 12 => 0x1e3879cd9999a1e3879cd9999a1e3879cd9999a1e38318d999921e3879c99991a1e3879499911a1e3879499911a1e3869c99191a
  | 1, 13 => 0x1e38fbdfbbbba1e387bcf9b9ba1e3879df99bba1e3879cd9999a1e3879cd9999a1e3879cd9999a1e3879cd9999a1e3879cd9999a
  | 1, 14 => 0x1efe79cdddddf1ebc79cddddda1e7a79cddd99f1ef879cdd9d9e1e3e79cd9d9db1ebc79cd99dda1e7a79cd9999f1e38fbdfbbbba
  | 1, 15 => 0xd43e368f9f9e35e3a7fcd9f99bbfbc79ff99ffa9ebc79df99ffabdb411bf99fe03fb879fd99f9a7f7b7ded9999f1efe79cdddddf
  | 2, 0 => 0x2b41c961e001c0241c841e001c02410001400140001c840a000800008001e0000de3e7fcf9f9fbde3e370f1f1f39e3c7bcf9f9fa
  | 2, 1 => 0x54aaa499e1e0304808091e1e00048000014140000008090a0a000e41c9c1e181c23c1c871e061c9275c84fe01fc424bec41e001f
  | 2, 2 => 0x2b41c9f0a0a1c2901c9f0a0a082901c9f0a0a082901c960a0008290149e080808290101200000006c1c8d1e1e1c0e80c9d1e1e18
  | 2, 3 => 0x2f01c9f1a1a182f01c9f1a1a182f0149e1818182d01c9f1a1a082b01c9f1a0a1829c1c9f0e0e0c291fc9f0b4b4b2d81c9f0a1e08
  | 2, 4 => 0x2f81c9f1e1e182d81c9f1e1e082d81c9f1e1e082f41c9f1e1a1c2b41c9f1e0a1c2b41c9f1e0a1c2b41c961e001c2901c9f1e0a08
  | 2, 5 => 0x2fc1c961e141c2fc149e1c1c1c2fc149e1c1c1c2fc14961c141c2fc113274b4b42fc149614141c2fc10121414142fc1c9f1e1e1c
  | 2, 6 => 0x2fc1c9f1e1e1c2fc1c9f1e1e1c2fc1c9f1e1e1c2fc1c9f1e1e1c2fc1c9f1e1e1c2fc181b1e1e142fc1c9e1e1c1c2fc1c961e141c
  | 2, 7 => 0x2fcbc9f1e1e1f2fc1dbf7ebebc2fc1dbf7ebebc2fc1cbf3e3e3c2fc1c9f7e1ebc2fc1c9f1e1e1c2fc1c9f1e1e1c2fc1c9f1e1e1c
  | 2, 8 => 0x7febedf9e1e1f2fdfc9f1f5f5f2fdfc9f1f5f5f2fd5c9f1f5f5c2fcbc9f1f5e1f2fd9c9f1f1f1e2fc7c9f1e5e5d2fd5c9f1e1f5c
  | 2, 9 => 0xefc7873367675afc5cbf3e7e7ce5c786b3e7e656fc3cff1e7e1dbff5c9ffe1ffcafd5c9f7e1ffcbdb481bfe1fe03ff1c9fde1f9c
  | 2, 10 => 0x2fc9f9f1f9e1e2fc9e9f1f1e1e2fc1d9f1f9e1c1e79f9cdf999e1e7979cdd999e1e38f9cdf999a0249f841f801eefc7cff3e7e7d
  | 2, 11 => 0x2d11d9f5b9b882901d9f4a8a881eb8f9ddf9f9a1eb879cdd9d9a1ca0f9dde9e881e38f9ddb9b9a1820f9dca8a8804909095f9f80
  | 2, 12 => 0x3f39e9f9b1b1a3f3979ed9999a3921f9fca8a883921e9f8a0a08392179ec888882fd1d9f5f9f9c2fd1c9f1f1f1c2fc1d9f5e9e9c
  | 2, 13 => 0x3ff9e9f9f1f1e3ff979edd9d9e3ff969e9d1d1e3ff92129515163fe1f9fde9e9c3fe1e9f9e1e1c3fe179edc9c9c3f39f9fdb9b9a
  | 2, 14 => 0x208fa41fe01a39209329fe00000009201fe000000000015400000009200aa0003ff9f9fdf9f9e3ff9f9fdf9f9e3ff9f9fdf9f9e
  | 2, 15 => 0x4001fe41fe0084241fe41ea01c4209fe41ba01a4495fe40ab548424bfe40aa01f4001fe40aa00840012400000000241da41fe01c
  | 3, 0 => 0x424bec41f401f424bec41f401f424b7c41dc01f424b7c41dc01f424b6c41d401f424b249754ab7424b6c415401f424b240154017
  | 3, 1 => 0x424bfe41fe01f424bfe41fe01f424bfe41fe01f424bfe41fe01f424bfe41fe01f424bfe41fe01f424bb601fe017424bfc41fc01f
  | 3, 2 => 0x46df24015555746dffe41ff55f424bfed7feabf424bfed7feabf424bfe53fe23f424bfe47fe0bf424bfe41fe01f424bfe41fe01f
  | 3, 3 => 0xd27ffe4ffe1ffd27f360f5e1f7d27f240954157c25ffe47fe1ffd03eb60ffe1e37b6bff69fe01f7b6b6d695401f46dffe41ff55f
  | 3, 4 => 0x4109285ff9804e4bffc1ff81f464bfec1ff81fe3cffe73fe67fe3cfa63376677e3cf242154457c2cffe53fe67fe1c79633fe665
  | 3, 5 => 0x465bfec5ff99f465bfe41ff11f424bfec5fe89f1e38fbcdff99a1e3879cddd99a1820fbcdfe8881e38fbcdbb99a1820fbccaa888
  | 3, 6 => 0x5e7b2509551175a6bffcdfe89f5a6bff49fe01f5a6b7dcddc89f5e39ffcdbb99a5e397dcd9999a5821ffccaa88858217dcc88888
  | 3, 7 => 0x2901dbf1fea082fc1dbf1ebe1c2901dbf0aaa0804809291ffe005e7bffcdff99f5e7bffcdff99f5e7bff49ff11f5e7b7dcddd99f
  | 3, 8 => 0x6fc1edf1e1e1c6901fff0aaa086901edf0a0a0846cbfed1ffe1f46cbfe41ff41f424bfed1fea1f2fc1dbf1ffe1c2fc1c9f1f5e1c
  | 3, 9 => 0x6fcbfff1ffe1f6fcbff61ff41f6fcbedf1f5e1f6fcb2521554176b4bfff1fea1f6b4bff61fe01f6b4bedf1f4a1f6fc1fff1ebe1c
  | 3, 10 => 0x80000000000007ffbfffdfff9f7ffbedf9f5f1f7ffb7dedddd9f46dbfed5fff9f2fd1dbf5fff9c1eb8fbddfff9a6fcbfff1ffe1f
  | 3, 11 => 0x849400015554080009297feaa084809297ebea084109297bbba084949296abfe0824a9296aaab78000dad6aaaa880009296aaaa0
  | 3, 12 => 0x84949297fffe084949297fffe084949297fffe084949297fffe084949201ff54084948091f5f4084941085dddc08494484155548
  | 3, 13 => 0xbdb401bf55fe0bdb493beabfe086de9297ffff786de00015555786de9297ffff78494dad7fffe884949297fffe084949297fffe0
  | 3, 14 => 0xd6feb69fffff7d4beb69ffffe3d4be360f5f5e3d4be240955543d4b4b69ffffe0d03eb69ebebe3d020b69eaaaa0bdb493bffffe0
  | 3, 15 => 0x8694dad7ffff8e7df96b7ffff7e5d796b7fffe5e5d7863377765e5d7042155545e59596b7fffe0e1c796b6eeee5e10196b6aaaa0
  | 4, 0 => 0x9ea0fbdfebeb89e38fbdfbbbba9e3879cd9999a9820fbdeaaaa8982079cc88888869cfad7ffffa869cb297ffff28e94dbd7ffff8
  | 4, 1 => 0x9ebcfbdfffffa9eb4fbdfffff89cb4fbdffffe89cb4b39ffffe09cb479cddddc89e38fbdfffbba9a28fbdffeaba9eb8fbdffbfba
  | 4, 2 => 0x9ebcfbdfffffa9ebcb39fffff29ebcfbcdffdda9ebcfb49ff55a9ebcf9ddfdfda9ebce9d9f5f5a9ebc79cddddda9ebc210955552
  | 4, 3 => 0x86d5dad7ffffc86d59297ffff49efefbdffffff9ebcfbdfffffa9ebcfbdfffffa9ebcfbdfffffa9ebcfbdfffffa9ebcfbdfffffa
  | 4, 4 => 0xafc1dbf7ffebcab41dbf7feabcafd1dbf7fbfbcafc1dbf7ebebcafc1c9f1e1e1caf11dbf7bbbb8a901dbf6aaaa8a901c9f0a0a08
  | 4, 5 => 0xafd5c9f1f5f5cafd559e5ddddcafd5012155554afd5dbf7ffffcaf95dbf7ffff8ad95dbf7fffe8ad9593b7fffe0ad95c9f1f5f48
  | 4, 6 => 0xafd5dbf7ffffcafd5dbf7ffffcafd5dbf7ffffcafd5dbf7ffffcafd593b7ffff4afd5dbf1fff5cafd5db61ff55cafd5d9f5fdfdc
  | 4, 7 => 0xbffde9f9f5f5ebffd79edddddeb921fbfeaaaa8b921fbfeaaaa8b921fbfeaaaa8afdfdbf7fffffafd5dbf7ffffcafd5dbf7ffffc
  | 4, 8 => 0xc6cbfed7ffebfc65bfed7ffbbfc24bfed7feabfc24bfe41fe01fc001fed6aaaa8bffdfbffffffebffdfbffffffebffdfbffffffe
  | 4, 9 => 0xc6dffed1fff5fc6dffec5ffddfc6dffe41ff55fc6dfecd1f5f5fc6df7cc5ddddfc6df240155557c495fed7fffe8c495b697fffe0
  | 4, 10 => 0xc6dffed7fffffc6dffed7fffffc6dffed7fffffc6dffed7fffffc6dffed7fffffc6dffed7fffffc6dffed7fffffc6dfb697ffff7
  | 4, 11 => 0xf921252800000f921252800000efdffff7fffffefdffff7fffffefdfedf1f5f5fdeffffdffffffdeffffdffffffdeff7dcdddddf
  | 4, 12 => 0xf921fffeaaaa8f921fffeaaaa8f921fffeaaaa8f921fffeaaaa8f921b7beaaaa0f921ff68aa008f921edf8a0a08f9217dec88888
  | 4, 13 => 0xf9e7a73a66665f9e7252844445f93ffffebebebf93f372e1e1e3f93f252814143fdb5fffeabfe8fb6bfffeaaabff921fffeaaaa8
  | 4, 14 => 0xff397ded9999aff39252911112fd31ffffbbba8fd31ffffbbba8fb29ffffbaabafb29ffffbaabaff21ffffabab8f9e7fffeeeeed
  | 4, 15 => 0xffe1edf9e1e1cffe1252941414fda1ffffebea8fda1ffffebea8fb61ffffeaabcfb61ffffeaabcff39ffffbbbbaff39ffffbbbba
  | 5, 0 => 0xfb6bb7bffeab7fb6bff69fe01ffb6b252954017f921fffffeaa8f921fffffeaa8fff9fffffbfbeffe1ffffebebcffe1ffffebebc
  | 5, 1 => 0xfdb5fffffffe8fdb5fffffffe8fdb5b7bffffe0fdb5252955540ffebffffffebfff7bffffffbbffb6bfffffeabffb6bfffffeabf
  | 5, 2 => 0xffff252955557ffff252955557ffffffffffffffffffffffffffffffb7bfffff7ffff252955557fff5ffffffffcffbdffffffffa
  | 5, 3 => 0xffff35addddd7ffff35addddd7ffff7d69dd55fffff6de9d5d5fffffa73b77777ffff372f5f5f7ffff25bf55ff7ffff6d695555f
  | 5, 4 => 0xfffffdfdfdfdfffffedf9f5f5fffffedf9f5f5fffffa5b9f5f57ffffa5b9f5f57ffffed69f555fffff7dedddddfffff7dedddddf
  | 5, 5 => 0xffffb7bfffff7ffffb7bfffff7fffffff9fff5fffffffedffddfffffff69ff55fffffff69ff55fffffb729ff557ffffb729ff557
  | 5, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 696 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wjoin_576_696 : ∀ i, 576 ≤ i → i < 696 → wireDOK i = true := range_split wjoin_576_672 wcheck_672
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_696 : ∀ i, 384 ≤ i → i < 696 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_696
private theorem wjoin_0_696 : ∀ i, 0 ≤ i → i < 696 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_696
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 696 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_696 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 696 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 9 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 10 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 170 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 170 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 170 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 170 → Z 5 i = true := z5_m2_0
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
private theorem z6_c56 : span (Z 6) 1 1792 = true := by decide +kernel
private theorem z6_b56 : ∀ i, 1792 ≤ i → i < 1793 → Z 6 i = true := span_ok z6_c56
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
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1793 → Z 6 i = true := range_split z6_m2_6 z6_b56
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1793 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1793 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1793 → Z 6 i = true := z6_m5_0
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
private theorem z7_c32 : span (Z 7) 11 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1035 → Z 7 i = true := span_ok z7_c32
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
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1035 → Z 7 i = true := range_split z7_m4_0 z7_b32
private theorem z7 : ∀ i, 0 ≤ i → i < 1035 → Z 7 i = true := z7_m5_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462534299942912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462534299942912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462534299942912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112596__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (23 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (23 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112596__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446462534299942912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446462534299942912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112596__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112596__k11

theorem PEqualNP.Outside.V_meta_112596__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435502748416870340497917345792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112596__k11.Seven.upper, PEqualNP.Outside.V_meta_112596__k11.Seven.lower⟩
