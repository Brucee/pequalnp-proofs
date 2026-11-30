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

namespace PEqualNP.Outside.V_meta_112962__k11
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
def goal_63 : Nat := 0xfff0ee00ec000000fff0ee00ec000000fff0ee00ec000000fff0ee00ec000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 26), (19, 27), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (33, 41), (34, 42), (35, 43), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 44, 44, 44, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [41, 26, 42, 27, 43, 29, 45, 30, 46, 31, 47, 26, 27, 52, 29, 53, 30, 54, 31, 55, 26, 56, 27, 29, 57, 29, 30, 60, 41, 42, 43, 52, 45, 53, 46, 54, 47, 55, 41, 42, 56, 45, 46, 60, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48499024079416, 25508232895796, 16592116394269, 48486359244073, 16600789562394, 27587434002461, 48443409308969, 56294993701162, 16660565734442, 25353933826333, 27552637397290, 30894441376029, 48598212680248, 25477999372596, 25397000673833, 16711971121690, 27608908835101, 27677022825016, 56182854988826, 30954082871604, 16592200542490, 27587316820506, 27587433998621, 27587433339421, 16557353350186, 56294993704986, 56195741395256, 42945800116788, 16592200542746, 30851491965210, 31005790251316, 56174298609716, 48443794463274, 42988716956201]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 16
  | 5 => 235
  | 6 => 1616
  | 7 => 993
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x565b49de35fd132d1477d260
  | 4, 0 => 0xfc1830ddd328f179d129cb3fbd124205afa48a72a50273cb8982e6ea7e0199836fa7fdf3603ea1253a8992a82f521f8c1d9d71aa1b9dd3041755b65d0eb0eaad
  | 5, 0 => 0x4907c44748ea7d82484e728147b9567b460bd1c6460b0144451264d94388cef3411a0cb24100194c402f2bdd3fadcfbb3f633d0d3ec5cf393e400e993ddb701d3dc192583d6a6bde3c753dcd3b45ff9239e29379397336b43958205137bc82533298c17d31cb3db930380ba02fb81f222f3e5f6e2cfb28482c5386cc296fc96f28e1468627d740212726855e24ab8dd121394d8b210111c11fcacef91f44884e1f139f521c22d4f618358ffc13b4ee0b109815c21069aadd0f582fd00f086b320f04e9c00ea7aed70ea0eb660e7033040c0a7b0609c1d96308a8e1a4072652cb067fab54062a347b0524cb04036071b10300865902512b980208b0e30035837b
  | 5, 1 => 0x8ca2d2488c740f328c569e9c8b7e92488a88da65897f6c0e8743752185da908d854bb0b084e72c9a8484d49d83b4968283ac1cfc7ff22ac07f1313787e3297927dd60b4b7bba89477aed95b07957b42877607d8e771015177659f05b75b5794275911177754c60f37477ff10720be4a770c2a7a16e77f8596b2783fd6a8d051467fa2b4166da3d7565d6d855644120676397e6a162531cc8604faedf5fd9e9c25f32447a5e56b7345e4831d25d8ce0b05d18df8a5c37d74459f2b0ab586c3cba584b46a957bccbeb5784c4c2571d793c53eda0a653bf852251936d7f515079bc50d8cf014ffaa5d14fdccbc74f29cdb14e2ffd0d4d37bef24b26f71a4b13b9b6
  | 5, 2 => 0xda5b5f52da0f83d0d981d6eed92b1b4dd7f88535d769ce4bd75bc975d2ce7cbad0785eedd06f0a93cf4401c3ce208c75cbd4ce09cbc8e274ca18c020c916fdd0c7bceb90c683540bc6324e4dc50eb80fc3158424c2b41934c23c8c8cc222749dbc506f0ebbe8fadfbae34e59ba932028ba2a437bb6c8b4d2b2f81ebfb2df5691b25af38cb1fa4afcb10b664fb0b68054afce96d3af500badab732be0ab28af20aa012ffaa9f9f332a98ef346a905a175a84ab352a6d9d995a596b292a4cf89fca258fe63a1ae29a1a15a59d5a0a58d469f57a8699e950eb49abadc5f9a4eeff797c098179791161b93fb258a91c771ac90865abf90189f1c8e26822c8d278fcb
  | 5, 3 => 0xff0ebcb8fe869f60fe7f6d0cfe762c60fde59967fd8e2bdefcbe428afc140215fb45c960fb38127af96e47a9f8ec5544f7e9dc5bf75d1342f6efb094f6bb4aaaf41d83eaf2f2f485f2f2dc26f23f14b1ee7d3de4ed5a0ed6ed1baa99ec7da4fbeb8abd9deb16a4b7ea180cd2ea0e9618e8ca9a68e7fa26e9e7fa00c7e727e803e549ff83e4ca4972e1528627e10b2909df442360df291f65dea84640de6daadfdd4c17a7dd02171adbaf8448
  | 6, 0 => 0xc80e6530c62bb2f0c5bd8530c1b642b0bed97cd0bcaffed0b9a8fd50b9362a20b845d9d0ad0faae0aa8196609e90e4e09dde17509d6c3810989a6b008d010fd08cea7750889bb03087ac7bd0846951a0838a80e07b143520767284d076544d3073d06f20712e10a06fdbd9306fc084b06aa83e806a0f18c069cd6c3068c446b06859ddc0649d2be0625450a0578b830055c00da05486a85053de0eb049fc885049ea066047f78e8045dd3cc041ed5b40411e61803fd101d038c2915033acba00337e1d2032c26c10300d051024b661801d1a7a201cfc98501b0da2c015e878b011524d300d2cec2009a58ef008406df0083fc0b00668cc1001cd4df00094a57
  | 6, 1 => 0x1423a6521388ab8e137b0452135ab4b51357029e1344b59b134288d01300680312f56ad912d776c112a2e18d127fcc1a125720661252992811ce2b67119f2608117ebc7c117c6c9f116e9047116d304411647fb01112772f10e3b43c10e1b16d10cd113010b4450410b0d6d4108d6dfb107ccc2b105be58b10583fa8103ea6181031b3fe10306e6210130d2d0fc6c43a0f6b3a320f4cb4460f25242b0f1fda390f1d4f220f1a6ba10ec97f570eabf9e60ea401460e7aff9d0e62efad0e38b01a0dff27980dfb1ccd0df2cfda0de3c6b80ddbb0630dd920b80dbcba830d8980780d5c01c70d4d0ee80cfb57fe0ce5d9e60ce0e7820ce094770cb26ec30c953649
  | 6, 2 => 0x2092961320232cb22012dee11ffca32d1fcdac661f87832b1f8163731f0cefcb1ef4fbe41eb7d2601e852f501df86c171d7f3d131d5b138f1cd10b831ca879d21c67ad571c4fd5821b722db31b551c961b2e92191af80ab71acb740e1ab036231a9d63d41a2f42de19f39cb519e5e27619c2bfe6198ff6561980145719648f75195fc4ba194b89451939724f1933589d190f85b218ff53d018f7901a18a57000185c3dff183566f618206c8b17febdff17f3474717e82fef17b577ad17a4fc3a1756038a173201d6172940b416c82cb916c5481d15e7266115c7d8c515ad4233159eeed115231f5a151f003d14b67c2e14800fa2145a67be143d2f4414390a69
  | 6, 3 => 0x291d7b1629136dc0290b4a5328e4717228be973528788d36287524372874d9422860e3f22857ee9b28525c1a2851eac92822d4a22811853827e052b627bad7dc279d17c22775a561277174222761067a274262f92710a2c3270e321a270769b426c1dae026b7adad269cf27d269a6d5e2686b2d4265f084e264d853d262c23dc2583c122254d6443254cb41f250324b124d092db2466fb8023f7ce7d23df3e7a23b7c92e23844d1823714564235c62ab2335a38b2332c8b52312e30e22fc112422f4695d22e375f822cbf1f5227d7602227b16532253b8b02251ff682247313b221dc49d21c625b8215bed4a21394d8b211f63f420f75b5a20cce047209e212c
  | 6, 4 => 0x333277b3332e550832a9bdff32931cd832912a4d323992ed321213ce31e8c3f631cb3db9315a4b08312ed1bd30d6747630cbe07c30acd89e3098a7a13082e2d3306914e6305a5ddd3058c065302c86de3020e826300c4c0b300587042fbb95322f7dafa62f1eca322eb89bbe2e82d8542e81f2c72e63948d2e5ce8c32e4760012e0d17b62d7c113b2d512e302d15b2c82d0276a82cd4fb9f2c788bd62c6fcbe02c224c902c1706cb2bdc6d1a2bb941c02ba593ef2b8e800e2b64ec662b2d316e2b0ee77d2ae931522ae09e972add9c862ad2fc432abb28ac2aa7d91c2a846c5d2a6c60c92a5e4fbe29e98c4a29b13d062986c81e2984604729789fa1293ab390
  | 6, 5 => 0x3c8d77623c88317d3c55f1333c332b0f3c144d0b3c0eb80e3b97efe33b53c7a33b41d6ae3b2fc5ef3b2b8c203ae911df3ae7d0a73ae393553aba668c3a8d9b7c3a69de393a588f6b3a3ec4f93a09c78839efcfc439d94ba639d5d0ac3973bf4d3958205139084ce838f2d42038d81a4f3882791f3873d97738388ff1381b16713812bc173800b96037e68620377d3aa7376c311f3750150f3738c8fc372947ae370d76eb36c423cd36a75b3736a6617a367d90333604e1be3604983b35bd60913588ec56356243c934ecdbd434cd8b4b34bcb3e0348b32143460a2d13459a9a434493f0b34477e9433cadee933ca458b33ac13d833a554dc3399ddb33334e2be
  | 6, 6 => 0x475a26c446c276fb468818e74681c86745f6acbe45cf542245c0774645bf80f7457ce9e8455665ca44bc1bd744a77b0d44920245445a1ada444ca6ac43f18ef843d99d0543ae7f024398e79043473dc042ea2c6742cfde72428fc9a241d0b38c41889975417553e041676f024158d7a8411f39114114ea4140e7b5f640e4399240b045e340af2504407f84da40396bb4402a721a40174a3b3fd37fca3fbde8583f8e7f1b3f7dbf8b3f72ef1b3f6dc2573f658c073f64bba13f4d2ac13f0f2d2f3ee6ac603e9565c43e8f91103e34a48a3e3495853e2197f13e1787fc3e13f52c3d6a6bde3d5525143d0964093d03a79b3ce31c9c3c9b23ae3c998df33c9377be
  | 6, 7 => 0x50e67cac50222280501631724fe6b6ea4fbf89bc4fbb12c84fa8ae874f8b81b04f88cae04f6cd6a04f05ade74ee6f56b4ebb874b4eac93ee4eac6dd34ea3d3374e87b7754e24dc4f4def34be4ddd40bb4da210a14d54c2514d5425494d4ed8184d4e38404d0522bd4cf673834ce105324cc978274c90df3d4c7b15114c4f74084c4210494c0777b84b9a13a24b61e6314b3cfb964b367c5a4b3556a24b0e66dc4ae52d904ab4e4e64a57cd4b4a1d127b49d4a19249aa6efd4979c3194957e92049363034491b744b490a157348ee2f9648e048ae48dc2ce348d5c2c748cbcb9048bce33c48aa915d486b64bf483abf194827a5e44771761f4768e3644760095c
  | 6, 8 => 0x5c2041e55bfcaf825bd17a025ba5a9e45b8cab0a5b67748b5b4351e75b2aafd55b1c856a5b0b3b045abdb0d15a9fccc95a884db65a82c9205a4a35135a3ab9d0598f40cb597fed66595b33e45951222e5918e547591381dd58e8966058c3bd3f58b8db0a584542ad57f8396757981f09577015745722f9d856d28a0656cf1f1955b4877655972db9550abdec54da633554d31b0054c1c6e2548d40e6546fa0ed5448f6175415a57f53ea0d6b53d9e8455390ede55376ecdb5346aa805322a59852f41fe152e5fe1d52b65fd7529fba645290449e52809c6d51d9883e51b6349851b33ae9519647f4518c9852515267f8512bf9e7511376e15110d04451042cd0
  | 6, 9 => 0x65bdfac265acf12965ab9cb06581a1616564cbee64cf1649649790ec648dba39645c31c964452b846403955063cc1f8063b5c28c63a95cdc63a4a87d6370b3346354f8426343286f633f0da663289ee8630b7bff62d7517862c47e6562ac4624629329dd629186a06286d7616269df1162697a54624a9f34624a6bf46220f53261ce29be61a7cc3b6176eefd615ffae8614757af613739c661313ef8612fbfda61104d2d60cd62da6082ca4b605f4d41604a91e86023d3335ff46bb55ff120485fd17b735fce5da45fb8f8545fb4ab965f8855d85f634dc05f32447a5f23304a5f052f675df0df425d9d2f0e5c7be4695c7b13fb5c6f92b05c5f6f745c22b63d
  | 6, 10 => 0x70a9658b7094df4c707b7d7b70778bd670744668704b952570127593700c30a96fde726c6fbb97076fa29ee66f8e87076f8047b06f6bc4636eaeb2f66e7331916e67fb316e3f9ba66de0e53a6dc9b71d6d55ad396d00d8ee6cfd091c6c6352d66c35b3346c2c1ea26c1f7fc56c0cf96f6c08eb346bdd55766bc4638e6bab8e4b6b748c796b6be00d6b564fc86b324e146b1075ae6aa59c146a937e0a6a8234f66a77798b6a63ebac6a5b304c6a5b179069d1a486697a9e47695fe4d2692d3cc66912686068d384806814ae6b679aee0e6796aba9674d107e671e27a7671a0cde670b46bb66ef3cf966e7f08066ccc7c466801858667b598a6659dae16632b3ca
  | 6, 11 => 0x7beb928d7b10ef017aecbf2a7acce3327ac8604c7aa70e2c7a9eb5eb7a808d847a57248f7a52c6e97a2ddffc79fd4a7279dcfad579baccb2796ccba47928344578eaae9c788e6d497884f44f7872e56177c33c6177a4ca3777866b67776f8041775caee97730f7cf76f8f5e076e3448f76178598760ff42c7601fb9d75f1962675ea0aa775c150cf75b1bfe575812e5275538bfe74fd45bd749da263749bc67a73aa2f2d73854e71737d9e1e737be1037358a8ea733edaf173206751729c434e7287fa77727fe44a7241769a722597be7206a3bd7202062f71dac97b71c4d2a971642a39715b5fcd7152866a713e117a70e8ab1970caec6670c7178770be493a
  | 6, 12 => 0x8587a68e857160bf855bc94d854bb0b08529e94a851a632984f91ec584eb2ff984d4a58184c50b8584bd147584b6e1fc84a4658f8478f1b3846abfbb8459391a83dbee6383cd53da83bd106a83b2c971839bcb6a8365d59b833ea177833ccb08832abff283013f3182e5648582b8e7fc8285f21b8283249282435bd38211a6ce81f8d22381f7e2f181ebdfc581e036f7818f83b5818c4e238115ff0681029ce380cad57e80bfad44809fa5f5808bda1d802683fb7faddf877f8d50a47f734cb77f4fc0ba7f4005a57ee97d907e9d8cbd7e685c9b7e3297927dc90b447da64c047d92c6597d81f04f7d36d36a7d08a3037c696c817c2ed1787c2dbbf57c0129ff
  | 6, 13 => 0x8e03bf888dd4abe98dc9aa2c8d5331338d4ed89d8d4421008d2f9f898cd781548c66b7398c52d0778c517fb18c22ca0a8c1fe6898bcca44d8b82b3a98b754cd58b1bebc08b0dc3298af03ffe8ae92c2b8a71e7b58a61ad658a0d662289bdc50d89b7e9ab899ab13189882ff289867d52896921c88931e2d48921a23c88f8e66888c4ab6288a54dd588a00abd8884cad28881214688747dc688659a43885bc454885142da884b63138847cad2882bd4088804cf5a87d5f9cb87cd5cdf87c9e39987bb5834878245b7875f26c0875c9fc48759805b86ee53f286dc3e69868d7686864adbad863550b885d58be585c92b7c85bfb1f985a6dfa2859f625c85972e5d
  | 6, 14 => 0x96f310ff96ea78a596cdb80d969c488a969ade58965db8e5960467d69601fc7395efeff195e80839958ca197957a51329569885d9567adae94f42ed794e88503949861fc9485ad559469188794649efa94627244945f04c8945ed84394052517938e4bc9938889679387f31393733b5993566aa3930eec5892e3794a92c49f5a92aa26149295b2029271bf46924c5854923b4d439209a66091c45f6691b55f1d91a67efe919859b691917176915fe2a69156398191519d729144d80e913376dd90dff35d90df4fc790958dd790926b66906b762e90583bbe904d46d08fdcf1a98fc3eaba8fbe43908f8e1b0a8ef934e88eed27798ebfe1518e37e3998e24b6c4
  | 6, 15 => 0xa074ef02a067309aa05598a7a03b1e739f90bdbe9f900f289f5933989f28829d9eb5cfe19e7a808a9e687bc49e2917319e14409d9dfb0e8b9dd25b2f9d97e8ec9d8c520f9d58355e9d224a2d9d131f669d07c8ca9cee21cd9ce920829cd3274e9ccb56669cb8dc0a9c86de5b9c79a0d59c64f7779c3e1d799c2f7d309c2513509bbd4d489bbb9c5d9b6f75cd9b3834b99b2fec0e9afe639e9afc267b9ac5b71a9ab61b029a9475c89a6f9d909a5088a29a2c86ee9a0a351c99f75bf799be2ee299a07041996f2f4d9955506a994e77f99941429c993d5a919906888798fb09d698f8281698c2252c98636bbf98594b84979933ce9758a7fa972b49bc970ee745
  | 6, 16 => 0xaa0b27dba9f65c2ca9f38682a994c2b6a98cfa04a93f0c6fa927c778a903b9cba8dcee9ba8b72938a8b44da7a8860ce2a8525b18a84945e2a84056b2a7ff474ca7af5e17a7876473a76714d6a74832bda7413c57a728840ba720c412a6ff89a4a6f02346a6e9f232a6d91a4fa69c0578a695aaefa68fadf3a656e7c3a6411feca6402e78a60e9a5ba5cab584a5c3252ea54cc840a53c8a08a52d92a2a4afc1c5a4234eb8a413ad02a401f93fa3aee80da34e9104a343322fa3176ec8a30fd076a2f6125ca2aa8fb7a2875fbea258083ca252df2ba22c71e4a210f606a1f8819da1d60dc3a1c2be33a18745e0a1550e8fa137312ea1172848a107b81fa0fd4965
  | 6, 17 => 0xb4a9ac4fb47a33c7b4124c57b3c594f3b3b8172cb387f3c4b3487eb5b2f9fbd7b2e55436b2cad819b2b2d4fab27834beb20295ffb1d54ba3b1d32cc2b1b57d4eb1b320d6b1acf4cfb190acfcb18b9d34b17f4a1cb17d5d6cb141e519b0c28d96b0b4d9f3b0afbbb6b09f589bb0819fafb075012cb04bb348b04949e8b043c4f8b01037e0aff446e2afe99897afe7dc87afdeaf70afb9216aaeffabe2ae2ec3cbae1a46bfae1a0d34ade3b66aadd15b64adc40645adb5adc4ad98754aad7dd02fad5e3b4dad1ea32cacf202e9acc45963acb904a5ac9ed1a0ac7324b9ac5a5676ac54ac7fab6263abab455871ab453771aacf6b57aabbbd70aa594d6daa4d5cca
  | 6, 18 => 0xbea96116bea02e3bbe6fb95abe4b7f02be251f1ebe1a6529bde87088bdd1f6bdbdcb9d46bd84ffc2bd531483bd1e8435bcda1c8bbca2df68bc97ceffbc61c022bc526b07bc42098bbbca9038bb77577ebb678bc3bb51b41dbb364f96bb1e73e5bb1d02e4bace3b01bacac682baca3eaaba4012e6ba3f65f1ba07fc03b9e573e4b9e46027b9cb3344b938a5f7b9255667b923ab8cb8d98466b8391510b7ed4b8fb7e9bb8ab7cc6bbeb7b29f24b7931664b74203acb709cdf7b6ee64e1b6d8cd6fb6d032a5b62a24beb62a1246b5dd9537b5a724e5b58fea87b58baf65b587f407b57af67cb55da6bfb53933beb51e74c3b5069cafb5058be7b4fdb552b4de47ee
  | 6, 19 => 0xc9dcccb0c8fd91fbc8f9af64c8f46d55c8d6c0e0c8ce6585c8c0ee98c861adecc83637e1c8214645c813e1c4c7f3b449c7c519e1c7af3e81c7abe21cc74b3492c719b06ec6f8458ac6afe9e5c6a9041ac6936ca8c683540bc60715a0c606effbc5ebaa19c5e4b17fc5de68a4c59c8622c5938cacc56ca22bc55143dec4fb0d7ec4f8b4ddc4bce472c4573584c444b9b7c438e28cc413ad8fc386462ec3557debc3407bd0c3141773c2d4eaadc2c4fbdfc26d7433c20278d9c1e80be1c1d02f57c1d01f48c18feadcc183ea12c14a5b8ec1161de2c0d0eb67c094a830c084a274c07d2ccfc0365962c003e921bfd040cabf3f03b7bf176e63bf0941aabee9fca7
  | 6, 20 => 0xd3fa6733d3ca4879d3bb1c89d3a45890d3988779d38a77c7d35fd4bed3588eacd33abe1bd3011eefd2ec02f7d2ca23f7d2b9bc7bd2a19f05d24421bfd1d895e8d1cf1f7dd1773c20d15bff66d15bca1bd123383dd0fec72ed08b30cbd069b8bfd04f4769cff0f89bcfe7f674cfdad3d4cfd0f3e5cf9add52cf6027c4cf3a8480ce88e505ce50fd15ce1e4839ce18f1c9ce05a239cdfd96b0cdb29d5acdab73f5cd7e04c3cd6f5d7ccc8e45c8cc5fb16fcc5a1f5acc526e38cc30f845cbf93cb1cbec7053cb6d6a53cb5c7530cb222afccaf4afa6caaf2155caa25201ca8ab1a8ca776412ca6bfb37ca6b1780ca3df291ca30b0e2ca10f85cca0f04f8ca0e8954
  | 6, 21 => 0xdf572927df3e982ddf1ac6fddf0a453fdea24debde7bc926de711e67de32a814de29729cddb835e9dd9afd6fdd3e289edd2e1100dca9a128dc8c2deedc68c8a8dc67e647dc0f5572dbeb0fa8db90da7ddb70220adb6c606cdb58270dda80909dda76c366da5e0d86da59f2bdda0b8be9d9fc28ebd9f7de8ad9db5950d9c9a431d99b76ead99265b2d953e58ed9022a6ad8f0a8fbd8af0c8ed88dc970d8876c2bd8220052d8131fa4d801cf71d7f74064d7ecf578d7af302cd7a547b1d798f196d7884408d775e161d7485db5d72b0c30d70c055fd6e942bbd6c76f17d694bbb3d6871de9d643a811d62dfe99d6169237d539e455d48eede0d447011ad43ff8a4
  | 6, 22 => 0xe93b2e1ce9216a9be908ee1ce8f04a77e8ee5800e8e2d05ee8dab305e8715a10e83d2b9ce7aa6fc9e79aac61e788c630e6ea7e86e6c6a498e6c2bff8e6bd83fde6a3e1f4e689cb6ce6742d63e632b7aee5d8ff68e5bf5f27e5aaba0ee59f57d4e598f35be58a3785e572c578e5662c21e5602ee4e55cd9d3e546899ce51d3065e51b7a4ae507d126e4d0671ae4c5bc9de4c491f1e4bf48f6e4995840e4953cd9e438f67fe37aaf6be3451700e33148e7e328426ce3120e08e2b37d6ce28233c5e257233ae224c528e21c3aa4e1fe0030e1ed99ffe1a55fc4e19ee6d7e1933521e1446d3ee11ef245e1091038e0e62142e0b4b003e07e4a0cdfb2d70adf7dd139
  | 6, 23 => 0xf48d1ed8f45bbec9f43b6ab1f4289207f365d986f3521ca4f2ef1263f2d60a2cf1d2a76df1c0a5baf1bc8af1f1ba14d8f19d343af16f0b5cf15b797df14485cff118a607f0d3738cf0b170f8f0afaa15f0872a99f054d6b3f04cd8f9f0354225efeea7d8efd04255ef924ed6ef492c0bef46f182ef37de27ef370ff6ef324156eef273bfeee96a41ee8adc09ee4bdaefee086729edd0674eedbc2da0edaed38ded559ca8ed1ce0b4ed0d0df3ecf0a546ece3ed54ecd78c36ecd5745bec793d68ec696376ebf5631aebdf7222eba47f2aeb735b7feb6d7619eb673edeeb44d4bdeaed0ffbeaadadfeea58f01aea18acbfea1491f6e9f56816e9eff5dce9554fb3
  | 6, 24 => 0xfe1b79eefe1216f5fe0fd99afe08e54afdff2131fd49d960fd37faa6fd2716bcfd1cb711fcffee83fcf7cf8afcd77fedfc7258b5fc1fc46bfc194883fbeef878fbee2455fbdff09cfbb59d09fbb00253fba30bcafb7326b3fb2e700afb0dd281fb095909faff73f6fad59096fac1ce00fab7042cfa970b5efa876b37fa407ab6fa1c2448fa16c0def9ecece6f9c84bc8f971c79ef95d7ec7f90cc2cef8e35ce1f8ce71c0f884ccacf87bb36af81669e9f80e7297f7f7cad5f7de6ad3f7a6b9a4f777e805f72fdda0f719df12f6d32e34f6cbef38f6ac6bfff6846db8f67a6a7ff6782336f66aa5d1f5d240b5f58341b2f55a79e4f50128d5f4fd95a3f4e4012d
  | 6, 25 => 0xffe65423ffcdf4f6ffcd5bcdffc422c2ffacf1c7ff9fc3d0ff7150baff63f199ff62afe9ff549f7cff24a6dafe99efbdfe94fe9dfe858f6efe2cbfc3fe201c31
  | 7, 0 => 0x10472cc6103ea6180f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d038da00cfc97570cdc55ab0cb26ec30c9536490c6db15d0c5108db0c1f0e000bbdcae60b9a8fd50b8506bb0ab417a50a8102840a4423ee0a37662809d6c381092efea20916179c090f95ba08a9cc26089f33cb0889bb03086460ee07fa652907ca88f7072cc77206fc084b06edc883068b8800065f23a30625450a05fd5b980580a2f7053de0eb05165154050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503df9881030a85b5027df79d024753ff01f8b0d30143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee0096d21400276699
  | 7, 1 => 0x20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fcdac661face0891f8163731f2268931e268b4a1e013d7f1dfb4ab11dc4750a1d96888e1d919b581d51ade61ca116c71c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d5019562f5f18fbccf418cba8c418723762183566f618195e9a180c4f2216be2ba416a993be16a849611660a9ab14ba503714b33fef148099ea145da40e145a67be1426c87513bcccb013b45aae137a88fd1318f67212f56ad912718a3412518a1a11f189ee11cf33d111bc967a11806bee1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627
  | 7, 2 => 0x2c7a8afd2c6225072c224c902bf829422be3a8ff2b832bec2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a7002102a0ab14829c0cf4729a703d029999734293ab39029392346290b4a5328f9ea3a28d748e828bd10b528b66c2d28a752cd286c676f2844556e280f9e2127f476ae27bd9fd72783a8672777f9d22710a2c326e9630d26e78aef26c4925a269d98d625f1c52f2527789824fc49b024de895924d092db2458c7552452cdc42427675d241d4e53241544ca23f7ce7d233e2fb22335a38b22847708226410042208833d21bd913e216e0155216351582151742e20cce04720c46e7420bdcc172061d50f
  | 7, 3 => 0x3e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3c332b0f3bca0a203bb48dc83b77dcfe3b4b41b53b2b78583ae7d0a73aca590b3a8d9b7c3920297239084ce83907abd038ed936338d81a4f3882791f3800e7bd37f376e3379f1bc63747a33c3728610b3726a6e33686c9cc35f3c47c35ee7aef35a0434c35847f2a3542839334ee3c503499b06f348b321433cfe40333c0338b33ab47e93399ddb33380075e337bd49d32d852ca328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dfc90ef2da2f9af2d15b2c82cec9af4
  | 7, 4 => 0x4c2c42b44c06b8254bc5b85b4bbb63f04b22cbbf4b0e66dc4a5318cb4a3cd3554a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c4913bc09490ff18948f3301948dff8e748509f2348476cbe47fb653f47cd49bb47b89e9c479702754769b008470a126f46e268c946aad186468a39f0467a579345dd327745bf80f7455ae285453eb0fa45315ed044f5657844a77b0d443626984421c37643839dd5437ad2c44318d0d442fdbfc542d7453842401eb9422a5d5741d1bbf641b38e97416bc30e4114ea4140cf7f42405b2760404afab33faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43eba49d63e3740d13e325e97
  | 7, 5 => 0x5c93f7045c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfcaf825bfab1675bde174d5b1c856a5acdc93c5ac0007d5a9fccc95a2630c359fe078c598f40cb598009fc593dff4f58f343c758c48c98584e7c4657eef7d65795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0054ba75995473ca4553d9c15753cb1d3b53c9293d539eb8de51f3fa1b51940cc75153fc53513ad299511376e150ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4ff8981e4fed32064ec2265e4ea184244e0075444def34be4d94237d4d02db804cf333df4ce293504cd677234cd50d014c7f6798
  | 7, 6 => 0x6e86f1a16e67fb316d2c97716c6028536c35b3346c1b06786bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697698ccbd569312ed568d38480689d6acd6833eab1674fca3a673dd816672bcafc668268046645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea6520e9146503916164de2bae648dba3964452b846424cfef6403955063e804d862ec02f962c48a1a62bc7e726222d9da61e3275261ae9954613ba461613564c160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ea5d7675e3d3ec55e099f4d5df407db5ddef85f5d3fcaab5d1606c25cf912485c9d3289
  | 7, 7 => 0x7ed86a567ec4ae837ebdc4967e584d187d81f04f7d7db69f7d4d035b7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157baac2f97ba446cd7b3afd9f7b301d977b10ef017aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778247a4177c869c377a4d5ec7778a69a7733446677161f997634d98b762b060775a50a60758f9198754f335c753e177d74cbf73073c9d6b4739a6d777333f1ae73206751724ed3ca7241769a7220167d720dae277202970771c040997189da48717442d67147ddb070caec66709395f47051442e704d82d86fde726c6f5bd5f76f2c12466f1dcb1d
  | 7, 8 => 0x922d4f2d9224dfdb91a67efe9167163a904ea41b9016d4c2900c538b8fcdd41e8f8d1c798f68ffbf8e2d73338dc45a808d8a8fee8d69d10f8cc4b79b8ca504ad8c60d3658c2ce74c8c2983ba8c283f288b754cd58b5ee6068b5e8acf8af4ea418a778e518a61ad658a0d662289fb9d2b89b7e9ab899b077d898ed1d7896d46be88a54dd5884a1a7e87f62e2887f4901c87b401de871cce6686e89b8e86c24e33868fea9e8654e00085a4aeb3856bdd258533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983af4c9683673d73831d3b798285997581e3a36a81e036f781c9af7b8115ff06804e352d800c08e37fb4639d
  | 7, 9 => 0xa1e21acea1e0e7dda1781f09a1537116a13c7f5ea0f1c4f4a05598a79fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9cddf7a59cd679fa9cc9eb919cb62c479c71b1e49c172ec79be0d8e19ba29a059b2fec0e9afd85b69ae74bf49ab8b7ce9a8478e99a5088a29a2c86ee9a14481b99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698c0fff4983672d697b44c86978f8c239716e5d696d76d9f96d169f596a2744c95fd810195efeff1957a513295267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c893dd017f93d864889387f31393566aa39329d65f9306df01929ce33c9239bfcd
  | 7, 10 => 0xb3f83c3eb379c6fbb3573cd9b32ec8b4b2601deab20d9da0b1b320d6b190acfcb17e4e9cb17d5d6cb1679528b151fdb6b141e519b0e18d4fb0d55eebb01eb719b01037e0afa94676af969bdaaed44ea8aec04cbbae9f33ceae7dab5fade3b66aadbee75dadb5adc4acfc9db3acfa5fb3acc109e7ac724a76abd1ce00abadfb45aba19132ab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa0b27dba9a272cca98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea6efb4ada68f712fa66b02e7a656e7c3a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1e
  | 7, 11 => 0xc3f5a761c3c4d2fec3b49a7ac39557abc32c5e84c3281db1c3210f03c26d7433c2605d6dc25502c8c216fef1c200fca8c1c7ad75c18feadcc18aba8dc13b59b7c11f18b5c0913df2c0804dacc003e921bfbcc91cbf982cf8bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd87199fbd531483bd27e8bbbd1e4c92bd158983bcd099bebca54e74bc97c672bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6ba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b665dce9b5caf07ab566e058b511a1d5b4fc0d5cb4b799afb43a8cbdb4368c92
  | 7, 12 => 0xd4823c91d3c8b82fd392c3c9d37a265ed3460116d29d4c98d27b6f78d1fce127d1f178f1d1c02167d1b47341d14559c6d0fa61ccd0bfbff8d04f4769cff0f89bcfcea77fcfab6502cf14380cced8a4abcec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccd974070cc743a09cc526e38cc42b533cc35c40ccc3398d0cba5222acb54035dcb222afccafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca33a57dc9b9ab2ec927175ac9202378c880bef6c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6a9041ac6a6a991c6936ca8c5e4b17fc5dfd410c5c1d921c5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6
  | 7, 13 => 0xe5627e90e4bbaa12e47e11c5e4716d0fe3b8f07de34b1fe9e3451700e334c597e27d7739e26f020fe26bf825e1933521e16a1d4de15485dbe1470e65e1077c27df1ac6fddeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbcd980cdbacb6aadbab524fdb70b12adb4f75d6db399693dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d979959dd93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed6814e29d62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232d5067746d4d32304d4a036c4
  | 7, 14 => 0xf6a2d07af69b10b1f6782336f672b767f62e76c6f5ef3d0af50128d5f500897ef48b452bf4662174f43dba5df42f49e8f365d986f2efe03bf2bf0bd8f2b3260af2aa8548f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf0a05725f050fcfcf03b6c13f002dfd9efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8ec8750edebfb57f7eae4bbcbeaddbe6feadcbe92ea4becf7ea18acbfea1491f6e9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee6cbbc2ce6c6a498e6a3e1f4e65e2186e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e56514f8
  | 7, 15 => 0xfffb26d5ffc22430ffbd0a64ff7b92f2ff63f199fe6ceccffda0718afd53b015fcf7cf8afce52379fcd77fedfc4243fafc3620f5fbdf5e92fbd1083dfbb216adfb75c936fb579f69fa9f5b04fa8d6fedfa42ca62fa0265aef9ce9059f9bc3353f9b7fa5ff978b0ddf91bc0fbf8e49492f8d00aecf7f7cad5f7d55f41f78bea83f76d0a1a
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb29b2fec0e94c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffff000000000000fff0fff000000000ff00ff00
  | 0, 2 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000555500003333333333330000333300003333
  | 0, 3 => 0xffffffff00000000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff000000000000fff00000fff00000ff000000ff000000f0f00000f0f0
  | 0, 4 => 0xaa00aa00aa00aa00550055005500550033003300330033000fffff000fffff000f000fffffffff000f000f0f0f0f0f000f000f000f000f0000ffffffffffff
  | 0, 5 => 0xff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cc00cc00cc00cc
  | 0, 6 => 0x5050505050505050333033303330333030f030f030f030f030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff00
  | 0, 7 => 0xf0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000f000f00000000000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a055505550555055505050f0f05050f0f
  | 0, 8 => 0xf0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c
  | 0, 9 => 0xf0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f0fff0fff
  | 0, 10 => 0x111111113333333311111111131313131111111111111111111111110000000011001100110011000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff
  | 0, 11 => 0x22002200220022001515151515151515131313131313131311ff11ff11ff11ff1155115511551155113311331133113311115555111155551111111155555555
  | 0, 12 => 0x330033003300330030f030f030f030f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa2222222222222222
  | 0, 13 => 0x33333333000000003333330033333300333322223333222233332222222222223333000033330000333300000000000033303330333033303322332233223322
  | 0, 14 => 0x333333ff333333ff33333333ffffffff33333333cccccccc3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300
  | 0, 15 => 0x3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc
  | 1, 0 => 0x555500000000000055505550555055505544554455445544550055005500550050505050505050504c4c4c4c4c4c4c4c44444444cccccccc4444444444444444
  | 1, 1 => 0x55555555555555555555555555550000555555555500550055555555505050505555555544444444555555550000000055555500555555005555000055550000
  | 1, 2 => 0x555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa555555555f5f5f5f5555555555ff55ff555555555555ffff
  | 1, 3 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa
  | 1, 4 => 0x99999999999999998888888888888888888888880000000088880000888800008800880088008800808080808080808077777777777777776666666666666666
  | 1, 5 => 0xa5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 6 => 0xaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8
  | 1, 7 => 0xaaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0a
  | 1, 8 => 0xaaaa5555aaaa5555aaaa2222aaaa2222aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0
  | 1, 9 => 0xaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 1, 10 => 0xaaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa22222222
  | 1, 11 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00
  | 1, 12 => 0xaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffff
  | 1, 13 => 0xaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaaf
  | 1, 14 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333b3b3b3b3b3b3b3b3afafafafafafafafafafaaaaafafaaaa
  | 1, 15 => 0xcc00cc00cccccccccc00cc00cc00cc00cc00cc00cc000000cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0
  | 2, 0 => 0xcc88cc88cc88cc88cc88cc88cc00cc00cc88cc00cc88cc00cc80cc80cc80cc80cc44cc44cc44cc44cc33cc33cc33cc33cc0ccc0ccc0ccc0ccc00cccccc00cccc
  | 2, 1 => 0xcccc4444cccc4444cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00ccc0cc00ccc0cc00
  | 2, 2 => 0xcccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00ccccc0c0ccccc0c0cccc8888cccc8888
  | 2, 3 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc0c0c0c0cccccccc88888888cccccccc33333333
  | 2, 4 => 0xccccccffccccccffccccccccffffffffccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 5 => 0xccffccffccccccccccffccccccffccccccfcccfcccfcccfccceecceecceecceeccddccddccddccddcccfcccfcccfcccfccccffffccccffffcccceeeecccceeee
  | 2, 6 => 0xdddd5555dddd5555ddccddccddccddccdd55dd55dd55dd55dd00dd00dd00dd00d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fccffccffccffccff
  | 2, 7 => 0xeaeaaaaaeaeaaaaaeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0ddffddffddffddffdddddddddddddddddddddddd55555555
  | 2, 8 => 0xececececececececececececccccccccececccccececcccceccceccceccceccceca0eca0eca0eca0ec00ec00ec00ec00eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 9 => 0xeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ec00ec00ee00ee00cc00cc00ee00ee00aa00aa00ee00aa00ee00aa00ececeeeeececeeee
  | 2, 10 => 0xeecceecceecceecceecceecceccceccceecceecccccccccceecceeccaa00aa00eeccaa00eeccaa00eeaaeeaaeeaaeeaaeeaaeeaaeca0eca0eeaaeeaacc00cc00
  | 2, 11 => 0xeeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeeceeeceeeceeeceeeceeecececececeeeaeeeaeeeaeeeaeee0eee0eee0eee0
  | 2, 12 => 0xeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeecceeeeeecceeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeeaeaeeeeeaeaeeeecccceeeecccc
  | 2, 13 => 0xeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeececcccceeeeeeeeecec0000eeeeeeeeeccceccceeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeee0e00000
  | 2, 14 => 0xf0000000f0000000eeffeeffeeffeeffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeeaaeeaa
  | 2, 15 => 0xf0f00000f0000000f0f00000a0a00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000
  | 3, 0 => 0xf0f0a000a000a000f0f08080f0f08080f0f05050f0f05050f0f03030f0f03030f0f00f0ff0f00f0ff0f000f0f0f000f0f0f00000f0f0f0f0f0f00000f0f00000
  | 3, 1 => 0xf0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a0a0a0a0a0a0f0f0a000f0f0a000
  | 3, 2 => 0xf0f0f0f030303030f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0f000f000f000
  | 3, 3 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f0a000a000
  | 3, 4 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 3, 5 => 0xf0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0fcfcfcfcf0f0f0f0f5f5f5f5
  | 3, 6 => 0xf8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3f0fff0fff0fff0fff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fff0f0f0fff0
  | 3, 7 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 3, 8 => 0xfcf00000fcf00000fcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 3, 9 => 0xfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcf0cc00fcf0cc00
  | 3, 10 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 3, 11 => 0xff00ff0000000000ff00f000ff00f000ff00ee00ff00ee00ff00ee00ee00ee00ff00cc00ff00cc00ff00cc00cc00cc00ff00aa00ff00aa00ff00aa00aa00aa00
  | 3, 12 => 0xff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000ff00ff00aa00aa00ff00ff0055005500ff00ff0000ff00ff
  | 3, 13 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fc000000
  | 3, 14 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff33ff33ff33ff33ff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ff00ffffffff
  | 3, 15 => 0xffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0
  | 4, 0 => 0xffccffccccccccccffccffcc00000000ffccff00ffccff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffaaffaaffaaffaa
  | 4, 1 => 0xfff00000fff00000fff00000ff000000fff00000fcf00000fff00000f0f00000fff0000000000000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00
  | 4, 2 => 0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0ff0000000000fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 4, 3 => 0xfffcfffc00000000fffc0000fffc0000fffafffafffafffafffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fcf0fcf0
  | 4, 4 => 0xffff0000f0f00000ffff0000eeee0000ffff0000cccc0000ffff0000aaaa0000ffff0000aa000000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 4, 5 => 0xffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000
  | 4, 6 => 0xffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff222222222222ffff0f0fffff0f0fffff00ffffff00ffffff000fffff000f
  | 4, 7 => 0xffffaaaaaa00aa00ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffaa0000000000ffffa0a0ffffa0a0ffff8888ffff8888
  | 4, 8 => 0xffffcc00ffff0000ffffcc00cc00cc00ffffcc00cc000000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaeeeeaaaaffffaaaaaaaaaaaa
  | 4, 9 => 0xffffeeee00000000ffffeeccaa00aa00ffffee00ee00ee00ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00
  | 4, 10 => 0xfffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeeeeeeeeeeeffffeeeeccccccccffffeeeeaaaaaaaa
  | 4, 11 => 0xffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff0f0fffff0f0
  | 4, 12 => 0xffffffff0000ffffffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaa
  | 4, 13 => 0xffffffffa0a00000ffffffff88888888ffffffff55ff55ffffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff000f000f
  | 4, 14 => 0xffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0
  | 4, 15 => 0xfffffffffcfc0000fffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffcccccccc
  | 5, 0 => 0xffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfc
  | 5, 1 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2658354d38b616530e6583d4c3
  | 4, 0, 0 => 0x26583dee5b90009962d8614d40022d859d35350009962d85d4c40026583dd35350009962d8694c40022d859ee5692658b5e8695755002467a9a537d0008b6167157540022d8594237d2658b5ea6956e50022d859ee5b92658b5ee6956c5002457a9a537d0009960d7b9754
  | 5, 0, 0 => 0x26592a2d771a550020e77da548cdf50022d859a53f8b55002217a9a537c725002658b5ee72d3d50025b759a548c8f59de658b5ee6954d60026584dd648cdf5885ea77da548cdf60027691dee694df5002658b5ee48caf500265759803f8b55002658b5ee48c9e5002658b5cb5482e50022d781a548cdf50025b759a53f8df5
  | 5, 0, 1 => 0x22977d8048cdf5002658b5a537c7c5002216952337c2f5002658b5ee6956d50022977da548cdf5002657b9a548cc75002658b5ee694a05002658b57a48cdf5002658b5ee694a759962d885ee6956e6002658b6175352359963f8b5ee695236002658b6177b95a59963b7b9d6695236002758b5ee695755002658b5e9695755
  | 5, 0, 2 => 0x22977d2337c465002217a9a548cdf50025b759a548ccc5002658b5ee6f14759964a8b5ee678df6885df7598048cdf69963b8b5ee6952360022977da55d5235002217b9a547cdb5885df759a548cdf60025b759a537c725002658b5d8694fe5002658b5ee6954c59962d7b9a548c6c6002658b5ee6016d5002217a9a548cb45
  | 5, 0, 3 => 0x26583dee51cdf5002658b52337c515885df759a55d52360022985ddf48cdf5002658b5ee7255259964a8b614694df6002217a98048cdf5002658b5cb5d42e5002658b5ee6955659963b8b5ee601236002658b61a74d4d5002657b9cb5d41d5002658b5ee6556e5002658b5ee71d755002657b9a548c985002658b5ee6dd525
  | 5, 0, 4 => 0x8861777dd648cdf6002656952337c3259962d7b9805a12360022d859ee48cc05002217a9a55d5235001ea6952337c2058b62177da55352360026575da548cdf5002658b5ee72d595002296952337c3159962d7b9a55a1236002657b9a537c785002658b6076954d59962d7b9e3695756002658b6173f8b559964a8a5ee694df6
  | 5, 0, 5 => 0x26583dee74d7550025b7598048cdf50025b7599248cdf5002657b9a55201d5002658b5ee548355002657b98348cdf5a1a658b5ee6956e60022d7b9a537c7550025b759a548cdf5001ee6952337c1f5002658b5ee6956b5002658a1ee6957550022d79d953f8df500275921ee694df5002217a92337c46500265835ee48cdf5
  | 5, 0, 6 => 0x2658b5ee74d5850025b7592337c465001d66952337c0e50022d77d9e470df5002217a9a53f4df5002657b9b25201d50022d7b9a548c9350025b759a55d52350022d7b9cb5480c5002658b5ee6955150022977d9e48cdf59e2658b5ee6014d6002658b5ee7215250022d7b9a55b80c59962d85dea48cdf60022d859ee51cdf5
  | 5, 0, 7 => 0x2658b61a7b96e59964a8ee2d7b9a56002658b5ee72d415002658b6187b97550022977da5470df50022d859ee74d755002658b5ee725755002658b5ee6016e5002658b5ee72d52592a2177dd6694df68b62177da53f8b569964a8b5ee640df6002217a9a148cdf50026583de748cdf5002658b5ee6dd755002658b5ee6956e5
  | 5, 0, 8 => 0x9da658b5ee6954d69963b8b5ee61d236002658b5ee6dd57500286919ee694df5996408a5ee6952360022977d7f48cdf5002658b5ee5b8465996408b614695236002127598048cdf5002658b5e46954d5002217a9a548cdb5002658b5a55346750024a885ea694df500212759a548cdf5996408b5ee679236002217a9a547cdf5
  | 5, 0, 9 => 0x9963d8b5ee661236002658b5ee7217550022d77d9e3f8df50022d6952337c305002658b5ee72c5550022d7b9a5460df5002227b9a548cdf50022d7b9a95d40c50022977da548cb550022d859c548cdf5002658b61a508df5002658b5a5408df5002658b5ee3e4df5002658b5ee72d4d5002658b5da694b55002658b5ee5d4355
  | 5, 0, 10 => 0x9962d7a1a548cdf6002658b5ee72d755002217a9a548cb55002658b5ee37c7e50022d7b9a548cd15002658b5ee6f14450022977da53f8df50025b759a5450df5001df6952337c1e5002658b5dc695235002658b5ee6a5755885df759a548cb560026583da55352350022d7b9cb5d40c5996438b5ee661236996338b5ee695236
  | 5, 0, 11 => 0x9963b8b5ee694fe6002658b5ee74d3e5002658b5e46955759022177dd6695236996408b5ee641236002657b92337c4f50022977da548cd85885df759a53f8df60022d859793f8df50026575980535235002658b61a715755002758b5ee6955250026583dee48cd550022977da548c8f5002658b5ee711435002658b5ee72c5b5
  | 5, 0, 12 => 0x27d8b5ee6556e5002658b5ee72d5750025b759a548cb55002217a9a548c8f5002657b9a5438df59962d7b9a55b846600240885ea695235002658b5a548cba5002658b5ee6696759962d84dee5d5236996217b9cc695756002267b9a5595235002217a9a53f8df59e2658b5ee6797560022d85979428df50022d859a5535235
  | 5, 0, 13 => 0x24f7b9a55712350021683d7948cdf5002657b9a55b81d5002217b9a55c9235002658b5ee694565002658b5a55353050022d7b92337c4a5002658b5a548c9c50022977da537c7259e2658a5ee6957560022d859ee48cd550026583da53f8b55996468b5ee694b560025b6952337c335002658b5ee695485002658b5ee6955a5
  | 5, 0, 14 => 0x9962d7a9a548cd569964e8b5ee6952369fe658b5ee695756002657b9cb5481d5002658b5ee6c9485002658b5ee71d5250022d7b99648cdf500265895ee6017558ee2d7b9df695236002658b5a55b82e59964d8b5ee695236
  | 6, 0, 0 => 0x278995ee695750758009964a8b5ee37c466002798b5ee6956548d800a02658b5ee695756002738b5ee694cf1c980099609694fe37c1d6002658b5ee69523305800996437b9a5314726002658b5ee695232cd8008b5a548cdf0b80c6002658b5db695232d58008b5ee72d2337c0c6002657b9a5400df0758009962d7b9a5598fe69f2657b9d66012337dc009962d7b9a548cd46
  | 6, 0, 1 => 0x2658b6077b9a55d58008b6167b9a548cb56002658b5ee62d2337d8009965c759a548cdf6002658b60972cfe37da658b5ee77d803f8df7002658b5ee695233098007b98048cdf0740c6002658b5ee6a52337d8009962d7b980470df6002788b5ee6956645d8009962d7b9a559c8f6002658b5ee694df1eda659022d7b9df695237002657b9a5535230758008b5a54c0df0b80c6
  | 6, 0, 2 => 0x2657b9a548cdf071a65885ee759a548cdf70022d6012337c2e0318009962d7b9a53ccdf60022d7b9a55d40c0198009962d7b98048cd46002658b5a5535230b98009962d7b9a548cea6002658b5ee6956148d8009e2658b5a55d42e69962d7b9a548cdf1a9c00a0a2d77da548cdf6002658b5ee695233bd8009962d7b92336c466002658b5ee74d751198009960f7b9a548c8f6
  | 6, 0, 3 => 0x2657b9a548c55075a2d7b9a56552337c427002658b5ee74da555d8009962d7b98c48cdf6002659022d7b9a51c9800996027b98048cdf6002658b5ee694df1f58009962d7b8df1c850600265961ee6017548d800995ee695232741d600265979d6695232d5a2d885ee77da55d5237002658b5ee2d4721198009962d7b9a5548fe60026583dee6950a37d8009962d7b9a548cec6
  | 6, 0, 4 => 0x2658b5ee6952317980093e2d7b9a55d5236002658b5ee6946717d8009962d7b99c48cdf6002658b5ee48cdf1398009962d695233b82769962d7a9df6952337dc00995ee711232ac1d69964a8b6217b9a52d5c009962d7b9a559cab6002658b5ee695754518009962d7b98048cc26002658b5ee6955d48d8009962d7b9a5578fe6002657b9a548cdf0758008b5ee695232d40c6
  | 6, 0, 5 => 0x996217b9d66012337dc009962d8697948cc260022d7b9a548c840318007b9b248cdf0740c600286885ee694fe37d8009962d7b9a548ce960025e96dd66952337d8009962d7b99548cd56002658b5ee6948f1c9800995ee6953037c1d6002658b5dd6952337d8009962d695232742e6002828b5df6012337d800996297b9a55d5236002658b6107b92337d8009965e6952337c336
  | 6, 0, 6 => 0x2658b5ee601523f98009962d7b9a548cae60022d871ee6952337d8009962d825a53f8b56002658b5c448cab0b98009962d7b9cb695756002658b5ee5fd2337d8009962d7b9a5504fe6002657b9a548cdf0698009962d7b9a54fd236002658b5ee404df1198009962d6952337c2e6002658b61a79d2337d8009962d695231542e60022d801a548cb50318009962d7b9cb48cdf6
  | 6, 0, 7 => 0x9962d7b9df695753f9c00996487b9a5434df6001ee6957548c1d0318009962d7b9a55d51c6002657b99248cdf075800995ee759803f8df6002658b5ee600df1f58009962d7b91437c466002658b5a54c0df0b98009962d7b9233b8ad6002658b5ee695754e5800995a548cb50b81d6002658b5ee6952537d800996377b9a548c886002658b5ee694fe331800995ee7592337c506
  | 6, 0, 8 => 0x22d6957548c2e0318009962d6492337c2e6002658b5ee6953648d8009963c7b9a548cdf6002658b5ee6008f1c98009f62d7b9955d523600286902217b9a548d8009962d7a9a537c726002658b5ee37c7d1998009962d7ada548cdf6002657b92337c500f9800996327b92337c3e6002658a5ee48cdf119800995ee6012337c1d60022d7b98048cb50318009962d7f1a548cb56
  | 6, 0, 9 => 0x2658b5ee470df119800995f97b98048cdf6002708b5ee6952333d8009962d7b99848cb56002658b5ee6951337d8009962d869c548cdf600286885ee6952323d8009b22d7b9a548c8a6002658b5ee6013f48d8009962d6012337c2e6002658b5ee4c52337d8009962d7b9d34ecdf6002658b5ee69575019a6592a2d7b9a537c727002658b5ee695232b18009961a5e52337c1d6
  | 6, 0, 10 => 0x22d7b9a51c8600318009962d7b9a548cb568b621859ee6952337de658b5ee6692337c8f70022d695233b82e031a658b6137b98048cdf7976217b9df6952337dc009962d7b9a5360726002658b5804c0df0b9a659724a8b5ee694df7002658b58248cdf0b9a2d886177b9df48cdf7002658b5f8695232d58008b5ee6952337c096001ee48cdf1181d031a719962d7b98048cdf7
  | 6, 0, 11 => 0x9962d7b9a551cdf23dc009962d7b98f48cdf6002658b600695232d58009962d7b5a548cdf6002658b5ee69523211800a1a217a9a548cdf6002657b9b248cdf075a65885ee759a55d5237002658b5ee694d51c98009962d7b9a54c0b560022d859ee694fe37da658b5ee6952337c3c7002828b5df6957548d8008b52337c460b80c6002657b9d66012323d8009962d7b98b5d5236
  | 6, 0, 12 => 0x2658b5ee649232d58009965e759a53f8df6002658b5ee695522998009962d7b9bb48cdf68fa2d7b9df6952337dc009962d7b9a54b4df6002658b5ee48cdf0a9a6a8b5ee77da548cdf7002658b5ee695751f58009962d7b923308466002658b5ee68d2337d8000022977da548cdf59962d85dee48cdf119c00996427b9a548cc560025b8b5ee6952337d80090dee695233140c6
  | 6, 0, 13 => 0x2658b5ee6955348d8009962d7b9a548ced6002658b5dd6957548d8009962d7b9a548ce260022d7b9a53f8df0318009962d7b99c5d5236002658b5ee601232d58008b5ee694df19c0c6002658b5ee6950f23d800a0a2d77d2337c4660026b9962d7b9a55d58009962d6c92337c2e6002657b9a55d5230758009962d7b9233bc4669be658b5ee6012337dc009962d7b9a5538fe6
  | 6, 0, 14 => 0x9962d7b9a551cdf27dc009962d7b98048c8460025b8b5ee6492337d8009962d7b9d8695236002658b61a5e5232d58009962d6957548c2e6002657b9a548cee075a789962d7b99e48cdf7002658b5ee72d7548d8009962d7b9a548c8c6002658b5ee695231698009962d7b9a553cfe6002658b5ee695232198009962d7b9523f84660022d7b9a548ce40158009962d7b9a548cda6
  | 6, 0, 15 => 0x22d7b9232d4460318009962d7b9a55b8df69f2658b5ee6012337de65885ee731a548cdf7002658b5ee694fe18da658b5ee77da5599237002658b5ee694f418180096e2d7b98048cdf6002658a5df6952337d8009a22d7b9a548cdf6002779962d7b9a55d5a658b6217b9a5535237002658b5ee37c7d1198008b6167b9a548c8f6002658b5ee6954337d8009962d8018048cb56
  | 6, 1, 0 => 0x22d859ee6950a37d8009962d695233b82e6002658b5ee695233c1800995ee6017548c1d60022d7b92337c50031800995a53f8df0b81d6002657b9a54e5230758009962d7b9b248cac6002657b9cb3f8df075800996418b5ee6952360022d7b9aa48cdf01d8009962d7b9a548cc66002658b5ee6851f37d8009962d7b9c73f8df6002658b5a55d5300b9800995ee48cdf1181d6
  | 6, 1, 1 => 0x2658b5ee695753ed800a0a2d85ddf48cdf6002658b5a54c0ee0b98009962d48cdf1182e60026583dee694df1c98009962d8657948cdf60022d7b9803f8df0318009965e759a548c8f6002658b5ee694721818009962d7b9a548c586002658b5ee67d2337d8009964b7b98048cdf6002658b5ee23c721198009962d7b9a55c5236002658b5ee6954d3f98009022d7b9a548c0c6
  | 6, 1, 2 => 0x2658b5ee695661c98009962d7b9a148cdb60026590dee695233158009962d7b9cb548df6002658b5a548c9d211a869962d7b9a548cd570027d9962d7b9a55b98009963d7b9a548cc56002658b53037c460b98009962d7b9b248cb56002658b5805d5230b98009962d6953948c2e6002658b5ee74d754ed8009962d6952337c2f60022d7b9a548c8f0318009962d72cfe37c2e6
  | 6, 1, 3 => 0x26585dee48cdf0758009962d7b9a537c736002658b5ee694fe2758009962d7b9a55d4a36002658b58048cee0b9a658b5ee6954737c467002658b5f4694df19da658b5ee77da55492370022177dd66952337d8008b5ee6950a37c0c6002658b5ee6b92337da829964a8b5ee694df7002738b5ee6952333d8009962d7a9a548cb46002658b5ee6412337d8009962d7b9c6695756
  | 6, 1, 4 => 0x9da658b5ee694fe2d5c009962d7b9c43f8ab60022d7a9a548cdf0318009962d7b9a5414df69e2658b5ee69575155c009962d7b9a53f8df6002658b5ee6955948d8009962d7b9a53f85569c66590e2d7b9a548dc00995a548c8f0b81d6002658b5ee6954237d8009962d7b9801c86069c6658f62d7b9a548dc009962d7b9a537c5d6002658b5ee694df19d8009962d825a53f88f6
  | 6, 1, 5 => 0x22d87dee6952337d800996437b98048cc569f2658b5ee6957548de86885ee77da548cdf7996408b5ee6957d48dc0096e2d7b9a55d5236002658b5ee6950437d8008bdee6952337c0a6002658b61748cdf0b9a658b5ee6952337c6d7002658b5ee6955f37d8009962d7b98f5d5236002657b9a53f8b50758008b5ee6012323c0c6002657b9b25d523075800a0a2d6952337c316
  | 6, 1, 6 => 0x9962d885ee69523329c009962d694fe2d42e6002658b5ee695231898009962d7b9cb3f8b560022d7b9a548cd80318009962d7b9a5548726002658b5ee6951f36da658b5ee6952337c387002658ee2d7b9a548da658b5df759a548cdf79962177dd66952337dc009962d7b9232d4466002788b5ee6951737d8009ce2d7b98048ccf69e2658a5ee6952337dc009962d6cd2337c296
  | 6, 1, 7 => 0x9962d88dee695232d5c008b5ee6952337c0e6002658b5ee48c841198009962d7b9803f8df69964a8b5ee694df23dc009962d7b9a54a0df6002657b98e48cdf0758008b5ee695753f80c6002658b5ee600df19d8009962d7b9923f8df6002658b5ee709232ad8009962d7e9ee695236002659022d7b9a548d8009962d805a53f8df6002657b92337c3e0758009962d7b92337c506
  | 6, 1, 8 => 0x2658b5ee6947217d8009962d48cdf0f82e6002658b5ee3f8df19980099a2d7b9a548cdf60022d7b9a548cd50318009962d7b9a537c116002658b5ee6952323d8009962d7b9a548cbc600000885ea6952337d40096e2d7b92337c46600265931a5434df0b98009962d7b99148cdf6002658b5ee6955e1c98009962d801232d4466002658b5ee695752858008b5ee6952337c236
  | 6, 1, 9 => 0x9962d77dd66012337dc009964b7b9a5434df6002658b5ee6953023da658b5ee759a551cdf7002788b5ee6011737d8009963d7b9a548cb16002657b9a55d50d075800995ee5d5231181d69f2658b5ee6017548dc009962d869793f8df6002658b58e48cdf0b9800a1a217b9a537c726002789962d7b9a55998009962d7b9bf48ca96002217b9a548cdf001800995ee6692337c1d6
  | 6, 1, 10 => 0x2657b9af48cdf0758009962d695754342e6002658b57548c460b9800995ee7598037c726002658b59a48cdf0b98009962d85dee48cb56002659022d7b98048d8009962d7b9a53307269962d7b9a548cdf0d9c009962d7b9a556d2360025f8b5ee6952337d8008b5ee3f8df1180c60022d7b9a545cdf00d8009962d7b9a5428df69962d77ddb6952337dc009962d7b9a5504726
  | 6, 1, 11 => 0x2658b5ee6c8fe37d8009962c7b9a548cdf6996498b5ee695232d5e4a8b6217b9df694df70021683dee6952337d800996257b98048cdf6002658b5ee694f237d8009962d7b98048c8f6002657b9a555d230758009962d7b9a5554df6002658b5ee6492323d8009962d7a9a548cdf600265885ea6952337d8009962d7b9a5534a66002657b9a551cdf0758009962d7b99d48cdf6
  | 6, 1, 12 => 0x2658b5ee69523269800995ee6950737c1d6002658b61a5e52323d8009965292a2d7b9a56002658b5a548cee2d5800995ee6952937c166002789962d7b9a55498009964c7b9a5434b56002658b5ee6010a37d8009962d7b872180466002658b5ee6a12337da7f9962d7b9a548cdf7002658b5a551cdf0b98009962d48cee1182e6002658b5ee48cf01198009962d765a53f8df6
  | 6, 1, 13 => 0x20f7b9a548cdf0318009962d86979428df6002768b5ee694fc37d8008b5ee695231800c6002658b6155e52337d800996297b99e48cdf6002658b5ee639232d58009962d7b9a55d4fe60022d7b92323c460318009962d869a5535236002658b5ee48cb50f98009962d7b9a55d46760022d7b9a559cdf0318009962d7b9a548cd86002657b9a548cbe0758009962d6955748c2e6
  | 6, 1, 14 => 0x22d859ee694df1c98009962d7b9a546cdf6002658b5ee695233558009962d7b9a5525236002658b5ee694fe16d8009962d695232f82e6002738b5ee48ccf1198009962d7b9a5298556002658b5ee6952332d8009962d7b9a748cdf6002658b5a541cdf0b9800996437b923314466002618b5ee6952337d8009962d7b9a5490df69962d831ee77d2337dc009962d7a98048cdf6
  | 6, 1, 15 => 0x2658b5ee6c92323d8009962d7b8df19c466002658b5ee6791c37d8009962d7b9e4695756002658b5ee6212337d8009962d7b9a548ce860022d7b9a559923031a658b5df759a55d5237002658c5ee6012337d8009962d7b9a548cd96002788b5ee6957545d8009962d7b9a53f8ee6002658b5ee6b52337d8009962d7b99a48cb569962d7b9df6954f48dc009962d7b9a548cbb6
  | 6, 2, 0 => 0x2657b9a148cdf0758009965e759a537c726002658b5ee601753f98009962d7b9a558d236002658b5ee6954437d8009962d7b9a54e4fe6002657b9d33e0df075800976217b9a548cdf60022d849ee6952337d8009962d7b9b748cb56002658b5ee695231918009962d7b98048cd869962d7b9d369575119c009962d7b8fe37c466002658b5ee5d5231418009962b7b9a548cdf6
  | 6, 2, 1 => 0x2658b5d33e0df0b98009962d7b98048cd56002788b5ee45cdf1198009962d7b9a555ca360022d7b9a537c720318008b5ee79d9548cdf600265899ee6952337d8009ca2d7b9a548ccf60022d7b9a55d4a60318009e22d7b9a537c766002658b5ee695472d5800995ee6950d37c106002658b5ee6d523211a658b5ee77da5535237002658b5ee6512337da789962d7b9df695757
  | 6, 2, 2 => 0x2658b5ee6956737d8009962d7b9c56957560022d849ee6012337d8009962d7b9a548c8560022d7b9a5549230318009d62d7b9a548cdf6002658b5ee48cf00f98009962d7a5a548cdf6002658b5ee695072d5800995ee694fe23c1d69962d886177b92337dc009962d7b9a55d50a6002659022d7b923119800996547b98048cdf6002658b5ee6957348d8009962d6852337c2e6
  | 6, 2, 3 => 0x2658b5a53f88f0b98009960f7b9a548cdf6002658b5ee72cfe23da6592a217b9d6694df7002658b5ee695754658009962d7b9a55347269962d885ee694fe2d5c009962d7a9a55d5236002658b5ee695231818009962d85dee3f8df600265694df1c82e0758009962d7b92323c466002657b9b26012337d8009962d7b9a548ceb6002658b5ee6951537d800a0a2d77d9e48cdf6
  | 6, 2, 4 => 0x2658b5ee705232ad8009964a7b9a537c1d6002658b5a55d9230b98009962d825a537c7d69962d85ddf7592337dc009962d7b9a55992360000096dd66952337d4009965e759a548ccc69962d7b9df6953037dc009962d825a5548fe6002658b5ee428df1198009962d801a541cb560022d7b98037c72031800995ee6951f37c1d6002658b61a7b9233558008b5ee6955e48c0c6
  | 6, 2, 5 => 0x9962d7b98048cdf229e7a9962d7b98048cdf7002658b5ee74cf82d58009f62d7b92337c4b6002658a5ee6951c37d8009962d7b98059cdf60026590dee695232658009962d7a92337c4660022d7b9a548ccc0318009962d7b9b048cdf69962d849ee6012337dc009962d7b9ce3e0df6002658b5a547cdf0b98008b5ee6954148c0c6002658b5ee74cdf1fd800995ee6792337c1d6
  | 6, 2, 6 => 0x2658b5ee6953748d800995ee6952336c1d6002657b9d3695750758009ce2d7b99a48ccf6002658b5ee6956248d8009962d7b93237c3b6002658b5ee601231818009962d7b9a5274726002658b5ee3f8df0f98009962d7b9a148cb56001ee7598048cdf031800996437b9a5571236002659462d7b9a537d8009962d7b99737c726002658b5ee6f1232ad8009962d695764c02e6
  | 6, 2, 7 => 0x2658b5ee738f637d8009962d7b9a537c7069962d77da55352337dc00995ee6012337c0f6002658b5ee710ab1c98008b5ee6952333c046002658b6177b92323d8009962d7b9a537c726002658b5ee69472155a658b5ee77d8048cdf7002658b5ee695752998009962d6792337c2e60026591a2d7b9a537d8009964a8b5a537c2e60026583dee6012337d8009962d7b98e3f8df6
  | 6, 2, 8 => 0x9962d885ee6954737dc009962d7b9a5549236002658b5ee694d01c98009962d7b9a5484df6002658b5ee5d4fe119a6d9962d7b9a548cb57002658b5a548cdb0b98009962d74da55d42e6002658b5ee6016648d8009961a83d7948cdf6002658b5ee668fe37d8009962d759a5535236002657b9a52d472075a7d8b5ee6552337c4670026596dd66952337d8009962d7b923360466
  | 6, 2, 9 => 0x2658b5ee48cdf105800a0a2977da548cdf60022d7b9a55d4720318009962d7b99237c72600265899ee6957548d800996537b9a557123600265931ee6950d23d8009962d7b9a54d1236002658b5ee48cd51198009e2658b5ee6954d6002658b5ee6812337d8009962d694b51c82e6002658b5ee6dcfe37d8009962d7b9a5591236002658b5ee695232398009962d7b9a54b8df6
  | 6, 2, 10 => 0x286885ee6952337d8009ee2d7b99548cdf6002658b5ee6952317d8009962d7b9a548c5c6002658b5ee695573f9a658ee2d7b9a548cb57002658b5ee6392323d800996368b5ee695236002658b5ee600df1c9a659022d7b9a548c727002658b5ee48c8f0f98009962d7b9a547cb56002658b5a548cdf0b58009962d7b9a5579236002658b5ee6192337d8009962d7b9805d4a66
  | 6, 2, 11 => 0x9962d7b9a55d523229c009ce3e8b5ee695236002658b5ee6015248d8009da2d7b9a545cdf6002658b5ee6692323d800a0a2d77da5470df6002658b5ee6957559d8009960f7b92337cab6002658b5ee6954148d8009962d7b9a52e4726002657b9a5450df0758009962d7b99e48cb56002658b61a5e4df1c98009964a8b5ee694b569da2d7b9df694fe37de65972408b5ee695237
  | 6, 2, 12 => 0x2657b9a55d5290758009960f7b9a55d5236002657b9d66012337d800979d66952337c0c6002659618048cdf0b98009962d7b9c93f8df6002658b5ee6d52323d8009962d7b9ce695756002658b5ee72d7537d8008b5ee37c721180c6002658b5ee694fe2f9800995ee7599248cdf6002658b5ee6952330d8009962d7b9a548ccc69960f82dee6952337dc009ce658b5ee695676
  | 6, 2, 13 => 0x2658b5ee6352337d800995ee6012337c3e6002658b5ee6954723d8009962d48cdf2b42e6002658a5ee5fd2337d800996296952337c2e6002657b9a548cb70758009962d7b9ca3f8df6002658b5ee6952f37d8009962d7b980579236002658b5a5450df0b9800996508b5ee695236002789962d7b9a51558009962d694df1f46769962d7b9df6957548dc00995ee6c52337c1d6
  | 6, 2, 14 => 0x22d825a53f8df0318009f5ee6552337c1d60026583dee48cdf1198009962d7b98048ccc6002658b5ee6952335d8009962d7b923180466002658b5ee6014148d8009962d7b99248ccc6002658b5ee6c8df1c98008b5ee6552337c0269962d7b9df695233b9c009962a7b9a548cdf6002658b5ee59cdf119800a1a217b98048cdf6002657b9a5470df0758009962d7b1a548cdf6
  | 6, 2, 15 => 0x2658b5ee599231198009962d7b9a55d472600265921ee694fb37d8009962d7b9a13f8df69962d7b9df6017548dc008b5ee6954d48c0c6002658b5ee695353f98009962d7b9a541c8f69962d7b9df72cfe37dc009e22d7b9a55d40c6002657b9a548cc50498006952337c2e0740c6002658b5a5470df0b98008b5df6952337c016002658b5ee739805d58009962d7b9a543cdf6
  | 6, 3, 0 => 0x2657b98b48cdf0758009962d7b9a5450b56002658b5ee694ee1c98009962d7a9a53f4df6002657b9a548cc2075800002658b5ee6956e500265961ee601232d58009962d869a53f8b560026e9962d7b9a55d58008b6167b9a548cdf600265931ee694df1e58009962d7b92337c4d60027d8b59548cdf0b9a658b5df695755352378b6217b9df695232d5c009962d7b9a55990d6
  | 6, 3, 1 => 0x2658b5ee6954e48d8009962d7b9a548c9260022d7b9a548c9d0318009965e759a548cdf6002658b5ee6952c37d8009962d7b99948cdf6002658b5ee37c72119800995ee6952339c146002769962d7b9a5549800996297b9a548cb569962d7d5ee6952337dc009962d7b9752984660028277da548cdf075a498b5ee77da548cdf7002658b5ee695232d1a659762d85dee48cdf7
  | 6, 3, 2 => 0x2658b5ee695751e58008b5ee6952337c0c60025b8b5ee6951437d8009962d7b9a537c8260022d7b9a548c550318009962d831ee48cdf6002658b5ee74cf823d8009962d7b9bc48ca86002658b58b48cdf0b9800995ee695523f81d60026a8b5ee48cdf1098009962d7b9805d4726002657b9a548cdf0918009962d7b9a54e4726002658b5a548cc20b98009962d7b97e48cdf6
  | 6, 3, 3 => 0x2658b5ee735a537d8009962d7b9a55490d6002658b5ee54923119800002658b5ee72d5250022d859ee6012337da82996408b5ee695237002658b5ee694df1b9800a1a217b9a55d5236002658b5ee69523399800995ee694df1f41d6002867b9a548cdf081a658b6217b99e48cdf70022d7b9c448cab0318009962d795a548cdf6002658b5a548cea0b98009962d7b9a148c8f6
  | 6, 3, 4 => 0x2658b5ee6952318d8009962d7b9a548c8d6002658b5ee48cdf1158009962d7b8f837c346002658b5ee6950037d8009a62d6952337c2c6002658b5a5548fe0b98009962d7b9cb548fe6002658b5ee695572998008b5ee6953037c0c6002658b5a548cec0b9a6590dee695233148f7001ee695232d41d0318009962d7b9be695236002658b5ee6951c2d58009962d7b9a553d236
  | 6, 3, 5 => 0x2657b9d66017548d8009962d825a53f8df6002658b5a537c7d0b98009965e7599248cdf6002658b5ee71d2337d8008b61a8597948cdf6002658b5ee579231198009962d7b9a5561236002658b5ee72cdf1f58009962d7b9a55bd236002657b9a523c720758009f62d7b99548cb569962d885ee74da55d5c009962d7b98437c7269962d7b9a548cdf21dc009962d7b99e3f8df6
  | 6, 3, 6 => 0x2658b5ee694fe36d8009962d85dee37c72600286885ee48cdf1198009962d7a9a148cdf60022d7b99248cdf0318009962d7b9a5535236002789962d7b9a55d58009962d791a548cb56002656952337c2e0758008b5a548cb50b80c600265979d66012337d8009962d7b9a55c1236002657b9cb48cdf0758009962d7b98548c8f6002658b5ee695233858009962d7b9a54acdf6
  | 6, 3, 7 => 0x26592a408b5ee6958009962d7b9a547c8f600265845ee6012337d8009962d7b923330466002658b5ee6f98048d8009962d72d2337c2e6002658b5ee7358037da6c9962d7b9a548cb57002658b5ee505231198009962d7b99551cdf69962d859ee6012337dc009962d6948f1c82e6002656953037c2e0758009964c895ee694df69962d7b9df6392337dc008b5ee6012337c0c6
  | 6, 3, 8 => 0x2657b9a548cac075a658b621851a548cdf7002658b5ee6953d3f9a658b5ee695232d4427002658b5ee6612337da659022d7b9a548c8f7002658b609600fe37d8009962d48cee2b42e6002828b5df695232d5a658b5ee77da55d50d7002658b5ee3f8df0d58009962d7b9a55d4d26002658b5ee62d232d58008b61a5e52337c0c69962d7b98048cdf1bdc009962d801a5535236
  | 6, 3, 9 => 0x2658b5ee6957500d8009962d7b8df1c83e6002658b6257b9a55d5a2d85a0b7b9a548cdf7002658b5ee7112327d8009962d7b980535236002658b605694fe37d8009e2658b5ee601756002658b5ee695232758009961b7b9a548cdf60022d859ee48cdf2ad8009958048cdf0b81d6002658b5ee6792323da65885ee759a548cb57002658b5ee65d2337d8009964a8b5ee6948f6
  | 6, 3, 10 => 0x2658b6037b9a537da769962d7b9a548cb578b6217b9df694fe37dc009962d7a9a547cdf6002658b5ee694b51f58009962d7b9c448cab600265961ee48cdf1418008b6167b9a55d5236002658b5ee72cf537d8009962d8692337c526002658b5ee6952337d8009962d7b98e37c726002658b5ee69523155800995ee6952337c1e6002658b5f348cdf0f58009962d7b9a5551236
  | 6, 3, 11 => 0x9962d7b9e36952337dc009962d7b99a37c726002658b5ee74d0a37d8008b5ee6c92337c0c6002789262d7b9a537d800996477b9a53f8df600265961ee600fe37d8009962d7b9a549cdf6002658b5ee6953037da658a6217b9a548cdf79f2658b5ee60123351c00995ee695232d41d6002658b60069523275a658b5ee77da555d237002658c1ee6952337d8009962d7b9a540c8f6
  | 6, 3, 12 => 0x9962d85dee77d7548dc009962d7b9a5514df6002658b5a548cb50b98009962d7b98048c9d60026590e247b9a548d80099600695232d41d6002658b5ee72d232d5800996297b9a53f8df6002657b9a548c840758009962d7b9a55d434600265979d66957548d8009964c7b9a55790d6002658b5ee5d4721198009965d759a548cdf6002658b9ee6952337d8009962d7b9a548cd06
  | 6, 3, 13 => 0x2658b5a54c0b50b9800996408b5ee625236002658b5ee6950837d8009962d7a9a548cdb6002658b5ee6012337d8009962d7b98048c556002658b5e56957548da408b6217b9df695237002658b5ee73da55d58009962d7b9a537c776002658b5ee6956a48d8008b5ee6957548c0c6002658b5ee6492337d8008b6167b92337c4660025b7b9a548cdf0758009962d759a53f8b56
  | 6, 3, 14 => 0x2658b5ee48cdf1998009962d7b9a555c726002657b98048cb5075a658b5ee6957548c6f7002658b5ee695232fd8009962d7b98248cdf6002658b5ee679233618009962d695232102e6002658b5ee694df15d8009962d7b9c83f8df6002656c92337c2e0758009962d7b9a548cca6002658b5ee69523371800996357b9a537c6b6002658b5a53f8df19da869962d85dee48cdf7
  | 6, 3, 15 => 0x2658b5ee6951237d8009f62d7b9953f8df60022d7b92337c46031800995a55d5230b81d600265961ee6012323d8009963c7b9a548cb56002658b5a54b4df0b98009962d825a55d4fe6002658b5ee695232e58009962d8697948cdf600265979d648cdf1198008b5ee695233b80c69962d7b9e16952337dc007b9a53f8df0740c60025b8b5a548cdf0b98009962d7b9804c0df6
  | 6, 4, 0 => 0x26590dee62d23315800995df7598048cdf6002658a5ee6952323d8009962d7b9a248cdf6002658b5a548ced0b9a719962d7b98048cb57002658b5ef6952337d8008b5ee6017548c0c60022d694fe37c2e0318008b5ee6953948c0c60022d7b9cb3f8df0318009962d7b9a52f8726002658b5ee695232458009962d7b980514df6002658b5ee6951423d8009962d601232d42e6
  | 6, 4, 1 => 0x26548cdf1182e0758009962d7b9a548c596002658b5ee69575445a658b5ee6957548c547002657b9a51c8600758009962d7b9a5549076002658b6093f8df1198009962d7b98048cbf60022d865df6952337d800995a548cee0b81d60022d85e167b92337d800995ee6c9232b01d6002658b5ee6953348d8009962d7b92337c406002658b5ee6010837d8009962d79da53f8df6
  | 6, 4, 2 => 0x2658b608694fe37d8007b9a548c8f0740c6002658b5ee6951c23d800996287b9a548cdf69962d7b9a548cdf0e5c009962d7b98b3f8df6002658b60a6954d48d8009962d7b9a55350d6002658b5f27b92337d8009962d7b94d48c466002658b5ee6954048d8009960f7b97948cdf6002789962d7b9751198009962d7b9a55cd1f6002658b5ee6c92337d8009962d7b9a53f8c26
  | 6, 4, 3 => 0x2658b5ee6957548d8009cdee6952333c1d60027d8b5ee6552323d80096e2d7b9a548cb56996217b9d6694fe37dc009962d7b9a548c906002658b5a51c8600b98009962d7b9a55d46b6002658b5ee74da55498009962d7b92337c4760022d7b9df6792337d8009e22d7b9a5594df69962d82dee6952337dc00995ee6c9232d41d6002658b5ee6692333d800a0a2d77da53f8df6
  | 6, 4, 4 => 0x26590da548cc50b98009962d7b98c3f8df6002658b5f669523211800995ee694df19c1d6002658b5ee695232258009962d7b9a548c5b6002658b5ee695754c1a658b5ee77da547cdf7002789962d7b9a555d8008b5a548c8f0b80c6002658b5ee6ed232d58009962d7b9d3655756002658b5ee684df1c98009962d694fe37c256002657b9ae48cdf0758008b6177b92337c0c6
  | 6, 4, 5 => 0x2658b5ee48cdf1198009962d7b9a543455699640885ee759a548dc009962d7b9d3695416002658b5ee48c55119a6592a2d7b9df694df79962d7b9a559cdf23dc009962d7b923274466002658a5ee695233618009962d7b9a55d43b6002658b5ee695233b98009ce2d6952333c2e6002657b9de6012337d800995ee694fe37c1d60022d7b9a53f8b50318009962d7b9a551ccf6
  | 6, 4, 6 => 0x2658b5ee6017548d8009e1ee6951737c1d6002658b5a53f8df0b9800a0a2d77da548c8f6002658b5ee6fd232ad8009962d7b9a54e5236002658b5ee72cfe37d8008b5ee695232d80c6002658b5ee62d2323d8009962d7b9925d5236002658b5a537c670b9a658b5ee6952337c977002658b5ee64d2337d8009962d7b9a54c0ee60024c7b9a5434df0318009962d7b9a5478df6
  | 6, 4, 7 => 0x286885ee6852337d8009962d7b9ab48cdf600265901ee69523075a658b6237b9a548cdf7002657b92337c50075a658b5ee7998048cdf70026595dee6012337d8009962d7b9a5470d86002677b9a548cdf06d8009962d7b9a5428c260022d7b98e48cdf0318009962d7b93037c466002657b9232d4460758008b5ee48cdf0f80c69f2658b5ee601232d5c009960f7b9d348cdf6
  | 6, 4, 8 => 0x2658b5ee6112337d8009962d7b9a523c7d60022d7b99a48cdf0318009962d48cb51182e6002638b5ee6952337d8009962d7b9a558d146002658b5ee601233b98009e22d6951737c2e6002658b5ee769a537d800995ee600fe37c1d6002657b9a54a0df0758009962d7b98a48cdf69962d7b9a548cd5119c009962d7b9d3504f86002658b61a5e57548d800a06217b9a548cdf6
  | 6, 4, 9 => 0x2658b5ee48cdf10d8009f62d7b99548cd56002658b5803f8df0b98009962d7b9804e5236002658b5ee4c4fe37d8009962d7b9a537c1760022d7b9a548ce3031800996408b5a548c2e6002658b5ee711a551d8009962d7b99e37c726002658b5ee695233018009962d48cdf1402e6002657b9a548c8f0758009962d7b92337c4860022d7b9a55d50d0318008b5ee5d5231180c6
  | 6, 4, 10 => 0x2658b5ee694df1a18009962d7b9a55d4606002658b5ee6953c48d8008b5ee6952337c0b60022d7b9a551cdf031a789962d7b9a55d472700265909ee6012337d8009962d7b9a536c726002658b5a548c8f0b98009962d7b9cb48c8f6002658b5df6954d48d8009962d695232d48469962d885ee695232d5c00995ee6950a37c1d6002658b6177b92337d8008a5ee77da548cdf6
  | 6, 4, 11 => 0x2658b5ee6954b37d8008b6177b99548cdf6996477b9df6952337dc008b5f06952337c08600286885ee6951f37d8009962d6950a37c2e6002658b5ee695232f5800995ea6952337c1d6002658b5ee72d0a37d8009962d6953023c2e6002658b5ee694fe2d5800a0a2d77da548cd86002658b5ee6c97548d8009962d7b9a548cce60022d7b9a555d230318009962d7b9a52d4676
  | 6, 4, 12 => 0x25b8b5ee694fe37d8009962d7b92337c3e60028692a217b9a537d8009e22d7b9a545cb56002658b600694fe2d58009962d7b9a53f88460022d7b9a548cbe031800995ee6c8fe37c1d6002658b5ee695232d98008b5ee6950737c0c600265931ee6950d37d8009962d7b9a537c8160022d8a5df6952337d8009962d7b9a55a5236002788b5ee69575595800995ee6012323c1d6
  | 6, 4, 13 => 0x286885ee6952336d8009962d7b9c44ed236002658b5ee695233798009962d5e52337c216002657b9a55d4fe0758009962d7b9a5540df69b22d7b9a548cdf229c009962d7b9232d45060027d9960f7b92337da6583dee6952337c467002657b9a548cd80758009962d6012323c2e6002658b5ee6392337d8009da658b5ee6957569962d885ee601232d5e658b5df759a548cb57
  | 6, 4, 14 => 0x2657b9a548cd50758009962d7b9a559cc56002658b5a548cd80b98009962d7b9a55d50d6002658b5ee5d523119800002658b5ee72d755002658b5ee7513b48d800996587b98037c72600265911ee6012337d8009962d7b99a48cdf6002658b5ee48cdf1318009962d7b9a548cd36002658b5ee695230558009962d825a53f8be69962d885ee761a548dc009962d7b9803f8b56
  | 6, 4, 15 => 0x2658b5ee6950a2d5800996297b9a537c726002658b5ee6957448d8008b5ee74cf837c0c6002658b5ee6954637d8009962d7b9b748cdf6002658b6137b92337d8009962d6953037c286002658b5ee695752c18008b6167b97948cdf6002658b5a55d4fe0b98009962d7b9a548ce36002658b5ee72d753f98009962d7b9a548cdd600265931ee6010d37d8009962d7b9b548cdf6
  | 6, 5, 0 => 0x2658b5a53f8ee0b9800995ee6c92337c1860025b8b5ee6952323d8009962d7b9a551cdf6002658b5a548cd50b98009962d7b9af48cdf6002658b5ee5d4460eda658b5ee6952337c8b7885ee77dd66952337dc009962d7b9233b8466002658b5ee74da5535800995ee3f8df1181d6002658b5ee694df1a5800995ee6c92323c1d60022d7b9a148cdf031a7c9962d7b9803f8df7
  | 6, 5, 1 => 0x9962d885ee6412337dc009962d7b9805d50d6002658b5ee695552d58009962d3f8df1182e6002658b5ee4e5231198007b9a537c720740c60026583dee69523309a768b5ee77da548cdf7002658b5ee694fd37d8009962d7a9a548cb56002658c58048cdf0b98009962d7b9233c43a6002658b5ee48cdf1118009962d7b9a555d2360027c8b5ee5f52337d8009962d7b9c451cab6
  | 6, 5, 2 => 0x2738b5ee694fe33d8009962d789a53f8df60026590dee694fe3158009962d7b9a548ccd6002658b5a548cb50998009962d7b9c948cdf6002658b6177b97548d8009f62d7b99537c726002658b5ee695232f98009962d7b9a541cdf6002658e5ee6012337d8009962d7b9cb6955268b62177dd66952337de658b6077b9df6957570022d7b9a53f88f031a658b5ee77d8b48cdf7
  | 6, 5, 3 => 0x2658b5ee6015748d800995ee48c8f1181d6002658b5ee69514331a658b5df715a548cdf7002658b5ee7292337d8008b5ee6951f37c0c6002658b5ee74da5155a7c9962d7b97d48cdf70022d859ee74d2337d8009962d7b9a448cdf69962d7b9df695523f9c009962d7b98051cdf6002657b9a559cdf0758009962d7b9a548cd66002658b5ee695232558008b5a537c720b80c6
  | 6, 5, 4 => 0x2658b5a548ceb0b98009962d7b9b648c8369963b8b6217b9a548dc009962d7b98b37c7260022d7b99e48cdf03180092a2d7b9a537c0c6002778b5ee6951737d8009962d6956737c2e600265931ee695754358009962d7b9a5308726002658b5ee69523185800885ee7a9a548cdf6002658b6187b92337d8009962d7b9a5480df6002657b9a548c60075a829e2658b5ee695757
  | 6, 5, 5 => 0x2658b5ee6953548d8009962d869ee51cdf69962d7b9df72d2337dc009960f6952337c2e6002658b5ee6397548d8009962d7b9d33e0df6002657b9a5599230758009962d7b98848cb56002658b5a548c600b98009962d7b97548c3e6002828b5df694df1c98009962d7b98048cbe6002657c5a548cdf06580099615759a548cdf6002658b52323c460b98009962d7b98041cdf6
  | 6, 5, 6 => 0x2658b5ee6697548d8009962d7b92337c3f6002659022d7b9a53f98009962d7b8fe37c5060022d885ea6952337d8009f22d7b99548cdf6002658b5ee695442d58009962d7b9a54a8df6002658b6155dd2337d8008b5ee6952336c0c60022d7b9d369575031a658b5df759a53f8df7002658b5ee695232e1800995ee6c12337c1d6002658b5ee3f8b51198009962d7b9a148cdf6
  | 6, 5, 7 => 0x265855d66012337d8009962d7b9cc695756002658b5ee694fe23d8009962d7b9b437c656002658b5ee6152337d8009962d825a5535236002658b5ee6956e48d8009962d85dee48cc06002658b5ee6948f19d800995ee694df1c81d60022d7b9a52d472031a65885ee7a9a548cdf7002657b9a55d4a60758009962d7b9a537c7a600265931ee434df1198009962d6956648c2e6
  | 6, 5, 8 => 0x2658b5ee695672d5a658b5ee77da544cdf7002658b5ee48cab0dd800995ee6955248c1d6002658b5ee695594298009962d7b9a55d5476002658b5ee695752918009962d694df1c82e6002658b5ee72cdf1c98009962d7b9a55d4fa6002658b5a55d4a60b98009962d7b9a55487d6002658b5ee6d1a55d58009962d7b9a537c716002738b5ee6956548da789962d7b9a55d48f7
  | 6, 5, 9 => 0x2658b5ee695764c1800995ee6955e48c1d600265979d66951437d8009f62d859ee48cdf60026583dee695232d58009962d7b9a54e92368b6167b9a548cdf119c009962d7b9a54f92369963b8b5ee6952337dc009962d7b9a55b8d56002658b5ee6951f37d8009962d7b9754344669964a8b5ee6957d37dc009e22d7b9a545c8f6002658b5ee6957648d8009962d7b9a52b8726
  | 6, 5, 10 => 0x26592a2d7b9a537d8009962d7b9a548c136002658b5ee6957541d8009962d6952e37c2e6002658b5a5549230b98009962d7b9d1695756002658b5ea694fe37d8009962d7b9c348cab60022d7b9a5498df0198009962d7b9cb549236002658b5ee6952326d8009960e7b9a548cdf6002657b98037c72075800a062d77da548cdf6002587b98048cdf0318009962d7b92323c506
  | 6, 5, 11 => 0x2658b58037c720b9a6a9962d7b9a548cb57002657b9a5505230758009962d7b9a555d0d6002658b5ee6951d37d8009962d6955e48c2e6002658b5ee55d23119800996438b5ee669236002297b9a548cdf0318009962d7b94737c4669962d885ee69523361c009962d7dda548cb56002657b98048cdf0658009962d7b99e48cdf6002658b5ee600fe23d8008b5ee6951437c0c6
  | 6, 5, 12 => 0x2718b5ee695232c98008b5ee694ff37c0c69962d885ee69523355c009962d7b9a54288f6002658b5ff695232d5800a1a216952337c2e69962d7b9df48cdf0a9c008b5ee6052337c0c6002658b5ee6011f37d8009962d7b9a53f8d86002658b5ee6950337d8009962d7b9a548cdb6002658b5ee74da55d5800995ee695233301d6002658b5ee69575441a658fa2d7b9a548cb57
  | 6, 5, 13 => 0x2658b5ee694fe3558009964c7b98e434df6002658b5ee48cdf0d58009964a8b5ee600df6002738b5ee695232518009962d695233302e6002658b5df694fe2d5800996438b5ee695476002658b5ee694b51c98008b5ee6951c37c0c69962d7b9df601232d5c009c62d7b9a548ccf6002658b5a5505230b98009962d7b9232f8466002658b5ee695523ed8009962d7b90737c466
  | 6, 5, 14 => 0x2658b600694b51c98009962d7b9a52107269963a8b5ee695232d5c009962d6952f37c2e6002657b9b237c720758009722d77da548cdf6002658b5ee6857548d8009962d7b9a5424df6002658b5ee695392018009962d7b9a537c746002658b5ee6953d48d8009962d7b9ac48cdf6002657598048cdf0b98008b6167b9a548cc26002658b5ea6952323d8009962d7b9d35d4f86
  | 6, 5, 15 => 0x2658c5a548cdf0ad8009962d7b98948cdf6002657b9a55d4720758009962d7b9a5404df68b6217b9df6952337dc009962d7b9a5458df6002658b6146952337d8009962d7b9a55c11c60025b8b5ee694df1c98009962d7b98048cdb6002658b5ee74d805d5a658b5ee6952337c967002658b5ee695233958009962d7b9a54e1236002658b5ee6955228d8009962d7b9a5418df6
  | 6, 6, 0 => 0x24f8b5ee6952337d800a1a217b9a548cb56002658d22d7b9a537d8009ce2d7b9a559ccf6002658b5ee6992337d800859ee6952337c1d6002658b5ee48cb8119a7d9962d7a9a548cdf7002658b5ee6951437d8008b5ee62d2337c0c60026594a2d7b9a548d8008b5ee695233080c60026591dee6952337d800996587b98048cdf6002658b5ee600b51c98008b5ee6a52337c0c6
  | 6, 6, 1 => 0x22d7b9a5548fe0318009d62d7b9a53f8df69962183dee6952337dc009962d7b9a55d51f6002658b5ee6c52337d8009962d7b9a55d52969962d885ee69523181c009962d7b92337c2260026b8b5ee694df1bd8009962d869ee74d756002658b5ee48cdf2b58009962d695751c82e6002708b5ee6552337d800996297b9a548cdf60025b7b9d66952337d8009962d7b9a548c536
  | 6, 6, 2 => 0x2658b5ee695391558008b5ee694df1f40c6002658b5ee7212337d8009962d7b9a53fcdf6002658b5ee3f88f1198009962d7b9a548cb76002658b5ee69467181a2d885ee77d8048cdf7002657b9d6601232d58009962d7b98148cdf69de658b5ee695232d5c009962d7b9a548ce06002658b5ee694c61c98009962d8518048cdf60022d859a548cdf0b9800995ee37c721181d6
  | 6, 6, 3 => 0x2658b4df1c8460b98009962d7b92337c4960025b8b5ee695233318009962d7b9a5488df6002657b9a548ce60758009962d7b99e5d52360025b8b5d66952337d8009964a8b5ee695756002658b5ee6491437d8009960f7b9a53f8df6001ee6952337c1d0318009962d7b9a5470df6002658b5ee6950b37d8009962d7b9a53f860600265759a548cdf0358009962d694ee1c82e6
  | 6, 6, 4 => 0x2658b5ee6954a48d8009962d7b9a51f4636002658b5ee47cdf1198009962d7dda53f8df6002658b5ee72cf837d800996297b98048cdf600265879ee6952337d8009f62d7b99548cdf60022d7b9a523c720318009962d7b9b86957569e2658b5ee759a55d5c00995ee6012337c336002658b5a54b0df0b98009962d695303f8df6002658b5ee6957248d8009962d7b980450df6
  | 7, 0, 0 => 0x2657b9a548cdf0740c70026c9962d7b9a548cdf79962d7b9df695233f0df8002658b61a7b9a55d5237002658b6217b9a537c727002658b5ee6012337c4670026590e2d7b9a53f8df7002658b5ee6952337c4b79962d7b9a548cdf3148f8002658b6007b9a537c727000008b5a548cdf0b80c6002658b5ee6957b48cdf7002658b5ee695173f8df70022d7b9a548d0d37c0c7002658b61a7b92337cab7002739962d7b9a548c8f7
  | 7, 0, 1 => 0x2658b5ee6952337c427002658b5ee77da548c8f700000a0a2d77da548cdf6002658b5ee6953948c8f70027d9962d7b99548cdf79962d7b9a56552337c468000009962d7b98b48cdf6002658b5ee6952337c607002658b5ee48cdf23c467000009962d7b9a548cc26002658b5ee695232d4a379e2658b5ee6952337c728002658b5ee74da537c727002658b5ee6952323c8a7002658b6177b9a548cdf700265961ee6952337c1d7
  | 7, 0, 2 => 0x2769962d7b9a548cdf7000009962d7b9a537c7d60026590e2d7b9a548c8f7002658b5ee48cf137c4679964c8b5ee77da548cdf8002658b5ee6956648cdf7002658b5ee6952345c8f7000009962d7b9a5548fe6002658b5a548cdf0b8277002658b6097b9a548cb57002658b61a7b92337c467002658b5ee6957548cab7002658b5ee759a548cdf700265885ee759a548cdf7002659622d6952337c2e7002658b5a548cdf0b80c7
  | 7, 0, 3 => 0x2658b5ee7598048cdf7000009962d7b9cb48cdf6000009962d7b9a523c726002658b5ee6957537ca67002658b5ee48cdf2ac4670022d7b9a548cdf030077002829962d77da548cdf7002657b9a548cfe37c1d79962d7b9a56552337c4b8002658b5ee6958e48cdf7002658b5ee694fe37c7d700000995ee6952337c1d6000008b5ee695232d40c6002868b6217b9a548cdf7002658d62d7b9a537c727002658b5ee6952337c3e7
  | 7, 0, 4 => 0x2659322d7b9a537c727002658b5ee6952337c217002658b5ee6952337cb07002658b5a548cfe37c2e7002719962d7b9a548cdf7002658b5ee72d233f8df7002658e22d7b9a548cdf7002658b5ee6957548c467002658b5fb7b9a548cdf70022d7b9a548cdf33c0c7002657b9a548cdf0741670022d7c1ee6952337c0c7000009962d6952337c2e6002658b5ee76da548cdf7002658b5ee6959a48cdf7002658b5ee69523434df7
  | 7, 0, 5 => 0x2658b5ee60123434df7002658b5ee6955e48cdf7002658b5ee69523430df7002869962d7b9a53f8df70027d9962d7b9a537c727002658b6247b9a548cdf70026590e2d7b9a548cab70026597a2d7b9a537c727002658b5ee48cdf1183b700000995ee6012337c1d6002659622d7b9a548cb57002658b5ee695232d40c7002658b5ee6955248cdf7002658b5ee6952339cdf7002658b5ee6952337ca87000009962d6953037c2e6
  | 7, 0, 6 => 0x2658b5ee695233f8b57002658b5ee694fe37ca379962d7b9a548cdf2d48f8000009962d7b9a548cb56002658b5a56552337c2e7002658b5ee6952337ccc70022d7b9c46952337c0c7002658b5ee6954148cdf7002658b5ee755a548cdf700265979ee759a548cdf79962d81dee77da548cdf80022d7b9a55e52337c0c7002658b5ee694fe3ecdf7002657b9a56552337c1d7000009962d6012337c2e6002658b5ee694fe3d4df7
  | 7, 0, 7 => 0x265931ee69523434df7002658b5ee6952337cb270022d801ee6952337c0c7002869962d7b9a548c8f7000009962d801a548cb560026597a2d759a548cdf7002879962d7b9a548cdf7000009962d7b9a548c846002658b5ee6952337c88700000995ee6c92337c1d6002658b5ee759a55d5237002658b5ee6952337c0779962d7b9df6957548cdf8a0a789962d7b9a548cdf8002658b5ee6952337c527002658b5ee6d9a548cdf7
  | 7, 0, 8 => 0x2658b5fc7b9a548cdf70022d7b9d36952337c0c7000009962d7b98048cb56002658b5ee74da53e0df700000995ee6957548c1d6002658b5ee6953b48cdf7002657b9a548cdf0b81d79965d8b5ee77da548cdf80022d885ee6952337c0c7002789964c8b5ee694df70027c9962d7b9a548cdf7002658b6097b9a53f8df70000096e2d7b9a548cdf6002658b5ee6952337ccf70026597a2d7b9a548ccc7002658b5f07b9a548cdf7
  | 7, 0, 9 => 0x2658b5a548cdf0b81d7002659922d7b9a548cdf7a1a7d9962d7b9a548cdf8000009962d6957548c2e6002657b9a548cdf2981d7002658b5ee6957548d0d7002869962d7a9a548cdf7002739962d7b9a537c727002658b5ee6957537c727002658b5ee7592337c467002657b9a548cdf3141d7002658b5f17b9a548cdf7000008b5ee694fe37c0c6002658b5ee695a148cdf7002658b5ee48cdf118427002658b6117b9a548cdf7
  | 7, 0, 10 => 0x996438b5ee77da548cdf8002658b5ee6954737cab7002658b5f87b9a548cdf7002679962d7b9a548cdf700000995ee48cdf1181d69e2658b5ee6952337c8f80027c9962d7b98048cdf7002658b5ee731a548cdf7002658b5a548cdf3142e79962d7b9df6952345cdf8002658b5ee6957948cdf7002658b5ee48cdf1183e7002658b5ee6012337ccf7002658b6277b9a548cdf7002658b5ee6959548cb570026596e2d7b9a548cdf7
  | 7, 0, 11 => 0x2658b5ee751a548cdf7002659622d7b9a53f8df7000009962d7b9a51c8606002658b5ee694fe37c0c79962d7b9a548cdf1c8468002658b5ee6956648d177002658b5ee6954748cdf7002658b5ee6952337ca47002658b5ee711a548cdf7000009962d695233b82e6002658b6097b9a548c8f7002658b5ee695233e8df7002658b5a548cdf2982e7002658b5f47b9a548cdf70026595a2d7b9a548cdf7002658b5ee6d1a548cdf7
  | 7, 0, 12 => 0x24c8b5ee6952337c0c7002658b6217b9a548cdf7002658b5ee6959e48cdf7002829962d7b99e48cdf7000009ce2d7b9a548ccf6002658b5ee6951737c727002658b5ee6017948cdf700000996437b9a548cc56002658b5ee6952341cdf7002658b6007b9a548cdf7002658b5ee745a548cdf7000008b5ee6952323c0c69962d885ee6957d48cdf8002658b5ee77da537c727000009962d48cdf1182e6002658b5ee48d0d37c467
  | 7, 0, 13 => 0x2658b5ee6952323c0c7002658b5ee6954d48cdf7002789962d7b9a55d4df7002658b5ee69523314b57000009962d7b9a53f8df6002658b5ee74da548cdf70025e8b5ee6952337c0c7002658b5ee69523440df7000009962d7b9a537c676002658b5ee695232d41d7002658b5f37b9a548cdf7002658b5ee7118048cdf7002658b6017b9a548cdf7002658b5ee6952337c807002658b5ee695232d42e70026590e2d7b9a537c727
  | 7, 0, 14 => 0x2658b6217b98048cdf7002658b5df759a548cdf7002658b5ee695754ed237002658b5ee74d233e0df7000009962d7b9232d4466000009e22d7b9a545cdf6002658b6067b9a548cdf7002739962d7b9a548ccf7002658b6007b98048cdf7002658b5ee6957548ccf7002658b5ee749a548cdf7002658b61a7b97948cdf7002658b5ee695232d4a67002659222d7b9a53f8df7002659622d7b9a548c8f70027d8b5ee6952337c0c7
  | 7, 0, 15 => 0x9962d7b9a548c8f6002709962d7b9a548cdf7002657b9a548cdf1c81d7002658b5a548cdf0b8297002658b5ee48cdf33c4679962d885ee6959548cdf8002658b5ee6952337c9d7000009962d7b9803f8df6002658b5ee69523468df7002899962d7b9a548cdf7002658b5ee74d8048cdf7002658d62d7b9a548cdf7002657b9a548cdf0741b700000996408b5ee695236002658b5ee695233f0df7000009962d7b92337c506
  | 7, 1, 0 => 0x2658b5a548cdf1c82e7002658b5ee711a55d5237002659322d7b9a548cdf7000009962d7b9a5428df6002749962d7b9a548cdf7002657b9a548cdf2d41d7002658b5ee695953f8df7002789962d7b9a545cdf700265961ee6958048cdf7002658b5ee695233f88f7002658b5ee7112337cab7002658b5ee695795d5237002658b5ee765a548cdf7a1a658b5ee77da548cdf8002658b5ee6952337c5570026b9962d7b9a537c727
  | 7, 1, 1 => 0x2738b5ee6952337c0c7000009962d7b98048c8f60027d9962d7b9a548cdf7002658b5ee5e52337c4670022d7b9a55d52337c0c7002658b5ee695232d4b17000009962d7a9a548cdf6002658b5a548cdf2d42e7002658b5ee779a548cdf7002658b5ee6952347cdf70026597a2d7b9a548cdf7002658b5ee6952948cdf7002658b5ee751a55d5237002658b5ee6952337c837002658b61a7b9d348cdf700282996297b9a548cdf7
  | 7, 1, 2 => 0x2659322d7b98048cdf7002658b5ee6e1a548cdf7002658b60a7b9a548cdf79e2658b5ee759a548cdf8002658b5ee6fda548cdf7002658b5ee6952337c2c7002658b6217b9a55d5237002658b5ee6952337c207002658b5ee7112337c4679962d7b9a548cdf2ac8f8002839962d7b9a548cdf7002829962d7b9a5470df70026592a2d7b9a548cdf7002869962d7b9a537c727002658b5ee6952337c007002658b6007b9a55d5237
  | 7, 1, 3 => 0x2658b6047b9a548cdf7002809962d7b9a548cdf7002658b5ee69575535237002658b5ee694fe37c1d70026597a2d7b98048cdf7000009962d7b9a55d4fe6002658b5ee74da55d5237002658b5ee694fe37c2e7002658b5ee6952337ca270026597a2d7b99248cdf7002658b5ee6952337c1470027d8b5ee6959548cdf7002658b5ee6959548c8f7000009962d7b9a548cd860026595e2d7b9a548cdf7002658b5fd7b9a548cdf7
  | 7, 1, 4 => 0x2658b6077b9a548cdf79962d7b9a548cdf23c468002658b5f37b92337c467002658b5ee6fd8048cdf70022d7b9a548d1737c0c7002658b5ee694fe37ca679962d7b9a548cdf2ac9f8002658b6217b92337c467000009962d7b9a548cd56002658b5ee695232d47270027d9962d7b98048cdf700278995ee6952337c1d70022d7b9df6952337c0c79962d7b9a56012337c468002658b5ee694fe37cc57002658b6007b92337c467
  | 7, 1, 5 => 0x2658b5ee6957548c5579962d7b9df6952337c318002658b5ee6952337caa70027d9962d869ee48cdf7002658b5ee6952323c2e79962d869ee6952337c4680022d7b9a548cdf0300670026590a2d7b9a548cdf7002658b6097b9a537c727002438b5ee6952337c0c7000009962d7b8fe37c466002789962d6952337c2e7002658b5fe7b9a548cdf7002658b5ee6958b48cdf7002658b5ee6952337c017002658b5ee74d2337c467
  | 7, 1, 6 => 0x9b2658b5ee6952337c8f89962d7b9a548cdf2ac468002659762d7b9a548cdf7002658b5ee695233b8df7002658b5ee695232988f7002659322d7b9a55d5237002658b5ee694df1c86f700282995ee6952337c1d7002658b5ee69523450df7002658b5ee6952337c187002658b5ee695233148f7002658b5a548cdf0b82b7002739962d7b9a548cdf7002658b5ee6952323c1d7002658b5ee6957548cdf7000008b5ee694df1c80c6
  | 7, 1, 7 => 0x2658b5ee6017548cdf7002789962d7b9a548cb57002659622d7b9a537c727002657b9a548cf837c1d7002658b5ee6953948cdf7002659122d7b9a548cdf7000009960f7b9a548cdf6002658b5ee694df1c80c70027d9962d7b9a55d5237000009962d7b9a548c606002658b5ee72da548cdf7002829962d6952337c2e7000009962d7b92323c466002658b5ee6952337c8a70026597a2d7b9a55d5237000009962d7b9a559cdf6
  | 7, 1, 8 => 0x2658f62d7b9a548cdf7002658b5a548cf837c2e70026597a2d7b92337c467002658b5ee6952345cdf7002658b60a7b9a55d5237000009962d7b9a5599236002657b9a56012337c1d7002658b5ee6952337c287002658b61a7b9a548cc27002659322d7b9a5434df7002659322d7b92337c4679962d7b9df695233f8df8002739962d7b98048cdf7002658b5ee69523470df70028a9962d7b9a548cdf7002658b5ee77da548cdf7
  | 7, 1, 9 => 0x9962d7b9a537c726002658b5ee77d8048cdf7002658b5ee6957c48cdf7000009962d7b9a55d4a66002658b5f67b9a548c8f7002658c62d6952337c2e7002658b5a56012337c2e79962d885ee6952337c728002657b9a548cdf23c1d70027d9962d7b92337c467002658b5ee6952337c067002658b5ee6f5a548cdf70022d7b9df6959548cdf70026590e2d7b9a548cdf7002658fa2d7b9a548cdf70026a9962d7b9a548cdf7
  | 7, 1, 10 => 0x9962d7b9a55492360026590e2d7b98048cdf7002658b5ee694fe37cb57002658b5ee6012345cdf79962d7b9d66952337cab8002658b5ee6952337c3a7002829962d7b9a548cb57002658e62d7b9a548cdf7002658b5a548cdf23c2e7002868b5ee6952337c0c7002658b5ee694fe37c72700265869ee6952337c1d7002659822d7b9a548cdf79962d885ee6952337cb589965c8b6217b9a548cdf8002658b5ee694df1c8677
  | 7, 1, 11 => 0x2658b5ee6958048cb5700000a1a217b9a548cdf60026b9962d7b9a548cdf7002658b6007b9a541cdf7000009962d7b98037c726002739962d7b9a55d5237002658b5ee695233e0b57000009962d7b9a5579236002658b5ee6952337c7d7002658b5b36952337c2e7002657b9a548cdf2ac1d7002658b5ee6952337c7f7002658b5ee6955248cfe7002657b9b26952337c1d7002658b61a6952337c2e70026594e2d7b9a548cdf7
  | 7, 1, 12 => 0x995ee7598048cdf6002739962d7b92337c467002779962d7b9a548cdf7002699962d7b9a548cdf7002658b5ee695232d48f7002658b5ee69575434df7002658b5ee5d52337c467002658b5ee6952337ca57000009962d7b9a548ccc60022d825ee6952337c0c7002659322d7b98e48cdf7002658b5ee6959537c727000009962d7b9a5505236002658b5ee6952323c727002658b5a548cdf2ac2e70022d7b9a54992337c0c7
  | 7, 1, 13 => 0x2658b5a548cdf1182e70026590e2d7b9a55d5237002658b5ee6955748cdf7002658b5ee695233d4df79962d7b9a548cdf33c8f8002658b5ee6957548d177002869962d7b9a548cdf700286996217b9a548cdf7002658b61a7b9a548cb57002658b5ee6952323c847002789962d7b9a53f8df7002657b9a548cdf1181d79f2658b5ee6958048cdf8002658b5a54c12337c2e7002658b5ee77da55d52379962d7b9df6952337c2e8
  | 7, 1, 14 => 0xa0a658b6217b9a548cdf8002588b5ee6952337c0c7002658b5ee6952337c767002658b5ee6952337cbe7000009962d7b9a55d4726002658b5ee695232d4ab7002658b6197b9a548cdf7002658b5ee694df1c82e7002658b5ee719a548cdf7002658de2d7b9a548c8f7002729962d7b9a548cdf7002658b5ee77d2337c467002658b5ee6952337c377002799962d7b9a548cdf700273996438b5ee695237002658b5ee695233ecdf7
  | 7, 1, 15 => 0x2658b5ee6952648cdf7002658b5ee694df298727002829962d7b9a53f8df7002789962d7b9a548c8f7000008b6167b9a548cdf60026590e2d7b92337c467002869962d7b98048cdf7002658b5ee6952337c1970026a9962d7b92337c467002658b5ee694df314727002658b5ee70da548cdf7002658b5ee6952337ca37002658b5ee69517434df7002658b5ee48d1737c467002658b5ee6952337cc47002658b5ee694df1c81d7
  | 7, 2, 0 => 0x2658b6167b9a548cdf70026592a2d885ee694df7002658b5ee694fe3e0df7000008b5ee6952337c0c6002658b5ee48cdf1183a79962d885ee6958048cdf8002658b5ee695232d4467002658b6177b9df48cdf7002658b5ee6956048cdf7002658b5ee6f1a548cb57000009965e759a548cdf6002657b9d66952337c1d7000009962d7b8df1c8466002658b6097b9a548cdf7002658b5ee6952337ca970026594e2d7b9a55d5237
  | 7, 2, 1 => 0x9962d825a53f8df6002829962d7b9a548c8f7002658b6097b98048cdf7002739962d7b99a48cdf7002658b5ee6012337ca970022d7b9a548cdf0300579962d885ee6952337c8f8002658b5ee695803f8df7002658b5ee6952337c6f7002658b5ee6952337ca17002658b5d66952337c2e70022f8b5ee6952337c0c70026596a2d7b9a548cdf7002658b5ee6952337c5070022d7b9a548cfe37c0c7002658ca2d7b9a548cdf7
  | 7, 2, 2 => 0x2658b5ee695231c8607002658b5ee6957848cdf7002658b5ee6952337c277002869962d7b9a55d5237000008b5ee6012337c0c6002659622d7b9a548cdf7002658b5ee6952337c317002658b5ee6952337c0c79962d8861a7b9a548cdf8000009962d7b9a5535236000009e2658b5ee695756002658b5ee694fe37c8f700000995a548cdf0b81d6002658b5ee6952337c047002657b9a548d0d37c1d7002658b6057b9a548cdf7
  | 7, 2, 3 => 0x2869962d7b92337c467002658b5ee694f437c727000009962d7b9a548c9d6002658b5ee759a548cb57002658b5ee6958048c8f79962d885ee6952337cab8002658b5ee6957d48cdf79962d7b9a55e52337c4680022d7b9a56552337c0c7002799962d7b9a55d5237002658b5ee6952333cc57002658b5ee695233e08f7002658b61a7b9a53f8df7002658b5a548d0d37c2e7002658b5ee6012337c507002657b9a548ce737c1d7
  | 7, 2, 4 => 0x995ee695232d41d6002658be2d7b9a548cdf7002658b5ee6952337cdb7002658b5ee6952337c337002658b5ee74da55d4df7002659222d7b9a548cdf7002658b5ee695233f8df7000009962d7b9c448cab6002829962d7b9a548cd87002658b5ee6952337c677000009962d7b9a548cdf6000009962d7b9a548c556002658b5ee694fe37cab7002659622d7b98048cdf7002658b5ee6012337c0c7996438b5ee6952337c728
  | 7, 2, 5 => 0x2658b5ee791a548cdf70022d7b9a548cdf0b80c7000009962d695232d42e6002658b6157b9a548cdf7002658b5ee695233dcdf7002658b5ee69523434b57002788b5ee6952345cdf7002658b5ee694df2d4727002658b5ee6017d48cdf7002658b5ee6952337c167002658b61a7b9a548c8f7002658b5ee6952337c057002658b6097b9a55d5237002658b6207b9a548cdf7002658b6297b9a548cdf7000009962d7b9a54c0df6
  | 7, 2, 6 => 0x2658b6097b92337c467002659662d7b9a548cdf7002658b5ee695232ac8f7002658b5ee601233f8df70022d7b9a548cdf3140c7002658b5ee695232d4a87002658b5ee694fe37c467000009962d7b98048cdf60022d7b9a548cdf0740c79962d7b9d36952337c468002658b5ee79da548cdf7002719962d7b9a548cb57000008b5ee6957548c0c6000009962d7b99248cdf6002658b61a7b9a5428df7002657b9a548cdf33c1d7
  | 7, 2, 7 => 0x2659622d7b9a55d5237002657b9a55e52337c1d7002658b5ee6957548c0c7002658b5ee69523428df7002658ca2d7b92337c467002658b6157b98048cdf7000008b5ee48cdf1180c6002828b5ee77da548cdf7002658b6087b9a548cdf7002658b5ee6959548cdf7000009962d8697948cdf6002657c5ee6952337c1d70022d7b9a548cdf2980c70026598a2d7b9a548cdf7002658b5a548cdf33c2e79e2658b5ee77da548cdf8
  | 7, 2, 8 => 0x2658b5ee48cdf1180c7002658b5ee6558048cdf79962d885ee759a548cdf80026597a2d7b9a5450df7000009962d7b9b248cdf6002658b5a55e52337c2e7002658b5ee69523464df7002658b5ee6952323c467002789962d7b9a537c727002658b5ee6e9a548cdf7002657b9c46952337c1d7002658b5ee715a548cdf700267995ee6952337c1d7002658b5ee6952337c257002659562d7b9a548cdf7002658b6027b9a548cdf7
  | 7, 2, 9 => 0x2658b5ee6953037c2e7002658b5ee6957548cfe79ce658b5ee6952337c8f8002658b5ee6952337c127002658b5ee6952337c1d700265885ee6952337c1d79962d7b9a55d52337c8f8000009962d7b9a55d5236002658b5ee759a53f8df7002658b5ee6952333cb57002658b5ee6953248cdf7002658b5ee6952337c2e700265801ee6952337c1d7002658b5ee695232d4b27002658b5c46952337c2e7002659622d7b92337c467
  | 7, 2, 10 => 0x9962d7b92337c466002658b5f97b9a548cdf79962d7b9a548cdf23c8a89962d7b9df6958048cdf8002829962d7b9a537c7270026c9962d7b9a548c8f7002658b6216952337c2e7000009962d7b9a548cee6002658b5ee6952337ca6700000995ee694fe37c1d6002658b6006952337c2e7002657b9d36952337c1d7002769962d7b9a53f8df79f6658b5ee6952337c468002658b5ee6952337cc57002658b61d7b9a548cdf7
  | 7, 2, 11 => 0x2658b5ee711a548cb57002658b5ee6012337cc57002658b5ee6552337cab7002658b5ee759a548c8f7002658b5ee6012337c1d79962d7b9df6952337c8f8000009962d7b9805d5236000009962d694fe37c2e6002658b5ee6957948cb57000009962d7b9a54e5236002658b5ee6950d3f8df7002658b5ee48cfe37c467000009962d7b9cb3f8df6002658b5ee6012337c2e7002658b5d36952337c2e7002658b5ee6952337cc27
  | 7, 2, 12 => 0x2658b5ee6956748cdf7002658b5f67b9a548cdf7002658b6007b9a548cb57002658b5ee6957748cdf70022d7b9a548cdf2d40c7002658b5ee701a548cdf700000995ee6952323c1d6002658b5ee6958037c727996438b5ee6952337c8f8002658b5ee695955d5237002658b5ee6012337ca670022d7b9a548cdf1c80c70026586a0f7b9a548cdf7002658b5ee695523f8df7002658b5ee694f837c7270027b9962d7b9a548cdf7
  | 7, 2, 13 => 0x2658b6097b9a548cbe7002657b9d66958048cdf700265979ee6952337c1d7002658b5ee74da548cb57002657b9a54a52337c1d7002658b5ee6952337cb17002819962d7b9a548cdf7002869962d7b9a148cdf7002658b5ee6552337c467002658b5ee739a548cdf7000009962d6952323c2e6002658b5ee695234348f700265931ee6952337c1d7002658b6217b9a548cb57000009962d85dee48cdf6002658b5ee694df23c727
  | 7, 2, 14 => 0x2658b5ee695233d0df7002658b5ee6952337c2970026597a2d6952337c2e7000009964c7b9a5434df6002658b5ee6957548c2e7002658b5ee6017748cdf7002658b5ee6954148cf870027d995ee6952337c1d7002659322d6952337c2e7002659262d7b9a548cdf7002658b5ee6952337c0d7002658b61a7b9a537c727002658b5ee6c92337c1d7000009962d7b9a53f8b56002658b5ee6952337c027002658b5ee6952337cc87
  | 7, 2, 15 => 0x2658b5ee694df1c8657002658b5ee694df1c86b79962d7b9df6952337c468002658b5ee695233b82e7002658b5ee694df2ac727002658b5ee7398048cdf7002657b9a548cdf074147000009962d7b98e48cdf60027d9962d6952337c2e7002658b5ee6957548cc570026592e2d7b9a548cdf7002658b5ee6952337c1b7002658b5ee694fe37ccf7000009962d7b92337c3e60022d7b9a548cdf030087002658b5ee6957548c1d7
  | 7, 3, 0 => 0x2658b5ee6952337cb57002659722d7b9a548cdf7000009962d7b9a55d50d69962d885ee6957948cdf8000009962d7b97548c466000009962d7b99a48cdf6002658b5ee4c92337c467002658b5ee48cdf1182e7002869962d7b9a547cdf7002658b5ee695232d49d7002658b5a548cdf0b82c70022d7b9a548ce437c0c7002849962d7b9a548cdf7002658b5ee6952337c727002658b5ee6957548ca67002788b5ee6952337c0c7
  | 7, 3, 1 => 0x2658b5ee6952333c8f7000009962d7b9a551cdf60022d7b9a548cdf0300a7002658b6006952337cb57002658b5ee6952337c847002658b5ee48cdf298467002658b5ee6952323c887002659322d7b9a548cb57002658b5ee695793f8df7002658b5ee6e5a548cdf7002658b5ee789a548cdf7996568b6217b9a548cdf8002658b5ee48cdf314467002658b5ee6d9a548c8f70026e9962d7b9a548cdf7002658b5ee48cdf1181d7
  | 7, 3, 2 => 0x2657b9a548cdf074187002658b5ee6956548cdf7002658de2d7b9a548cdf7002658b5ee6012337cb5700273995ee6952337c1d70026590e2d7b9a548cc570027d9962d7b9a548cb57002657b9a55d52337c1d7002828b5ee6952337c0c7002658b5ee6952337c797002658b5ee6012337c727000009962d7b9a555d2360026597a2d7b9a548cb57002869962d7b9a548cdb7002658b5ee711a53f8df7002658b5ee694df1c8467
  | 7, 3, 3 => 0x2658b5ee6952333cab7002789962d7b9a548cdf70026590e2d7b98b48cdf70022d7b9a548cf837c0c7002658b5ee6957948c8f7002739962d6952337c2e7002658b6217b9a53f8df7002658b5ee709a548cdf7002658b5a55d52337c2e79962d885ee74da548cdf89962d7b9df759a548cdf8002658b5ee6952337c087002658b6007b9a53f8df70025e96e2d7b9a548cdf7000009962d7b9a548cbe6000009962d7b9a541cdf6
  | 7, 3, 4 => 0x2658b5ee6952337c2b7002659022d885ee695237002657b9a548d1737c1d7002658b5ee6952337cd27000009962d7b9d33e0df6002658b5ee694df1c86070022d86a167b9a548cdf7002658b5ee6952337c3d70022d7b9a56012337c0c7002658b5a548cee37c2e7002657b9df6952337c1d7002658b5ee711a548c8f7002658b5ee6952337c107002658b5ee69523390df7002658b5ee74da53f8df70027e9962d7b9a548cdf7
  | 7, 3, 5 => 0x2658b6257b9a548cdf7002658b6217b9a548c8f7002658b5ee694fe3f0df7002738b5ee6952337ccf7002658b5a548cdf0b8287002789962d7b98048cdf7002658b5ee6957548c7270026590dee6952337cc57002658b5ee6952337c0a7002658b6007b9a548c8f70026590dee6952337c1d7000009962d7b9a148cdf6002658b5ee759a537c727002658b5df6952337c2e79962d7b9df69523434df80022d7b9a548cdf23c0c7
  | 7, 3, 6 => 0x9962d7b9a53f88f6002658b5ee711a548cab7002739962d7b9a548cb57002658b5ee74da548c8f7002658b5ee6952337c9470026590e2d6952337c2e7002658b5ee6955c48cdf7002829962d7b9a548cdf700000995ee694df1c81d6002658b5ee6957548cb57002658b5ee7a9a548cdf70022d869ee6952337c0c7002658b5ee6952323c807002658b5a548d1737c2e7002658b5ee6952337c997002658b5ee6952337c037
  | 7, 3, 7 => 0x2829962d7b98048cdf7002658b5ee6959248cdf70026597a2d7b9a53f8df7002658b5ee73da548cdf7002658b5ee48cdf2d44679f6658b6217b9a548cdf8000009962d7b9a547cdf6002658b5ee695233e0df7002658b5ee6952337c347002659322d7b9a53f8df70022d7b9a548cdf2ac0c7000009962d694df1c82e6002658b5ee6950d37c727002658b5ee48cdf1c84670022d7b9aa6952337c0c7002658b5ee6952337c267
  | 7, 3, 8 => 0x2658b61a6957948cdf7002658b5ee6952337c8f7002658b609695233f8df7002658b5ee6955e48d0d7002658b5ee695233d8df7002658b5ee6952345cb57002658b5ee6956737ccf7000009962d7b99e48cdf6000009964a8b5ee694df60027d9962d7b9a53f8df7002658b5ee741a548cdf7002658b5ee69575595237002658c62d7b9a548cdf7002659022d7b9a548cdf7002658b5ee6958048cdf7002658b5ee77da548cb57
  | 7, 3, 9 => 0x2658b5ee695233c4df70026597a2d7b9a548c8f7002659522d7b9a548cdf7002658b5ee6952323c837000009962d7b9a52d4726002658b61a7b9a548cdf7002659322d7b9a548c8f70022d7b9a548cdf1180c7002658b5ee6959b48cdf7002658b5ee601233e0df7002789962d7b9a55d5237000009962d7b9a548cdb6000009962d7b9d3695756002658b5ee6557948cdf70026590e2d7b9a548cb57002658f62d7b9a548cb57
  | 7, 3, 10 => 0x2869962d6952337c2e7002658b5ee6952337cab7002859962d7b9a548cdf7002658b5ee694df33c727002658b5ee6a9a548cdf7002658b5ee6c9a548cdf7002658b5ee6952337cc97002658b5ee6012337c8f7002789962d7b92337c467002658b5ee601233d8df7002658b5ee6952337c9f70027d9962d7b9a548c8f7002658b5ee69523444df7002699962d6952337c2e700286995ee6952337c1d7002658b5ee6cda548cdf7
  | 7, 3, 11 => 0x2658b5ee705a548cdf7002739962d7b9a53f8df7000009962d7b9a5450df6002657b9a548cdf074197002658b5ee6953048cdf7002658b5ee695753f8df700000996587b98048cdf6002658b5ee74d9548cdf7002658b5ee6952337cd87002658b5ee69575571237002829962d7b9a55d5237002658b61a7b98048cdf70022d885ee77da548cdf7002658b5ee6952337c657002658b5ee6952337c6b7002658b5ee48cdf1183d7
  | 7, 3, 12 => 0x2658b5ff7b9a548cdf7002658b5ee6952337c4679962d885ee77da548cdf8002829962d7b92337c467002658b60f7b9a548cdf7002658b5ee6012337cab7002658b5ee6957937c727002658b5ee6957548cf8700265825ee6952337c1d7002658b5ee6f1a548cdf70022d7b9d66952337c0c7002658b5ee6952337cd5700000996297b9a548cdf6002658b5ee6952337c3b7002889962d7b9a548cdf7002658b5f77b9a548cdf7
  | 7, 3, 13 => 0x27d9962d7b9a548cd57002658b5ee48cf837c467002658b5ee6957548c8f7000009f62d7b99548cdf6002869962d7b9a548cb57002658b5ee77da53f8df7002658b6096952337c2e7000007b9a548cdf0740c69962d7b9df74da548cdf8000009962d7b9a5470df6002658b5ee695805d5237002658b5ee711a537c727002658b5ee6952337c0f7002658b5ee72da53f8df7002658b5f47b9a537c727002658b5ee6d1a537c727
  | 7, 3, 14 => 0x2658b5ee6955748cb57
  | 8, 0, 0 => 0x9f6658b5ee6952337de6597a2d7b9a548cdf79964c8b5ee6952337dc009962d7b9a548c8f6002658b5ee694fe37da658b5ee74da548cdf79962d885ee6952337de658b6007b9a548cdf79962d7b9c46952337de658b5ee6957948cdf79962d7b9a548cdf33dc009962d7b9a548cb56002658b5a548cdf0b9a658b5ee69523434df7002657b9a548cdf075a658b5ee759a548cdf7
  | 8, 0, 1 => 0x9962d7b9a548cdf0b9e658b5ee6959548cdf7002658b5ee6012337da658b5ee695233f8df7002658b5ee6952337da659622d7b9a548cdf79962d7b9a548cdf031c008b5ee6952337c0c69962d825ee6952337de869962d7b9a548cdf7002658b5ee694df1c9a6590e2d7b9a548cdf79962d7b9a548d1737de658b5ee77da548cdf79ce658b5ee6952337de658b5ee6957548cdf7
  | 8, 0, 2 => 0x2658b5ee6952337c4679962d7b9a548cdf2ade658b61a7b9a548cdf79962d7b9a548cdf23de658b5ee6958048cdf79962d7b9a548cf837de829962d7b9a548cdf79e2658b5ee6952337de658b5ee6952337cb579962d7b9a548cdf1c9c009962d7b92337c4669962d7b9a548cdf299e658b5ee6952337cc579962d7b9a548cdf075c009962d7b9a55d5236
  | 9, 0, 0 => 0x9962d7b9a548cdf6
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
  | 0, 0 => 0xe0fe7e000000000f1f9e0000001ccd679000000e332986000000ff0e0610000001f0181f00000000ff80000000000007ff
  | 0, 1 => 0x1c07000001f0003fffffffff0003ff0000000000000fffffff000000fffffff000000ffff800000000fffe7ff000000ff007ff
  | 0, 2 => 0x3c600f1f9e0003c6000079e0003351ccd679000335000067900fccae33298600fcca000018600fc39ff0e06100fc390000061
  | 0, 3 => 0xffffffff80000ffff00fffff00ffff00007ff00ffff00007ff00ffff000000000fff800007ff00fc0000007ff00e3f800007e0
  | 0, 4 => 0xcc033500cd0003300ca00328000f0039000e000ffffff0001fffff0007fffffffff00071f0181fff0007000180000fffffffffff
  | 0, 5 => 0xff03ff00fffffff03ff00ff800ff03ff00ff800ff03ff0000000ff000000ff8000003f8e0fe7e00003f800fe000f003c600f1800
  | 0, 6 => 0x331c0203008060f1c391f0e001ff1c071f018010f1c011f00001ffffff00ffffffffc0000fffffff03fffffffffff03ffff007ff
  | 0, 7 => 0xff00051f01819ff00001f01800001c001f0001f001c000000000f00006000181ecc00051c01019331cca0332806331c07030081f
  | 0, 8 => 0xff1c071f01fffff1c071f0181fff1c071f01800ff1c071f0001fff1c071c01019ff1c070000000ff1c001f0181fff00061f0181e
  | 0, 9 => 0xffe3f81f01fe0fffccf1f0199ffffc3f1f0187fff1fff1f0181fff1c07fffffffff1c07e0fe7e0ff1c07ff3399fff1c071fff81f
  | 0, 10 => 0x3fc08ff0e06103fc08ff0200103fc08e30200003fc08000000000fc00e300000ff1fff1fff81f001ff81ffe01fffffff1f01fff
  | 0, 11 => 0x1c0006133fc0ae3028060ffc09ff02001ffffffe3ff80033fccae3328000ffc39e30e00003fccae30218603fc08e332986
  | 0, 12 => 0xfc00ff0006100e3f8e0fe06000e038e00e060cc00351c0d079cc03351ccd0610c03351c0c6790c00311ccd6790c00311c0c061
  | 0, 13 => 0xffc3900000000ffc00ff0e0610f0031ff0e0610f00311c0c0610f0000ff0e0000f0000000000000fc38ff0e0610cfc31ff0c061
  | 0, 14 => 0xfffffff0e0610ffc39fffffff0ffc3900f1f9e0ffc39ffff8610ffc39ff0e7ff0ffc39ff0e0610ffc39ff0e0000ffc39ff00061
  | 0, 15 => 0xfffc3fff0f87ff0e03ee00f87effffffffff861f0ffc6fff18613ffcfbff3e861fffc3fff0f8610fffffff0e7ff0f03c6ff0e79e
  | 1, 0 => 0x330000000000000fcc8e33218630fcc2e33098600fc00e30018600e0c8e032180f000c6003199e3000c200f1f9e3000c20030986
  | 1, 1 => 0x33fccae33298633fccae33280033fccae30018633fccae03218033fcca003098633fcca000000033fc00e332986330000e332800
  | 1, 2 => 0x33fcfbe3329e733fccfe33299f33ffffe33298633fccafffffff33fcca1ccd67933fccaff3399f33fccae3ff98633fccae332fff
  | 1, 3 => 0xfffccfff3399fcce0cdfc33199ffffffe3ff986ccff35e3cd1863ffcfbe33e986fffccfe33398633ffffe332fff330335e332e79
  | 1, 4 => 0xc3ff0ce3c3618c0030400c1618c003040000000c0000000c1000000000000061800030000c06003ffcfbff3e9e73c00f31c3c9e7
  | 1, 5 => 0x331f3203cce660c03311ccc6610003f800fe66000033500cc67900033000cc660000330000000000000000cc0000000000000660
  | 1, 6 => 0x3351c006790000001ccd6790000001c006790000001c00000000000000066000000000000000000001c00000c0033400cd678
  | 1, 7 => 0x1ccc679c003041cc1679c003041c00679c000001cc16790003001cc06793300ca1c32e790c00311c0c679cc00051c01679
  | 1, 8 => 0xccfcca1ccd186cc00311ccd061cc00001ccd000cc00000000000c003341ccd6790003301ccc6790003301c0067900033000cc660
  | 1, 9 => 0xcc03350000000cc03301ccd679cc03041ccd679cc00001ccd679cc00001ccd000cc00001c00679cc03301ccd660cc03041ccd618
  | 1, 10 => 0xcc03351c00000cc033500cd678cc033500cc660cc033500cc000cc03350000660cc033500c1618cc0335e332986cc03351c0c061
  | 1, 11 => 0xcc03351ccd679cc03351ccd679cc03351ccd660cc03351ccd618cc03351ccd000cc03351ccc679cc03351cc1679cc03351c00679
  | 1, 12 => 0xccffff1ccd7ffcc03f71ccd7ffcc03ff1ccd679cc0335fffffffcc03351cfdfffcc03351fcde7fcc03351cffe79cc03351ccd7ff
  | 1, 13 => 0xfc03371ccde7fff03ff1cffe79ff03ff1ccd679ff03351cffe79cc03fd1cff679fc03f71cfde79cf033d1ccf679ff03371ccde79
  | 1, 14 => 0x3c0000000000000000f00000000000000780cfff3dffcf679cfff3dff0e0610fff39ffce661ff1f371fcde7fff03351fcde79
  | 1, 15 => 0xf1f9e000000000079e000000000000000000000000000000000000000c003c400f17980f1fc11ff07810003c000f0780
  | 2, 0 => 0xc0030400c179ec00304000079ec0000000c179e00030000c079e3000c20030f9e0f0039000e79ef000060001f9e0003c6000079e
  | 2, 1 => 0xf000c200f1986f0fc3900f1861f0000000f1800f000000000000c003c400f179e0003c000f079e0003c0000079e00000000f079e
  | 2, 2 => 0xf003c60000000f003c000f1f9ef0030400f1f9ef0000000f1f9ef0000000f1800f00000000079ef003c000f1f80f0030400f1e18
  | 2, 3 => 0xf003c600f1800f003c600f079ef003c600c179ef003c6000079ef003c60000000f003c600f0780f003c600c1618f003c6ff0e061
  | 2, 4 => 0xf003ff00f1f9ef003c6ffffffff003c600fff9ef003c600f1ffff003c600f1f9ef003c600f1f9ef003c600f1f80f003c600f1e18
  | 2, 5 => 0xff03ff00f1f9eff03c600fff9ef003fe00fff9efc03f700fdf9ef303ce00f3f9eff03c700f1f9ef0ffff00f1ffff003f700f1fff
  | 2, 6 => 0xf3fccae3f3986f0ffc6e3f1f9e33fccae332f9e00fc00e30079e33ffcae3f2f86ff1fc71ff1f9fff1c071f01f9fff03ff00fff9e
  | 2, 7 => 0xcc03351cfd6790003c01cf07f9cc03351ccd7f90000001c007f90003f000fc7e0ffffffe3fff9ef3ffcee3f3f9ef3ffcee332986
  | 2, 8 => 0xf003f600fdffef003f600f1f9ef003c600fdf9ef003c600f1ffe00033000cc7fe00000000007fecc03f51cfd7f9cc03f51ccd679
  | 2, 9 => 0xcc03351ccd679cc03351ccd6790000001c007ff00000000007fe000000000079e0000001c006790000001c00679f003f700fdfff
  | 2, 10 => 0xf003c61cf1ffff003c600f1ffef003c600f1f9ef003c61c00679f000001cf1e79cc03351ccd7ffcc033500cc7fecc0335000079e
  | 2, 11 => 0xfc03c600f1f9efc03351cfde79fc03351ccd679fc00001cfd800f003f61cfdffff003f600fdffecc03f51cfd7ff0003f01cfc7ff
  | 2, 12 => 0xfc03f700f1f9efc03f71ccd679fc03f70000000fc03c61cfdffffc03351cfdffffc00001cfdffffc03f51cfdff9fc03c61cfdf9e
  | 2, 13 => 0xfc03f71c007fffc03f700fdffefc03f700fdf9efc03f700fd800fc03f700f1ffefc03f71cfd7f9fc03f700fc7e0fc03f700fc000
  | 2, 14 => 0xe000000ff03ff1cffffffc03f71cfdffffc03f71cfdf9efc03f71cfde79fc03f71cfd800fc03f71cf1ffffc03f71ccd7ff
  | 2, 15 => 0xe00000000000000cc000000000000000000e3c0e0f07e000e330e0cc7e0ffe007e001fe000e000e0007e000e0000000000
  | 3, 0 => 0x660000300e0fe60000e0c8e0fe18000e038e0fe060001c07e0fe01f0003f8e0fe000000000e0fe7e0000000e0fe000
  | 3, 1 => 0x3f0e0fe7e00003c0e0fe7800003c0e0fe000000000e0fe780000330e0fe660000330e0fe00000033000cc660000000e0fe660
  | 3, 2 => 0xe3f8e00e06000e3f81f0181f00e3f8000000000e3c0e0fe7e000e330e0fe7e000e000e0fe7e000e000e0fe00000e000e0007e0
  | 3, 3 => 0xe3f8e0cc7e000e3f8e0007e000e3f8e00000000e3f800fc7e000e3f800f078000e3f800cc66000e3f800cc00000e3f80000660
  | 3, 4 => 0xe3f8e0fffe000e3f8e0fe7ff00e3f8e0fe7e000e3f8e0fe7e000e3f8e0fe78000e3f8e0fe66000e3f8e0fe00000e3f8e0f07e0
  | 3, 5 => 0xe3fee0fe7fe00e3fde0fe7f900fffae0fe7e600fff9e0fe7e100e3ffe0fe7e000e3f8fffffff00e3f8e0ffffe00e3f8e3fefe6
  | 3, 6 => 0xe3f8e0fe7f833fffae3fefe600fff8e3fe7e60ffff9fffe7e1ffe3ffe0fffe000ffffe0fe7ff00ffffe0fe7e000fff8e0fe7ff
  | 3, 7 => 0xcc0335fcff679cc03351ccd679cc0000fcff00000e3f8fcfe7f900e3f8e0fe7e0cce335fccd7f900e000fc007f9c0e3fce0ff7f8
  | 3, 8 => 0xe0fe000f0e3c6e0f1ffe00e000e0007fecce3fdfcff7f9cce3fde0fe7e0cce3fd1ccd679cce3fd0000000cce3f8fcff7e0
  | 3, 9 => 0xf0e3f8e0fffe0f003c6e0fff9ef003c600f1f9ef00000e0ff80000e3f8e0fe7fe00e3f8e0fe7e000e3f8e0fe7e0000000e0fe79e
  | 3, 10 => 0x3ffff00000000000ff000000000000000000fce3fffcffffff0e3fee0ffffef0e3fee0fe7e0f0e3fe00f1f9ef0e3fe0000000
  | 3, 11 => 0xfc00000000000e000ff007e0000000ff007ff0000001c007ff000000ff0079e000000000079e000000ff006790000001c00679
  | 3, 12 => 0xfc00e0007e000fc00e00000000fc001c007ff00fc00000079e00fc00000000000fc001c0067900fc00e30018600fc0000ff800
  | 3, 13 => 0xfc00ff007ff00fc00ff007ff00fc00ff007e000fc00ff0079e00fc00ff0067900fc00ff0000000fc00e0007fe00fc00e000000
  | 3, 14 => 0xc0ff04ffc17ff33fccaff32fff33fccae3329860ffc39ff0e7fffffc07ff01ffffffc071f0181f00ffffff007ff00fc00fffffff
  | 3, 15 => 0xccff35ff007ffccff351ccd679ccff350000000ccfc00ffcd7ffcc0335ffcd679cc03351ccd679cc0000ffcd00000ff30ffcc7ff
  | 4, 0 => 0xf0ffc600f1f9ef0ffc60000000f0fc00fff1ffff003c6fff1f9ef003c600f1f9ef00000fff180000ffc0fff07ffccff35ffcd7ff
  | 4, 1 => 0xfffe000000000ff00000000000e0fe000000000e0fe0000000000000000fcfff7fffdffff0ffc6fff1ffff0ffc6ff007ff
  | 4, 2 => 0xfff8e0fe7e000fff8000000000fc00fffe7ff00fc00ff007ff00fc00e0fe00000fc00000000000e3f8fffe7e000e3f8e0fe7e0
  | 4, 3 => 0xf0fffe0000000f00000ffff800ccfffdffff7ffccfffd0000000cc0000ffff00000fff8fffe7ff00fff8ff007ff00fff8e0fe7fe
  | 4, 4 => 0xff0000e0fe000ff00001cfd800ff000000f1800ff00001ccd000ff00001c00000ff000000007ffff00000000000f0fffefffffff
  | 4, 5 => 0xff0000fffffffff0000ffff800ff0000ffff800ff0000fffe000ff0000fff1800ff0000ffcd000ff0000ff00000ff0000e0ff800
  | 4, 6 => 0xfffccaffff986fffccae332986fffc39ffff861fffc39ff0e061ff00311c0c061ff1c07ffff81fff03ffffff800ff0007ffff800
  | 4, 7 => 0xff03351c00679ff03350000000ff0000ffffe79ff0000ffff800ff00001c00679ff00000000000ff0330ffffe60ff0304ffffe18
  | 4, 8 => 0xff0000ffff800ff0000000079eff00000000000ff03c0fffff80ff0335ffffe79ff0335ffff800ff03351cfde79ff03351ccd679
  | 4, 9 => 0xff03f70000000ff03c61c00679ff00001c007ffff03c6fffff9eff03c6ffff800ff03c600f1f9eff03c60000000ff0000fffff9e
  | 4, 10 => 0xffe3f8ffff800ffe3f8e0fe7e0ffe3f80000000ffe000fffffe0ff03f7fffffffff03f71cfdfffff03f700f1f9eff03f71ccd679
  | 4, 11 => 0xffff350000000fffc00ffffffffffc00ffff800fffc00ff007fffffc000000000ffe3feffffffeffe3fdffffff9ffe3f8fffffe0
  | 4, 12 => 0xffffff00007ffffffff0000000ffffff0000000fffff8ffffffffffff80000000ffffc6fffffffffffc60000000ffff35fffffff
  | 4, 13 => 0xffffff00cc000ffffff00c1618ffffffe3ff986ffffffe332986ffffffff0e061ffffff1f0181fffffff00ff800ffffff0001800
  | 4, 14 => 0xffffff00f1800ffffff000079effffff0000000ffffff00f0780ffffff1ccd679ffffff1ccd000ffffff1c00679ffffff00cc660
  | 4, 15 => 0xffffffe0ff800fffffffcff7f9ffffffe0fe7e0ffffffe0fe000ffffffe0007e0ffffffe000000ffffff1cfdfffffffff00f1f9e
  | 5, 0 => 0xffffffffffe79ffffffffff800fffffffffe7fffffffffff1fffffffffffcd7ffffffffff007ffffffffff00000ffffffe0ffffe
  | 5, 1 => 0xffffffffffffffffffffffffe0fffffffffff9e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x68542a00000004551a8a0000002c4522800000041108820000002804020000000050180a00000000000000000000000000
  | 0, 1 => 0xc0700000150000006d55aaa00000000000000000006d55aaa0000006d55aaa0000006d55aaa0000006d55aaa0000006d55aaa
  | 0, 2 => 0x49464551f9e00494600005140025152c4567900251500004510048424110986004842000010400241128040610024110000041
  | 0, 3 => 0x6d576d55fff006d570000555006d570000555006d570000555006d570000555006d570000555006d5700005550061500000540
  | 0, 4 => 0x44022000880001100880022000050028000a000006d5700005550000006d55aaa000000050180a0000000000000006d576d55fff
  | 0, 5 => 0x5502a800aa0005502a800aa0005502a800aa0005502a800aa0005502a800aa0005502a868fe2a05502a800aa00050028000a0000
  | 0, 6 => 0x22180203008060f1429120a0010a140112000010a14011200001556fff00aa555556fff00aa5555502a86dffaaa5502a86dffaaa
  | 0, 7 => 0xaa1405170181baa1000170180aaa1c07170181faa1c071200015a00806050181e880405140101933188a0322806221c070300817
  | 0, 8 => 0xaa1c07170181faa1c07170181faa1c07170181faa1c07170181faa1c07160101daa1c071200015aa1c07170181faa1806170181e
  | 0, 9 => 0xaa71501701d4aaa5c47170191faa3c17170185faa1c07170181faa1c077f55abfaa1c077a542b5aa1c07571189faa1c07170181f
  | 0, 10 => 0x39008aa060200390088202000039008820200003900882020000290008200000ff1eaf17ab81fff1eaf17ab81faa7d571701d5f
  | 0, 11 => 0x82411380406123980a83028060b940992020015792a882aa0001390888222000079028820a00003d84a8202104039008c312882
  | 0, 12 => 0xab411ba0406155a2b8a8ae06005a038a80e0608c24353c0d0794c2631388c0610c2535380c4710c24313c4d2690c2431380c061
  | 0, 13 => 0xfb439920a0410fb439ba0e0610fb439ba0e0610fb439ba0e0610f9028ba0e0200f9028920a0000fb439ba0e0610eb431ba0c061
  | 0, 14 => 0xfb439ba0e0610fb439ff5faeb0fb439d75bacb0fb439ba0e0610fb439ba0e0610fb439ba0e0610fb439ba0e0610fb439ba0e061
  | 0, 15 => 0xafbc3fbf0f87fa5a83ead0f87e5fb6b9baae0615ab691baa40611fb4b9ba2e0610fb439ba0e0610ffd7fba0e5750fd96eba0e534
  | 1, 0 => 0x339088822200033d8cac33298632d8c2c33098622d842c31098611c0c8c032180b048c6453199e3048c24571b8e3048c24130986
  | 1, 1 => 0x33d8cac33298633d8cac33298633d8cac33298633d8cac23218433d8cac33298633d8ca822210433d8cac332986339088c332882
  | 1, 2 => 0x33fcdbc3329c733dccfc33299733d8cac33298633d8caef77bae33d8caae6732c33d8cac73398e33d8cac33298633d8cac332986
  | 1, 3 => 0xbbdccfd73399f99c4cdd43319977daeac3ba98666da62c39898637d8eac33a98633d8cac33298633fddfc332dd733b59dc332cd3
  | 1, 4 => 0xc3930c86c3618c0030404c1618c003040080410c0020004c1208800104044161840030000c06003ffcfbfb3e9e73c6cf3793c9e7
  | 1, 5 => 0x663b322bcce664c273138cc6615523b828ee66044273528cc67144233028cc660442330008844044022028cc2200021102844660
  | 1, 6 => 0x8825153c456798825153c456798825153c456798825153c45679882515384467188251510004518800003c45228c423342ccd678
  | 1, 7 => 0xcc27353ccd679c827153cc5679c827153cc5679c827153cc5679c827153cc567999259d3c676798c25353c4d6798825153c45679
  | 1, 8 => 0xcc4a623ccd32ccc26313ccd269cc02203ccd228cc02201088000cc27353ccd679cc27353ccd679cc27353ccd679cc273538cc671
  | 1, 9 => 0xcc27351088451cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc23303ccd668cc03243ccd638
  | 1, 10 => 0xcc27353ccd679cc27353ccd679cc273538cc671cc273538cc671cc273538cc671cc273514c9659cc27355198cd3cc2735388c471
  | 1, 11 => 0xcc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679cc27353ccd679
  | 1, 12 => 0xcc6f773ccd77dcc6f773ccd77dcc27353ccd679cc27357dddefbcc27357dddefbcc27353dcde7bcc27353ccd679cc27353ccd679
  | 1, 13 => 0xec2f373dcde7fdd27bd3cef679dd27bd3cef679dd27bd3cef679dd27bd3cef679dc27b53ced679cd273d3ccf679cc27353ccd679
  | 1, 14 => 0x5043c000a050050028040f02800041404050780cfb73dbecf679cfb73dba8e4714fb739bace661ee3f373fcde7fee37353fcde7b
  | 1, 15 => 0xa049464551f9ea049464551f9ea049464551f9ea049460000514a000004551a8ad043c444f17985a57c152f07815043c040f0780
  | 2, 0 => 0xe04b4645d1f9ee04b4645d1f9ee04b4645d1f9ee04b4645d1f9eb049c64571f9ea5496e455bf9ea049464551f9ea049464551f9e
  | 2, 1 => 0xf04ac245f1b8ef0269145f1acbf0028045f1a8af0028000a0000f04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9e
  | 2, 2 => 0xf04bc600a0514f04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef043c045f1f8af0038445f1e9a
  | 2, 3 => 0xf04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc640f0794f04bc604e171cf04bc628a4534
  | 2, 4 => 0xf04bc645f1f9ef04bc66df5fbef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9ef04bc645f1f9e
  | 2, 5 => 0xf54bee45fbf9ef54bee45fbf9ef54bee45fbf9ef44be645f9f9ef14bce45f3f9ef04bc645f1f9ef06fd745f1fdff06fd745f1fdf
  | 2, 6 => 0xf3dacac7f3b8ef2dbc6c7f1f9eb3d9cec773f9ea2d946c751f9e73dbcac3f2f86fa5fc757f1f9faa5d475751f9ff54bee45fbf9e
  | 2, 7 => 0xdc27b57cfd6f9d867d57cf57f9cc67757cdd7f98865557c557f95463f068fc7e0f7dbeec7fbf9ef3dbcec7f3f9ef3dbcec3b2d96
  | 2, 8 => 0xf46bf66dfdffef46bf645f9fdef44be66dfdfbef06bd66df5ffee46b766dddffea069566d55ffedc67f57cfd7f9dc67f53ced779
  | 2, 9 => 0xec6f773ccd77dec27357dddefba86d577d55fffa86d577d55fffa86d575551fdfa86d573c4577da825157d55efbf46ff76dfdfff
  | 2, 10 => 0xf86fd77df5ffff86fd77df5ffff86fd755f1fdff86fd73ce577df827957df5efbec6f777dddfffec6f777dddfffec6f7755d9fdf
  | 2, 11 => 0xfc4be655f9f9efc27b57dfdefbfc27b53ced679fc02a07dfdaaafc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdfff
  | 2, 12 => 0xfc6ff755f9fdffc6ff73ced77dfc6ff710a8555fc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc67f57dfdffbfc4be67dfdfbe
  | 2, 13 => 0xfc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77cfd7fdfc6ff778fc7f5fc6ff778fc7f5
  | 2, 14 => 0x8000e8542a0fd6fff7dffffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdffffc6ff77dfdfff
  | 2, 15 => 0x5582a8e8fe2a05582a8a8ee2205582a880aa00050e3d0e8f47e044e370e8dc7e000e150e8547e000e150e8547e000e1508000540
  | 3, 0 => 0x55a3b8a8ee6605583a8e8fe6a055c2e8e8fe3a055a2b8e8fe2e0558eafe8fe2b55582a8e8fe2a05582a8e8fe2a05582a8e8fe2a0
  | 3, 1 => 0x55e3f8e8fe7e055c3e8e8fe7a055c3e8e8fe7a055c3e8e8fe7a055a3b8e8fe6e055a3b8e8fe6e055a3b8a8ee66055a3b8e8fe6e0
  | 3, 2 => 0x55e3f8a8ae56055e3f885abd4a55e3f880aa54055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e0
  | 3, 3 => 0x55e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8c0fa7c055e3f8a8ee76055e3f8a8ee76055e3f8a8ee760
  | 3, 4 => 0x55e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e055e3f8e8fe7e0
  | 3, 5 => 0x55ebfee8fe7f455e7fde8fe7f155ebfae8fe7e455e7f9e8fe7e155e3f8e8fe7e055e3f8edfffea55e3f8edfffea55e3f8e9fefe2
  | 3, 6 => 0xd5e3fcecff7f877fbfaebfefe677fbfaebfefe65ff7f9fafe7e155e3f8e8fe7e055efffe8fe7f555efffe8fe7f555efffe8fe7f5
  | 3, 7 => 0xdda7bdfcff6f9dda7bdbcef679dd82a8fcff2a8dde7fdfcff7f9dde7fdf8fe7f1cce775fcdd7f988e555fc557f9d5e3fcecff7f8
  | 3, 8 => 0xf582a8edffaaaf0ebd6edf5ffea0e956ed55ffedde7fdfcff7f9dde7fdf8fe7f1dde7fdbcef779dde7fd90aa551dde3f8fcff7e8
  | 3, 9 => 0xf5e3f8edfffeaf5cbeeedfffbef5cbeec5fbf9ef582a8edffaaaf5ebfeedffffef5ebfee8fe7f4f5e3f8edfffeaf5cbeeedfffbe
  | 3, 10 => 0xaa9000ff55aaaaa9000ff55aaaaa90009200000fdeffffdffffff5ebfeedffffef5ebfee8fe7f4f5ebfec5fbfdef5ebfe80aa554
  | 3, 11 => 0xaafd579200555aaf150ff55feaaafd57ff55fffaafd57ff55fffaad946ff55fbeaad946d751f9eaab515ff55efbaab515be45679
  | 3, 12 => 0xaafd57fa547f5aafd57fa547f5aafd57ff55fffaafd57d751fdfaafd57d751fdfaafd57be4577daafd57d310dd7aafd579200555
  | 3, 13 => 0xaafd57ff55fffaafd57ff55fffaafd57ff55fffaafd57ff55fffaafd57ff55fffaafd57ff55fffaafd57ff55fffaafd57ff55fff
  | 3, 14 => 0xeaff57ffd5fffbbfddfff77fffbbfddfd332dd7affd7fff5ffffaafd57ff55fffaafd579701d5faafd57ff55fffaafd57ff55fff
  | 3, 15 => 0xeeff77ffddfffeeff77becd77deeff779288555eeff77ffddfffeeb735ffddefbeeb735becd679ee9220ffddaaaeeff77ffddfff
  | 4, 0 => 0xfaffd7d7f1fdffaffd792a0555faffd7fff5ffffadbc6fff5fbefadbc6d7f1f9efa9280fff5aaafaffd7fff5fffeeff77ffddfff
  | 4, 1 => 0xff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8fafe2a0ff92a892aa000fefff7fffdffffaffd7fff5ffffaffd7fff5fff
  | 4, 2 => 0xfffffffafe7f5ffffff92aa555fffffffffffffffffffffffffffffffffafe7f5ffffff92aa555fff3f8fffffeafff3f8fafe7e0
  | 4, 3 => 0xffffff92aa555ff92a8ffffaaafffffffffffffffffff92aa555ff92a8ffffaaafffffffffffffffffffffffffffffffffffffff
  | 4, 4 => 0xff92a8fafe2a0ff92a8ffffaaaff92a8d7fba8aff92a8beef228ff92a8beef228ff92a892aa000ff92a892aa000fffffffffffff
  | 4, 5 => 0xff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8ffffaaaff92a8ffffaaa
  | 4, 6 => 0xffdaeaffffbaeffdaead3ba986ffb6b9ffffaebffb6b9baae061ffb6b9baae061ff9eafffffabfff92a8ffffaaaff92a8ffffaaa
  | 4, 7 => 0xffb7bdbeef679ffb7bd92aa451ffb7bdffffefbffb7bdffffefbffb7bdbeef679ffb7bd92aa451ffb3b8ffffeeaff93acffffeba
  | 4, 8 => 0xffdbeefffffbeffdbeed7fbf9effdbeed7fbf9effd3e8fffffaaffb7bdffffefbffb7bdffffefbffb7bdffffefbffb7bdbeef679
  | 4, 9 => 0xffffff92aa555ffffffbeef77dfffffffffffffffdbeefffffbeffdbeefffffbeffdbeed7fbf9effdbee92aa514ffdbeefffffbe
  | 4, 10 => 0xfff3f8fffffeafff3f8fafe7e0fff3f892aa540fff3f8fffffeaffffffffffffffffffffffffffffffffd7fbfdfffffffbeef77d
  | 4, 11 => 0xffffff92aa555fffffffffffffffffffffffffffffffffffffffffffff92aa555fffbfeffffffefff7fdffffffbfff3f8fffffea
  | 4, 12 => 0xffffff92aa555ffffff92aa555ffffff92aa555fffffffffffffffffff92aa555fffffffffffffffffff92aa555fffffffffffff
  | 4, 13 => 0xffffffbaee775ffffff96eb75dffffffd3badd7ffffffd3badd7ffffffbaae575ffffff97abd5fffffff92aa555ffffff92aa555
  | 4, 14 => 0xffffffd7fbfdfffffffd7fbfdfffffffd7fbfdfffffffd2fa7d5ffffffbeef77dffffffbeef77dffffffbeef77dffffffbaee775
  | 4, 15 => 0xffffffffffffffffffffeff7fdfffffffafe7f5fffffffafe7f5fffffffafe7f5fffffffafe7f5fffffffffffffffffffd7fbfdf
  | 5, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 1 => 0xfffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 651 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 651 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 648 = true)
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
private theorem wjoin_624_651 : ∀ i, 624 ≤ i → i < 651 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_651 : ∀ i, 576 ≤ i → i < 651 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_651
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_651 : ∀ i, 384 ≤ i → i < 651 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_651
private theorem wjoin_0_651 : ∀ i, 0 ≤ i → i < 651 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_651
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 651 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_651 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 651 then wireAt i else 0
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
private theorem z3_c0 : span (Z 3) 3 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := z3_b0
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
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 11 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 235 → Z 5 i = true := span_ok z5_c7
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 235 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 235 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 235 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 235 → Z 5 i = true := z5_m2_0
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
private theorem z6_c50 : span (Z 6) 16 1600 = true := by decide +kernel
private theorem z6_b50 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok z6_c50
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
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1616 → Z 6 i = true := range_split z6_m0_24 z6_b50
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
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1616 → Z 6 i = true := range_split z6_m3_2 z6_m1_12
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1616 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1616 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 1 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 993 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 993 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 993 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 993 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 993 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 993 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 993 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18442502161809014784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442502161809014784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18442502161809014784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 6, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112962__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (16 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (26 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112962__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18442502161809014784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18442502161809014784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112962__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112962__k11

theorem PEqualNP.Outside.V_meta_112962__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515940765259573958472105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112962__k11.Seven.upper, PEqualNP.Outside.V_meta_112962__k11.Seven.lower⟩
