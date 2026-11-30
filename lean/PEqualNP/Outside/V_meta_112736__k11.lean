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

namespace PEqualNP.Outside.V_meta_112736__k11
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
def goal_63 : Nat := 0xfffffec0f0000000fffffec0f0000000fffffec0f0000000fffffec0f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(24, 56), (13, 29), (7, 39), (36, 44), (27, 31), (34, 50), (23, 31), (40, 41), (37, 39), (12, 44), (40, 44), (19, 49), (33, 49), (34, 42), (18, 50), (14, 30), (9, 41), (40, 42), (35, 39), (20, 52), (11, 42), (40, 56), (33, 41), (15, 31), (26, 30), (20, 28), (27, 59), (37, 52), (25, 28), (14, 38), (26, 42), (37, 44), (13, 44), (35, 49), (22, 50), (14, 44), (35, 41), (25, 29), (14, 28), (34, 38), (36, 48), (6, 38), (23, 30), (13, 41), (24, 48), (23, 39), (13, 45), (35, 50), (36, 38), (35, 38), (27, 29), (22, 28), (36, 52), (13, 28), (23, 55), (24, 30), (17, 48), (37, 41), (14, 42), (35, 43), (37, 49), (35, 42), (12, 28), (6, 39), (18, 48), (12, 29), (37, 45), (34, 48), (20, 48), (37, 53), (10, 42), (25, 41), (37, 38), (26, 28), (40, 48), (24, 28), (20, 29), (16, 48), (36, 39), (14, 46), (4, 38), (24, 29), (15, 39), (16, 28), (4, 28), (0, 48), (35, 51), (21, 28), (2, 38), (8, 28), (12, 30), (20, 30), (1, 41)]
def r1sG : List Nat := [24, 13, 7, 36, 27, 34, 23, 40, 37, 12, 40, 19, 33, 34, 18, 14, 9, 40, 35, 20, 11, 40, 33, 15, 26, 20, 27, 37, 25, 14, 26, 37, 13, 35, 22, 14, 35, 25, 14, 34, 36, 6, 23, 13, 24, 23, 13, 35, 36, 35, 27, 22, 36, 13, 23, 24, 17, 37, 14, 35, 37, 35, 12, 6, 18, 12, 37, 34, 20, 37, 10, 25, 37, 26, 40, 24, 20, 16, 36, 14, 4, 24, 15, 16, 4, 0, 35, 21, 2, 8, 12, 20, 1]
def r2sG : List Nat := [56, 29, 39, 44, 31, 50, 31, 41, 39, 44, 44, 49, 49, 42, 50, 30, 41, 42, 39, 52, 42, 56, 41, 31, 30, 28, 59, 52, 28, 38, 42, 44, 44, 49, 50, 44, 41, 29, 28, 38, 48, 38, 30, 41, 48, 39, 45, 50, 38, 38, 29, 28, 52, 28, 55, 30, 48, 41, 42, 43, 49, 42, 28, 39, 48, 29, 45, 48, 48, 53, 42, 41, 38, 28, 48, 28, 29, 48, 39, 46, 38, 29, 39, 28, 28, 48, 51, 28, 38, 28, 30, 30, 41]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [40746743766060, 16609228891676, 40854318884396, 29858866145840, 25439546973222, 16643385995305, 29751912443932, 29837526178858, 29845981242928, 16592082578460, 38581944724016, 25447935777840, 16592048566300, 38599260118058, 38582146052134, 44131043517994, 16651976580137, 16664929246252, 29845981895721, 25405321520668, 29858866146346, 44139968604713, 44131412878890, 44131412879658, 44131412616745, 16651975927340, 40832928328230, 16643453102630, 40780967979312, 38642494549030]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 15
  | 5 => 349
  | 6 => 2279
  | 7 => 1180
  | 8 => 50
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4d974bec993a7cac368d9c1c23407adbceba76889b7dc0c7cd6b1b7750a9431726b6f32707288045a5e1b7c48c907ea3984da6b2855d5381d7ccf6a
  | 5, 0 => 0x2b7c022e2b36e70b2a3c2fdf29ed7740296b128b28ec900f28dc168d2849186327ad8e9227313f6526e2ba48268c7a1925c45c3f254ac5d52443425c235284fc231edd8d22cb794c226ddec21f0d8f791de522321dd0893f1db5c9421daea5831d336f5d1d06de851ceef0971b6339881a069e6e19d1d0fb1834a75d17fb957c17f2ef5917d464ad177b0a84175356e6168819e015605b0f13a00b4c1308e92612cbf95111c0680f104c2d4b0fa5cc3e0ef623100ecb4aa30e9420750df02ca00b02f5ab0a5a757b098b5873093c177207ecb5620779a1360738396606f321f405a1a7180419048e030e261a02b3e50e01c6a7e0011ea8b900b523cb003dc596
  | 5, 1 => 0x5d8820165c5bc4cb5c59482a5c2cb7525a88e5c759f3eae45880c5935846e6525846bcd357d4e309578ad2b35618ebac55f9515c5464013f53fb00fa532ea1a352fdff3e52948f7d52873b72523dcf8251cb3ed55040af1a4f7023dd4f607da74f0e5d524e73c2a54d8fa97d4cdfd5a64c6d8ffd4c1fe9194a99c1b74a7ec7274904d66e48a266fa477bacdf4439c5664435d35f43daa37a43c9fbb34363e690411a0cb24027610a3fdac9c93f9fcd673f88e7583f280fe93ced1db13beb05fc38092b6d365a15c834c6b4fa34bc2455348daab733fcfc93338f30a43327120132861885325edb1332287dfb31ce1d0e30b91f86304c302c2ec82eb22bc328b1
  | 5, 2 => 0x889c2c30886f9b5887f6839c8791aace86c335f88641925a86095fd2853280a384ae3cc58489ca588444041983ecbca082b57716826693228244cb13823c356281efd16b8062b5167ea9c14b7d1df9a97cfd8bf07bcffc4d7bb6e8f07b3977957a89a87c7a2ca8817975c82c78e18cf7789da6df77c340c4779c9fd4770674da75233e5f74ca3c0d74404308728196297230660b6f22082a6ec6144f6e631c426d85db476c13e7636be7568b69811b056948228f68fb6ff968a82de6689f6b926801858b67ecdc9967e2009b664b434965b3f09562ca93926243ddfb5f2ac3165ef10dce5ee0d4505eb1fc815eb132c85eac82895e2467655dbbfc525db36b63
  | 5, 3 => 0xc19a9089c184527ac157c1a2c04cb9b4c01fbb85bf5298e8bd71f0a2bcc0aa54bbc71ee4bba15528bb245bacb9937077b98c9fb1b95a5fabb9259d86b90ab5c3b88d52beb723154cb6fdd469b6a3cc6fb6958386b2559881b06c6923b030e048af9eab14af8b936daf81904cae523d8eacd449bbac95e09dac1a23c3abb09435aaf2b592a8b4e8dba768e7b2a6c0aaada66399e6a5203e03a4b3097aa3c474e7a38cbafea1cb8db9a16e51dba0d80a429f49d2059e48188b9d4752939d2f158d9ac4583d9a9ad07f9a758f9c9945d38697c28b00970f9de29409d5ae9332c09692a057af90c895b18ea2b7638bf8ba438b9efcde8abaf0638a9e74868a1d7f19
  | 5, 4 => 0xefe5fab3ef70d6dfef542109ee0f3f43eadf1f47eac69cd7e94a4dcce919624be8ecd173e6af99b6e657b36de6213e36e5e9e77ee5c23f4ee53e6313e5152984e5070073e4f9ebb5e4bd1877e41f8b8ae37df72be2e6b075e2cb65e3e2b96b7de12c013be1175849e032918cdf87200bdf5649e3df009cf4dede6c45dcee6ffcdad83f51da9885c5da90189eda447399d95ec312d94ff7d1d8ee66eed8e8c4e5d7c8ade2d583c3dad5464ea1d508c2e2d5052ee7d18b6001d083bf25cfda5abecfc10520cf9baaaaceeb44ffce6f477fcd33d0c3cd0d0aebc960b878c891423fc88ed429c7d2fbb7c65e6ba8c6364c3bc541e8fac509286ac2785827c22edd5b
  | 5, 5 => 0xfffb64feff41b04afde038fbfd19cd74fbde8eb0fb8c44d6fb66b112fb096a52fadcd97afabae103fa6273d8fa1027edf9d32d98f9817839f976b4c9f934dffef57f86eff576abbbf4a21abcf4a1d1daf408e30cf2b41d9af234723bf221a11bf205f881f169be0df0c71b84f0b4f529f070646e
  | 6, 0 => 0x87600ac083138e10811448c0809d43707c407580767284d076544d307441a2a073d06f2073a1e5807178bee06dcd7ee06c73e9906b19df906aa83e806a0f18c069341f7068614a106859ddc065d3d590631dff90623cba805d1bf9105d132ca05848790058270f1053de0eb0536a7c104e74cd204d91b3504cfe10304a2b7d30451d9650431f85c0425e619041fddb203f7a40b03bc4e1f03b9e4ca039424b8038c2915035421810351e03c032c26c1031cb99702d424a8028e06ff0276de4e0270f0a70268e32c020c917501cb6eda01b0da2c01b052b5015ba8890142607d011524d300f588b400d2cec200a0b0a50083fc0b0044de7a000971dd00094a57
  | 6, 1 => 0xe7a64700e715a300e62efad0e3bcde10e2ae1e60e2170140dff27980dce77e30dbc86a40d92f77c0d8c2bd40d748f540d73b5410d5296360d28bfdc0ce0e7820cb26ec30c9536490c80e6530c7471170c680d050c5bd8530c36effe0bf5a1cd0bed97cd0be3ffc30b9658c30b8506bb0b61740f0b41d7910b3e9b630b3716a10b1d022d0af7147c0af519470ae7db880ad0faae0a9ed4870a450ed20a0424c709f35a8909f03df409ed0cb709dde17509db0d92099e2cf9097315030964386609534d290951204c093c177209308a8509229f6d08df58de08d6fd5108d010fd08cea77508c24c0a08b91fc508ad08fc0892d6c1088fc13e0885999c0883171b
  | 6, 2 => 0x15056b7a14ea855a14d9ca7014bc073c14800fa2147ca2171478c2a51440bb001438da831438b5ce13ef796e13c0c3be13a1254c137b0452135ab4b5135011bc133c75d6133622cf1333d470132182851318f457130681b112ff028012e25bb912ba71a612a3ef3a12a2e18d12948df0128f886a128e153d128c7367127fcc1a12572066123b53c211bb5fe511912a05117c6c9f112d956e112cf0ca10e4d0ef10c2d2d710b44504109728991094c6c3108d6dfb105be58b1050560c1045747f103aa9c110130d2d0f84479d0f7157fb0f6bb7840f4cb4460f3e842d0f1d4f220f1cc26f0f0ea32e0eecf1720edf44480eb48efd0eabf9e60e8ba1f30e7aff9d
  | 6, 3 => 0x1b35e8b91b2ebe321b2e92191b26b1ec1b24770d1afc76ca1ab036231aa6ae2c1a8473661a7543dd1a6b01df1a697de21a69057c1a502ac51a38e14819ffae0b19f7b75e19dd435619c50dc119acaa811995accb19801457195fc4ba1903006a18f94c8318e71bb018c5e19418b965df188fc63d1853cbba184038d517c72afb17b577ad17a28fcb179426ee17634af217616bc01756038a17442904172fbdb5172e3579172c9edc172940b416f4bd9116e968aa16c82cb916c22c9d169a44a51696c4901696b941168abb4f167eee7216764e001642b0ca1631d0491602441e15ec7f3215ad4233157c88cc156585c3153f610f15231f5a1513497c150fef9b
  | 6, 4 => 0x232d635e23235b0322ff1e5d227d7602224712a021f5f2fb21c625b821c2d94f218dee6d215bed4a2158c7c820f4f61620ee334f20bed2b120b5102e2092e6042080b2b8204229971ffca32d1fde25e81fddb2491fcdac661fc1d7dc1fa9db7a1f92d0461f84781b1f6f58b21f64287e1f40b1f31f351fd31f01a0ae1f0113411ef4fbe41eac8e6b1e99e3811e94d6421e61c7a21e46412c1e22ace71e19118e1df4908f1de6d6d51d9d3f6a1d7528f31d5eb4c31d5b138f1d35b1b81d34d2c11d28f5721ceb01671cc7c1721cc21ae81ca046f71c7200081c67ad571c4fd5821c1b380d1c1389a81c06c7141bfc24501bf18f371bb202a31ba8e2631b3c56f9
  | 6, 5 => 0x2a25a1182a24ac5929c9c7df29b13d062986c81e2944d2ec29427218293ab390291d7b16289db7bc287de69a286fd6452860e3f2282c4c2527b20afd27ad8e9227966615276eed5727651b752761067a274262f9272ac92d271c0af92710a2c3270e321a27032040270041c426fe5a3b26d994be26d843e726b7adad269cf27d2686b2d4267882c1265163c9262f3b9c262c23dc260614fc25e1e94f25bfb2802583c12225826ef325627910254d64432532ea6b250324b124ca8ed424993a06247d35e92476c96f2468e73024441c45243361de241895dc23b8b18123a38522239759de23708f7423657fba236537de235f77532335a38b2332c8b52332018e
  | 6, 6 => 0x32861885327ceb593274c3ff32631be531edca9031d106d0317fab92316f0b9b316becd9315a4b083146f457312796e430fbee6230acd89e30843acc3082e2d3306914e6305a5ddd3020e8263018e1932f9ed5c62f7c77152f3f17542f3a0f482f25560b2ed712c62eacc54d2ea1ec212e82d8542e672da42e63948d2e5ce8c32e492a822e4278472e23c6002ddc7acf2dd3b0c72db3d2c92da6a7942d80fbe62d77f2592d1d0b902d15b2c82cd8b91f2ccb393b2c4ad57d2c49028d2c224c902c1706cb2bdc6d1a2bce28e12ba593ef2b8e800e2b75363f2b6789152b2d316e2b0586a02afed15f2afeb9f82ae931522ae09e972aa7d91c2a5e4fbe2a31affe
  | 6, 7 => 0x39ee10d439d94ba639d5d0ac39816622395820513957c87e39506fb63943636d38e43aef38d81a4f38ca7f2e38ca476838b58217387730893833c58f37bdf5e537afc7eb37866f113784bb97377ad4573758db663751054e37355ab437334e0e372ec03336fb740936f346ac36b3d5e136a75b37369da7503692e320368fd9eb3687f2d83655c81135adb6fc35a464b8358cfa843575707e3571c985355a3f8f35561907354ed709353ea5f8353bf206352926d9351d18493510fb2334fc960134ecdbd434ce342b34c87da2346bedbe3460a2d1344a042034477e94344749bd337d025e332e550833266d1933201ef3331d4d4f331a168c32b211fe328f0b85
  | 6, 8 => 0x4114ea4140e4399240bba6ab40b1df4a40952961408e5c543ff1b3ea3fdd54d63fbde8583fa6ae2d3fa14d473f94d0b83f8e5e893f8917d63f79ded03f48cc143ee6ac603ecf576d3e804b943e7e37c83e67eef53e65f05e3e5889e93e3740d13e3495853e2197f13e1d41e23e19c86e3e1787fc3e13f52c3da828ff3d9d43143d891f5b3d759d933d712e043d2cf6d13ce31c9c3cd498913cb70cd13cb35d1c3c8c569c3c709b403c55f1333c370faf3c309ec03c22555c3c144d0b3c075b133be1afb33b6cdba33b55d38f3b4da7f03b22284e3ae911df3ae7d0a73ace85f93aae478a3aa243643a8ed1a33a3ec4f93a317ef33a0d2d5f39f7657e39efcfc4
  | 6, 9 => 0x48e048ae48de0c5a48aa915d484a1fff481f670d48092e6f47dc1fad479bd6974771761f4768e364476695b3475fb5234759807a4737352d472f1f1d471f487746edc15146e95f6c46c276fb46ade5e546a71765469a7725466e751a46621d9c46061df845aafb8845aa01d445a6b8fc459d13fb457ce9e8455665ca455181dd4509764244ea626c44d3bb3144b4c39744b490f244a77b0d44a5e0ed44920245446f20c744341d4f4428c148440c65d743f18ef843c88dbf43bb798643a44fc64398e7904397fdec42decf6042d9a89642d9345042d7453842d6fa7b42a671fb420f55f041d0b38c41a1460f419aab8e417553e0415e26f64152d3a141268c12
  | 6, 10 => 0x4eaf5a494ea54b154ea3d3374ea008aa4e9551954e7817e84e3aeacd4e30feb04e24dc4f4def34be4de972574ddd40bb4dd467a74dd43a164dce04254dc7106a4d9404604d8f04614d6835ec4d54c2514d4e38404d20dc184d0522bd4ce8d37e4cc978274ca0c4364c90df3d4be2b5c54bc75c214bc1fa4c4b86fea84b6f44bd4b61e6314b43fc064b367c5a4b31b3d74b2aa5824b1775224b1234654afa47af4aef72714ae52d904adb10304ad9fac64ad813ec4aba525d4aa5e98b4a9d18b04a811f3f4a5bf5944a4957e74a4940314a3a18a84a1021ad4a079a6349c2f1f649aa6efd499de2bf4979c3194962106c4957e920493630344934f8bd48ee2f96
  | 6, 11 => 0x55d8b48355d024dc559cf362557ba261557596885558a2965545d1d354dbb4e454da633554d9b58154d31b0054ba759954b5fefb54373690541fe29d5412ab5253da739953d94a1b53bea83e53bc11e753b3228f539b2a7153766503536a6b1b535b9afd5353deb85346aa80531b27ed52f41fe152e32a1152d83cd952cbbef152a7fbef529fba64529f7bf55295d8ff52916cdf5290449e5247eb045229070d521dd8e35205b3f851fdb54b518c985251554ac751042cd050f3d63550ef708950a658f450924c3e502fe964501631724fbb12c84fb1da9b4fa8ae874fa863c04fa25b594f8a8f274f77bb1e4f6cd6a04f4337e44f2ad7144f00383b4ed1996f
  | 6, 12 => 0x5d9d2f0e5d81afa35d513a285d5062b35d06d9565ce914c55c923a985c6f92b05c59482a5c22b63d5be437305b9e40915b8cab0a5b6cf6df5b67748b5b4466685b419de15b2aafd55b1c856a5b0b15e75aef6b4d5abdb0d15aae4c025a9fccc95a82c9205a57b7e95a3a7f6f59f427ff59ddaddf599f16e6595a7a005951222e592bda1e592a4fe15918e54758da297d58c3bd3f58a952bb5890fe33587dceb9586058f45841d02f581235c857fb238057dc1a7b57d2d91757b775575799dad357981f0957936a2d577fa7ce577cfc8c57701574575ee09056e6c65f56d28a0656cf1f1956b8adc256934c7f5672e7af565d012155fa041655e2e3c855e00d4b
  | 6, 13 => 0x652de1ac652973c365287fdd6518378f64ec3b3a64dfbe95648dba3964678459645d5c89645c31c9645365ba64506ced63eada5663d9222c63d49d4f63cc1f8063a95cdc63a192d2638acf126380de916371a439635f91336354f8426343286f630b7bff62fb132762ac462462aab4a0629186a06289ce1661d8781c61cacbeb61c2ff546194c2946191bb0f61878c3161660ce461481bb0614757af613bd13b612fbfda61104d2d60e511ce60c3e962604a91e86023d3335ff120485fce5da45fc9a70c5fb8f8545f9c3d365f98a71c5f642c385f634dc05f4730dd5ed137925eca6a855e5cf4c55e32b7215e1ea9b05de3bd895dca6cba5dc0b3195da28250
  | 6, 14 => 0x6b999e6d6b5cea496b564fc86b50fa1b6b1391136b0a65646af046ca6ac32f9a6a96e4656a8234f66a7784b66a77798b6a5b304c6a5b179069f51ea869cf5e9669c853e669a8d664697a9e47695fe4d2693655e0692d3cc66903275168ffa66568f336c768d926e168d60ea468d3848068c940dd68b085336857dc1e684a3f196814ae6b6814245668134ca468104b056806c5016801858b67d7311b679aee0e67961ed3673af5f16734239e671e27a766f9818866d0fe6c66801858664c1a9c6632b3ca662ed122662d86e86628f90d65e581fb65ccf43a65b3f09565acf12965a1b73d659bc3546563edc9655b56a86552e9ed65514d5365489c2465382343
  | 6, 15 => 0x72b5b260726fd7fa7259383c71df159671d8ab0471c4d2a971c04099716c39a8715b5fcd71571922713f41d6713604d3711f38427108007e70e8ab1970daecb170caec667094e468707e0a17707d5d4b706ba535705b80cb701b844b6fde726c6fbb97076faa3e596f99c3356f8e87076f7019226f6bc4636f3925df6f0617e26f0136706ef81d4b6eeef0fd6eee904b6ea524106e75901b6e73eedb6e3156af6e2099916dede8cc6de0e53a6ddd8f946dc9b71d6db1567c6d72f58c6d55ad396d327b946cb426196ca224a66c9a44756c6528a86c6352d66c13e7636c138ede6c0cf96f6c08eb346bec80e66beb8a526be7568b6bdd55766bcb12926bc7ab7a
  | 6, 16 => 0x7a09f47079fd4a7279dcfad579cff91479715e36791436eb79134aa078cac24878c8c11178c23ed97893c61a788e7a7878768da0786edb9a785bace47810c32377d3b00277caea3e77c9e2ae77c33c6177b8fdbf77b77db777a4ca37779c9fd477665e12775fc391771adf5077062fd076e3448f76dffcb676d552d276bfe6e576921639767f7a397662980b765f3271763409bb760d33a87601fb9d75f1962675e398467599bfd4758349f8757b05b3755c567675464425754016d9750bec8c75033b5d74fd45bd74c1541f74b5ebe974b59e4e749da263740a4e98740711bd7404e46b73e341c773c5a1a173b6ac43737be103731c708e72e4e7ad72e08842
  | 6, 17 => 0x8256b78f82435bd3823c356281f8d22381f7e2f181ebdfc581c588a48199b4cf818d9a2c81831c858115ff0680c5681980bfad4480bf5fb2809ff516809fa5f58082700e804f83a1804b21bb803eebfd803226f5800ed15f800e58347fb6138e7f960c2f7f8d50a47f7f38c87ef3c5187ee97d907ed7a67c7ec0d3d37e685c9b7e60bce97e5c28fa7de4a6ad7dce46727d924e3a7d0648477cef36237ce4607a7cb2d9547c8c76107c8092017c6ec5527c5cc3df7c2482037c0c76ca7c0231e97beb928d7bbda2687bb7c2aa7b78f9ed7b77141a7b370d257b10ef017b0611457ae098ff7ace48c97abb30ec7abafbee7aa70e2c7a8400097a3af9eb7a3223ef
  | 6, 18 => 0x888d19cd88659a43885bc454885aacca884b6313884a15378847cad288312cd988176d228809bff887ec156787cf462a87bb5834878245b787613c02875f26c08759805b871a62ca8718ab3586e4002686dbe0a986b25e3c867d6375867d37978654e000864c5936864adbad863c4b93861b183485e4d3c685d58be585c92b7c85bfb1f985add12885a6dfa2859f625c859c4fc985972e5d8587a68e85770422855bc94d85266f5f85201d7d84d4a581846d7b4d846abfbb846520ad845dc2508459391a8421902c83d798bb83cd53da83c2ec51839bcb6a83441bde8344193f831ffd5a82f7012a82c4b65282b5cbb582b13dda828324928281eafe826c12a6
  | 6, 19 => 0x9067e28e90583bbe90571a8c90539ba6901f39419014b935900200c78fd048e28f67d0958f5b1dec8f561fcd8f3df72d8f16fae28f124cd18ee7445a8ee125cb8ea7fd8e8e80b21c8e03bf888de242328dd4abe98db529bc8da26eab8d6eafc78d5331338d50bbf48d1d29358cc170658cae379e8c88fafd8c6bdf208c66b7398c522fb68c4b73028c22ca0a8c034e378bf26c5a8be4bf308be34d9f8bdc89f78bbcd1228bb440378baf03bd8b8670258ae92c2b8ae2f8058ad473e48ad23ff78acaaaa68a90f3578a61ad658a407c5a8a3e9f428a3720118a27988389e2b31789dbd34189bed45189b7e9ab899ab13189867d528921a23c88fb1cb5889c2c30
  | 6, 20 => 0x970ee745970528f396f8976096ca88a9969b27b396855558967d50c8961a90139606f86f95f5585f95f2c4f695c4b033957a5132956870619545b3bd95367d1f952d84f8951c0ae794b97759949861fc94649efa944c28d9944591dc94281a869426f27a93fa387993e3dbb193d8648893a3241d93957d8f9387f3139356fb8993566aa3932a29bb930eec5892fd625092f1fa1a92d7263192d7056692c49f5a92c07c2892c0287b926bdd1392509aa3924d9c75924cc4339211fbaf920b31a29205d12a91f0004291e49b4391d02bb991a67efe918b802a916aa19a915fe6f391563981913376dd912be68e90dff35d90cabdac90abe62b90a217fc907c8e5e
  | 6, 21 => 0x9df50a849de4668c9da6d8e79da0a9d29d704a089d6fc8f59d5ddd8e9d58355e9d43118c9d07c8ca9ce920829ce8810a9cd814c89cd7c86e9cd3274e9cc730ca9c97162c9c79a0d59c64f7779c4fe18a9c23baa99bfdc6b89be033f39b9f5e699b947de49b74acb79b718e509b5960639b4bbc149b3834b99b206eab9ae784289aca925a9aafbc649aad46d89a79e1599a758f9c9a6f9d909a6ec14d9a5088a29a4884fb9a3e401a9a17e6249a11fa2699b5081e9979738a996f2f4d996743729955506a98f8281698f70a1f98da40c39845e7359838bfd69801f1b297f85e2297c45f3197a726b7979933ce978fe3ee9770bcdc97707cc7974fb823972b49bc
  | 6, 22 => 0xa405b46ea3c474e7a3c45939a3ab55e4a3a2a797a35f9fd5a356deb1a3501cc8a34e9104a2eb1af9a2d337a6a2c7907aa2a14d37a2959dd3a2878fd2a2875fbea25fbebfa25d8f3aa258083ca252df2ba210f606a1d009bca1c8336ca1c2be33a163f164a1550e8fa138dcc6a137312ea1326563a10fb441a10c40f2a109bfc6a0fe1d20a0ebf3a6a0d051c2a0c89a53a0c1d40aa0c0e1c5a05598a7a04686a9a03b1e73a00d67c39fcba0f19fc0eaad9fbca0009f900f289f8abb5c9f7bdf799f5d440c9f4c8d889f1ada149f15bd259f1280a39f01764a9efb6de39eccec0a9eb5cfe19eaceaa39e3795649e306dd19e2917319e21f99c9e14409d9df92675
  | 6, 23 => 0xaad92bafaacf6b57aab09c49aa67e611aa5b9950aa189828aa0b27dbaa09bcfba9f8df53a9d900c1a9c5e82fa9bec388a9b615bea93f0c6fa9348e2ea927c778a9169de4a90b9588a8e2e7aba8e18891a8c1ce90a8b72938a88a08e4a84515efa83fa4ada83ba401a80bf0bca7cb79e9a7b44508a791a954a7876473a76714d6a761c5f0a74832bda7402b2ea72eff47a72b1c00a6fe2c77a6e9f232a6d91a4fa6cf8c91a6cf7934a6c927fea6c6e40fa6c4ce70a6b33699a69dbdd1a68fadf3a688a08aa659fc6ba640d54ca6402e78a60e9a5ba5f1f7dda5cab584a5bcd138a5860be7a57cf24da54cc840a4b971a6a4b7c48ba46cdf88a42185e1a413ad02
  | 6, 24 => 0xb3985e08b2f9fbd7b2f21abab2de02cab2cad819b2850406b22aedb1b20295ffb193d19cb1872ea0b184f7d2b17d5d6cb16fdd3fb1524a19b11cdeb2b1072594b0c28d96b0b208f8b0b05f53b092d712b08cf081b088d264b0819fafb07b80feb043c4f8b03a8612b02599dbb01037e0afdeaf70afbd5ed0af546144af455a95af35fc04af3504c1af194638af18d220aebf4213aeb89c8fae95b96eae2ec3cbae1a46bfade3b66aadbea456ad84b975ad0a27c7ad0896e6accb47d3acb904a5ac9ed1a0ac9c265eac905595ac54ac7fac4a9aa3ac44923cac2ad0f3ac16dbadabdffac9abde7cdcab78ae7eab6ed3deab6263abab455871ab19a095ab0ef50f
  | 6, 25 => 0xbb9e01f2bb9df1ffbb8a05debb1e73e5bb1d02e4baca3eaaba98ebccba847292ba5ed0feba3f65f1ba1c4224b9f80dc2b9e99bd0b9d08c15b9cd3d68b9be2bf9b9ae9075b9829e9cb9740067b96ed931b92ef723b90ac49ab8dffdc6b8d98466b8ad7f39b8a0601eb8509e1fb8391510b80a1764b7ed4b8fb7d870d8b7cc6bbeb7bdb280b7b29f24b7a351a3b7761322b755253db748e333b74203acb72f1013b709cdf7b6efaea4b6d8cd6fb6810d7db678cda6b6650d19b64679e5b6149ba4b6043ba0b601b857b5dd9537b5ac9716b5a724e5b58bc654b57eb71bb5777071b5379186b510f3bdb4d3b8d7b4568036b41ceda0b4124c57b3d2d00eb3ce4233
  | 6, 26 => 0xc341454ac33d36f0c33b7b66c3019f9cc3019b36c2eedc89c2e24138c2d4eaadc25d03a1c22bc2f8c20ef12ac1d53774c184527ac14dc08dc1212a29c10a2653c0fb0f87c0d93b04c09bccf0c099c14fc094a830c07d2ccfc05afb86c018e7bdc013db1cbfcef5f8bf6589bfbf176e63befa3302be9e307abe934fb4be70358cbe521a44be5058a7be4b0382be43ef97be3a2d8ebe33f1f2be1a6529bde87088bde7287ebdd1f6bdbd83bb92bd686013bd522f4bbd50df20bd336f56bd08b85bbca2df68bca09cd8bc97ceffbc73d320bc51f8d3bc4af4cebc44e4cdbc42098bbc254964bc155405bc094b10bbca9038bbc0b9e7bbaeac0dbba9b4e3bba5fb60
  | 6, 27 => 0xca7fc677ca6bfb37ca30b0e2ca0f04f8c9dcccb0c9723bc0c971dd21c92d08afc929786ac92249cbc9189a62c8ff8727c8fd91fbc8f9af64c8d75c1bc8c77534c85313d9c8400c60c83b68bac7f3b449c7d44b6ec7af48afc7af3e81c765667dc71c2625c719b06ec70aca31c6ff2340c6feb5c6c6fddcc1c6e5a80bc6afe9e5c6936ca8c69134bfc6812420c65e6ba8c63b577dc5f2776ac5d17f93c5cbebe2c5a0bc33c59c8622c5938cacc58c0bb3c54edd83c52444d2c513453dc500dca1c4ec75fcc4e4b0cdc4d49b1ec4c7e97ac49133a3c48f42f4c4573584c441f0d2c42541b4c3eeda54c3d57869c396df4cc388e16cc386462ec363215ac3522b85
  | 6, 28 => 0xd1ffb53ed1efbd0bd1d895e8d1d0a598d1a7b54bd19883dbd1967790d18fd6add1729d00d1678902d15bca1bd1348cf6d0ef8261d0e0f8b2d0dd1eb3d0747275d04f4769d046bf35d00ca78ecfee193acfda5abecfd61482cf85801dcf7e45bacf79dc92cf3efdf5ce9abd74ce7d85b8ce71e443ce5ac5afce496112ce1e4839ce0cb97dce05a239cdfd96b0cdf4ccc7cdd158b1cdcf0cb5cdc5c0efcd6f5d7ccd1aeffccd03c5cbccf475fccce1b1b3ccd6a789cccb5886ccc8eefccc6b7e34cc5a1f5acc526e38cbd0e412cbcd9f62cb9f27a7cb54035dcb521ba7cb44a517cb4065b5cb386321caf4afa6caccc18dcac03323cabdc185cab28baecaae8294
  | 6, 29 => 0xd8f6c28dd8e398f2d8da3da0d8d3399bd8b54c6dd88ea7e8d88dc970d86ba574d84718c9d8220052d80d1bedd806f68bd7e3e868d7beaccdd7b0afd5d7a547b1d7884408d7867616d7766248d75d32d1d70c055fd70a1fe6d6f7dcf9d6e942bbd6b80a9dd6ad860dd6ac2b53d64774e7d643a811d62dfe99d5c70b38d5bfeeb8d5620d4dd54b856ed5218509d4fd6b31d4b4dbd7d48eede0d46c1991d447011ad3fa2926d3dd6a0ad3ca4879d3b30d2cd3988779d38e3526d38df0dcd38a77c7d36b7282d32e8c33d32b4f54d312589bd308298fd3011eefd2a19f05d29ce071d28e64c0d25e850cd24ecfdcd24421bfd2422f7ad234dbe3d20ede3fd20a5064
  | 6, 30 => 0xe12d3c39e12b4448e12b281be11ef245e1077c27e0fbb3c9e0f0fd7ae07e4a0ce017178ce0112639e0015e6ee0001163dff2b898dfd2187cdfb770c9dfaf0a59df869c66df65826edf580298df5649e3df5374bddf4bc824df332520deddf304de9978adde9709b7de7bc926de711e67de2b48bdde0a3a45ddecb329ddb835e9dda197f0dd9afd6fdd7a362cdd66eeb3dcee6ffcdcca7067dcc343c3dcac43bddca9a128dc866ef1dc763bbfdc68c8a8dc3b3906dc331ca6dc078996dbd3fb32dbbfc9c3db8b834bdb58270ddb0cbae0db0ba4e8db02f3ccdad89d74da872a8bda80909dda5e0d86da537008d9fc28ebd9d5f427d9c9a431d9b42b69d99b76ea
  | 6, 31 => 0xe8ee5800e8e2d05ee8dab305e8d128a0e83d2b9ce83b3bdfe832a85be806b5f3e7f5d1c8e7cce9e4e73ffacae6fa9990e6ea679ae6e4db97e6d7d177e6c6a498e6a3e1f4e689cb6ce65ca490e65b3ebbe6499212e632b7aee5e9e77ee5d8ff68e572c578e53e6313e537a59ae50a45ebe507d126e4bf5b63e4bf48f6e4953cd9e486fa67e47faa4ae46836a8e4653b53e45f1a38e4273571e418c980e4098050e3922b46e3489015e3451700e33301d0e32e73f5e31f9a58e2cd9d63e2b37d6ce28233c5e27abc37e2732dc8e22e762ae1fe0030e1ed99ffe1e09a37e1dc4a37e1cd63ace1c4ef9de1933521e17dadaee14a12a0e14230dee13dadcde131b75c
  | 6, 32 => 0xef924ed6ef727ca4ef4c0852ef370ff6ef0e13f6eee9dea1eed42203ee86d226ee70bfd5ee69d441ee484ac1ee4595b0ee2db70dee181b7aedfae1cdede5f620edd0674eedc88810ed9a5f50ed7b0c26ed7399e7ed559ca8ed44f554ed3b2b25ed1ce0b4ece3ed54ece17093ecd78c36ecbb064bec765e07ec30daf8ebedbbdfebeb0905ebe02e10eba4eac2eba47f2aeb70c905eb49ab8eeb15121beaead4afeaa05a8bea9b73f1ea94fe4aea87845bea7d1194ea751f2bea74cc9cea488acaea18acbfea0a409de9ffccc4e9f56816e9e5e0c2e9cf6fdfe9bf6018e99f107be998859de945fffbe942ff9ae939e943e919624be908ee1ce8f85e2ae8f04a77
  | 6, 33 => 0xf633852ff61ff699f5d240b5f5d055faf5c40a6ef5994102f58341b2f582fd0ff55b3fc5f55a79e4f5392904f52d0b17f51b0d51f503743ff500f331f486daccf486283cf4587fbff43b6ab1f427506cf4170662f3ff4591f3fab505f3e1d4aaf3521ca4f2efe03bf2ef1263f2e9132ef2e0340cf2d60a2cf2b028bdf296c63cf26d34e9f261d15ef251f23cf2363757f20eb813f20e2435f208b645f1f0c3f0f1e91563f1ba14d8f19d343af18fefa8f17885b4f16f0b5cf16c68b5f13ae97bf0fdf4d9f0d72f73f0d3738cf0cc9062f04cd8f9f0354225f02f1c02f026f925f01e1440f002dfd9efe763c3efd04255efbc91e9efbb2d48efaeab31ef990b2b
  | 6, 34 => 0xfcf7cf8afceaa3bbfcda4de7fcd77fedfc9d3e49fc94cf82fc7258b5fc6e0405fc606629fc5b533efc564cc2fc3b0294fc23a1b0fbf151fefbeef878fbee2455fbbd2346fbac66aefba6d4d6fb88ff90fb872f22fb7326b3fb633f7efb2b683efac4307ffac1ce00faba0736fab7042cfab41671fa407ab6fa072445f9c84bc8f9ba6bfdf98ed192f979ff51f971e3dbf95062c4f945cee0f923d1ecf8c920f4f8c33da4f89c901cf88d4e8ff821d21ff81669e9f813c818f80d8f9bf7f7cad5f7b6d36cf7b07101f7a6b9a4f794ffadf78ab0eff786a4aaf71b9671f719df12f706f136f6cbef38f6849336f6846db8f680b3c4f66d5357f6561caff64304bc
  | 6, 35 => 0xffe9bb3bffe65423ffe1985effcd5bcdffbed04cffb9bbdfffa9ec47ff7b92f2ff6cf4caff694a6aff62afe9ff391ac2ff37c1faff325239ff22a692fed977edfea5f6b1fe9f2fb7fe72dbc3fe5b3d21fe4d346afe2cbfc3fe26e8d5fe22bd51fe1b79eefe182bdcfe0d5df0fe08e54afdff2131fdcb1dccfdb58106fd996371fd87d655fd581bfdfd54fe89fd49d960fd34b6c1fd2716bcfd09dd3b
  | 7, 0 => 0xd8bff020cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bf5a1cd0bbdcae60b8506bb0b657f9e0b399cc60b2913090b1211600ad3837a0ac395b80ab417a50a4423ee0a376628092efea20916179c090f95ba08a9cc26089f33cb0889bb03086460ee084bb7c307fa652907ca88f7072cc772071954df06edc883068b8800065beee505fd5b9805c16e280580a2f7053de0eb051651540514648204d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b9e4ca032f5274030a85b50298d1d7027df79d024753ff020c91750143c5010142391700fce9f100d2cec200bf5a2e00ab104000a9b6ee007626be00472e260028900600276699
  | 7, 1 => 0x1abf489a1ab8ea191a8c5d501a6b01df1a3cac2519ffae0b19a03eb41995accb19421b8b18fbccf418723762184038d517b3255717a1d4e016f4bd9116be2ba416a993be16997c461660a9ab162b89361606daaf15ec7f32157dfcbb151aebab14d5f4d614ba503714b33fef148099ea14791392145efc6a145da40e1426c87513d3d5aa13bcccb013b45aae137a88fd1318f67212718a341252c7fe12518a1a11f189ee11cf33d111bc967a1162bb2611228fcc110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0eecf1720ee46b7e0edf44480ec8db060eaedc2b0e7021fb0e6bec110e239eb20df43499
  | 7, 2 => 0x26e78aef26c4925a269d98d6265163c925f1c52f25d677f72527789824fc49b024de895924ca8ed42484a3232458c7552452cdc424342e36243361de2427675d241d4e53241544ca23c7684123625cbf233e2fb22335a38b22e70b582284770822641004224712a021f5f2fb21e1a5bf21bd913e21929846216e0155216351582151742e20c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49201eedab1fe5ed231fd30aa21fcdac661face0891f2268931e99e3811e46412c1e3fc1051e268b4a1dcb9ee81dc4750a1d96888e1d919b581d2c03951cbeb3591ca116c71c4fd5821c4d369a1bf18f371babc2941b75ba961afc76ca
  | 7, 3 => 0x332af0ac33201ef3331a168c3312030732f0feb832dbd398328c7aad3237c45432227313320176c331fb38f831b123d5317830773155c7bc30f9371a30da0ebd30ad986530426352302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32e33539c2df856482dd41b8d2dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c224c902b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2ae931522addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727b687b82783a867271c0af92710a2c326e9630d
  | 7, 4 => 0x41f7bc0441d1bbf641b38e97416bc30e4114ea4140cf7f42405b27603ffd25853fcbe0843faa0f863f904bf93f594dd23f3fdaf63f39a0f53f08f0b43ef8d7bc3e7195ec3e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d37f9163c87552c3c118eb43bca0a203bb48dc83b51c5b73b4b41b53b2f7a493b2b78583ae7d0a73aca590b3a90ed8d3a2c9a1339084ce83907abd038ed936338d81a4f38a530ae3800e7bd37f376e33751054e3747a33c3728610b3726a6e3369da7503692e3203686c9cc3635668a35ee7aef35a0434c35847f2a354283933499b06f33efb1fa33cfe40333c0338b33ab47e93380075e337bd49d33645858
  | 7, 5 => 0x4e0334ef4e0075444def34be4dbd02604d94237d4d1ead174cf333df4ce293504c7f67984c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4b4314be4a9d762e4a5318cb4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be6499bdcec496505ac4964c3174926913c490ff18948f3301948509f2348476cbe4844a42a47fb653f47cd49bb47b89e9c479702754769b008470a126f46e95f6c46e268c946aad186468a39f0467a579345dd3277455ae285453eb0fa45315ed0453133a94509764244f5657844a77b0d445a49b8443626984421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425fb333425f623e422a5d5742037672
  | 7, 6 => 0x5c5f41475c5e339a5c49674a5bfab1675bf09d825bde174d5bb4500b5b419de15b1c856a5acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359fe078c59faba28598009fc591f854a58f343c758c48c985868a844584e7c465800af9357eef7d65795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e1475597d1b05547b9d854ebfe0954d9b58154d31b0054ba75995404d90853d9c15753c9293d53a382e35283cb5c51f3fa1b51a0668951940cc751554ac75153fc53513ad29950ce331750c8629350b4682e507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4ea184244e81372a4e3aeacd
  | 7, 7 => 0x69f51ea8698ccbd569312ed568d38480685cfb2867e78b16672bcafc668268046680b25b6645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65440bea651431fe64de2bae648dba396424cfef63f86b9f63e804d862ec02f962c48a1a62a9da60626c9aee6222d9da61e3275261d8781c61ae995461959945613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f7664e15f634dc05ee98ae25ecc520e5ea5d7675e6e6bde5e3d3ec55e32b7215e23e5ff5e0f9ee25e099f4d5e07eeb55df407db5d81afa35d1606c25cf912485c9d32895c909a9e5c74a7ca5c64ad2c
  | 7, 8 => 0x78d5a2f57893c61a7826769478247a4177c869c377bc7acf77a4d5ec7778a69a7733446677255e1c77161f99765bb5537634d98b762b060776257b4575e3984675a50a60758f9198755c5676754f335c753e177d751d4ba075033b5d74bf20bf74808b2273c9d6b4734110bf7333f1ae732067517306f3a572b5b2607220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6e86f1a16e69b79a6e1475e36dba8b396d508f746d2c97716d1adc806d15c5bb6c3428a26c1b06786c13e7636bfca8066bdd55766bd916aa6b528ff76b51130e6a7a24be6a154a566a108697
  | 7, 9 => 0x85a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d73831a15d582af3023828aeb1582859975823479d081e3a36a81c9af7b81a360e58199b4cf8191497781752d298115ff0680a0c4e6804f83a1804e352d800c08e37fb4639d7f29db1a7f1d799d7ed86a567ec4ae837e584d187e26d7447df19bd27d9c6bf17d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c6ec5527c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977b10ef017aee79cd7aed884c7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7
  | 7, 10 => 0x95b1eee3957a513295267c5e94f982ed94f7acee94f0857b94c9b8e99497c38494281a8693dd017f93d864889387f31393566aa39306df0193002bab926bdd13922d4f2d9224dfdb91a67efe9167163a91201bea904ea41b901a8c90900c538b8fcdd41e8f8d1c798f68ffbf8ee8e5178e2d73338de180848dc45a808d69d10f8d5e72bd8d13ca228ca5c5cb8ca504ad8c60d3658c2ce74c8c2983ba8c283f288c0f4c408bbdd7668bbcd1228b9539878b5ee6068b5e8acf8af4ea418a61ad658a3e9f4289b7e9ab899b077d89917c1f898ed1d7896d46be89404f1a884a1a7e88312cd987d0b47b87a82f6b871cce66871a62ca86e89b8e868fea9e8654e000
  | 7, 11 => 0xa264a4c8a2421a9da228bd1ea1e21acea1e0e7dda1781f09a1537116a13c7f5ea08bd44aa05598a79fbca0009fb13b5a9fa82ea49f58456f9f47bbb29f15bd259e0905099e0448249dcdfd5f9dcdace59dc9e95c9d6fc8f59d5987ce9cd7c86e9cd679fa9cc9eb919cb62c479c296cd39c172ec79be0d8e19bd87a229afd85b69acb4d9c9ab8b7ce9a8677eb9a8478e99a5088a29a14481b99eeea2499a208f7997ef51b9979738a9955506a9949cbf9993ea81599330d2b992c389698eb3ddb98c0fff498995e8e98758bd39847b04f983672d69831b2f1978f8c23977fb57d9716e5d69711b12696dc2e2596d76d9f96d169f596a2744c960124e295fd8101
  | 7, 12 => 0xb193d19cb1928328b17e4e9cb17d5d6cb151fdb6b13c39dcb0d55eebb07b80feb01eb719b01037e0afa94676af969bdaaf5c2a1baf455a95af2e2725aed44ea8aec04cbbae9f33ceae9abaf8ae7dab5fadeb8e97ade3b66aadbee75dad8192d2ad78ba00ad4d1a65acfc9db3acfa5fb3abd1ce00abadfb45ab4cedb1ab083cc7aaca9169aab824efaaa2ac27aa5c6920aa427bafaa0b27dba9f8df53a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea727e641a6efb4ada6b33699a6abb062a659fc6ba5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33d1ad6a33b3f73a309b862a2daddbea2c412e4a291472f
  | 7, 13 => 0xc13b59b7c11f18b5c0cd5560c0913df2c09048bdc0804dacc05c9a54c0579f48c0162ac8bfbcc91cbf8b44f0bf569422be855e35be713df6be5058a7bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bca33401bc97c672bc4af4cebc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6ba26f742b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b756617ab74b3e38b74203acb6d677fbb6c4d658b665dce9b645ef01b6245d62b6149ba4b5eea7e8b5caf07ab5ac9716b5777071b5183c56b511a1d5b43a8cbdb4368c92b3f83c3eb3df80e7b32ec8b4b20d9da0b1ce9eb1
  | 7, 14 => 0xce0cb97dcdffe65ccdf4ccc7cdf37e53cd974070cd5739facd44cd80ccd6c929cc576b08cc526e38cc42b533cc35c40ccbc63ce5cba5222acb54035dcb44a517cb157577cafd6bbdcaf3b50fcaae8294ca821623ca472c2aca3c7572ca33a57dc927175ac9202378c87e89e0c85a12cdc8261d77c81ab465c74e1866c74069bcc730abb0c71353fdc6a6a991c6936ca8c60e06e4c5dfd410c5c1d921c5906acac5622e4dc54f379bc54ce7a6c54bd80dc5475b0fc51cb283c4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc388e16cc34a5386c32c5e84c3210f03c2605d6dc25502c8c216fef1c200fca8c1d46443c18aba8dc1792907c167c752
  | 7, 15 => 0xdcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb8b834bdb4f75d6db44c7a0db399693db0cbae0dab80af6da86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d94ee17bd93dbef1d9042f2cd8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d89a3367d70322bed62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4a036c4d4823c91d3c8b82fd37a265ed3460116d2d8c274d29d4c98d29ce071d2869fc0d1fce127d1f178f1d18fd6add1729d00d14559c6d08c09add04f4769d04b8feecffc5625cfcea77fcfab6502cf14380ccee2f620cec24d60cea4683ace5e7691ce22c4f4ce1679b9
  | 7, 16 => 0xeafad8feeae4bbcbeaddbe6fea4becf7ea3a2400ea18acbfe9e711a8e9c00856e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee766eb92e758e99fe71c54f6e6c6a498e6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e5a9966ae56514f8e4bbaa12e4716d0fe3b8f07de36a6108e3451700e334c597e27d7739e26f020fe26bf825e1c4ef9de1933521e18661b7e173b94ee16a1d4de15485dbe1470e65e12d3c39e1077c27e0cf511de0655558e0015e6edeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd293507dcfb0037dcccb1b4dcc7593d
  | 7, 17 => 0xf9b7fa5ff979ff51f978b0ddf9771726f91bc0fbf8e49492f8d00aecf85d6e15f7f7cad5f7d55f41f7b07101f78bea83f76d0a1af7403d5df6dedd7af6d64198f6a2d07af672b767f65560c0f62e76c6f566c459f54dc236f5013eedf4b826c9f48b452bf4662174f43dba5df2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1e91563f1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefaeab31efa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ed559ca8eced04d8ec8750edec30daf8ec2f8c84ebfb57f7ebedbbdfeb80e818eb734685
  | 7, 18 => 0xfffb26d5ffe9bb3bffc22430ffbd0a64ff9b4bc7ff7b92f2ff694a6afea9ff6bfe6ceccffdb58106fd54fe89fd53b015fd2be6b5fcf7cf8afcd77fedfc4243fafc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa8d6fedfa42ca62fa0265aef9bc3353f9ba6bfd
  | 8, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f00000a0a00000a0a0000050500000505000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0x333333333333000033330000ffff0000333300003333000033330000000000002222000022220000113300001133000011110000111100000f0f0f0f0f0f
  | 0, 3 => 0x55ff000055ff00005555ffffffff0000555555555555000055550000ffff00005555000055550000555500000000000055000000550000003333ffffffff
  | 0, 4 => 0xcccccccccccc0000cccc0000cccc0000cccc000000000000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa000000000000aa000000aa00000055ff0000ffff
  | 0, 5 => 0xffff000000000000ff00ff00ff000000ff000000ff000000fafa0000fafa0000f0f0f0f0f0f00000f0f00000f0f00000eeee0000eeee0000eecc0000eecc
  | 0, 6 => 0x33003300330033000f000f000f000f0000ffffffffffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff0000ffff0000ff000000ffff0000f0f0
  | 0, 7 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055005500550000000000333333003333330033113300331133
  | 0, 8 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff0000000000ff000000ff000000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc
  | 0, 9 => 0x1ff01ff01ff01ff0133013301330133010101010101010100ffffff00ffffff00ff55ff00ff55ff00ff00ffffffffff00ff00ff0fff0fff00ff00ff00ffffff
  | 0, 10 => 0x50505050f0f0f0f0505050505050505050505050000000005000500050005000333033303330333030333330303333303030303030303030202020202020202
  | 0, 11 => 0xa000a000a000a0005ff05ff05ff05ff0555055505550555050f050f0f0f0f0f050f050f050f050f050555550505555505050505ffffffff0505050555555555
  | 0, 12 => 0xccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a00000000
  | 0, 13 => 0xf0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0e0e0e
  | 0, 14 => 0x10101010101010100fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f
  | 0, 15 => 0x1111333311113333111111331111113311111111ffffffff11111111555555551111111133333333111111111111111111111111000000001100110011001100
  | 1, 0 => 0x11ff11ff11ff11ff115511551155115511331133ffffffff1133113355ff55ff1133113333333333113311331133113311331133000000001111555511115555
  | 1, 1 => 0x22aa22aa22aa22aa2222aaaa2222aaaa22222222aaaaaaaa22222222222222222222222200000000220022002200220015151515151515151313131313131313
  | 1, 2 => 0x32323232303030303230323032303230322232223222322232003200320032003131313131313131303030303030303030003000300030002a2a2a2a2a2a2a2a
  | 1, 3 => 0x33333300333333003333323233333232333330303333303033332222333322223333000033330000333033303330333033003300330033003232323232323232
  | 1, 4 => 0x3333333333ff33ff333333333333ffff333333333333333333333333333300003333333333003300333333333030303033333333222222223333333300000000
  | 1, 5 => 0x33ff33ff33ff33ff3377337733773377333f333f333f333f3333ffff3333ffff333377773333777733333333ffffffff3333333377777777333333333f3f3f3f
  | 1, 6 => 0x54545454545454545050505050505050500050005000500044cc44cc44cc44cc4444cccc4444cccc44444444444444443f3f3f3f3f3f3f3f3737373737373737
  | 1, 7 => 0x5555505055555050555544445555444455550000555500005550555055505550554455445544554455005500ff00ff0055005500550055005500550000000000
  | 1, 8 => 0x555555555555ffff5555555555555555555555555555000055555555550055005555555550505050555555554444444455555555000000005555550055555500
  | 1, 9 => 0x5555ffff5555ffff555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff5555555577777777555555555f5f5f5f5555555555ff55ff
  | 1, 10 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ffffffffff55ff55ff55ff55ff55ff55ff000000005577557755775577555f555f555f555f
  | 1, 11 => 0x88888888000000008888000088880000880088008800880080808080808080807777777777777777770077007700770072727272727272727070707070707070
  | 1, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0008a8a8a8a8a8a8a8a8888cccc8888cccc8888aaaa8888aaaa8888888888888888
  | 1, 13 => 0xaa00aa00aa000000aa00aa00a000a000aa00aa0088008800aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0a0aaaaa0a0aaaa
  | 1, 14 => 0xaa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00eeccaa00eeccaa00aaaaaa00aaaaaa00aa00ffffffffaa00aa00ff00ff00aa00aa00aaaaaaaaaa00aa00aa00aa00
  | 1, 15 => 0xaaa0aaa000000000aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00aa88aa8888888888aa88aa8800000000aa88aa00aa88aa00aa80aa80aa80aa80
  | 2, 0 => 0xaaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0
  | 2, 1 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa0a0aaaaa0a0aaaa8888aaaa8888
  | 2, 2 => 0xaaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000
  | 2, 3 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888
  | 2, 4 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 2, 5 => 0xaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaabbbbbbbbaaaaaaaaafafafaf
  | 2, 6 => 0xaaffaaaaaaffaaaaaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaafafaaaaafafaaaaaeeeeaaaaeeee
  | 2, 7 => 0xafafafafafafafafafafaaaaafafaaaaaeaeaeaeaeaeaeaeaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaff00ff00ffaaffaaff00000000
  | 2, 8 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbaaaabbbbaaaabbbb3333bbbb3333bb33bb33bb33bb33babababababababababababa30303030
  | 2, 9 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 2, 10 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0ccc0ccc0cc00cc00ccc0ccc0c0c0c0c0ccc0ccc000000000cc88cc88cc88cc88cc00cccccc00cccc
  | 2, 11 => 0xcccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc0000cccc0000cccc000000000000
  | 2, 12 => 0xccccccccc000c000cccccccc88888888cccccccc88880000cccccccc88008800cccccccc80808080cccccccc44444444cccccccc0c0c0c0ccccccccc00cc00cc
  | 2, 13 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00cccccccccc000000ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000
  | 2, 14 => 0xccccccccddddddddcccccccccfcfcfcfccccccccccffccffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 15 => 0xcccceecccccceeccccccddddccccddddcccccececccccececcccccccffffffffccccccccffffccccccccccccffccffccccccccccfcfcfcfccccccccceeeeeeee
  | 3, 0 => 0xcececece00000000cecccecccecccecccdcdcdcdcdcdcdcdccffccffccffccffccffccccccffcccccccfcccfcccfcccfccccffffccccffffcccceeeecccceeee
  | 3, 1 => 0xd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcececfcfcececfcfcccccfcfcccccecececeeeeeeeeecececececececececececececccccccccececece0a0a0a0a
  | 3, 2 => 0xdddddddd55555555dddddddd11111111dddddddd00000000ddddccccddddccccdddd5555dddd5555ddccddccddccddccdd55dd55dd55dd55dd00dd00dd00dd00
  | 3, 3 => 0xeaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0ddffddffddffddffddddddddffffffffddddddddddddddddddddddddcccccccc
  | 3, 4 => 0xececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeac0eac0eac0eac0
  | 3, 5 => 0xeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00cc00cc00ee00ee00aa00aa00ee00ee0000000000ee00aa00ee00aa00ecececececececec
  | 3, 6 => 0xeecceecc00000000eecccccceecccccceeccaa00eeccaa00eecc0000eecc0000eec0eec0eec0eec0eeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaa
  | 3, 7 => 0xeecceecceecc0000eecceeccee00ee00eecceecceccceccceecceecceac0eac0eecceecce0c0e0c0eecceecccccccccceecceeccaa88aa88eecceeccaa00aa00
  | 3, 8 => 0xeee0eee0eee0eee0eeceeeceeeceeeceeecceeccffffffffeecceeccffccffcceecceecceeeeeeeeeecceecceecceecceecceecceecccccceecceecceeccaa00
  | 3, 9 => 0xeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeeceeeceeeceeeceeeceecceeeceecceeeaeeeaeeeaeeea
  | 3, 10 => 0xeeeeeeaaeeeeeeaaeeeeee00eeeeee00eeeeeaeaeeeeeaeaeeeececeeeeececeeeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeecccc00000000
  | 3, 11 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeecceeeeeecceeeeeecceeeecccceeeeeecceecceecceeeeeecccccccccceeeeeeccaaaaaa00eeeeeecc00000000
  | 3, 12 => 0xeeeeeeeeeeee0000eeeeeeeeeecceecceeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeecccccccc
  | 3, 13 => 0xf000f000f0000000f000f00000000000f0000000f0000000eeffeeffeeffeeffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaa
  | 3, 14 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0a0f0a0f0a0f0a0f000ff00f000ff00f000f0f0f000f0f0f000f000f000f000
  | 3, 15 => 0xf0f0f0f050505050f0f0f0f030303030f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00000f0f00000
  | 4, 0 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0
  | 4, 1 => 0xf0f0f5f5f0f0f5f5f0f0f2f2f0f0f2f2f0f0f0f0fffffffff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 4, 2 => 0xf2f2f2f2f0f0f0f0f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0f0f0fff0f0f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fafaf0f0fafaf0f0faf0f0f0faf0
  | 4, 3 => 0xf5f0f5f0f5f0f5f0f555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f333333333f3f33333f3f33333f333f333f333f333f2f2f2f2f2f2f2f2
  | 4, 4 => 0xf8f8f8f8f8f8f8f8f5fff5fff5fff5fff5f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f5f5f500000000f5f55555f5f55555
  | 4, 5 => 0xfaaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00f000f000fa00fa00aa00aa00fa00fa0000000000fa00aa00fa00aa00
  | 4, 6 => 0xfaf0faf0f0f0f0f0faf0faf0aa00aa00faf0faf000000000faf0aa00faf0aa00faeafaeafaeafaeafac8fac8fac8fac8faaafaaafaaafaaafaaafaaaf000f000
  | 4, 7 => 0xfafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000faf8faf8faf8faf8faf0faf0faf0faf0
  | 4, 8 => 0xfafafafa32323232fafafafa00000000fafafaf0fafafaf0fafafaf0f0f0f0f0fafafaaafafafaaafafafa00fafafa00fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 4, 9 => 0xfafafafafa00fa00fafafafafa000000fafafafaf8f8f8f8fafafafaf0f0f0f0fafafafaeaeaeaeafafafafac8c8c8c8fafafafaaaaaaaaafafafafa50505050
  | 4, 10 => 0xfafafafafffffffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0fafafafafaaafaaafafafafafaaaaaaa
  | 4, 11 => 0xfcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccf000f000fcccfcccccccccccfcccfccc00000000fcccccccfcccccccfc00fc00fc00fc00fafffafffafffaff
  | 4, 12 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccf0f00000fcfcccccccccccccfcfccccc00000000fcfc0000fcfc0000fcf0fcf0fcf0fcf0
  | 4, 13 => 0xfe00fe00fa00fa00fe00fe00f000f000fdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcfcccfcfcfccc
  | 4, 14 => 0xfeccfeccfa00fa00feccfecceecceeccfeccfeccccccccccfeccfecc00000000fecceeccfecceeccfeaafeaafeaafeaafe00fe00fe00fe00fe00fe00fc00fc00
  | 4, 15 => 0xfefcfefcfefcfefcfefceeccfefceeccfefafefafefafefafef0fef0fef0fef0fef0fef0f0f0f0f0feeefeeefeeefeeefeccfeccfeccfeccfeccfeccfcccfccc
  | 5, 0 => 0xfefefefeccccccccfefefefeaaaaaaaafefefefe00000000fefefeccfefefeccfefefafafefefafafefeeeeefefeeeeefefeccccfefeccccfefeaaaafefeaaaa
  | 5, 1 => 0xff005500ff005500ff000000ff000000ff00000000000000fefefefefefefefefefefefefcfcfcfcfefefefefafafafafefefefef0f0f0f0fefefefeeeeeeeee
  | 5, 2 => 0xff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff000000ff00aa00aa00aa00ff00aa0000000000
  | 5, 3 => 0xff00ff00f000f000ff00ff00f0000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055005500ff00ff0033003300ff00ff0000000000ff00fe00ff00fe00
  | 5, 4 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00
  | 5, 5 => 0xff33ff33ff33ff33ff33ff3333333333ff333333ff333333ff0fff0fff0fff0fff0fff00ff0fff00ff00ffffff00ffffff00ff00ffffffffff00ff00ff0fff0f
  | 5, 6 => 0xffaaaaaaaaaaaaaaffaaaaaa00000000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff555555ff555555
  | 5, 7 => 0xffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000
  | 5, 8 => 0xffccccccccccccccffcccccc00000000ffccaa88ffccaa88ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00
  | 5, 9 => 0xffcceeccffcceeccffcceeccffccccccffcceeccff00aa00ffcceecceecceeccffcceeccccccccccffcceecc00000000ffccccccffccccccffccccccff000000
  | 5, 10 => 0xffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccfeccffccfeccffccfcccffccfccc
  | 5, 11 => 0xfff0f0f0f0f0f0f0fff0ccc0fff0ccc0fff0aaa0fff0aaa0fff00000fff00000ffeeffeeffeeffeeffeeeeeeffeeeeeeffeeccccffeeccccffeeaaaaffeeaaaa
  | 5, 12 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0faf0fff0faf0fff0faf0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0ff000000
  | 5, 13 => 0xfffafafafffafafafffafafaff000000fffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0f0f0fff0fff0fff00000fff0fff0ff00ff00fff0fff0f0f0f0f0
  | 5, 14 => 0xffff0000f0f00000ffff0000f0000000ffff0000cccc0000ffff0000aaaa0000ffff000000000000fffcfffcfffcfffcfffcccccfffcccccfffafffafffafffa
  | 5, 15 => 0xffff0000ffff00ffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000
  | 6, 0 => 0xffff0f0f0f0f0f0fffff0a0affff0a0affff0a00ffff0a00ffff0505ffff0505ffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0f0f
  | 6, 1 => 0xffff3333ffff3333ffff3333ffff0000ffff333333333333ffff333300000000ffff2222ffff2222ffff1133ffff1133ffff1111ffff1111ffff0f0fffff0f0f
  | 6, 2 => 0xffff55ffffff55ffffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff555555555555ffff555500000000ffff5500ffff5500ffff3333ffffffff
  | 6, 3 => 0xffffaa88ffffaa88ffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffaa0000000000ffffa0a0ffffa0a0ffff8888ffff8888ffff7777ffff7777
  | 6, 4 => 0xffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaaa0ffffaaa0
  | 6, 5 => 0xffffaaffffffaaffffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaa
  | 6, 6 => 0xffffccc0ffffccc0ffffccc0ffff0000ffffccc000000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c000000000
  | 6, 7 => 0xffffccccffccccccffffccccff00cc00ffffccccfcfcccccffffccccf0f0c0c0ffffcccceeeeccccffffccccccccccccffffccccaaaa8888ffffcccc00000000
  | 6, 8 => 0xffffddddffffddddffffceceffffceceffffccccffffffffffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffff8888ffffccccffff0000
  | 6, 9 => 0xffffeecceecceeccffffeeccccccccccffffeeccaa00aa00ffffeecc00000000ffffeeaaffffeeaaffffee00ffffee00ffffee00ffff0000ffffeaeaffffeaea
  | 6, 10 => 0xffffeeeeeeeeeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000ffffeeccffffeeccffffeeccffffccccffffeeccffffaa00ffffeeccffff0000
  | 6, 11 => 0xfffff0f000000000fffff000fffff000fffff000ffff0000fffff000f000f000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeffffaaaaffffeeeeffff0000
  | 6, 12 => 0xfffffaaafffffaaafffffaaaf000f000fffffa00fffffa00fffffa00ffff0000fffff5f5fffff5f5fffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0
  | 6, 13 => 0xfffffafaffffaaaafffffafaffff0000fffffafafafafafafffffafaf0f0f0f0fffffafaaaaaaaaafffffafa00000000fffffaf0fffffaf0fffffaf0f0f0f0f0
  | 6, 14 => 0xfffffefe00000000fffffeccfffffeccfffffecc00000000fffffcfcfffffcfcfffffcccfffffcccfffffcccf000f000fffffafafffffafafffffafafffff0f0
  | 6, 15 => 0xffffffaaffffffaaffffff00ffffff00ffffff00ffff0000ffffff00fff0ff00ffffff00ff00ff00ffffff00f0f0f000ffffff0000000000fffffefefffffefe
  | 7, 0 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff000000000ffffffccffffffccffffffcc00000000
  | 7, 1 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 7, 2 => 0xfffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeecceeccffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 7, 3 => 0xffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000
  | 7, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe16fe7d1ad400385bfa717d5000e16fea55fc4e16fe7d5ad1e9400e02fea560a400385bfa957d5000e16fe8ad56400385bfa987e9000e16fe9c5fa400377bfaa67e9000e16fe7d1ab4e16fe7d5ad295400e16fe7c1b3400375bfaa6829000e16fe9b9494
  | 5, 0, 0 => 0x385d26a682973500385d1afea9a0a500385bfaa67f1ea500385bfaa6829dd5e16fea9a0a77d97600338bfaa282925500385bfaa682828500385deefe829c2500385bf9c21c047500385cdaa682925500380bfaa6829ea5e1735bfaa682925600385a99c21c0325e16fea99f57a8a56e16fe829ad5cc78600385d4b1da9a0a5
  | 5, 0, 1 => 0x2feb3ea68280a500385cc6a69ad25500385bfa0a6e847500380d6efea9a0a500385bfacda9a0a5e16fea9a0a5cc97600385a9a0a6e832500385bfaa69e20a500385bfad6829ab500385bfacba9a0a500385d8340a9925500385bfa718295e500385bfaa6828845e5b5ea9a0a5cd25600338bfaa691a0a500385e06fea560a5
  | 5, 0, 2 => 0x385bfa799c60a5002fea9a0a6e00a5002fea9a0a70c0a5002fea9a0a7140a500385bfaa684173500385d6efea99fc500385c76a6829ba500385a9a0a5cc20500385bfaa2829c2500385c76a2829735003859c60a5cc325e16fea9a0a708b66e1779bfa2c82973600385bfaa6829865e1738bfaa68e20a600385da2fea99735
  | 5, 0, 3 => 0x385bfaa68297d500385bfaa6829c9500385bfa7197a0a5e16fea9a0a7a996600385bfaa68ddba5e16feb5e0a6b47a6e16fe829ad5ccb9600385bfaec8ad73500385bfacfa9a0a500385bfa71829c2500385d1afea9870500385bfaa6829d9500385bfaa6774705e16fea99f57a8c6600385bfaa682885500385bfaa6829895
  | 5, 0, 4 => 0x385d3efea9a0a500385bfaa6618705e16fea9a0a6dcc6600385bfaa67d5e0500385bfaa693156500385d12fea9a0e5e1744bfaa682898600385bfa2c82956500385bfaa6829b85e1753bfaa6828c6600385bfaa6829c3500385bfaa69ed735e16fea9a5680973600385bfad79c60a500385bfaa6829c5500385bf9f06b5495
  | 5, 0, 5 => 0x385a99f57a832500385bfaa68dca55ce2feb9ea6829256e1729c56a682973600385bfacfa9870500385bfa0a5cc4f5e16fea8a0a55525600385bfa0a20847500385bfaa6829bd500385bfac2829ea500385bfaa6624705e5afea9a5682973600385a9a0a20832500385bfaa65cc5c500385c76a6828a5500385d130ba9a0a5
  | 5, 0, 6 => 0xe171ec56a6829736e16fea9a0a7a997600385bfaa67d1df500385bfaa6829d45e16fea9a0a57898600385bfaa6a31fa5002fea9a0a7100a5e1783d12a682925600385bfaa66e0705e16fe9c60a5cc7a6e16fea9a0a5ccd6600385bf9f57a8475e16fea9a5080973600385bfaa68298d500385bfaa67d5de500385bfaa6829be5
  | 5, 0, 7 => 0x385de2fea99fa500385bfa0a6dc475002fea9a0a7080a50031da9a0a5cc0a500385bfaa69d60a500385d4efe82847500385a9a0a6dc325002fea9a798280a500385bfaa68284e500385bfaa6829db500385bfacaa9a0a500385d4ea6828325002fea9a0a6280a500385bfaa685ca05e16f6a9a3182973600385bfaa68298b5
  | 5, 0, 8 => 0x385bfaa69e60a500385bfaa6828f55002fea9a375cc0a500385bfad1a9a0a500385bfaa68298a500385bdea6829c2500385829c211c32500385bfaa6829c4500385d92a6829735e16fea9a0a708db600385def4082925500385bfaa6828935e16fea9a0a774c6600385a9a0a5fc32500385bfaa6829bb500385c7aa6819735
  | 5, 0, 9 => 0xc86fea9a0a5ccc1600385bfa71828a55e16f6a9a5e829256002fea998a1c00a500385bfa9f8e173500385bfaa682838500385bfaa675070500385bfa6f829735e16fea9a0a5cd40600385bfaa6829c2500385c76a682973500385c16a6829735e16feb22a695a0a600385bfaa69da0a500385bfaa6634705e16fea9a0a5ccd96
  | 5, 0, 10 => 0x385bfaa68287e500385a9a0a0c828500385bfaa6829da5e16feb3ea6828c6600385d4afea9a0a500385bf9f0558f05e16fea9a4e82973600385bfaa624c705e16fea99f57a87a6e1772bfaa6829256de6fea9a568295e6002fea99c21c00a500385bfa6e82973500385bf9f56b573500385bfaa68dd73500385bfaec7c1c25
  | 5, 0, 11 => 0x385bfaa670870500385c76a65cc705e16fea9a0a6e0c6600385bfaa6829b3500385bfaa69fa0a500385bfa0a77447500385c16a65cc70500385bfaa67d5df500385bfaa691173500385bfaa69e4705e16fea9a4882973600385bfacea9a0a500385bfac29ad25500385a9a0a774325e16fea9a0a5cc96600385bfaa6628705
  | 5, 0, 12 => 0x385bfac37c1ea500385bfaa6829c6500385bfaa6829ba5e16fea9a79828a5600385bfa7082973500385a9a105cc325002fe9c60a5cc0a500385bfa7182949500385bfaa685ca5500385c2afea9a0a500385bfaa67d5b25e16fea9a4782973600385bfaa6828815002fea9a0a6e80a500385cc6a6829df5e8785cdea6829256
  | 5, 0, 13 => 0x385bfaa2829c15002fea9a0a7797c500385bfaa6a31f55e16febbaa682973600385bfa98829735e16fea9a0a5cc95600385bfacf82847500385bfa7182973500385def2982973500377bfaa6829735e177ebfa2c8295e600385b3ea682832500385bfaa6829c0500385d36fea9a0a500385bfad6829ad500385bfaa67d1ea5
  | 5, 0, 14 => 0x385d82fea99c2500385bfaa671870500385bfaa66e8705002fea9a0a2080a500385bfaa69ce0a500385bfaa6819c25002fea9a0a778a0500385bfaa67d5ad500385bfa9f829bd500385bfa0a6e0475e16feb5e0a6b4a56e16fea99ea52492600385d12a68282950036abfaa68295e500385bfae88b173500385a9a0a6e0325
  | 5, 0, 15 => 0x385bfaa685d735e16fea9a0a708c66e171da9a0a5ccc6600385bfa715cc705002fea99f57a80a500385bfaa680dc25e16fea9a79828c66e16fe8b20a5ccb96e1730bfaa6829ea600385bfaa6a25495e16fea9a0a628c66e16fea9a0a7083b600385d131da9a0a500385bfaa6829bc500385bfaa67d47a5e5afea9a31829736
  | 5, 1, 0 => 0x385c2ea6828155002fea9a0a6dc0a500385d3afea9a0a500385bfaa6829bf500353bfaa68280a5e16fea9a375ccc6600385bfaa682883500385c7aa2829735e16fea9a0a708d7600385bfaa683815500385bfaa682882500385d1309a9a0a500385d12fea9a375e16fea9a0a5cc9e600385bfaa6829875e16fea9a0a628d76
  | 5, 1, 1 => 0x385bfa718294c500385bfa9f829c25e16f6a9a5682973600385bfa6f8295e5002fe829c211c0a5e5afea9a5e82925600385bfaa682988500385bf9f57a9ad500385c76a68295e5002a6829c20c80a500385cc6a6829ea5e16fe9c60a5cca5600385bfaa69e9f5500385bfaa69de0a500385beaa6829c2500385bfaa67d5ea5
  | 5, 1, 2 => 0x385bfa7982847500385bfaa68297f500385bfaa682812500385d6efea99f5500385bfaa68dd5e500385bfaa620870500385bfae2a9973500385bfa0a62847500385a9a7982832500385a9a0a3d4325e1766bfaa682973600385bfaa67a875500385bfaa6829b7500385bfaa661c70500385a9a0a62832500385d4efea9a0a5
  | 5, 1, 3 => 0xe16fea9a0a6e8c6600377d12fea9a0a500385c76a6829c2500385bfaa69e5f5500385bfaa6829dc5de738bfaa682925600385bfaa69d20a500385bfa0a70847500385c760a5cc47500385bfaa6a120a500385bfaa683973500385bfa9f8dd735e16fea9a0a5cc98600385d031ea9a0a500385a9a0a70832500385d32fea9a0a5
  | 5, 1, 4 => 0x2fea9a0a7740a500385d4efea98705e16fe9c60a5ccc6600385bfac2829df500385bfaa662070500385bfa375cc47500385d46fea9a0a500385d12fea620a500385deefe829db5e16fea8a0a55925600385bfaa67d5c25e16fe829ad5cc99600385d12fe9c60a500385a9a375cc32500385bfaa6829b9500385bfad7a560a5
  | 5, 1, 5 => 0xe16fea7a5682973600385bf98a1c047500385ddafea9a0a5e16fea9a0a5cc94600385bfaa66dc70500385bfaa6829d8500385a998a1c032500385bfaa68ddc2500385c76a68dd73500385d42fea9a0a500385bdea68e173500385bfacca9a0a500385bfaa6829c15
  | 6, 0, 0 => 0x385bfac9a9a0a7a9800e16fea9a0a5cd17600385bfa9f82973495800e16fea9a2182973600385bfaa682973405800e16fea9a3b82973600385a9a0a578f00c9800e16fea9a0a7c1c2600385bfaa6829733b9800e16fea9a0a5f1106002fe8297349447029800e16fea9a0a5cc68600385a9a0a541250c9800e172da9a0a29432600385bfaa6a4e0a579800e16fea9a0a5cd1a6
  | 6, 0, 1 => 0x385bfaa68dd733b1b85bfaa682973494bb700385bfaa6828cb295800e172dbfa0a29447600385bfaa682973505800e16fea9a56829c2600385d132dbfaa6829b85cb6fea9a0a5cc3b700385a9a0a6b5730c9b85bfaa6829734ecc6700385d1321bfaa6829800e173abfaa649470600385d131ebfaa6829b85bfaa69320a5cca5700385d832dbfaa65cd800e16fea9a6c7e9256
  | 6, 0, 2 => 0x385d2afea9a0a5cdb85bfaa6829ea5ccd7700385bfad5a9a0a7a9800e16fea9a567d5736002fea9a0a7a95e029800e16fea9a0a5cc5e600385cb6fea9a0a5bd800e16fea9a65828c6600385bfaa688e0a5cdb85cc2fea9a0a5cd25700385bfaa682973409800e16fe8295e3c047600385d12a6828c60c9800e16fea9a375cd10600385bfaa6829df521800e16fea9a0a74d106
  | 6, 0, 3 => 0x385bfac9a99251c1b85bfaa68299757925700385ce2fea9a0a319800e16fea9a0a494a1600385bfaa695a0a2a9800e16fe829ad5cc47600385bfaa6829734d5800e16f78297349447600385bfaa6829d55cd800bfaa6829c24940a600385bfaa682925051800bfaa6829252a8a0600385bfaa697a56829800e16fea99f65cd25600385bfaa6829734f5800e16fea9973484706
  | 6, 0, 4 => 0x385cb6fea9a035cd800e16fea9a3e8295e600000e16fea9a0a775400e173acb6fea9a0a600385c12fea9a0a5cd800e16fea9a0a5cd126e16fea8a0a7bd73495c00e16fea9a0a5cd37600385a9a0a5cd250c5800e1744bfa0a31847600385bfaa69595e1c1800e16fea9a0a440a0600385df744a9a0a495800e16fea9a5c829256002a6829730c823029800e16feb06a6829c26
  | 6, 0, 5 => 0xe1721bfaa682973319c00e16fea9a0a57823600385bfad6a9a0a77db85c7afea9a0a5ccc6700385a9a0a5ccd30c9800e16fea9a4d829736002fea9a5e82925029800e16febcea6829c26e16fea9a6c52525295c00e1744bfaa682861600385c76fea9a0a5cd800e16fea98f0294706002fea99f55cd25029800e1759d02fea9a0a6e16fea9a0a7a973249c00e16fea9a565cc616
  | 6, 0, 6 => 0x385a9a0a5cd250c9800bfaa6829733c00a600385a9a0a5cc7a0c9b85bfaa695a0a5ccbd700385d02fea9a0a319800e16fea9a6c829c26002fea995e49470029800e175bd12fea9a0a600385c8afea9a0a295800e16fea9a0a73973600385a9973440700c9b85cb6fea9a0a5ccc6700385bfaa695a0a5f1800bfaa6829252a80a600385bfad28295e495800e16fea9a0a5cc1a6
  | 6, 0, 7 => 0x385cb6feb26a6829800e1771bfaa65cc70600385bfadfa9973495b85bfaeba8a0a5cd257e6385bfaa695a0a5cdc00e16feb5ea6a320a600385bfaa682973225800e16fea9a0a709ad600385be2a695a0a5cd800e16fea9a6282925600385bfaa689173159b85dfb38bfaa6829257e16fea9a3182973175c00e16a6a4e0a5cc32600385bfaa69160a5cd800e16fea9a0a735736
  | 6, 0, 8 => 0xe16fe829733c0c62e5c00bfaa6829732e40a6e16fea9a0a6b57321dc00e16fe5cd101c047600385bfaa68620a295800e16fea9a0a5cd34600385dfafa82973495800e16fea9a0a318a56e16fea9a0a5ccf036dc00e16fea9a56829d3600385bfaa6829e05cd800bfaa68297c4940a6e16fea9a0a77d5e1f1c00e16fe8297334c476002fea9a2c82973029800e16faa9a0a7a9736
  | 6, 0, 9 => 0x385bfaa682975495800cb6fea9a0a5780a6e16fea9a0a5ccc6185c00e16feadaa682973600385bfaa6829733a5800e16fea4e0a5cc476e16fea9a0a5cd25329c00e16fea9a0a77d66600385deefe82973441800e16fea9a0a68573600385d4efea9a0a3c1800e16fea9a0a62925600385bfa0a5cd2511d800e16fe829731e847600385bfaa682973351800e172abfaa6829736
  | 6, 0, 10 => 0x385a9a0a529250c9800e171fbfaa682973600385bfa9e82973495800e16fea9a6657925600385bfaa695a0a281800e16f7a9a0a5ccf0600385bfaa6829b73c1800e16fea9a7982925600385bfaa6829a3579800e16a6829ea52432600385bfaa6829ea665800e1729bfaa68295e6e172dbfaa68297335dc00e1732bfaa6829ea6002fea9a0a74d25029800e160a5ccf011c326
  | 6, 0, 11 => 0x385bfaa68297304d800e16fea9a0a7a840600385bfaa68ce0a5cdb85de6fea9a5682973700385beaa65cd251c1800e16fea9a0a5cc63600315bfaa682973029b85bfaa682973494c5700385bfaa6829de525800e1744bfaa67a8706e16fea9a0a5cd252f9f85d6efea9a0a5ccc67e16fea9a56829732c1c00a9a0a7a9730c80a600385bfaa6829ea5b1b85bfae4a9a0a5cd257
  | 6, 0, 12 => 0x2fea9a0a494a0029800e1709bfaa682973600385bfaa6a2a0a5cd800e16fe829ea524476e16fea9a0a5cd25355c00e16fea9a315cc706e16fea9a0a5cd25161c00e16a6959731c032600385bfaa6829ea579800e16fea8a0a494a56e172dbfaa682973249c00e16fea9a0a631256e16fea9a5689173319c00e16fea8e0a5cd25600385bfaa6829c234d800bfaa6829de5cc0a6
  | 6, 0, 13 => 0x385bfaa6829733a1800e16fea9a5d829256e16fea9a0a5cd250e9c00e16fea9a0a5cc5b6002fea9a4982973029800bfa0a7a97311c0a6e1713bfaa682973495c00e16fea66035cd256e16fea9a0a5cca5261c00e16fea9a0a5cce1600385bfaa6829925cd800e16fea9a0a70925600385bfad7a9a0a6b5800e171da9a0a5cd25600385bfaa6a260a5cd800e16a68fa0a5cc326
  | 6, 0, 14 => 0x385d12fea9a0a709800e16fe959731c047600385bfaa68295e4ed800e16fea9a0a44026600385bfaa67d573495800a9973494700c80a600385bfaa65b1251c1800e16fea9a0a749106e1744bfaa682910319c00e16a6829c23c0326e16fea9a0a5ccd7185c00e176ebfaa682973600385bfa9f829ea5cdb85d12fea9a0a494b9700385a9a0a5cc3208d800e1756bfaa6829736
  | 6, 0, 15 => 0x385bfa0a5cd3911d800e177bbfa56829736002fe829734ec47029800e16fea9a0a578c1600385cf2fea9a0a495800e16fea9a0a494aa600385bfaa68291e295b85bfae0a9a0a5cd25700385cb6faa9a0a5cd800e16fe8fa0a5cc476002fea9a0a5cd2e029800e16fea9a0a7d5ea6e5f85bfaa68c60a5cdf85bfa997f5f05cd257e177ecb6a6829f85cdc00e16fea9a5e829256
  | 6, 1, 0 => 0x385bfaa65cc701a1800e16fea9a0a7099c600385bfaa691a0a295800e16fe829c23c0476e16fea9a0a5ccf0265c00e16fea99731c01b6002fea9a0a2948c029800e16fea9a0a5ccf0600385bfa0a5cc4708d800bfaa6829734b00a600385dfafea9a0a709800e16fea9a9782973600385bfaa6579251c1800e1744bfaa682856600385bfae3a9a0a5cdb85bfaa682994494c67
  | 6, 1, 1 => 0x385bfaa68291b295800deefe829734940a600385bfaa68297c495800e16fea7d7349470600385d9efea9a0a5cd800e16fea9a2c829736e16fea9a31829ed5cdc00bfaa6829734600a600385d12fea9a0a3f5800e6785bfaa6829c2600385bfaa6829252a5b85bfaa695a0a578a5700385bfaa682999579800bf9734947011c0a6e16febaaa682973495c00e16fea99f67a9736
  | 6, 1, 2 => 0x385bfaa68960a5cd800e1744cb6fea9870600385bfaa582973495800e16feb5ea68287a600385ca6a6829730c9800e16fea9a0a5ccb960032ebfaa682973029800e16fea9a0a5ccc2600385bfaa6828c6055800cb6a6829730c80a600338bfaa6a660a495800e172dbfaa68296c600385bfaa68e20a295800e1744bfaa69320a600385cc6a682973495800e1744bfaa68290e6
  | 6, 1, 3 => 0xe1771bfaa682973295c00e16a68295e31832600385bfaa682973455800e16fea9a375cd25600385bfaa6829d3495800e172dbfaa68295e600385bfaa65cd021c1b85bfaa6829c25ccc6700385c86fea9a0a579800e16fea9a085cd25600385c7afea9a0a579800e16f8a9a0a5cd25600385bfaa6829b6495800e16fea9a0a7a8b16e16fea9a0a77d5e319f85bfaa6829734407a7
  | 6, 1, 4 => 0x385bfaa682973511b85de6fe829f05cd25700385bfaa68aa0a5cd800e16a6829730c82c600385c56fea9a0a5cd800e16fea9a5682826600385ca6fe8297311db85d8b44bfaa67c125700385bfaa6829733ed800e16fea9a0a559106002fea9a0a5cccb029b85d12fea9a56828c670032dbfa0a5cc47029800e16a6829ea5cc32600385bfaa65cd3d1c1ba1e16fea9a0a559257
  | 6, 1, 5 => 0x385bfaa6829732f1800e1744bfaa61c061600385bfaa682925281800e16fea9a3482973600385bfaa682973481800e16fea9a2682973600385c3afea9a0a495b85bfaa6829733f4c6700385bfaa6829b55cd800e16fea9a0a5cd116002fea9a0a7a97c029800e16fea9a0a5cd3a6e16fea9a0a5cd102d9c00e16fea9a0a5cd28600385bfaa6829de5cd800e172dbfa9f829736
  | 6, 1, 6 => 0x2fea9a0a49426029800e1744bfaa681925600385bfaa682966441800e16fea9a9182973600385bfaec7c1733c1800e16fea9a0a6e8ec600385bfaa69260a5cd800e16fe829ea5cc47600385a9a0a5cd3b0c9800e16fea8a0a5cd106e16fea9a4c82973319c00e16fe8295e318476e16fea9a0a5cd252c1c00bfad7a9a0a7a80a600385bfaa68297330d800e16fea9a0a5cc826
  | 6, 1, 7 => 0x385bfaa6829734b9800e16feaa20a5cd25600385bfaa68295e3f1800e16fea9a0a5cd07600385bfaa68196f495b85bfaa6829cf5cc80700385bfaa65cd251d5800e16a65cd251c0326002fea99733c070029800e16fea9a0a4c026600385d6f44bfaa61c1800e16a68297330432600385bea9982973495800e16fea9a0a57861600385bfaa6829ba44180000385bfacfa9a0a5
  | 6, 1, 8 => 0x385bfaa6829731f1800e16fea9a045cd25600385bfaa6829734b1800e16fea98c629470600385bfaa6829e65cd800e16fea99e05cc706002fea997c49470029800c8afea9a0a5cc0a600385bfaa6a020a5cdb85bfaa695a0a5cc7a7e16fea9a3182973295c00e16fe829734ec47600385bfaa6829734f9800e16a6829995cc32600385c92fea9a0a5cd800e175bbfaa68295e6
  | 6, 1, 9 => 0x385bfaa6a160a5cd800e1720bfaa68297360038fe16fea9a0a709800e16fea9a5682956600385bfaa682973461800e1740bfaa6829df600385d8344bfaa6495800e160a494470c826600385bfaa6829ea709800e16fea998a49470600385bf9734947011db85bfaa682973494c97e16fea9a0a6c973219c00e16fe82973304476e16fea9a8c829731e9c00e16fea9a0a2948c6
  | 6, 1, 10 => 0x385bfaa6829df295800e16fea9a065cd21600385bfa0a5ccd32e5800e16fea99f57a9736e16fea9a56829732d9c00e172ebfaa682973600385cb6a6829730c9b85bfaa681973494c6700385bfaa69620a5cd800e1721a9a0a5cc326e1744bfaa6829250edc00e171ea9a0a5cc32600385bfa0a6657311d800e177bbfa0a5cd25600385bfa0a5cd25121800bfaa6829733180a6
  | 6, 1, 11 => 0xe16fea9a0a6e1400e171ebfa0a5cc47600385bfaa67a95e1c1b85bfaa682973494c4700385bfaa6631251c1800e16fea9a5682966600385bfaa6829ea2a9800e16fea8a568297360032dbfaa68297c029800bfaa6829564940a600385bfab8a9a0a5cdb85bfaa691a0a5cc567e16fea9a0a5a525319c00e16fea8a0a5ccef600385bfaa69460a5cd800e16fea9a5e829ea6
  | 6, 1, 12 => 0x2fea8a0a5cd25029800e16f7a9a0a5ccc6600385a99731c03208d800e1744bfaa680d25600385bfaa6829c85cd800e1727bfaa68297360038582973318470c9800e16fea9a0a5cc55600385bfaa6709251c1800e16fea9a0a494a6600385bfaa682973065800e16fea9a0a5cccb600385d833abfaa6495800e172dbfa0a5cc47600385c86fe8297311d800e16fea9a0a5cced6
  | 6, 1, 13 => 0x385bfaa6979251c1800e16fea9a0a49418600385bfaa69ea5e829800e173fbeaa682925600385dfafe8b20a5cd800e16a682973184326e1760bfaa65cd25319c00bfaa682973440c1600385bfa0a5812511d800bfaa6829664940a600385c1efea9973495b85bfaa682973504a5700385bfaa6a660a709800e16fea9a0a7a97c6e16fea9a0a6b5731e9c00e171da9a99829736
  | 6, 1, 14 => 0x385cb6fea8e0a5cd800e1762bdea65cd25600385bfaa6494aa1c1800e175ba9a0a5cc32600385deefe8297342d800e16fea9a0a494266e16fea9a0a57910319c00e16feae6a6828a56002fea9a0a440a5029800e16fea9a0a52cc66002fea99734b870029800bfaa6829784940a600385bfaa6829d2495b85d12fea9a0a494c6700385bfad7a9a0a7a9b85bfaa68295e494b97
  | 6, 1, 15 => 0x385bfaa68295e159800e16fea9a0a6c8a5600385bfaa68296f485800e172dbfaa6829c2600385c72fea9a0a5cd800e16fea9a0a62861600385bfa0a5cc6111d800e16a6828f00c826600385c7afea9a0a709800e16fea99733c0706e1722bfaa682973075c00e16fea9a0a7a9d36e16fea9a0a5bd25319c00e8738bfaa682925600385bfaa6829c2579800e1744bfaa6829216
  | 6, 2, 0 => 0xe1729bfaa6829f05cdc00e16fe9c65682973600385d6efe8297311d800e1759bfaa682973600385bfaa65f1251c1800e16feadea682973600385c8afea9a0a5cd800e16fea9a2c5cc706e5f85bfaa697a0a495c00e16fea9a5582973600385bfaa6a3e0a5cd800e16fea9a0a5cc8e6e177ebdea682973495c00e16fea9a7282973600385bfaa682962495800bfaa6829734780a6
  | 6, 2, 1 => 0x385cb6fea9a0a2a9800e1755ce2fea9a0a600385bfaa69320a579800e1753bfaa682973600385bfaa6829cf295800e16fea9a0a7a8a0600385bfa8c9c60a5cd800e1744a9a0a44032600385cb6fea9a5e829800e16fea9a7182973600385bfaa65ccb91c1b85bfaa680d73494c6700385bfaa68295e3f5800e172dbfaa67d5736e173abfaa682925319c00bfaa691a0a5cc0a6
  | 6, 2, 2 => 0x385bfaa6828a5229800e16fea99d3494706002fea9a3882973029800e172dbfaa6578706e16fea9a5e829ed495c00e16fea9a1882973600385bfaa682925199b85bfaa6829734947a7002fea9a0a5cd1b029800e16fea9a0a49417600385cf6f7a9a0a495800bfaa68297a4940a600385bfaa682973319800e16fea9a0a5ccf96e1744bfaa68292535dc00e16fea9a65829106
  | 6, 2, 3 => 0x385bfaa682956495800e16fea9a0a694a5600385c56fea99731c1800e16fea9a998dd736e1744bfaa682925249c00e1744bfa0a44047600385bfaa682973141800e1738bfaa682910600385a99ea5cc700c9800e16fea9a2282973600385bfad7829ea6b5800e16fea9a0a6dd73600385dc744bfaa6829b85bfaa682973484c6700385bfaa697d5e495b85bfaa687173494927
  | 6, 2, 4 => 0x385bf9ea5cc7011d800e16feb6aa682973600385bfaa68282608d800e16fea9925280706e16fea9a0a579251f1f85bfaa682973494b6700385bfa0a5cd3811d800e1762d12a67e125600385bfaa68295e235800e16fea9a0a434a56e16fea9a568295e319c00bfaa695a0a2940a600385bfaa6829ca5cdb85bfac9a9a0a494c6700385bfaa6779731c1800e172dbfaa68297c6
  | 6, 2, 5 => 0x385bfaa682966495800e177bbfa0a7a973600385cb6fea9a0a74d800e172fbfa0a5cc47600385bfaa657870185800e16fea8a0a5cd25600385bdea68297346d800e16f3a8a0a5cd25600385a9a0a77d5e0c9800e1740bfaa6829106e16fea9a0a7a9491e9c00e16fe9c66c82973600385bfaa680973495800e16fea9a0a34cb4600385bfaa68920a295800e16fea9a495cc706
  | 6, 2, 6 => 0xe16fea9a5682973305c00e16fea9a0a440a5600385bf6a682973495800e16fea99734b8706e16fea9a8e9320a5cdc00e16fea9a0a494a2600385bfaa682978495800e16fea9a0a3b0a5600385cdefea9a0a495800e16fea9a0657925600385bfaa6829252d1800e1717bfaa682973600385d12faa9a0a495800e16a6829c25cc32600385bfaa6829ba495b85dfb44a9a0a7e1257
  | 6, 2, 7 => 0x385bfa0a5cd3b3c1800e172dbfaa6828a0600385bfaa62948c1c1800e16fe829df57847600385d1efea9a0a5cd800e16fea9a6595a0a600385daafea9a0a5cd800e174bbfaa682973600385bf9734ec7011d800e16fea99734f870600385cf6fea9a0a495800e1744bfaa68c60a6e1771bfaa682973319c00e16a68297315832600385d12a682925099800e1744a9a56828326
  | 6, 2, 8 => 0xe1779cb6fea9a0a5cdc00e16fea997346070600385bfaa696e0a495800e1738bfaa695a0a600385d12fea9a95829800e16fea7e0a5a525600385a9a11829730c9800e16fea9a0a590f0600385bfaa682973479800e16fea9a0a5cc0d600385a9a0a5ccfd0c9800e16fea9a0a709b4600385bfa0a7097311d800e16fea9a0a5ccd06e16fea9aa28295e495c00e1757ceafea9a0a6
  | 6, 2, 9 => 0x2fea9a0a5cc8c029b85bfaa697a0a494a5700385beaa680d73495800e16feaf20a5cd10600385dc2fea9a0a5cd800e16fe829f25cd25600385bfa0a5cc5611d800e1744bfa5682847600385deefe5cd251c1800bfaa65ccc61c00a6e1721bfaa6829f05cdf85bfaa67d573494a5700385d6efeb5ea6829800e16a69320a5cc326e171ebfaa6829f05cdc00d12a6829250c80a6
  | 6, 2, 10 => 0x385bfaa682973191800e1744bfaa68281b6e16faa9a0a5cd25319c00e16fe829733f447600385bfaa682973431b85d12fea9a0a7a8c6700385bfaa683173495b85bfaa68295e4943b700380bfaa682973495800e1710bfaa682925600385bfaa682974495800e1760bfaa657925600385cb6a65cc700c9800e16fea9a46829736002fea9a6582925029800e16f7a99fd5cd256
  | 6, 2, 11 => 0x385bfa998b20a5cd800e16fe9c60a5cd25600385bfaa6829733e1800e1740bfaa695a0a600385bfa4c8297311d800d12fe8292511c0a600385bfaa68e20a5cd800e8785bfaa6829c2600385bfaa68296b495800e16fea9a0a5cd1b6e16fea9a0a5ccdb231c00e16fea9a0a6a573600385bfaa68297a495800e16fea9a0a7a826600385ce6fea9a0a495800ce2fea9a0a4940a6
  | 6, 2, 12 => 0x385bfaa687a0a5cd800e175abfaa682973600385bfaa682976495800e16fea9a035b125600385bfaa6829734cd800e1744bfa9f829256002fea9a0a77d73029800e16fea997332c70600385cb6fe5cc7011db85bfaa68b20a5cca5700385bfaa6829ea521800e16fea9a0a5cd1f600385bfabaa9a0a5cdb85bfaa68c60a5ccc67e16fea9a1b82973495c00e16fea9a0a77d496
  | 6, 2, 13 => 0x385bfaa680d5e495800e16fea9a0a75d73600385bfaa6a320a295800e16fea9a0a49441600385bfaa68ca0a5cd800e16fea9a0a699256e16fea9a0a5b125319c00e16fea9a0a5cc7b600340bfaa682925029800e16fea9a0a5cd16600385a99731c0610c9800e16fea9a0a5cc90600385bfaa695a0a295800e16fca9a0a5cd25600385def2dbfa0a5cdb85bfaa682973494807
  | 6, 2, 14 => 0x385dd2fea99fa495800e16fea99251c026600385d52fea9a0a5cd800e16fea9a0a708fd600385bfa0a5cd25115800e172dc56a6829736e16fea9a0a5ccf02e5c00e16fea9a0a5cc11600385bfaa68da0a5cdb85bdea6a660a5cd25700385bfaa67f173495800e16feb5ea67a870600385a9a065cd250c9800e1744bfaa682902600396bfaa682973495800e16fea99f4579256
  | 6, 2, 15 => 0x385bf9731c06111d800e16fea9a0a49439600385bfad6a9a0a7a9800e16fea9a0a5cc3f6e177dbfa0a7c173495f85d8b38bfaa682925700385bfaa68fe0a5cd800e16fea9a568296a600385bfaa6829c2375b85bfaa68295e494c67002fea9a0a494a5029b85bfaa6829ea5cc7a700385a9a0a5a5250c9800e170fa9a0a494326e16fea9a0a5cd2531dc00e1781bfaa6829ea6
  | 6, 3, 0 => 0x385bfaa6829ea559800e16a682973494346e16fea9a0a5cd25219f85bfa9f82973494c6700385c8afea99731c1800e16fea9a0a440156e16fea9973494e72d9c00e16fea9a0a7a173600385bfa065cd2511d800e16fea9a1a82925600385bfaa6829252a1800bfab9a9a0a5cc0a600385bfaa67d5733f5800e16fea9a0a57921600385bfaa68e1f85cd800e16fea998a1c0616
  | 6, 3, 1 => 0x385d82a65cd250c9b85d132dbfaa6828c67002fea9a0a6c973029800e16feb5ea6829c2600385bfaa182973495800e16fea9a0a7a837600385bfa0a5a52511d800e16fea9a64829256e16fea9a4982973295c00e16fea9a0a6c949600385c3efe8292511db85bfaa6829ff5cd257e1715bfaa6829733c1f85bfab282973494b97e16fea9a0a7bd73495f85bfaa682973494c07
  | 6, 3, 2 => 0x385bfaa69960a495800e16fea8a0a7a973600385bfaa682973231800e16a6828c60c826600385a9a0a579100c9800e160a494a511c326e16fea9a0a5cd02319c00e16fea997331870600385bfaa6829734d9800e1744a9a0a49432600344bfaa6828f0029b89e16fea9a5682973700385cb6fea9a0a099800e16fea9a6c7d5256e16fea9a0a7a9732d9c00e16fea9a0a5ccbb6
  | 6, 3, 3 => 0x385bfaa6559251c1800e1738bfaa682925600385c2efea9a0a295800e16fea9a0a65d5e600385d82fe5cd2511d800e16fea9a0a2949c600385d12fea9a0a781800e16a68296f49432600000bfaa6829c2029400bfaa6829cf5cc0a6e16fea9a0a5792535dc00e16fea9a0a5ccb8600385bfaa6829ea599b85bfaa6829732648c700385bfaa6829ad295800e16f7a9a0a494a56
  | 6, 3, 4 => 0x385bfaa682973169800e16fe829ec5cc47600385bfaa6829ea639800e16feb42a682925600385bfaa682973085800e16fea9a0a77d736bfaf3a9a998295e495f85bfaa68295e49492700385bfa0a5791011d800e16fea9a7c82973600385d12fe8292511d800e16fea9a8195a0a600393bfaa6829de5cd800e1771bfaa68295e600385bfaa68b60a5cd800e16fea9a0a2a88d6
  | 6, 3, 5 => 0x385d02f3a9a0a495b85d12fea9a0a494be700385bfaa6599251c1800e16fea9a0a5ccfa6e175bd12fea9a0a319f85bfaa6a3a568295e700385beaa68296c495800e1733a9a0a57925600385bfaa25cd251c1800bfaa6829734340a6e16feac2a682973495f85cb6fea9a0a5cc7a700385bfa0a5bd2511d800bfaa6829a55cc0a600385a9a035cd250c9800e173aa9a0a494326
  | 6, 3, 6 => 0x385ceafe8292511d800e172dbfaa682956600385bfaa6a660a6e9800e16fea9a0a7080a600385bfaa6440a51c1b85bfaa68297350492700385bfaa6829935cd800e16a68297348432600385bfaa6829d65cd800bfaa68920a5cc0a600385bfaa6828d3295800e1744bfaa682813600385bfaa6819733c1b85dfb2dbfa0a7c173700385d02fea9a0a495800e16fea9a56828156
  | 6, 3, 7 => 0x385bfaa6a4e0a295800e16fea9a658fa0a600385bfa71829ea5cd800e16c9a9a0a49432600385bfaa69b60a5cd800e16fea9a0a5cc22600385bfaa682925295800e1728bfaa6829736e16fea9a0a78173319c00e16fea9a0a2947a600385bfaa6829693c1b85bfaa682973494ae700385d8afea9a0a709800e16faa9a0a57925600385c3efea9a0a3c1800e16fe80d73494476
  | 6, 3, 8 => 0x385bfaa65cd1e1c1800e16fea9a0a6e0f0600385bfab9a9a0a5cd800bfaa6829734400a600385d12a68283208db85bfaa682973408d0700000e16fea9a0a629400e16fea9a0a494a36002fea9a0a5ccec029800e16fea9a318295e6e172dbfaa6829732d9c00e16a695a0a578326e16fea9a0a5cd252ddc00bfaa6829733c80a6002fea9a0a49415029800e16fe85173494476
  | 6, 3, 9 => 0x385bfaa682914295800e16fea9a0a5a9256e16fea9a0a7a999319c00d12fea9a0a4b80a600385bfaa690e0a5cd80000385bfaa69e60a5e16feb5ea6829ea295c00e16fea9a0a5c525600385cb6fea9a0a599800e1744bfaa67d525600385cb6fea8a0a5cd800e16fe8297348447600385bfaa687e0a5cd800e16fea9a0a73173600385a9a0a3c0a50c9800e16fea9a0a5ccca6
  | 6, 3, 10 => 0x385bfaa6829985cd800e171ea9a0a7e173600385bfaa6829dd5cd800e16fea9a0a5ccc5600385bfa568295e11d800e16fea9a0a60d25600385bfaa6829731f5b85d6efea9a0a5cc7a700385bfac98292511d800a9a0a579250c80a600385bfabc82973495800e16fea9a0a6c973600385d82fea99733c1b85bfaa682973440db700385e075bbfaa6829800e16fea9a465cc706
  | 6, 3, 11 => 0x385bfaa68920a52db85bfaa6829ea578c67002fea9a0a7a8a5029800e16fea9a0a5cc58600385dc6a6829730c9b85bfaa68297349477700385bfac6a9a0a495800e16fea9a385cc70600385a9a0a601730c9800e16fea9a0a641736002fea9a0a5cd2b029800e16fea997346c70600385bfaa681573495800e16fe828f029447600385d12fea9a0a3c1b85bfaa6829733c03b7
  | 6, 3, 12 => 0x385bfaa682973071800bfa0a5792511c0a600345bfaa682925029800e16f7a9a0a5cd106e16fea9a0a70925319c00e1713bfaa682973600000e16fea9a0a709400e160a5cd1011c32600385bfaa68296f3c1800e16fe82973494466e16fea9a0a5cd250f1c00e1744bfaa68b20a600000e171da9a0a5cd400e16fea9a0a73d73600385bfaa68295e06d800e16fea9a0a6ad5e6
  | 6, 3, 13 => 0x385d12fea9a08495b85bfaa6819f05cd25700385bfaa682942495800e1771bfa0a5cc47600385bfad8a9a0a5cd800e16fea9a3e828a5600385bfaa682973349b85bfaa6829732648a700385bfaa6829855cd800e16fea7e0a57925600385bfaa682973229800e16fea9a5629470600385bfaa68297321d800e16a6829734c432600385d12fea9a0a2e5800e16fea9a0a7094f6
  | 6, 3, 14 => 0x385bfaa682973435800bfaa695a0a5cc0a600385bfaa68297312db85bfaa68b20a7e1737e16fea9a0a7a9492c5c00e16fea9a0a650c6600385bfaa6828a508d800e16fea9a0a69573600385bfaa6828f7295b85bfaa68620a5cca5700385bfa9f829733b9800e16fea9a035ccf06e16fea9a5e82925319c00e173abfaa6828f06002fea9a0a7ad7c029b85bfaa67d573494c67
  | 6, 3, 15 => 0x385bfaa68920a5cd800e1744bfaa6829de6e16fea9a0a55925295c00bfaa6a320a5cc0a600385d1315bfaa6829800e16fea9a65829ea6e16fea9a0a5ccf0319c00e16fea9a0a5cd3c6002fea992529470029800e16fea9a8182925600385bfaa682925209800e170fbfaa682907600385bfaa68295e409800e16fea9a8c82949600385bfaa68297340d800e1744a9a0a7a8326
  | 6, 4, 0 => 0x385bfaa682925055800e16fa8297349447600385d12fea9a49829800e1744bfa0a7a847600385bfac9a9a0a3c1800e16a6829733d0326e16fea9a0a5f125319c00e16fea9a0a6b173600385ce2fea9a0a7a9b85d7aa6829ed5cd25700385dfb40a9a0a495b85bfaa68b20a5ccc6700385d56fea9a0a5cdb85bfaa695a0a5ccdb700385a9a31829730c9800e16fea9a0a2808b6
  | 6, 4, 1 => 0x385bfaa682925389800e16568297311c326e16fea9a5682973011c00e16a6829730c8296e16fea9a0a5cd10265c00e16fea9a0a49452600385a9a0a5b1250c9800e16fea920a5cd25600385bfaa682973441b85de744bfaa6829257e16feb060a5ccf0319c00e16a68297349430600385bfaa6829733b1800e16fea99f15cd256e16feabaa682973495c00e16fea9a0a5ccf26
  | 6, 4, 2 => 0x385bfaa6829fd709800e1744bfaa68292e600385bfaa6995251c1800e16fea9a0a5cd1d600385ca6fea9a0a295b85bfaa6829d3494c6700385bfaa65cc8c1c180000385bfaa68dd735e172dbfaa68295e319c00cb6fea9a0a2940a600385bfaa682973419800e16f7a9a5682973600385beea682973495800e1744a99251c0326e175cbfaa682973495c00e16fe8c60a5cc476
  | 6, 4, 3 => 0x385ce2fea99251c180082973494470c80a600385bfa0a5b12511d800e16fea9a0a6b549600385bfaa6829b15cd800e16a6829730c81b600385bfaa68660a495b85bfaa6829733c0d7700385bfaeda9a0a5cd800e16fea9a0a7355e600385a9a0a579250c9800e1744bfa0a4ec476002fea9a0a578f0029b85bfaa6829e05cc7b700385d02fea9a0a7a9800e16fea9a4f829736
  | 6, 4, 4 => 0x385bfaa677d731c1800e16fea9a0a5cc6c6e16fea9a0a5ccf0249c00e1744bfaa682918600385bfaa68ba0a5cd800e169f8297349432600385bfaa6829ea295800e16fea9a7f82973600385def60bf973495800e16fea9a0a7815e600385bfaa67d5ea495800e1744bf9251c0476002fea9a0a6b573029800bdea6829734940a6e16fea9a0a77973319c00e16fea9a0a5cd2b6
  | 6, 4, 5 => 0x385d02fea99251c1800e16fea9a0a57d25600385bfaa6829730f5800e172dbfaa69960a6e16fea9a5682973261f85bfaa691a0a5cca5700385bfa0a5cc4706d800e1744cb6a6828326e172dbfaa682973305f85bfaa69260a5ccc6700385bfac8a9a0a495800e16fe8295e49447600385d16fea9a0a495800e16fea99ea63870600385def44bfa0a495800d12fea9a0a3180a6
  | 6, 4, 6 => 0x385bfaada9a0a495800e16fea9a5682973600385bfaa6828c1295800e16fea9a0a5cc5f600385bfaa697a31829800e1706bfaa682973600385ce32dbfaa6829800e16feaeea6829736e16fea9a0a5cd2e319c00e16fea9a0a5ccef6e16fea9a3882973295c00e16fea9a0a7ad7c600385bfaa68293b295800e1762bfaa693173600385c3ea682925055800e16a682973408326
  | 6, 4, 7 => 0xe16fea9a245cd252d9c00e16fe8297340847600000e16fea998a1c1400e16fea9a0a6b973600385bfaa682973325800bfaa68297334c0a600385bfaa6829c211d800e16fea9a8c829736e16fea9a0a7a9731ddc00e177bceafe82925600385bfaa6494a51c1800e1744bfaa6828cb600385beaa6829733c1800e1744cb6fe828476e16fea9a5682973265f85bfab1a9a0a5cd257
  | 6, 4, 8 => 0x385bfaa681973319800e16a68295e0c8236e177bbfa0a5cd25319c00bfaa6829734940a600385bfaa6946035cd800bfaa6829731e80a6e16fea9a0a5cd18319c00e16fea9a0a70832600385bfaa69f60a5cdb85bdaa6829f05cd25700385bfaa6829491e9800e16feae6a65cc706002fea997344070029800e16fea9a0a664a5600385bfaa682925095800e16fea9a8a8295e6
  | 6, 4, 9 => 0x2a6829733c032029800bfaa6829734b40a600385bfaa68f20a5cd800e16fea9a0a5b0f0600385c3efea9a0a319800e16fea9a0a6c173600385bfaa698e0a495800e16fea99f557925600385bfaa66c9731c1800e16fea9a0a494b3600385d6f44a9a0a0c9800e16fea9a0a5cd306002fea9a9382973029800e16fe829734d447600385d032dbfaa6829800e16fea9a0a709056
  | 6, 4, 10 => 0x385bfaa682950495800e172dbfaa6828a5600385bfaa6829d0495800e16fe829f06b573600385bfa2c8297353d800e1721bfaa6828a5600385d12fea98f01c1800e171ebfaa6828a56e16fea9a0a5cd2536dc00bfaa68295e4b80a600385bfaa6829c2381b8fbfaa682973440c6700385bfaa682969319800e16fe8297344847600385bfa0a5cd3711db85cb6a682973414c67
  | 6, 4, 11 => 0x385d1322bfaa6829800e16fea99cf5cc70600385bfaa6829c75cd800e176cbfaa682973600385bfaa6829e45cd800e175bce2fea9a0a600385a9a0a318a50c9800e16fea9a0a578f0600385a9a0a781730c9800a9a0a5f1250c80a600385bfacfa9a0a5cd800e1753bfaa682925600385bfaa68297323d800e16fea9a0a5ccc4600385d8322bfaa65cd800e16fea99734946f6
  | 6, 4, 12 => 0xbfaa682973440c6305c00e1760bfaa65ccc6600385bfaa6829ad5cd800e170cbfaa682925600385bdea682973495800e16fea9a0a6dd25600385bfaa68b20a579800e16feb0a0a5cd25600385bfaa690a0a5cd800bfaa6829ea5240a60038582973494470c9800bfa0a5ccf011c0a600385bfaa6829e55cd800e16fea9a0a5cd27600385d6f44bfa0a11d80000385bfaa6708705
  | 6, 4, 13 => 0x385bfaa68299a5cd800e170bbfaa682973600385bfa0a318a511db85bfad7a9a0a7a8c6700385bfa0a7817311d800bfa0a5f12511c0a600385bfaa682973271b85d12fea9a0a4947a700385d12fea9a0a319800e16fea99f055925600385bfaa68295e2e5800e16fea9a0a7a815600385bfaa281973495800e1731a9a0a57925600385bfa9f829733c1800e1753d12fea9a0a6
  | 6, 4, 14 => 0xe16fea9a0a5cd25275f85bfaa682a025cd25700385ceb22bfaa6829800e16fea9a8782973600385bfaa68296f319800bfaa68fa0a5cc0a6e177ed12fe829f0495c00e16fea9a0a49416600385bfaa65cd0d1c1800e16fea9a0a294616002fea9a565cc70029b85bfaa68292531826700379bfaa68295e495800e171ea9a8e82973600385bfaa68294b495800e16fea99a55cc706
  | 6, 4, 15 => 0x385bfaa684d73495b85c8afea9a0a5ccc6700385a9a0a5cce10c9b85bfaa682973494d1700385a9a0a709250c9800e1715bfaa68295e6002fea9a0a708f0029800e16fea9a52829736e16fea9a0a58925319c00bfaa68297308c0a600385d6efea9a0a295800e16fea9a245cc70600385a9a0a7a95e0c9800bfaa68297b4940a600385d76a682973495800e1778bfaa6829736
  | 6, 5, 0 => 0x385bfaa69ad48495800e16fe829ea11c40600385bfaa65ccec1c1800e16fe829734942e600385bfaa68297334d800e16fea99251c0156e16fea9a0a5cd25075c00e16fea9a0a7750d600385bfaa680d73319800e173abfaa6828c6600385bfaa6a0a65829800e16a6829733a0326e16fea9a0a5cd25261c00e16fea9a0a7795e6003a1c86fea9a0a5cdb85d12fea9a0a494b67
  | 6, 5, 1 => 0x385bfaa6829731e9800e16a697a0a49432600385a9a0a5cd250cd800e16fea9a498295e600385bfa0a7a95e11d800e16a6829100c826600385deefa82973495800e16fea9a0a6e173600385bfaa6931fd5cd800e16a67d57349432600385bfaa65cd101c1b85bfaaf8297349499700385bfaa095a0a5cd800e1744bfaa282925600385c4afea9a0a5cd800e16fea9a0a5cc546
  | 6, 5, 2 => 0x385bfaa68be0a5cd800e16a6579251c032600385bfaa6829c23ad800e16feb1ea682925600385bfaa28296f495800e16fea9a20829736e1761bfaa67c173495c00e16fea9a9382973600385a9a0a494aa0c9800e16fe829c2494476e16fea9a0a5cd25221f85bfaa68297349499700385bfaa65cd061c1800a9a0a5cd2e0c80a600385bfaa682973495800e16fe9660a5ccf06
  | 6, 5, 3 => 0x385bfaa682973451800e16fe97a0a49447600329bfaa682973029800e16fe8295e4ec47600385bf9f55cd2511db85bfaa682956494c6700385bfac9a9a0a319800e1700a9a0a5cd25600385bfaa68295e4b9800e16fea9a3082973600385bfaa68296946d800e1747d12fea9a0a600385a9a0a5ccf00c9800e16fea9a0a5cd2d6003858297311c3208db85bfaa6829a55cc897
  | 6, 5, 4 => 0x385bfa0a5ccf011d800e16a6829732e432600385bf95e4947011d800e16fea9a387c173600385bfaa65cc701b1800e16fea997349410600385bfa0a494aa11d800e16fea9a0a5787c600385a9a0a5f1250c9800bfaa68297c3c00a600385bfaa67a8a51c1800e172dbfaa682815600385a9a2c829730c9800bfa0a5cd2e11c0a600385d12fea9a0a479800e16ffa9a0a5cd256
  | 6, 5, 5 => 0x385bfaa682952495800e16febc6a6829256002fea9a0a5ccf3029b85bfaa682966494c6700000e16fea9a0a6e9400e16fea9a0a78973600380d12fea9a0a495800bfaa6829ea5cc0a600385deefe8295e495800bfaa68295e3180a6e16fea8a0a5cd25319c00e16fea9a0a52925600385bfaa68295e461800e16fea9a0a7a949600385bfaa6829a7495800e1744bfaa691a0a6
  | 6, 5, 6 => 0x385c1afea99731c1800e16fea9a0a5cd0b600385bfaa682973489b85bfaa6829975cd257e177ebfaa695a0a579c00e16feb6ac9a9a0a600385d12fea9a38829800e16fe8297c49447600385d12fea9a0a46d800e16feb5ea6829e0600385a9a0a74d250c9800e16feb66a682925600385bfa2c8297311d800e16fea8a0a5cd21600385cb6a68295e0c9800e16fea9a337d5736
  | 6, 5, 7 => 0x385a9a0a779730c9800e1748bfaa6829736e16febb2a282973495c00e16fea9a798b20a600385c56a68297306d800e16fea9a3e82973600385c56a6829730c9800e16fea9a0a708a5600385a9a5682832099800e16fea9a0a5ccfe600385bfaa680d73479800e1744bfabaa9a0a6e16fea9a0a7a97336dc00e16fea9a565cc70600385bfa0a5ccb911d800e16fea99731c05f6
  | 6, 5, 8 => 0x385bfad282973495800e16fe829d3494476e16fea9a0a5cd1e319c00e16fea9a0a5cc23600385bfaa6828a5159800e16fea9a0a578cb600385cb6fe8295e11d800e16fea9a0a5ed25600385bfaa6829733dd800e16a68297344432600385d6b44bfaa6829800e16fea9a0a5cd396002fea9a0a5cd3b029800e16fea9a8c5cc706e16fea9a9b82973495f85bfaa6819ef5cd257
  | 6, 5, 9 => 0xe5f85bfaa695a0a5cdc00e1744bfaa67f125600385bfaa682973135800e16fea9a0a5cd13600385bdea6829ea5cd800a9a0a494320980a6002fea997349470029800e16a69260a5cc32600385829ea5cc470c9800e16fea9a5e7d525600385d6efea9a0a055b85e0efea9a0a5cd25700385bfaa6829c23c1800e171da9a0a5ccf06002fea9a0a5ccc1029800e16a682925280326
  | 6, 5, 10 => 0xe1744bfaa6829ea1e9c00e16fea99f55ccf0600385bfaa681d73495800e16fe829734e847600385bfaa782973495800e16fe829de5cc47600385a9a0a4c032099800bfaa6829995cc0a600385d5344bfaa6829800e16fea9a0a3f4a5600385c56fe8297311d800e16fea9a0a5ccc86e16fea9a4682973319c00e1744bfaa682811600385da6fea9a0a5cd800e16fea9a0a4947f6
  | 6, 5, 11 => 0x385d12a6829ea72d80000385bfa7182973500385bfaa6828f02a9b85bfaa68e20a5ccc6700385cb6fea98a51c1b85bfaa68297346cc6700385bfa0a494a011d800e16a6829734b832600385bfaa68298f5cd800e1744bfaa68fe0a6e16fea9a0a77d731f1c00e16fea9a5e828f0600385c3efea9a0a231800e16fea9a4c828a56e16fea9a0a5cd251e1c00e16faa9a0a5ccc66
  | 6, 5, 12 => 0x385bfaa692e0a5cd800cb6fea9a0a5cc0a600385bfaa692a0a5cd800e15734947011c32600385bfaa682973201800c86fea9a0a5cc0a600385bfaa6829ea56d800c7afea9a0a5cc0a600385bfaa082973495800bfaa68297c4b80a600385a9a0a2948c0c9800e16fea995e3c0706e16fea9a56829ed5cdc00e177ecb68e82973600385bfa498297311d800e160a5cd3b11c326
  | 6, 5, 13 => 0x385bfaa68297c3c1800e16f9a9a0a5cd25600385bfaa699973495800e1759bfaa68295e600385bfa0a5cd2e11d800e16a68297346032600385bfaa66b5731c1800e16fea9a0a68d73600385bfae8a9a565cd800e16fea9a0a59d25600385c8afea9a0a579800e16f7a9973494706e1744bfa99829f0495c00e1729bfaa682973600385ca6f3a9a0a5cd800e16fea9a0a7a16f6
  | 6, 5, 14 => 0xe1760bfaa6a6573495f85cb715a9a0a5ccc67e7385bfaa695a0a5cdf85cb6fea9a0a5ccdb700385d12fea9a0a231800e16fea997349471600385db6fea9a0a5cd800e1744bfaa631870600385bfaa682973181800e1726bdea682973600385bfaa6829d1495b85d12fea9a0a494c1700385bfaa682973165800e177b82973494326002a68297331832029800e16fea9a0a5b0c66
  | 6, 5, 15 => 0x385bfa0a5cd1811d800e16fea9a06494a56e16fea9a0a5cd2131dc00e16fea9a0a5ccf36e16fea9a0a7a973265f85bfaa68295e4947a700385bfaa6829ea5cd800e16fea9a0a70882600385bfaa68295e319800e16fea98a51c0616e16fea9a4982973161c00e1753c7afea9a0a600385bfaa6829b63c1800e16fea9a0a5ccc7600385bfaa6829ea249800e16fe828a5230476
  | 6, 6, 0 => 0x385bfaa682973219800e16fea7e0a5ccc66002fea9a0a5cc61029800e4f85bfaa6829c2600385a9a0a5cccb0c9800e172d8297311c32600385bfa588297311d800e16fea9a0a5ccba6e16fea9a9e82973495f85dfafe829f0579257e16fea9a0a5cd18329c00e177ebfa93829736002fe8297331847029800e16fea9a375ccf0600385bfaa6829730b1800e16fea9a0a74cf06
  | 6, 6, 1 => 0x385bfaa69ea0a5cd800e16fea9a567e973600385bfaa6828f0281800e16fea9a0a5cc1f600385bfaa69520a5cdb85bfaa68295e494b670035bbfaa682973029800e16fea997334c70600385beaa682973479800e16fea9a0a5cd3b600385d6efea9a0a525800e16fea9a3d829736e16fea9a0a5cd102e5c00e1744bfaa6829df600385cb6f7a9a0a5cd800e16fea9a0a5ccc06
  | 6, 6, 2 => 0x2fea9a0a5ccf1029b85bfaa69960a494c6700385bfaa6a4d731c1800e16feb7aa6829256e16fea9a0a5ccc6231c00e16fea8a0a579256e16fea9a0a5cd25339c00e16a6829250c826600385bfaa68296e495800bfaa6829734b910600385bfa0a5cccb11d800e16fea997349470600385bfaa65cc7a1c1800e16d7a9a0a7a832600385d8afea7d73495800e16fea9a0a5ccc16
  | 6, 6, 3 => 0x385bfad7829ea11d800e16fea9a0a5b11e6e1738bfaa682925319f85bfaa6a320a5cca5700385bfaa682956409800e16fea9a2b82973600385bfaa68a20a5cd800e16a65ccf01c0326e16fea9a5682973295f85c62fea9a0a5cd25700385c9afea9a0a5cd800e16fea9a0a665736e1715bfaa682973441c00e16feb5ea6829de600385bfaa6828a522d800e1760bfaa6494a56
  | 6, 6, 4 => 0x385bfab0a9a0a5cd800e16fea99ea52470600385bf9733c07011d800e1721bfaa682973600382bfaa682973495800e16fea9a0a5791e600399e16fea9a385cd800e171ebfaa682973600385bfaa68297c4b9b85deafea9a0a5cd257e16fea9a0a77d73319c00e16fe8292511c26600385bfaa6829dd495800e1722a9a0a5cc32600385d12feae6a6829800d12fea9a0a4400a6
  | 6, 6, 5 => 0x385bfaa690173441800e16fea9a0a5cd00600385bfaa691a0a579b85bfaa695a0a5ccb9700385bfaa68297338db85d02fea9a0a494c6700385a9a0a5ccc60c9800e177bbfa0a5ccf0600385bfaa65cd251c9800e16fea9a0a294986002fea99ea5cc70029b85ce2febb2a682925700385d12fea9a0a6c9b85cb6fea9a0a5cc9970039de16fea9a0a709800e172dbfaa6829736
  | 6, 6, 6 => 0xe16fea9a0a5cd252adc00e1744bfaa6829cf6e16fea9a0a7a8e0319c00bfaa68297c3180a600385dfafea9a0a775b85bfaa6829ea5cc787e16fea9a0a5cd25225c00e16fea9a0a49427600385bfaa6a320a531800e177eca6a682973600385bfaa682960495800bfaa6829734a80a600385bfaa682953495800e1722bfa0a5cc47600385c0afe82973495800e16fea9a03494a56
  | 6, 6, 7 => 0x385bfaa65cc7008db85bfab9a9a0a5ccc67002fea9a0a77d5e029800e16fea9a0a484a5600385bfa0a5ccc611d800e16fe829733c0b9600385bfaa67d54f495b85bfaa6829732488c7e16fea9a56829732b1c00e16a68295649432600385bfaa68e20a579800e16fea9a3e5cc706e16feb5e0a53d25295c00e16fea9a0a5791b600385bfaa6829a45cd800e16fea9a1d829736
  | 6, 6, 8 => 0x385bfaa68297343d800e16feb5ea67d5ea6002fea9a0a70973029800e16fea7e0a5cd1b600385bfaa682961495800e16fea9a0a5cc61600385bfaa6708f01c1800e16fea9a0a7a88c600385bfaa681973441800e1763bfaa682973600385a9a0a0c82608d800e16fea9a0a67973600385bfaa6829c2525800e16fea9a3982973600385d8b40a9a0a495b85bfaa6829ad5cca57
  | 6, 6, 9 => 0x2fea9a0a5cc56029800e175bbfaa682973600385bfaa6829f8709b85bfaa6829b25ccc6700344bfaa695a0a029800e16a68296649432600385bfa0a5592511d800e16fea9a0a5ccfc600385bfaa682969441800e16a28297349432600385d12fea9a0a695800e170fbfaa6829106e16fea9a0a7a9991e9c00e16fea997344c706e1715a9a0a5cd252f5c00e171bbfaa6829736
  | 6, 6, 10 => 0x385bfaa682964495b85bfaa6a3a46829737e16fea9a0a7a95e1e9c00e1753bfaa6829c26002fea9a0a5ccfd029800e16fea9a0a5ccf1600385d12fea9a24829800e16fea9a0a3c026600385a9a0a440a50c9800e16fea9a56891736e1744bfaa6828f0319c00e16fea9a0a78573600385bfaa69a20a495800e5385bfaa6829c2600385bfac9ae6a6829800e1744bfaa68290d6
  | 6, 6, 11 => 0x385bfaa6829fa7a9800e16fea7dfd5cd25600385ca6fea99731c1800e1744bfaa6828ec600385bfaa6829c26dd800e1771bfaa6828a560032dbfaa65cc70029800e16a68297347832600385d82fea9973441800e16fea9a3782973600385bfa0a5992511d800bfaa69320a5cc0a600385bfaa6829c2319b85bfaa6829cf5ccc6700385d5744bfaa6829b85bfaa682973494b57
  | 6, 6, 12 => 0x385a9a46829730c9800e172dbfaa681d736e177dbfaa68295e495c00e16fea99731c060600385bfa99a4e0a5cd800e16fea9a5e828c6600385bfaa682973491800e160a7c97349432600385bfaa67d573319800e16fe8291029447600385cb2fea9a0a5cd800e1744bfaa482925600385d12fea9a0a441b8abfaa682973494c17e16fea9a0a5cd100edf85bfaa6a3a38829737
  | 6, 6, 13 => 0x385bfaa67a9731c1800e16fea9a5681973600385bfaa6578c61c180000385bfaa6828825e16fea9a0a5cd0d319c00e16fea9a0a62973600385bfaa6829734e1800e16fea9a0a65125600385bfaa68296f441800e16fea9a0a5cd19600385bfaa682973091800e16fea9a0a318aa6e16fea9a0a69573319c00e1716bfaa682973600385bfaeca9a0a709b85bfa99829f0579257
  | 6, 6, 14 => 0x385bfaa695a0a5a5800e16fea9a7982973600385bfaa6829a25cd800e16fea9a0a5cd2a600385c3efea9a56829800e172fbfaa682973600385bfaa68297348d800e16a68e20a5cc32600385bfaa696a0a495800e16a68297346c326e16fea9a0a5cd25361f85bfaa6829733c07a700385a9a0a7a832099800e16fea9a0a5788c600385bfa0a5cd25125800e16fe82973478476
  | 6, 6, 15 => 0x385a9a56828a50c9800e16fea99734ec70600385bfaa682925269800bfaa6819734940a600385bfaa6829563c1800e16fea9a82829736e16fea9a568297333df85bfaa695a0a5cc03700385bfaa68297c319800e16fea9a035cd106002fea99731c061029800e173abfaa682910600385beaa682925295800e16fea9a0a7a573600385ca2faa9a0a5cd800e16fe91a0a5cc476
  | 6, 7, 0 => 0x385bfaa65cd251b9800e16fea9a0a709736002fea9a0a5a525029800e16fea9973304706e16fea9a0a5ccf02d9f85bfaa682973440c670030fbfaa682925029800e16fea9a0a77d5e600385bfa388297311d800e1723bfaa682973600385bfa0a5cd1b11db85bfaa6829733b0c6700385bfaa68c60a295b85bfaa6829ea524a5700385bfaa6829c239db85bfaa682973494b97
  | 6, 7, 1 => 0x385bfaa682973159800e16fea99995cc706002a68292529432029800e1744bfaa695a0a600385bfaa6829663c1b85bfaa695a0a5cc3b700385bfaa682977495800e16fea8a0a5ccf06e16fea9a0a5ccfd345c00e16a6494700c826600385c46fea9a0a5cd800e16fea99734946a600385bfaa6829d3319800e16fea9a0a62870600385d82fea9a565cdb85bfaa682973494917
  | 6, 7, 2 => 0x385bfaa6829733f5800d82fea99734940a600385bfaa695a0a5bd800e16feaae0a5cd25600000e16fea99f57a9400e16fea9a8382973600385dfb44a3a0a495800e16fea9a0a494676e16fea9a0a779731e9c00e1744bfaa6a320a600385ceefea9a0a495800e172da9a0a5cc23600385bfaa6828f02d1800e16fe95a0a29447600385bfac9a9a0a441800e16fea9a0a6e8f06
  | 6, 7, 3 => 0x385c7afea99731c1800e16fea9a0a6a9736002fe8292529447029800e16fea9a9282973600385bfaa68e20a709b85bfaa682973494c37e16fea9a568295e159c00e16fea9a4c82973600344bfaa682925029b85bfaa682973494bc700385bfaa682973439800e173fbfaa682925600385bfaa6828a506d800e16fea9a0a318a0600385bfaa68460a5cdb85bfaa682973494bf7
  | 6, 7, 4 => 0x385ceafea9a56829800e16feb3ea6a4e0a600385bfaa6829c21c1800e16fea7e0a494a5600385cb6a682832099800e16fea9a095cd25600385bfaa682973471800e172dbfaa65cc70600385bfacfa9a0a495b85bfaa682973440d77e1744bfae7a9a0a495c00e16fea9a0a5cccc600385bdea682969495800e1721bfaa65cc70600385bfab9a9a0a579800bfaa68295e4400a6
  | 6, 7, 5 => 0x385bfaa690173495b85bfaa68297344092700385bfaa682973189800e16fea9a0a504a5600385bfaa6829b2579800e16fea9a0a5c125600385a9a65829250c9800e16a682973230326e1744bfaa68292536dc00e16fea997338c70600385a9973318700c9800e176bbfaa682973600385bfaa697d73495800e16fea9a5680d736002fea9a5782973029800bfaa68296f4940a6
  | 6, 7, 6 => 0x385bfa0a5cd3611d800e175bbfaa6829fa600385bfaa694e0a5cd800e17448292511c326002fea9a035cd25029b85bfaa6a320a5ccc67e16fea9a0a5cd251f1c00ceafea9a0a4940a600385d82f7a9973495800e16fea9a4c5cd49600385ce2a6829250c9800e16fea9a0a5cc0e600385bfaa682902295800e16fea9a0a5cc8d600385def22bfa0a5cdb85bfaa695a0a5ccc67
  | 6, 7, 7 => 0x385deefe82973319800e16feb76a682973600385bfaa6585251c1800e16fea99731c061600385bfac9a9a56829800e16a6829730c821600385a9a0a77d730c9800e16fea9a3582973600385bfa658292511d800e16fe82973230476e16fea9a9a82973495c00e1744bfaa6829ad600385d12f7a9a0a495800e16fea9a0a73d5e600385bfaa6829734a5800e16fe5ccc61c0476
  | 6, 7, 8 => 0x385bfaa6829a5579800e16fea9a0a5a525600385bfaa6829a63c1800e170fbfaa682925600385d0efea9a0a495800e1740a9a0a49432600385d6efea99731c1800e1738bfa0a49447600385bfaa682982495800bfaa6829734840a600385beaa682973441800e16fea9a0a5ccf66e16fea8a0a7c173495c00e16fea9a065cd25600385bcea681973495800e16fea9a0a645736
  | 6, 7, 9 => 0xe16fea9a0a578f0319c00bfaa6828f02940a600385df72da9a0a5cd800e16fea9a0a6e125600000e1753bfaa6829785bfaa695a0a5ccd7700385bfaa6829955cd800e16fea9a0a5790d600385bfaa6829252b5800e1778d12fea9a0a6002fea9a568295e029800e16fe829df5cc476e172dbfaa6829732adc00bfac9a9a0a4940a600385bfaa69ad49495b85bfaa6829fe5cd257
  | 6, 7, 10 => 0xe16fea9a568297326df85bfaa6829734407b700385ae6a6829730c980000385bfaa6829b75002a68297344032029800e1744bfaa6828d3600385bfaa68296c441800e1740bfa0a49447600385bfaec8b20a5cd800e16fea9a248295e600385bfad7829ad5cd800e16fea9a0a78d73600385bfaa682973079800e16a6829730c822600385dbefea9a0a5cd800e16a682925294326
  | 6, 7, 11 => 0x385d12fea9a0a495800e1725bfaa682973600385bfaa6a3a0a709800e16fea9a0a7a94c6e16fea9a0a5cd250edc00e1744bfaa68287a600385bfaafa9a0a7a9800e16fea9a0a494a4600385bfaa68297322d800e1744bfaa644070600385d82fea9973495800e16febb2a693173600385bfaa6829e0295b85bfaa6829ad5ccc67e16fea9a5682973249f85bdea682973494c67
  | 6, 7, 12 => 0x385bfaa6828e9295800e16fea998a5cc70600385bfaa6829e25a5800dc6fea9a0a5cc0a600385a9a0a6c9730c9800e16fea9a0a72156600385bfaa6828c6099b85bfaa68294b494c6700385d12fea9a93829800e16fea9a0a57910600385bfa0a494a511db85d12fea9a0a49499700385bfaa68292514db85bfad7a9a0a7a87a700385bfaa68295e3b1b85bfaa6829ea5ccb97
  | 6, 7, 13 => 0x385bfaa682962319800e16feb0df05cd25600385bfa9f82973441b85bfaa682973494da700385bfaa6829731e5800bfaa6829eb5cc0a600385bfaa67c1ea525800e16fea9a65828f06002fea9a0a5f15e495800e16fea9a5782973600385bfaa68296f495800e16feae60a5cc476002fe8297344047029800e1744a9a0a3c032600385bfac5a9a0a5cd800e16fea9a0a7b1736
  | 6, 7, 14 => 0x385ceafea9a0a495800e16fea9a0a5cc1d600385bfaa682965495800e16fea9a0a50d25600385ce2fea9a0a3c1800e16fe8298349447600385bfaa682973261800e16fe829b25cc47600385bfaa68297334580000385a9a0a708325e16fea9a0a5cd2527df85bfaa6829734ecb9700385a9a0a73d730c9800e16faa9a5682973600385bfaa68299b5cd800e16fea9a0a681736
  | 6, 7, 15 => 0x385bfaa68296d495800e16fe829cf5cc47600385bfaa6709731c1800e16feb0ea6829ea6002faa9a0a5cd25029800e16fea9a0a6bd73600385bfaa685173495b96bfaa6829f05cd25700344bfaa6829ea029800e16fea99df578706e16fea9a0a5cd1b325c00e1744bfa0a3c047600385bfaa67d173495b85df2f7a9a0a5cd25700385bfaa6829df2a9800e16fea9a035cd256
  | 6, 8, 0 => 0x385bfaa682973485800e1744bfaa6829226002fea9a3182973029800e16a68297343432600385bfaa68297315db85bfaa69597339cc67002a695a0a5cc32029800e16fea9a568296c6e16fea9a9382973319c00e16a6828a50c823600385d62fea9a0a5cd800e16fea9a5682957600000e16fe829c211d400e16a6829a55cc326e16fea9a0a5cd25319c00e16fea9a0a709596
  | 6, 8, 1 => 0x385bfad7a9a0a77d800e16a68920a5cc32600385bfaa6829c2391800e16fea9a0a558c66002fea9a0a4b8a5029800bfaa68295e494a0600385d12fea9a3e829800e1744c3ea682925600385d02fea9a0a3c1800e16fea99f5494a5600385bfaa65cc70159b85bfaa688a0a5cd25700385d12fea9a561c1b85bfaa682956494ad700385bfaa6a220a5cd800e3785bfaa6829c26
  | 6, 8, 2 => 0x385bfa0a5cd0d11d800e16f6a9a0a5cd256002fe95a0a5cc47029800e16fea9a8c8295e600385c52fea9a0a5cd800e16fea9a0a3c0a56e177ed8afe7c173495f85cb6fea9a0a5ccb97002fea9a0a5b125029800e16fe829a55cc476e175fbfaa67c173495c00e16fea99733f470600385d12fea9a0a08d800e16feaad7349470600385bfaa695a0a579800e16feb26a6829256
  | 6, 8, 3 => 0x385bfaa68299f5cd800e16fea9a8b82973600385bfaa68b20a295800e16fea8a0a5ccc6600385a9a0a5cd100c9b85bfaa6829ea524c6700385bfa9f95a0a5cd800e16a6829733b032600385a99f15cd250c9800e16fea9a0f82973600385caefea9a0a5cd800e16feb52a6829ea600385a9a0a49432055800e16fea9a4c5cc70600344bfaa649470029800e16fea9a0a2808c6
  | 6, 8, 4 => 0x385d0afea9a0a495b8ae16fea9a5682973700385bfaa6828b9295800e16febbea682973600385bfaa6819ea5cd800e16fea9a0a551256002fea9a0a5cc1b029800bfaa6829794940a600385d06fea9a0a495b85bfaa682973494d77e175fd12fea9a0a495c00e16fea9a0a494a7600385a9a0a494e20c9800e16fe8920a5cc476002fea9a0a57925029800e16fea9a0a598c66
  | 6, 8, 5 => 0x385bfaa682968495800e16fe829733b0476002fea7e0a5cd25029b85bfaa68295e494db700385bfaa6829ea5a5800e16fea9a9082973600385bfa0a49447055800e1765bfaa682973600385dc6fea9a0a5cdb85bfaa682973494cd700385bfaa6829734bd800e170fbfaa6829ea600385bfaa6829b0579800e16fea9a0a65d73600385bfaa6829805cd800bfaa68297c4400a6
  | 6, 8, 6 => 0xe16fea9a0a5ccc608dc00e1744ca6fea9a0a600385a9a0a7a8a50c9800e16fea9a0a58d256e16fea9a0a5cd25341c00d132dbfaa68280a600385bfaa685a0a5cd800e16fea9a0a7ad73600385bfaa68295d495b85bfaa68297349492700385bfae582973495800e16fe82973440476e16fea9a3e82973319c00e16fea9a0a7956c6e1738bfaa6829f0495c00bfaa68297332cc16
  | 6, 8, 7 => 0x385cfafea9a0a495800e16f7a9a0a57925600385d5efea9a0a5cd800e16fea9a0a778a5600385bfac28295e495800e160a5792511c326002fea9a0a5cd02029800e16fea9a0a510a5600385bfad7a9a0a6c9800e1733a9a0a5cd25600385c56fea9a0a295b85bfaa6829c23c0c6700385cb6feb3ea6829800e176dd82fea9973600385bfaa6952065cd800e16fea9a0a5cd316
  | 6, 8, 8 => 0x385bfaa6829423c1800e1744bfaa6829ea600385bfaa6829731e1800e170fbfaa6494706e16fea9a0a7a9730edc00e16a68295f49432600385cb6fea9a0a5c1800e170dbfaa6829256e1740bfaa6829f0495c00e16fea9a0b5cd25600385d82fea99ea5cd800e16fea99733d870600385bfaa68281504d800e66fea9a4682973600385bfaa65cd250ad800e16fea9a0a6b55e6
  | 6, 8, 9 => 0x385bfaa68c60a5cd800e8785c7aa682973600385a9a56829730c9800e1773bfaa682925600385bfaa6829c2441800e1761d12a682925600385c76a682973441800e16fea9a0a708ec600385bde9f82973495800e171da9a0a5ccec600385bfaa682973429800e16fea9a49828a5600385bfa0a7a8a511d800e16fea9969494706e16fea997352525249c00e16faa9a0a5cd256
  | 6, 8, 10 => 0x385bfaa68a60a5cd800e16a6829250c8256002fea9a568297c029800e1744bfaa68293b6e16fea9a1e82973495c00e16fea9a0a5ccf46e16fea9a0a5cd3b0edc00e16fea9a0a4b8a5600385a9a8c829730c9800e16fea9a0a5cd26600385bfaa68297e5cd800e16fea9a0a41ca5600385bfaa6829ba5cd800e16a6494a51c032600385bfaa6828f0209800e16fea9a0a7a96f6
  | 6, 8, 11 => 0x2a68297349432029800e1744bfaa6828c1600385d12fea9a567e9800e16fea9a0a5b125600385bfaa6a1a0a5cd800e16fea9a9582973600385bfaa682957495b85bfa0a5cd4f49499700385bfaa682973175800e16fea9a5e82910600385cb6fea9a065cd800d6f44bfaa68280a6e1729bfaa682973319c00e16fea99f55cd10600385bfa0a4eca511d800e16fea9a0a6647a6
  | 6, 8, 12 => 0x385bfaa6829733fd800e16fe494a51c047600385cb6fea9a0a5a5800e177ebfa035cd25600385bfaa682972495800e16a6829734c032600385bfaa6828f0055800e1744bfaa649470600385cb70fbfaa6829800e16fea9a0a578d3600385bfaa6829102a9800e16fe95a0a5cc47600385bfaa680dea5cd800e16fea9a0a5cc29600385ceafea9a0a7a9b85bfaa6829734947b7
  | 6, 8, 13 => 0xe16fea9a0a7a973319c00e177bbfa0a494a5600385bfaa68295e495800bfaa6828c62940a6e1744bfaa695a0a295c00e16fea9a0a5787a6002fea9a0a78173029800e1744bfaa682999600385bfaa682918295800e16fea9a0a6e15e600385bfa8c8297311d800e16fea9a7f829c2600385bfaa6829e0525800e16fea995e44070600385bfaa6829e75cdb85d12fea9a0a494ce7
  | 6, 8, 14 => 0xe16fea9a0a5cc1b600385bfaa6829ab5cd800e16fea9a0a5e525600385bfaa65bd251c1800e16fe829734940c6e16fea9a0a57925265c00e16fea9a7995a0a6
  | 7, 0, 0 => 0x385bfaeca9a0a7a973700385bfaa682973440ec700385bfaf3a9a0a494a5700385bfaa67e17349470700000e16fea7e0a5cd25600385bfaa682973494737e16fea9a0a5cd25414c6800385bfac1a9a0a494a5700000bfa0a5cd2511c0a600385bfaa6829f35cd25700385bfaa68295e53d257002fea9a0a5cd594940a7e1762bfaa6a3a0a5cd2580039de172dbfaa6829737e16fea9a0a5cd253183280038fe16fea9a0a5ccc67
  | 7, 0, 1 => 0x399e16fea99fd5cd25700385bfad7a99f55cd25700385bfaa6829734948c700385cb6fea9a0a5cd49700385bfaa65cd2531870700000e16fea9a0a5cd02600385bfaa6829733c0dd700385bfaa68295e52125700385bfaa69b20a494a5700385bfaa682973318c1700385bfae8a9a0a5cd25700385d8aa68297349432700385a9a0a5cd250c80a70038ae16fea9a0a5cd25700000e1744cb6fea9a0a6e16fea9a0a5cd25380c68
  | 7, 0, 2 => 0x385bfaa65cd3f49470700385bfaa6829df5cd25700385bfaa682973578c6700385bfa0a5cd2511c3e700385bfad7a9a0a5ccf0700385bfaeca997349470700385bfaa6829ea5cce7700385bfaa6a3a0a5cd25700385bcea6a3a0a5cd25700385d8afe8297349447700385cb6fea9a0a7e173700385bfa0a5cd2511c0a700385bfaa6829734946d700385bfaa6a660a5ccc670038fe16fea9a0a59925700385bfaa6829995ccc67
  | 7, 0, 3 => 0x385bfaa695a0a5cd10700385bfaa6829fa5cd25700000e16a68297349432600000bfaa6829733c00a6003a1bfaf3a9a0a5cd25700385c3efea9a0a494a5700385bfaa6829734946b700000e175bd12fea9a0a600391e16fea9a0a5cd25700385cb6fea9a0a5ccc6700385d1338bfaa682925700385bfad6a9a0a57925700385bfaa6829fd57925700385bfaa6829f05cd107e8785bfaa6829f05cd25800385d12fea9a0a495087
  | 7, 0, 4 => 0x2feaa6a6829734940a700000e16fe8297349447600385bfaa6a520a5cd25700385bfaa682a005cd25700385bfaa68297356525700000e16fea9a0a318a5600385cb6febb2a682973700000e16fea9a0a78173600385bfaa6829ea494e0700000bfaa68297c4940a6e16feacaa682973494c6800385bfaa65cd2539c707e6785bfaa6a660a5cd258002fea9a0a5cd250280770039de16fea660a5cd25700385a9a0a5cd4f494327
  | 7, 0, 5 => 0x385bfaf3a9a0a5cd10700385bfaa6829733c00a700385bfaa6829b25cd25700385bfaa6829734c925700385bfaa682973494e4700385d12fea9a0a494a5700385bfac1a9a0a5cd10700385bfaa68297349436700385bfaa682973494ea700385bfa0a5cd4f4944770038de16fea9a0a5cd25700385c66fea9a0a5cd25700385bfaa6829ea5cc70700385bfab9a9a0a5cd257002fea9a0a5cd254400a700385a9a0a5cd250c8267
  | 7, 0, 6 => 0x385bfaa68297356125700385bfaa68295e49432700399e16fea9a0a494a5700385bfaa69b20a5cd10700385bfaa68297c4940a700000e16fea9a0a7a95e600385bfaa695a0a7c173700385bfaa68295e49447700385d12fea9a0a494f0700385bfaf4a9a0a5cd25700385cb6fea9a0a5cce7700385dfafea9a0a494a57e16fea9a0a5cd49494a58e16fea9a8e829fd5cd25800385bfaa65cd251c065700385d8afea9a0a5ccf07
  | 7, 0, 7 => 0x385bfaa6829a55cd25700385bfaa6a360a5cd25700385dfaa6a3a0a5cd25700000bfaa6829734b80a6e16fea9a0a5cd25318a5800000e16fea9a5e82925600385bfaa68295e494e0700000e16fea99f55cd25600385bfaa6a3256829737002fea9a0a7c1734940a700385a9a0a7f57349432700000e16a6829730c823600385bfaa68295e49505700385bfaa695a0a5cd4c700000e16fea9a0a70925600385bfaa6829cf5cd257
  | 7, 0, 8 => 0xe16fea9a2c82973600385bfaf3a9a5682973700385bfaa682973494077e16febb2a682973494a5800385bfaa68297349476700385bfaa68920a5cd25700385bfaa68297353cf0700385cb6fea9a0a5cc70700385bfac1a9a56829737e16fea9a0a5cd253c0c6800000e16fea9a0a5ccf0600385bfa0a7f57349447700000e16fea995e49470600385bfaa6829734950d7002fea9a56829734940a700000e16fea9a0a494aa6
  | 7, 0, 9 => 0x385bfad7a9a0a53d25700385bfaa68297349510700385dfafea9a0a5cd0d700385bfaa69b25682973700385bfaa9a9a0a5cd25700385d12a68297356525700385bfaa682973494ec7002feb06a6829734940a7003a1e16fea9a0a5ccc67e16fea9a0a5cd25318b9800385dfafea3a0a5cd257003a2e16fea9a0a5cd25700000e16fea9a0a5ccb9600385bfaa682973494bd700385bfaa6a3a0a7a973700000e16fea9a0a5f1256
  | 7, 0, 10 => 0x385bfabda9a0a5cd257002fea9a6c829734940a700385d12fea9a0a5cd10700385bfaa6829731c061700385bfaa69b20a52525700000e16a6829ea5cc32600385d12fea9a0a49415700385bfaa68299d5cd25700385a9a0a5cd2511c32700000e16fea9a0a74d25600000e172dbfaa68295e600385bfaa6a326c829737002febcea6829734940a700385bfaa6829734b80a700393e1744bfaa682925700398e16fea9a0a5cd257
  | 7, 0, 11 => 0x385bfaa6829ea5cd597003a1e16fea8a0a5cd2570038fe16fea9a0a494a5700000e16fea9a0a494a0600385bfaa6829ea494a5700385dfafea9a0a5cd10700385bfaa6a397349470700385a9a0a5cd2541432700385bfaaaa9a0a5cd25700000e16fea9a0a779736e1715bfaa682973494c6800385bfaa682a065cd25700385bfaa65cd251c06d7e16fea9a0a5cd2529492800000e1715bfaa682973600385bfae1a9a0a5cd257
  | 7, 0, 12 => 0x386e16fea9a0a5cd25700000e16a65cd251c0326e4f85bfaa682973494c6800385bfaa69860a5cd25700385bfa0a5cd2541447700385bfaa6829f05cd25700385bfaa65cd251c06b700385bfaf7a9a0a5cd25700385bfaa6829fd5ccf0700385de6fea9a0a5cd25700385bfa0a5cd2511c32700399e16fea9a0a5cd10700385e12fea9a0a5cd25700000e16fea9a4982973600000e16fe829ea5cc47600385a9a0a5cd25380327
  | 7, 0, 13 => 0xe16fea9a0a2948c600385bfaa6829df5cd5e700385bfaa6829a85cd2570039de1744bfaa682925700385bfaa682973494de700385bfaa695a0a5cd25700385cb6fea9a8e82973700000e16fe829734ec47600385bfad7a9a0a5ccc6700385bfaa68297353125700385bfa0a5cd2538047700385bfaafa9a0a5cd25700385d82fea9a0a5cd25700385bfaa68720a5cd25700000e16fea9a0a5cd2e600385bfab4a9a0a5cd257
  | 7, 0, 14 => 0x385bfaa68295e494a5700385dfafea9a5682973700385bfaa68297354525700385bfac1a9a0a5cd25700385bfaa69aa0a5cd25700000e172da9a0a5cc32600000e177bbfa0a5cd25600000bfaa6829733180a600385d12fea9a5682973700385d02fea9a0a57925700385bfaa67c17352525700000e16fea9a0a5cd18600385bfaa6a660a494a5700000e16fe5cd251c047600385bfaa65cd5949470700385bfaa6a320a5cd257
  | 7, 0, 15 => 0xe7785bfaa682973494c6800000e16fea9a0a5cccb600000e172dbfa0a5cc47600385bfaa68295e494f0700385cb6fea9a0a5cd59700385bfaa69260a7f573700385bfac3a9a0a5cd25700385bfaa682973494b2700399e16fea9a5682973700385bfaa6829733c047700385cb6fea9a0a494a5700344bfaa6829734940a700385bfaf3a9a0a5cd25700385bfaa682a035cd2570039de16fea9a035cd25700385d12fea9a0a525257
  | 7, 1, 0 => 0x385d12fea9a0a494c6700000e16feb5ea6829ea600385bfaa6829733c0e0700385bfaa682973440e6700385d8afea9a0a5ccc6700399bfaa6829734940a700385bfaa6829733180a700385bfaa6829ad5cd25700385bfaa682973414f0700385ca6fea9a0a5cd10700385bfaa69b20a5cd2570037ebfaa6829734940a700385bfaa68297356925700385bfaa6829733c032700385bfaaca9a0a5cd25700385d12fea9a0a7e1257
  | 7, 1, 1 => 0x385a9a0a5cd250c82f700000e1722bfaa682973600385bfaa68297353925700385bfaa6829d349505700385d12febb2a682925700385bfa99a3a0a5cd25700385bfaa6829ea67573700385bfaa69b17352525700000e16fea99733c0706e16fea9a0a5cd49494c6800385bfad4a9a0a5cd2570038fe16fea9a0a5cd10700000e16fea9a0a49426600385bfaa6829ea5cd10700385bfaa69ae0a5cd25700385bfaeca99f05cd257
  | 7, 1, 2 => 0x385bfaa6a660a5ccec700385bfaa6829734947a700389e16fea9a0a494a5700000e16fea9a0a5ccc660038ce16fea9a0a5cd25700385a9a0a5cd2529432700385bfa0a5cd2511c42700385bfaa65cd25440707e16febcea6829fd5cd25800385bfaa682973494d3700399e16f7a9a0a5cd25700385bfaa6829735a5257003a4e16fea9a0a5cd257e177ed8afea9a0a5cd25800385c3efea9a0a5cd257e16fea9a0a7e173494c68
  | 7, 1, 3 => 0xe16febb2a682973494c6800385bfa0a5cd2529447700385bfaa695a0a7a973700385d12fea9a0a5cd25700000e16fea9a0a55925600390e16fea9a0a5cd25700385a9a0a5cd253c032700385dfafe829f05cd25700385d12fea9a0a494e7700393e16fea9a0a57925700385d8aa6829f85cd25700385bfaa68297353cc6700385bfaa695973494e7700385bfaa6829f07a973700385bfaa6a4e0a5cd25700385bfaa6a660a5cd107
  | 7, 1, 4 => 0xe16fea9a0a59925600385bfaa6829733c0eb700000e16fea8a0a5cd25600385bfaa6829ea52525700385bfa0a5cd253c047700385bfaa6a5a0a5cd25700385bfaa6829735bd25700385dfafea9a0a5cd25700385cb6fea9a0a5cd10700385bfaa6829815cd25700385bfaa6a320a7a973700385bfaa682973494b67003a2e172dbfaa68297370038fe16fea9a568297370039de16faa9a0a5cd25700385bfaa682973579107
  | 7, 1, 5 => 0x385bfaf3a9a0a7a973700385bfaa68297349435700385bfaa695973494707e16fea9a0a5cd2539cc680039ee16fea9a0a5cd2570039de16fea9a0a5b125700000e16fea9a0a440a5600385ceafea9a0a5cd257003a1e16fea9a0a494a5700385bfaa68297349400700385bfac1a9a0a7a97370038fbfaa6829734940a700399e16fea9a0a5cd25700385bfaa67c173494707002fea9a0a7a9734940a7003a3e1744bfaa6829257
  | 7, 1, 6 => 0x385bfaa69b20a7a973700385bfaa682973494dc700385bfaa68297349423700399bfaa6829fd5cd25700385bfaa6829fd5ccc6700000e16fea9a0a5cd1e600385d86fea9a0a5cd2570039de16fea9a0a579257e5f85bfaa6829f05cd25800385bfaa6a665682973700385bfabea9a0a5cd25700385bfaa689e0a5cd25700385bfadba9a0a5cd25700385bfaa68fa0a5cd25700385bfaa68297349444700385d12fea9a0a494707
  | 7, 1, 7 => 0x385bfaa695a3a82973700385bfaf3a997349470700000e16fea9a0a5cd1b600385cb6fea9a5682973700385bfaa6829733c0a57e16fea9a0a7c1ed5cd25800393e16a682973494327002fea9a99829734940a700385bfac1a997349470700385bfaa695a0a5cd5e700385bfac9a9a0a5cd2570039be16fea9a0a5cd25700385bfaa6829ea6b573700000e16fea9a4682973600385cb6fea9a0a7c173700385bfaa6829c2494f07
  | 7, 1, 8 => 0xe16fea9a56828a5600385bfad7a9a0a494a570032dbfaa6829734940a700393e16fe8297349447700385bfabfa9a0a5cd25700385bfaa6829f95cd25700385bfaa68297349401700385bfaa69b17349470700385bfad5a9a0a5cd257e16fea9a0a5cd2531870800385bfaaca9973494707002fea9a0a5cd5e4940a700385bfaa68295e525257e16fea9a0a5cd2539cd7800385bfaa6829250c826700000e16fea9a38829736
  | 7, 1, 9 => 0x385cb6fea9a0a5cd5a700385bfa0a5cd2511c4370038fe16fea9a0a5cd25700385bfaa68297331832700385bfaa6829ea5cd25700385bfaa68295e494c6700000bfaa6829252940a600385bfaa6829ea5cc7a700385cb6febcea682973700385bfaa682973494e6700385bfaa68297331847700385bfaa682973440df700385cb6feb06a6829737002fea9a0a5cd2502806700385bfaa6829f857925700385ca6fea9a0a5cd257
  | 7, 1, 10 => 0xe16fea9a0a7c173494a58e2b85bfaa682973494c6800385bfa99829f05cd25700385df6fea9a0a5cd25700385bfaa6829734ed25700385bfaeca9a0a57925700385bfaa682973380c67003a1e16fea9a0a5cd10700385d12fea9a0a7a973700385bfaa682925294a070039de16a68297349432700385bfaa68297357125700385bfaa6829734942a700385bfaa682973414c6700385cb6fea9a6c82973700385d12fea9a8e829257
  | 7, 1, 11 => 0x385a9a0a5cd4949432700385bfaa6829995cd25700385ccafea9a0a5cd25700385bfaa6829252940a7e16feabea682973494a5800399e16fea9a0a7a9737e16fea9a1c82973494a5800000e16fea9a6582925600000e16fea9a0a5cc8c600385bfaa69820a5cd2570039de16fe8297349447700385d12fea9a0a7e925700000e16fea997331870600000e1744a9a0a49432600385bfaa682973494c1700385dfafea9a0a7a9737
  | 7, 1, 12 => 0x385bfaa68297349440700385bfaa68297344104700385bfaeca9a0a5cd02700000e1744bfa0a49447600385d12fea9a94829257e16fea9a8e82973494c6800385d12fea9a0a56525700385bfaa68295e494e7700385d12fea997349470700000e1738bfaa682925600385bfaa6829735b1257003a5e16fea9a0a5cd25700385bfaa6a660a5cd25700393e16fea9a0a5ccf07e16fea9a5682973494a5800385d8afea9a0a494a57
  | 7, 1, 13 => 0xe1740bfaa682925600385bfaa68297349406700385cb6fea9a9382973700385bfaa68ea0a5cd25700385bfac9a9a8e82925700385cb6fea9a0a5cd25700385c86fea9a0a5cd25700388e16fea9a0a5cd25700385c7afea9a0a5cd25700385bfa0a5cd4949447700385dfafea997349470700385bfaa68297357925700385bfadba9a0a7a973700000e16fea9a0a77d73600385a9a0a7e17349432700385bfaa69320a5cd107
  | 7, 1, 14 => 0x385bfaa68294f494a5700385bfaa695a0a5cc56700385bb2a68297349432700385dfefea9a0a5cd257e16fea9a6c82973494a5800385bfaa68292529499700000e16fea9a0a494a5600385bfaa6829f55cd25700385d132dbfaa682973700385bfab2a9a0a5ccc6700385c0efe8297349447700385bfa0a7e17349447700385bfad7a9a0a5cd107003a1e16fea9a5682973700385a9a0a5cd2531832700399e16fea9973494707
  | 7, 1, 15 => 0xe1744bfaa6828f0600385bfaec8297349447700385d6efea9a0a5cd25700000e16fea9a0a6c9736e16fea9a99829fd5cd25800399e172dbfaa682973700385bfaa6829734946170039de16fea9a0a5ccf0700385bfaa68295e49470700385c6afea9a0a5cd25700000e16feae6a682973600000bfaa6829734400a600385dfb2dbfaa682973700385bfa0a5cd25318477003a1bfaa6829734940a7e16fea9a0a5cd59494c68
  | 7, 2, 0 => 0x385d8afea9a0a5cd10700385bfaa6829734400a700389e16fea9a0a5cd257e16fea9a0a5cd4f494af800385bfad7a9a5682973700385d6f44bfaa68297370038fe16fea9a0a7a97370000000385bfaa6829c2500385bfaa682973524f0700000e16fea9a0a73d73600385bfaa682973494af700385bfa158297349447700385a9a0a5cd2539c32700385bfaa682973494b1700385bfaa6829b25cd4f700385a9a1282973494327
  | 7, 2, 1 => 0x392e16fea9a0a5cd25700387e16fea9a0a5cd25700385bfaa6829733c0c6700385bfaa67a97349470700385bfaa682973494df700000e16fea9a0a5cd0d600000bfaa695a0a5cc0a6002feb5ea6829734940a700385bfaa6829fd494a5700000e16fea9a0a69573600385bfaa682973318a5700385bfa0a5cd2539c477002fea9a0a5f1734940a700385bfaa6829f85ccf0700385d12fea9a0a49510700393e16fea9a0a5cd187
  | 7, 2, 2 => 0x3a1e16fea9a0a5cd257003a1e16f3a9a0a5cd25700000e16fea9a0a5ccec600385bfaeca9a0a5ccf0700385bfaa682973318b97e16fea9a0a5cd25318bd800000e16fea9a0a494156e177ebfaa682973494a5800385bfaa6a3a0a57925700385a9a0a5cd251c032700385cb6fea9a0a7e573700385bfa0a6117349447700385bfaa6a660a7a9737e16fea9a2482973494c6800000e16fea9a248297360038fe16fea9973494707
  | 7, 2, 3 => 0x385d12fea9a5682925700000e16a68295e49432600385d8afea9a568297370038fe172dbfaa682973700385bfaa68297353525700385bfaa695a0a5cc0a700385bfa0a5cd251c047700385cb6fea9a0a7a973700385bfaa6829c25cd25700385bfaa68297353d10700385bfaa68297351925700385d12fea9a0a7c1257e16fea9a0a5cd25440c6800385bfaa6829ea5cd5e700385bfaa6829df57925700000e16fea9a0a5cd106
  | 7, 2, 4 => 0x385bfaa68297349504700385bfaa68292529432700362bfaa6829734940a700385bfaa682973494aa700385bfaa682973494fd700000e16fea9a0a7a8a5600385bfaa6829733c0e77e16fea9a0a7e1f05cd25800385bfae9a9a0a5cd25700385bfaa68292529447700385bfaa697a0a5cd25700385c56fea9a0a5ccc670038ee16fea9a0a5cd25700385bfaa6a657349470700385bfaa68297349456700395e16fea9a0a5cd257
  | 7, 2, 5 => 0x385bfaa68297c5cd25700385bfaa682925380a5700393e16fea9a0a5ccc67e16fea9a0a7c173494c6800385d82febcea65cd25700385d12feb06a682925700385cb6fea9973494707e16feb06a6829734943b800385bfaa6829734942d700388e16fea997349470700385bfaa682925414a5700385bfaa69320a5cd25700000e16fe8295e49447600385bfaa682973494dd700385bfaa68295e56525700385bfaa65cd5e494707
  | 7, 2, 6 => 0x385bfaa6829d35cd25700385cb6fea9a0a5cd5e700385bfaa68e20a5ccf0700385a9a8e8297349432700385bfaa6829fd5cd10700000e16fea9a8c82973600385bfaa695a0a5cd4f700385d12fea9a6c82925700000e16fea9925294706e16fea9a5682973494c6800000e16fea9a5682973600385bfad7a9a0a5cd25700385bfaa682973494e5700385d6efea9a0a7a973700385cb6fea9a9982973700385d12febcea6829257
  | 7, 2, 7 => 0x385bfa8e8297349447700301bfaa6829734940a7e16feb06a682973494c6800385dd2fea9a0a5cd25700385bfaa682973494747002fea9a0a5cd4f4940a700385c22fea9a0a5cd25700385bfae7a9a0a5cd25700385ceafebcea682925700385bfaa68294f52525700000bfaa6829734940a600385bfaa65cd251c061700385bfaa6829733c070700385cb721bfaa6829737e175ebfaa6829f05cd25800385bfaa68295e561257
  | 7, 2, 8 => 0xe16f7a9a0a5cd25600000e160a5cd2511c32600385bfaa68297349404700385dc6fea9a5682973700385a9a0a5cd5949432700385bfad3a9a0a5cd257e16fea9a6c82973494c680039de16fea9a0a5ccc6700000e16fea9a0a578f0600385dff2dbfaa6829737e16fea9a0a5cd25318b28002fea9a0a5cd2502805700000e172dbfaa6828a56e16febcea682973494c6800385bfaa682973494a0700385bfaa682973494db7
  | 7, 2, 9 => 0x399e16fea9a0a5a525700385bfaa68297344032700385bfaa68295e49510700385a9a0a5cd3249432700385bfaa6829732948c700385bfaa6829ee5cd25700385bfaa6829734943e7003a1e16fea9a0a7a973700385bfaa695a0a7f573700385d6f2dbfaa682973700000e1744bfaa6828c6600385bfaa68297344047700385d8afea9a0a5cd25700385bfaa6829734944a700385bfaa6829734940a700000e16fea9a0a6b5736
  | 7, 2, 10 => 0x3a1e16fea997349470700385bfaa682945494a5700000e16fea9a0a5ccd3600385bfaa6a3a0a5ccf0700385dfb44bfaa682925700385bfaa6829f85ccc6700385bfaa682973440e0700385bfaa6829f75cd257e16fea9a0a7c173494708002fea9a0a7f5734940a700395e16fea9a0a7a973700385bfaa68c60a7c173700385bfaa682973441057e16fea9a9982973494a5800385bfaa682973524c6700385bfa0a5cd59494477
  | 7, 2, 11 => 0xe177ebfaa6829f85cd25800000e16a6829733c032600385c06fea9a0a5cd25700385bfaa68297349521700385bfaa6829734944c700385cd2fea9a0a5cd25700385bfaa68297353d25700385bfaa6829f057925700000e16fea9a938297360039de16fea9a0a5cd1e700385bfaa68297349499700000e16fea9a0a5cd25600000e16fea9a0a5cc7a600385d8afea99f85cd25700399e1744bfaa682925700000e16fea9973440706
  | 7, 2, 12 => 0x393bfaa68297357925700385bfaa695a0a5cd05700385bfaf0a9a56829737e16fea9a0a5cd25318b6800385bfaa6829253c0a57003a1e172dbfaa682973700385bfaa68297349426700385bfaa695a0a5cc32700385bfaeca9a0a5ccc6700385bfaa695a0a579257e1744bfaa682973494c6800385bfaa68297349405700385bfad7a9a0a7a973700385bfaf2a9a0a5cd25700385bfaa695a0a5cc47700385bfafaa9a0a5cd257
  | 7, 2, 13 => 0xe6785bfaa682973494c6800385bfaa6a7e0a5cd25700385bfaa695a0a5cce070038de16fea9a0a5ccf0700000bfaa6829ea5cc0a600385bfaeca9a0a55925700385a9a0a5cd2544032700385bfaa6a760a5cd257002fea9a0a5cd2511c0a700000e16fea9a0a7a949600000e16fe829733c047600385bfae6a9a0a5cd257e16feb86a6a3a0a5cd25800385bfaa68297352125700385bfaa682973564f07e177ebfaa682973494c68
  | 7, 2, 14 => 0x385aaaa682973494327002fea9a0a5cd253800a700385e06fea9a0a5cd257e16fea9a8e829f05cd25800385bfa0a5cd2544047700000e16fea9a3e82973600385bfaf3a9a0a57925700000e16fea9a565cc70600385bfad7a997349470700385dc6fea9a0a5cd25700385bfaa68297339cc6700385bfaa6829e05cd107002fea9a0a5cd254140a700385bfaa6829733c0e4700385bfac1a9a0a579257002fea9a0a5cd250c80a7
  | 7, 2, 15 => 0x385bfaa68297349437700385d7efea9a0a5cd25700385bfac4a9a0a5cd25700385d8afea9a0a7a973700385a9a0a7c17349432700385bfaa6829ea5cc0a700385bfaa68297355925700385c22fea9973494707e16fea9a0a5cd25380db800000bfaa65cd251c00a600000e16fea9a0a708f0600385bfaa69b20a5792570039dbfaa6a660a5cd25700385bfad6a9a0a5cd25700385bfaa6829fd5cd25700000e16fea9a0a5cc236
  | 7, 3, 0 => 0x385bfaa67f5f85cd25700000e1729bfaa682973600385bfaa68295e53925700000cb6fea9a0a5cc0a600385bfa0a7c17349447700385bfaa68297359925700385bfaa68297331870700393e16fea9a0a494a5700385bfaa68c60a5cd25700385a9a56829734943270038fe1744bfaa682925700385bfaa69660a5cd25700385bfaa69ae0a57925700385cb6feb5ea682973700386e16a68297349432700385d12fea9a0a7a9257
  | 7, 3, 1 => 0x385bfaa6829734941b700385bfaa68297349432700385bcea682973494327e16fea9a0a7a973494c6800385d12fea9a9982925700000e16fea9a0a7a973600000e16fea9a0a578c6600385bfaa682973440f0700385bfaa68298e5cd25700385bfaa68297349447700385b06a68297349432700385bfaa6829733c0ec700385bfa568297349447700385d8afea997349470700385bfaa65cd251c00a700385bfaa682973440a57
  | 7, 3, 2 => 0x39de16fea9a0a494a570038ae16fea9a0a5ccc6700385d132dbfaa682925700385bfaf38297349447700385d8b2dbfaa682973700000e16fea9a0a5cd3b600385bfaa682973494e0700385cb6fea9a0a5cc0a700385bfaa69960a7e125700385d12fea9a0a57925700385bfac18297349447700385a9a6c8297349432700385bfaa68297349505700385bfaf0a9a0a5cd25700385bfaa6829ea5cd4f7e3f85bfaa682973494c68
  | 7, 3, 3 => 0x385bfaa695a0a5cca57e16feb5ea682973494a5800385bfaa6829f05ccf0700000e16fea9a0a66573600385bfaa65cd4f49470700399e16fea9a0a57925700385bfa6c8297349447700000e16a6829250c826600385bfaa68297349502700000e16fea997349470600385bfab5a9a0a5cd257e16fea9a0a5cd25318c1800385dfafea9a0a57925700000e16fea9a0a5ccc1600385bfaa697a0a7c1257e16fea9a99829f85cd258
  | 7, 3, 4 => 0x385bfaa6829730c823700393e16fea9a0a5cd10700000e172dbfaa682973600385bfaa695a2c82973700385bfaa6829fd7a973700000e1721bfaa682973600000e171ebfaa6829736e16fea9a0a5cd5e494c68002fea9a0a5cd252940a700385bfaa682949494a5700397e16fea9a0a5cd25700385bfaa695a0a5ccf0700399e16fea7e0a5cd25700385bfaa6a3a0a5ccc67e16fea9a9982973494c68e16fea9a0a66573494c68
  | 7, 3, 5 => 0x385bfaa682973564c6700385d12a68297349432700385bfaf3a9a0a5ccf07e16fea9a0a5cd49494b1800385bfaa682925318a5700385bfaa6829e05cd25700385bfab2a9a0a5cd25700385bfac1a9a0a5ccf0700385bfaa6829ed5cd257002fea9a0a5cd253c00a700385cb6fea9a0a5cd4f700385bfaa69060a5cd25700000e16a68297331832600385d6f44bfaa682925700385bfaa6829f8494a57e172dbfaa682973494c68
  | 7, 3, 6 => 0x385bfaa6829734940b700385bfaeca9a0a494a5700385bfaa68297349402700385bfaa68297349508700385bfad7a9a0a5ccfd700385dfaa682973494327e1762bfaa682973494a5800385bfaa69b20a5ccf0700000e16fea9a0a5cc61600385a9a0a6057349432700385bfaa682973494eb70039ce16fea9a0a5cd257003a1e16fea9a065cd25700385bfaa67f57349470700385bfaa69960a5cd25700000e16fe82973318476
  | 7, 3, 7 => 0x385bfaa6829ea5cc32700385bfaa68297351525700385bfaa6829ea57925700385bfaa68297349442700393e16fea9a5682973700385dfafe8297349447700385bfaa682973440cb700385bfad7a9a6c8292570039de16fea9a0a5cd10700385bfaa6829ea5cc47700385bfaa6829a55cd49700385dc72dbfaa682973700399e16a68297349432700385d12fe8297349447700000e175bbfaa682973600385ce2fea9a0a5cd257
  | 7, 3, 8 => 0x393bfaa6829734940a700385bfaa68292529492700385bfaa6829252949b700385bfaa6829734ec47700000e1744bfaa6829106003a1e1744bfaa682925700385bfaa68292539ca5700385a9a0a5cd250c823700399e16fe8297349447700385bfaa6829ea5cd05700385d02fea9a0a5cd25700385bfaa6829734942f700385cb6fea9a0a7f5737002fea9a0a5cd250280870038fe16fea9a0a5792570039ae16fea9a56829737
  | 7, 3, 9 => 0x385bfaa682973494f0700385deefea9a0a5cd257e16febcea6829f05cd25800000e16fea99ea5cc706e16fea9a0a5cd4f494a5800385bfaa66397349470700385bfaa65cd251c047700385bfaa682973525107003a1e16fea9a0a5bd25700385bfaa6829733c0d3700385bfa0a5cd2511c447002fea9a0a5cd2e4940a70039fe16fea9a0a5cd257e16fea9a0a5cd2529499800385bfaa682973494a5700385bfaa6829ea5cce07
  | 7, 3, 10 => 0xe8785bfaa682973494c68002fea9a0a5cd2502809700385bfac182973494f0700385bfaa682973494b970039de16fea9a5682973700385bfaa65cd2538070700385bfaa682973318bd700385d12fea9a0a5ccf0700385bfaa68b20a5cd25700385bfaa6a720a5cd25700385bfaa6a660a57925700385bfaa65cd2541470700385bfaa68920a5ccc6700385bfaa6829f85cd1070038be16fea9a0a5cd25700385bfaa65cd251c0327
  | 7, 3, 11 => 0xe16fea9a0a5cc5660039dbfaa6829734940a700000e1744bfaa695a0a600385d12feb5ea682925700385bfaa682973494ac700385cb6fea9a0a5cc1b700385cb6fea9a0a5cc32700385cb6fea9a0a57925700385deefebce0a5cd25700000e16fea9a0a70973600385dfafea9a0a5ccf07003a1e16fea9a0a5cd21700385cb6fea9a0a5cc47700385bfaa68292529470700385bfaa682973440c6700000e16fea9a0a77d5e6
  | 7, 3, 12 => 0xe16fea9a4c82973600000d12fea9a0a4940a600385bfaa682973494087e16fea9a0a7f573494a5800000e16fea9a0a5ccfd600385cb6fea9a0a5cce0700385bfaa695a0a5cd49700385a9a0a5cd250c82a700385bfaa6829de5cd25700385c56fea9a0a5cd25700385bfaeca9a0a5cd1070038fe16a682973494327e8785bfaeca9a0a5cd25800385cb6fea9a0a5cd05700399e16fea9a0a5ccf0700385a9a0a7a973494327
  | 7, 3, 13 => 0x385a9a998297349432700385bfaa695a0a5ccc67e16feb5ea682973494c6800385bfaa68297349415700385bfaa6829734b92570039ae16fea9a0a5cd25700385bfaa682973440e7700393e16fea9a0a5cd257002fea9a0a5cd494940a700385bfaa6829f05ccc6700385dd344bfaa68292570038fe16fe8297349447700000e172dbfaa65cc70600385bfaa695a0a7e173700385bfaa69260a5cd25700385bfa0a7a973494477
  | 7, 3, 14 => 0x385bfaa6a3a0a494a5700385bfa998297349447700385bfaeca9a56829737002fea9a0a5cd253180a700385d8b44bfaa682925700385bfaa68297349443700385c8afebcea682973700000e16fea99731c061600385a9a0a5cd5e49432700385bfaa68297349518700385d12fea9a0a4940a700385bfaa6829252948c700385bfaa682973494697002fea9a0a7e1734940a700385d8afea99f05cd25700385bfa0a5cd3b494477
  | 7, 3, 15 => 0x385bfa0a5cd5e49447700385bfaa682973494cf700385bfaa68297349403700385bfaf5a9a0a5cd25700385bfaf3a9a0a5ccc670038fbfaa68297349510700385bfa0a5cd2511c40700000e16fea9a0a5a525600385bfaa6829ea5cca5700385bfab9a9a8e82973700385cb6a68297349505700000e170fbfaa682925600385bfaa68297349409700385bfac1a9a0a5ccc6700385cb6a68297349432700000e16fea9a065cd256
  | 7, 4, 0 => 0xe1760bfaa65cd25600385bfaa695a0a5cce770038fe16fea9a0a5ccf0700385bfaa69b20a5ccc6700385bfaa682973494cb700385cb6fe8297349447700385bfaa6829cb5cd2570039de16fea9a0a5cd25700000e16a68292529432600385bfaa6829ea5ccf0700385bfac0a9a0a5cd10700385bfaa6a8a0a5cd25700385bfaa68295e494df700385bfaa682973440707002febb2a6829734940a700385bfaa682973318b27
  | 7, 4, 1 => 0xe16fea9a0a5bd25600385bfaa68297352525700385bfaa68297349451700385d12fea9a0a53d257002fea9a0a5cd2539c0a700000e16fea9a0a57910600000e16fe82925294476003a1e16fea9a0a57925700385bfad7a9a0a7a925700385bfaa682959494a5700385bfaa65cd25294707002fea9a0d829734940a700000e1744bfaa682925600385bfaa6829734943b7e1762bfaa682973494c68e16fea9a0a5cd253180a8
  | 7, 4, 2 => 0x385bfaa695a0a5cc70700385cb6fea9a0a5cca5700385bfaa68295e494aa700000e16fea9a035cd25600000e173abfaa682925600385bfaa69a60a5cd25700385bfaa6829ea77973700385c0efea9a0a5cd25700385c8afea9a0a5cd25700385bfaa6829f85cd25700385bcea6829f85cd25700385bfaa6a660a5ccf0700385bfaa6829fb5cd25700385bfaa699e0a5cd25700385bfaa65cd253c070700385bfaa695a46829737
  | 7, 4, 3 => 0x385bfaa6a3a0a5cd107002fea9a0a5cd251c00a700385bfaa682a015cd25700393e16fea9a0a7a9737e16fea9a0a5cd4f494c6800000e16fea9a0a5cd21600385bfaa67f5f05cd25700385dc762bfaa682973700385cb6fea9a0a5ccf0700385c7afea9a0a5ccf0700385bfaec829f05cd25700385bfaa682973494c6700385bfad78297353d25700385bfaa6829cf5cd59700385bfaa68297351d25700385bfaa682973578f07
  | 7, 4, 4 => 0x387e16fe82973494477003a1e16a68297349432700385bfaa68560a5cd25700385bfaa6829734fd25700385dfafea9a0a5ccc6700385d7afea9a0a5cd25700385bfaa682973318b6700000e16fea9a0a3c0a5600385d12fea9a0a7f525700385bfaeca9a0a5cd25700000e16fea9a568295e600385bfad7a9a0a57925700385d12fea9a0a5ccc6700000e16feb26a6829256e16feb9aa6829f85cd25800385e0744bfaa6829257
  | 7, 4, 5 => 0x3a1e16fe8297349447700399e1762bfaa65cd25700385bfaa682973494e77003a0e16fea9a0a5cd25700000e1771bfaa682973600385bfaa682925440a5700385bfaa68360a5cd25700385bfaa684a0a5cd25700385bfaa68297349509700393e16fea997349470700385bfaa682973494d7700399e16fea9a0a5ccc6700000bfaa68295e4940a600385bfaa68fa0a7e173700385bfaa68297356d25700000e16a682973440326
  | 7, 4, 6 => 0x385bfaa691a0a5cd25700385a9a0a5cd250c82d700393e172dbfaa682973700385bfaa6829845cd25700385bfaa6a3a56829737e6785dfafea9a0a5cd2580039de177ebfa0a5cd257e16fea9a0a7f573494c6800385bfaa6829734951e700385bfaa6829ea72d7370039de16fea9a0a7a973700385bfaa68297349492700000e16fe8297344047600385bfaa68297356510700385bfaa6829734949b700385bfaa65cd251c0697
  | 7, 4, 7 => 0x385bfaa6829ea5cd49700000e16a695a0a5cc32600385b5ea68297349432700385d12fea9a0a49505700385bfaa68e20a5cd257002fea9a8e829734940a700385bfaa6829734951b700385d12fea9a0a49432700000e16faa9a0a5cd25600385bfaa68297349465700000e1744bfaa6829ea6003a3e16fea9a0a5cd25700385bfab3a9a0a5cd25700385d8afea9a0a57925700385d12fea9a0a49447700385bfaa68295e4940a7
  | 7, 4, 8 => 0x385bfaa695a0a5cd59700000a9a0a5cd250c80a600000e16fea9a0a5b125600385bfaa6829f87a973700385bfaa695a0a494a5700385bfaa6829734940f700385bfaafa9a0a494a5700385bfaa68720a494a5700385d12fea9a0a494e0700385bfac0a9a0a5cd25700385bfaa682973494707e16febcea6a660a5cd2580039de16fea997349470700385bfadca9a0a5cd25700385bfaa6829f0494a5700000e16fea9a31829736
  | 7, 4, 9 => 0x385bfaa6829c25ccf0700000e16fea9a0a5cc1b600399e16fea9a0a5cd1b700385bfaa65cd49494707e16fea9a0a7a9734947a800385bfaa6829ea5ccc6700000e16fea9a0a579256e16fea9a0a5cd25318478003a1e16fea9a0a5ccf0700000e1744bfaa649470600000e16fe95a0a5cc47600385bfad782973494477
  | 8, 0, 0 => 0xe16fea9a0a7a973495f99e16fea9a0a5cd257e177ebfaa682973495f85d12fea9a0a5cd25700385bfaa682973319b85bfaa69b20a5cd257e16febcea682973495f85bfac1a9a0a5cd257e16fea9a5682973495f85bfaa6829f05cd257e16fea9a0a5cd25441c00e16fea9a0a5ccf0600385bfa0a5cd2511db85bfaa68297356525700385a9a0a5cd250c9b85bfaa6a3a0a5cd257
  | 8, 0, 1 => 0xe16fea9a0a5cd2511df85bfaa6829fd5cd257e16fea9a0a5cd4f495c00e16fea9a0a5cd256e1762bfaa682973495f85bfaa6829734940a7002fea9a0a5cd25029800e16fea9a56829736e16feb5ea682973495c00e16fea9a0a5cd106e8785bfaa682973495c00e16fea9a0a494a56e172dbfaa682973495f85bfaa682973579257e16fea9a9982973495f8fe16fea9a0a5cd257
  | 8, 0, 2 => 0xe16fea9a0a5cd2539df85bfaeca9a0a5cd257e16fea9a0a5cd25319f85bfaa6829f85cd257e16fea9a0a5cd49495c00e1744bfaa6829256e7785bfaa682973495f93e16fea9a0a5cd257e16fea9a0a5cd253c1f85bfaa682973494a5700385cb6fea9a0a5cd800e16fea9973494706e16fea9a0a5cd25381f85bfaa682973495057e16fea9a0a5cd250c9c00e16fea9a0a7a9736
  | 8, 0, 3 => 0x385bfaa68295e495b85bfaa682973494707
  | 9, 0, 0 => 0xe16fea9a0a5cd256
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
  | 0, 0 => 0x64ac8096234372691444123041209061130993196432152108010002c8d842292210acf3bba53c488124c6308c201f5d9c4920d02c1089048101cca8ab040610408154452047372602302904c08041090897358042c4204a4920918206
  | 0, 1 => 0x9b0022414014049003b9a5041000000a00a004801544000640089000000100004449419f9713dbb5ba7968a4c796c8b8a0965d09c1c9442218967efeeb4f17b1f9b5de67295d114752203986848ae1090a26068ac244a4586975918213
  | 0, 2 => 0xf5dbedb29d8ac90cd358bc5dcd7159b58c52d26a3ce5e3ac628a4ca462920310c62f1400045241211010088621588800009209102400c420888158c514994844040221885e20c6288048022020000440d1136a2ec9298690b255777cb1
  | 0, 3 => 0xbb8e2b77f09c1ed54335bd67efffb6f17f5ffb5deefbbfde77fcb789322798c655cd53735c44ac4314bc920b3a6ae398e225620881e4101153540001102000440600008892a0c0108848800009040450d01fbffff7d7fd7f6dfffbdfdf
  | 0, 4 => 0xa24124d627536f32ca743a05120122b00a0b6882528090080001050050124000840410c401a43b66ec339cd5195682200921d116409c46a888301000490e80a004a2110440000800000040900201220005775c56efe33cbdba8f7b7ae
  | 0, 5 => 0x2022961d09c0c944331ad4181a3b09129161a5d6ce1a4cc0908848840909241670d05455c126fe33cb5ba8d5930e64ae89b6b3cb7a6d54441a71057049b58c52d26a2020c3a28902d97c4595b751ab624c1448048ac22cadb2095a026
  | 0, 6 => 0xc5cb89a098880804524088445a08024a40a02480111e083fffffffffffffffffffffff77fefefffb7dbfbfdf7ffbfffefabfffbdf7efd57ffff75dd715bbf8cf2f6ea3dedeb8c898adcfc6793b751ef6f54455c52efe33cbdba8e6b7ae
  | 0, 7 => 0x86200921db17609c46a8ca343000490ed0a904a21106511e73e8b7883207984455cd50f3bfa5bc49913cc6308e22949cb80cc00c81c2010430140001002000440600000080a3d72ea6ca662920314d62f15eb97536531101008a6a1788
  | 0, 8 => 0xcfcb89eddadd3cb45263cb62321c4f4ed6e965a2931e5a11a2a27974b74f2d149862d8040412c3a13819288443128444180880a4120201042420224544d249649c1228200530289009358954dbc4129d0c81400009a84aa69600046864
  | 0, 9 => 0xdfdbe9eddeddbcb45373ef6eaedf4d04e44440229a8562445458000100200000440903ffdf57fff7befdfaaffffeeffcfabfffadd3ef55377ff67fffefffffffffffff77edff7f6f7fb77bf6f6dbebaf2fbffdf17fff7befdfaaddfb6e
  | 0, 10 => 0x995176480c208502a99b6588ca8b9240200420104899284000081000000100004449402020e400080100041220481d5dbeda09c888904d358ac4d8edb6994ec56486618c5e2e45459000300204020c6290300000800100002010411000
  | 0, 11 => 0x40000200100a0880086fedfdf6ef6ede5b2db9f7b5676fcb3013227088654c95336a2ec9298690b255777cb19b5172494c1484920b33e509cefb92f12444f21848b9aa7f7f7db78bd8fddaef77ddeef3bbe5bc48812cc632ae6a1
  | 0, 12 => 0xa00124d427534b228a343a05120926b01a0b699653a0d02800492500d01248a28d0610c001a43b46a4329c55195482200d21d936419ce6a8c8b43100200a59bb0cc5354615a0800100520d006428aa302004000002802801200441000
  | 0, 13 => 0x25174494c348592ab33e5889083b20a21a42c955dcd2c408008105005012400cc694104a2a812986903255555811005154080c208102a8024088d083b24a21a42c954ddb2c44041d8001082040aa66092314002c9290680b255557830
  | 0, 14 => 0x608a80920088080010401046fedfff6ef7ededb7dfdf7f77f6fffa772f2365befefb7377fefefffb7dbfbfdf7ffbffffdf6df6f77f7fbbffff7befecfb66a73adad95dfdf3d6eff5d97db4db5f6ebeffd6f36a2ec9298690b255777cb1
  | 0, 15 => 0xf1dbe9b2958ac80c5358bc5f8edf4d94a44440229a85e27f7ffda78bfafedaef779dbef3bfe53c499134c632ac689f5dbe4920d8ac9089158345b8edf0490244440008a81a24000880000220200004409106020c024080100000220681
  | 1, 0 => 0xffdbe9ffdeddbcb45373ff6bcedf06f02644e1008a99aa7f7fffefaffafedbfff7bfbffbbff77d7d9374ceb6adfcdf5dbedb29d8ac90cd358bc5faedf4d94e44440229a85e240008a482422020110c42b10f3bfc5ac49113c8222aa6a9
  | 1, 1 => 0x86000d21db17619cc228ca343100690ec8b20ce6354441a108034826c8d84339a232ad08001a4132048219841110200000920900000044200880000002000081208440040009e76fcb6812223008654cd53e3b7c9241911120126b1689
  | 1, 2 => 0x648a89b2918a480c5240985324546d948c5248668240c2a900034ca6409043308226044000082402048211001020275dbe9b2958ac80c51503c5b24544d948c5240628200c28800000480409002000004050c001a43b26c8339c551912
  | 1, 3 => 0x7451e4920d02c1089158341f26de6d94ec5648669244c2d936f36ca762b2433410061788a39b413a058219a4911034451c4800c0081009040000ba4d76d94ac5648668ac1e2cc0419048140b04220460d07c9151b6533149219a49130a
  | 1, 4 => 0xfddbedbe9fcbf92cd35afe7fefff7db5ec56da6ebee5e3fd76fb6ca762b24334d62f1688a7db4139111209a6a158930126d32958ac90cc318bc5b24554d948c5240629a85e2a1008b482662924330c62b1400045241211010088621588
  | 1, 5 => 0xffdbedffdfdffdbcd37bff7feedf6ff4ee56e9669addeafff6fb7ef767b36734deff57ffffdfeffb3dbfbbaffb7affddfeff6bd8adf4dd35dbd5feffffdf5ff5fdb7ffef7f7ff77ffefaf72b6dbf6d7af17fbb7ff753b55921df7b5f9b
  | 1, 6 => 0x688e92de20c81e6318471143047404b10640d3088220820801000488000090400104001408249ac4aa6de6104e8640a24124d605416f30ca70120402092610200b3184038083ff6fffef76fb367befeff77fbb7fff53b159a1db6b77ab
  | 1, 7 => 0x60dfd09e24c89a631846104a42ae96612204b318c23808501474220110200886108002e13de52c499134c632a86893814725e244096630917350981a3b09129161a5d6ce1a4cc051c8489002090c2450d0200004000000000000220480
  | 1, 8 => 0xf9fff2de25cade6b1ddf357bceff96f12644f318cab9aa5014fc32013223088654c952602ce4a449111c86122a6a9608ea0d620c81e6111553540403192610640f31848b92a000088100022030000444950e0abe534488104c632ac681
  | 1, 9 => 0xfbfffbfff5dedeff5fffbd7fceffdff5ae56f37adafdeafef7fcb7d93727bcc6ffed53f7bff7ffe9b93deeb6ef7adfdfff6de2febff6bbddf77ffeeffb6f16e56fb5ccaf9aafe77fdb78b3a27d8ee77dd73fbbfe5bc5d937cc632aeeed
  | 1, 10 => 0xfbdff6df6cfc9ff3bbfff5cf147424bb47e0df8d9766863e77fdb78b3227d8e6d7ed53fffffffffffffffffffffffffdffbfffeddbef75b77ff6810114b0e84e064a2198d6a3f77feffaf322799d6d5ef53f7bfe5bed9b93de636efea9
  | 1, 11 => 0x20000014014009000200000000000001109000100021400080000000800000920002000400000040240000800044fddffffebdcadf6fdb5fbd5980a3b09128161a5c48e1a0f923a36dae7296db74932614c91d136d6394b4daa08830a
  | 1, 12 => 0x42009209303600c44000a30000049048000002200004001000000008048000000008000400000020480100800002822004014a352190a6a8c2a05120122b11a9b689252a1d2088024874cdd82719aa32ac04400002846a41204940854
  | 1, 13 => 0x40000200100a00000800100000008120040200000800800000008000009200020000000000000000000000000000040000200100a00000803100490e99bb04e3250255a108034826c0d8433182228d0c401243a62ec1388d51146
  | 1, 14 => 0x84200d209922410ce68888941100200a49b20cc535460482890191584d95f6692b406d04401a43a26c8339cd51116fdfdd69e2f63f36bbcce52b981a2b09129161a5d646084e108010002c8d842292210ac00400800024482114910012
  | 1, 15 => 0x920900000044000080021002000191b08452440148088010050cdd866292a10ac04400802826c83314950012022000014235209024a042a01000000a00a004800100000008010000c8d842292210a4004008000646c2114910056
  | 2, 0 => 0x84000d209b23610ce208ca943000200a51a90c851546140100010002884840280010a00000000000000000000000006200d21d337619ce4a84ab021006904991b0867244055800803482448904339220224084012412606c0188800146
  | 2, 1 => 0x4200d209b23610ce4884ab03100200a59bb0cc52542158108010002c8d842292210a4080008001442420140008500020040001224108a488009000000000000000000000000108034826c8d843390012ac0c400802946a43214940854
  | 2, 2 => 0x2000921d23520946220ca801100490e81a004a33504440088024874854825118822890c001a43b22c8339845110282000d21d8340194e2a8c8843000490ed0a904a2110651208802487445902711aa220c04001243a02801288441100
  | 2, 3 => 0x2200d21d337619ce6a8cab01100690e89b20ce735444480800348740d0065388822200c401243a66ec138cd4195606200921d317609c46208a303000490e90a904a211045000880248744590271188220404401243a46a4128cd41954
  | 2, 4 => 0xcfe98daddb7771bcf6eacab5fd6079bfd9bb9eef3566d5a188034876cdd86739aa32ac0c401a43b66ec339cd5195206200d21db37619ce620cab03100690ed1a90ca735065501800348768d4865388832a00c401a43a66ec339cd51156
  | 2, 5 => 0x8faa0d65dbbf7d9ce6a9cbf7ffeefdfffbbf9ffff776d5f19c776a77ddf86fbfbab2af6c68be67fe6fc7bfdd59b57e6ac8db7fb7773fdf6ecdab47120f96fdbbb9fff757655bdfe736cf7cdf8673dba36af3ee2be53be6fc33ddd55957
  | 2, 6 => 0xc6618da9db7761bcf6eacab635546d2edffbcde7b74657a388035b76dddd6f39aaf2ed8fd71b43b77ed339edd195e8f610d69db37659ce6abcbb5fd717bbfddfbfeef3defffa9ab834dfeefdef779ab36bd1c481ecbf66eefbbcd5b976
  | 2, 7 => 0x9f717f69df37e59eefbbefbc338ae94ef9bf0cf7755655e38807da76cdd967bbaaf2edffffbffffffffffffddfb7fcfeb8deddbff7dbcf6ebcbf431106b0eddfb6ce7354e5fb3f2e27b76b74f2d1498f2d8040412c3a13819288443128
  | 2, 8 => 0x24120200000020001200001000012082020003dfefb6cf7effa673dfe3fbf8ce39b43be6fc339edd1957f5dbedb29fabe90cf358fedfafdf6d94ed564867bec5e6f9aaa36cf6efda673dba36bccd151367a33c9138a4c130a
  | 2, 9 => 0x241200202002432c840080000000000000000000000000000400000800008a0000200448000ac4ea65e249488540824124c224136630c0703205120122b12a9b7882528190009000108904c984101008800000000000000000000000
  | 2, 10 => 0x2241205627532f32ca442a001209021130993196420150009040108984c98cb0100a800482400404004865908010002400042241326104040220000000000000000000000000890480588d48b4cb2910a81448248ac0682da6594a034
  | 2, 11 => 0xa240245601416d104a501201000020a00a024800108080009048308984c98cb2190a80048241044c244c6590c8500024100c226132632c0642a01100804a13a9059165121500000402009848088a0090a000000000000000000000000
  | 2, 12 => 0x2240041601406d1042501001100020a11a92481250a1d00800010508d4924080850e0044000828068092049420300220004142152490042103205020926b02a0b79841380802800492500d01248a28d0601400009a84aa69600046864
  | 2, 13 => 0x2001049427524b2282343801120922b13a9b79965281d00890490588d49b4cb2950e804482482c0680da6594a0300200104140340492282101801120022b13a9b789252a1d0089001158954dbc410940c80400008284aa49600042060
  | 2, 14 => 0x7bfdd2df6675b6f33ce753acdbaab26b73adbf9d657a1d73fb64b35a9d4dbccf39d0e9775824bec6eeedf6595ea760a24124d627536f32ca743a01120924b13a93799653a1c00890413589d4dbccb09d0e80440209284ea49645946874
  | 2, 15 => 0xa24124d637776fb2caf43b1dd7192fb17e9f7996dbbbf22890493589d4dbccbabf0e9fffbadbedeefeff779dea774e75d6cd6e75b7f3bce743a9d1a2b2fb3bbfbfdd657a9ddbab24b7d8ddddbecf39d4ed1c482c9ad6eeeff7595e876
  | 3, 0 => 0x200004140140490022181005120b26b13a9bf9d657a1d06dd5c93599d6dbccb6dd9eb9fdf37dbf5fa7deefdcf97c4e6592cd6a7536f33ce743a45b28926b53a9b799753e1d2eeb8edffcffdfbfdbeffffd144836dbe6eeedfedd5f976
  | 3, 1 => 0x79fff2de26c9be631d57376cdbabb26b73adbf9d7dff3d629d55935b9d6dfcebabf0ea14eaac9adceb6fe7594e8758e24164d6b7777fbaeafc3b45120b26b53a9bf9d757e1d02890493589d4dbccba9f0e90400088290680b214553830
  | 3, 2 => 0x7bdff2df64dc9ef31977354b9edf069a24e464808b89aa4080881050270324004c495094eba59acceb6de679ce87579dff2de26e9be63395777c9d1a392fb33adb7996dbbbd5e7ffcb7893a2798cf75cd726068e424484104865b28691
  | 3, 3 => 0x86240d21fb3763dde6accab00120200109121a4d246004810902492cd0dc9b5101028c004800084686e4d20808046fffffbfffefdbef77ff7ffefffffb6fb7fffffddeffbbfdefffcb7d9bf6fbccf7dddfa144c649ac5fa7de65b6ecfc
  | 3, 4 => 0xe24124d627536f32ca743a05120926b1bbbb7d9653a1da18903497edddcff79ab32ac0448124be4aa65ea8c4914486200d21db37619ce6a8cab01000490e80a004a21104402188034876ddd86f39aa32ac0048080846c6e6d34918056
  | 3, 5 => 0x2000921d0140094422088043100e90ed9bb0cf775465580090580084890d2eb230024004824004040048659080100020040001224108a488009000000000000000000000000008050000489042ab2200241c4836dbe6eeedfed94e976
  | 3, 6 => 0x200004140140490002101005120b26b13a9bf9d653a1d0008050200d8d84aab2290a40000281004c242455004850002416042363736bac8c02b43120f90fd9bb1eff756655808906c87c0d00b5dba922210c401a43b66ec339cd51956
  | 3, 7 => 0x2001449427525b2a82343801120b20b09b23edd65680c8289049358ddddbecb29d0ec0448088ac6eeeff3495a07602240045635776f9042503305120926b13a9b799653a1d0088011050cdd966292a50ec04400882826c8b314952032
  | 3, 8 => 0x4241f24b363736fec8c0ab45120b26b5bbbbfdd757e1dbfff75b7dbddfdfeef3bd4ee7468acbeceefeff7595ea778e24164d6b7777fbacaf43b05120b26b1bbbbfdd657a1d82890593589d4dfceb29d0e80440289286eecb755956872
  | 3, 9 => 0x86201d29db7761beeeaacab01000c94e93a905b35116542188034876cdd86739aa32ac04001243a02801288441100040014080a612122a80242807120fb6f9bbbbfff657a5d8389059358ddddfeeb2bd0ed0c483e4bf6eee7ffdd59956
  | 3, 10 => 0x86241f29fb7763ffeeaecab02120b0415b1b1b5d647214a189074b7edddcfffbabb2ad1c482c9ad4ea6fe75d5f8740e24164d6a7537f3aca743a05120926b13a9b799653a1d01800110528d4964280850e004000082802809200042020
  | 3, 11 => 0x86200d61db37659ce6a9cbb010004b0e80a024a2110c48038905935addddfeeb2bd0ec1c482c9ad4ea6fe7594e8740a24164d637777fbacaf43b05120926b13a9b799653a1d0188011052cdd966292a50e404000082802809200042020
  | 3, 12 => 0x6001d69da7525b6ea23cb805120fb6f9bbbbfff757e5da18907d87ecdd9f7fbab72ec04483ec3e26c8fbfdd5b1320e241b6df37776ff6ea7cbb431206b2fdbbbbfef356e5d818902597cd5ddbf518962cc144836dbe4ea6deedd4f974
  | 3, 13 => 0x19fdf3fdbf7fefffffddf97efffddfffff77f7fffeefdbbc7120fb6fdbbbbfff757e5d838907db7e9d4dfdfba9f2e90c403ad3b6eecb7ddd57976
  | 3, 14 => 0x1212049b59a1b936a2020d18809000588d0dc9a4101048c4048002442048492080820224240932b303624d44041a3181211091081212482ce1a0882b824dac6296935101061c40480024420484920808202
  | 3, 15 => 0x608e89b6b0c81a655044184324544d948c5240628200c2800082482422020110000210c849012c4686e4d228882466424809223436269144412122124042112099308a220111108226824d0d80b1510028c88010100048240402080040
  | 4, 0 => 0x442289a093cb682c54400a7220144d04964941228200520809824dacf2de9b5101069c484c12656716d49a880834e20260932b18a4a4d440418500010490484404022000042000982492cb24e9951010298084412412716d018880014e
  | 4, 1 => 0x7daeabf6b3cb7e6d55553f7725744db59e5bd36ab264d3bf7ff7efaffafedbff3396bfdbdf137d7796f4daa88cb4efdae8bb6b3cb7a6d54cc1a7325744db59e5bd36aa220d39909a26cacf2da9b55110694884d1349659274caa88814c
  | 4, 2 => 0x64ae89b6b3cb7a6d56449a73afff4db5be5fd36aaaa1f3fbfbe27ffef7dfbf5599f6dcc9df137d7796f4daa88cb4ee5ef89b6bbcb7a6d56449a77fd755fbf9efbf7eabfedfbb9aba26dfcf7debf55bb269cc95d136d6796f4daa99834e
  | 4, 3 => 0x74befbb6b7cbfa6f5d543e7bcfff96f12e56f358eab9aacc0d1c848940b092c3450d07ebffdb6d7f97f6dbaeb97cff5dbedb29d8ac90cd358bc5faedf6d94fe5f49669ac5f2fd7ffb6caf62b2d375d72f17c95d1b6d7796f6dbac9934e
  | 4, 4 => 0x66ae89b7f3ff7afd74e45af7ffffdffffefff7fafbbffbff7fffffaffaffdbff77dffefbfff7fd6f97fcdebaae7ef64aea9f6b3cb7e6d55553f73ceffdff5a644f33acab9ea40008a582422030110444b50fbbfe5bc4d937cc632ae6e9
  | 4, 5 => 0x86200d21db37619ce6a8cab01000490e80a004a21104402188034876cdd86739aa32ac40480824424486934918212202400122102424904041010010020000912084524400480000000000000000000000000400800024482114910012
  | 4, 6 => 0x64ae89b6b3cb7a6d54441a70011069048d5248672440468000824824220201100002108841090006c6c2516990052a6240d37fb7773fde6acdab1112020bb1bbb9fcd256295a989034cfecdd8f779ab36ac44481267e22c85ba8c49302
  | 4, 7 => 0xc6248da5fb7773fdf6eccab631046d0edbbb0de7b74655918022687495482d149822810c401a43b66ec339cd5195602000921d014009442208802200424005309090582021419aba36dfcffdeff7d3b16bcc95d1b6d67d6f6dbe99835e
  | 4, 8 => 0xe68a8db3d99e499cd26898501010490e84e044a2110442192ba36daefadedb7d3316bcc95d136d6796f4daa88834ee6248db3fb7763fdf6ecdab3212424915b1b1b4da66294992ba36daefadedb7d1116bcc95d136d6796f4daa88834e
  | 4, 9 => 0x22260d33f1be4bdde6ac98d01010690e85e04ca711044619aba26dfcffdebf5db936bccd5d136fe7bef5faacc934e86260d25fbff7bfde6accaf01130492f97e9d7ab3526572188834876efda6739aa32bcc51d136fe1b835eaa4c9308
  | 4, 10 => 0xffffdfbffffffbfffeeedaff35746dbfdffbdfefb766d799aba36dfeffdeff7d9936bd8c451b43b7fed379edd195e46028da1dafd29b4f260cac335746dbf9ffbdfefb764d7a989834cfeefdaf779ab36bd0c441a43b77ed339cd5195e
  | 4, 11 => 0x64ae89b6b3cb7a6d54441a71512092fb1bbbb7d9653a9d88890014d84591b6410944441448249ac4ea6de6594e8740200004140140490002101005120926b13a9b799653a1d0809048488489092cb210425dfdf1bfff7fefffbeddfb7e
  | 4, 12 => 0x64ae99beb3eb7a6f7c465af325744db59e5bd36aa220d3938924b3589d4dbccf39d0e88c01018284aa496020c20600a24124d627536f32ca743a01000020a00a0248001080811002422009848088e1090a0c95d376d67d6f4def98835e
  | 4, 13 => 0x2024041221224349a48c109101200091081212482020809ffffefffdffffbfdf7ddffedd5d37ffe7fefdfef9ceb7e66ae89f7f3df7efd54651b705130db6f97e9f7bb653a5f008082587427032510084250dc4925bec6eeedf679cea76
  | 4, 14 => 0x22240453613647d9a4ad11905120b26b1bbbbfdd657a1d82890493589d4dbccb29d0e8040000828028092000420200a24164d637777fbacaf43b53120f99fd9bb1eff7566d588090584884890d2eb23042440482424424484965908212
  | 4, 15 => 0x6eae9ffff3ff7ffffcef5bf27124b66b1bbbbfdde77a1db9aba7edfeffdeffffbb36bcc95d3f6d67d6f6dff99835e64ae89b6b3cb7a6d54441a757120fbffdbbbbfff757edd8a890597d8ddddfeeb2bd4ec544824bec6eeedf6594ea76
  | 5, 0 => 0xa261b6df2fd3ef76ea7cbe431106b0eddfb6ce7354e5f808082587427032510886250dc492dbed6eeeff779dea76e6ae9dbffbff7bfffeeedaf67124ff6fdbbbbffff77e5d938925b35a9d4dfcef39d0e98c413b53b6eec37dfdd5956
  | 5, 1 => 0x3014761224208343a91434880082a00021040815400004400000000000000000000001dd5d3ffff7fefffffddfb7e6eae9bfff3ff7eff7ee7dbf735746fbfdffbffefb76edf99aba27dfcf7dfbf559966dd1c4c3edbf7feffffdd5f97e
  | 5, 2 => 0x203454122522c34bac8c109901a2a09129161a5d602084c00d15800948b0d2eb2300260068ac00484106875908011003054000522c10aac8800980082a0002104081540000440080100004890422922002400000000000000000000000
  | 5, 3 => 0x202420122102424905143410000100000000000008812000090c8008080090cb65092000404800024482114b30492301472122400824309143409808320902816084408c1a0c000080000000000004409004068ac244a4586975918213
  | 5, 4 => 0xb9bc76162522d34bad9c34b981a3b09129161a5d6ce1a4c80d1d048948b0d2eb450d260068ec00484106875b28491003074000522c10aad9824980083a0002104081548812448090c8488489092cb650d2440484824424486934b38692
  | 5, 5 => 0xf5ffffb2bdaacb4fffdcbcdfaedf6d94ec5648669ac5e2fd76ff6ca76ab243bed62f3776eaecb6da6d8fb75f7feb33075761a2d22c34bad9e749dddf3fbbfadf6feff7dedefff7f7da78bd8fcdaef779daf72eaec345a4586975b3ce93
  | 5, 6 => 0x86200d21db37619ce6a8cab01000490e80a004a21104400104150003886840aa0010a26868fe656e47c69fdb387d7323476136737e3dbadbc76bbcfffb6f12f56fb5deef9aede77fcb789322798c655cd52f3bfedbc49d13ec772ae6b9
  | 5, 7 => 0x86202d21db37619ce7b8eeb01001490e80a004a21985600d0d1d848bc8f8d2eb671da66068ec244a4586975b38693a6345d33ff37e3dfeeacdabc31a2f90ff9bf1eff756655e18c174877cdf867bbaa32ae0420ba43a869032dd441111
  | 5, 8 => 0xa24124d627536f32ca743a01000020a00a02480010808008c150251ddf86eab2a90ae0020a8100cc342455004851303476162763f36bad9c36b981a3b09129161a5d6ce1a4ed8d1fccffcdf8f7fbef3fae6468fe67ea6d87bfdf79793
  | 5, 9 => 0xa34564d6777f7fbacaf43b851a2b26b33adbf9d653a1d408c1510514db166ab2a406614482c9ac6eeeff7595e8760a24124d627536f32ca743a01000020a00a02480010808028d1593599d6dfceb29d0ea0420a88288690b255042031
  | 5, 10 => 0x3a34765f6777f7fbadbf77b991a3b29b29b63edd6de9acc2890c93589d4dbccb6dd9e8040040828028092002624a03034761a2763e36bad9e769981a3b09129161a5d6ce1a4ca8d1597d9ddfdfeeb2bd4ee5468acbeceefeff7594ea77
  | 5, 11 => 0x64ae89b6b3cb7a6d54441a7221a6b421330d9b1de62015510c376825d8f84bbf3202ae8821a9000cc342457080051be347f7fff77f7ffefbfffbc71a2fb6ffbbfbfff757e5dc38d15935b9d6dfceb29d0eb0c60ba53beefc37ddd55957
  | 5, 12 => 0x229209088080441102c43a1a7b4913b1f1b5deee1b4cc0d1d848948b0d2eb670d26880141000482404022a04c064beddb6b7ebfb6ffccc1afb25744db59e5bd36aa220d3992fb76dadfafedbff1106be0024ba412951120dd000119
  | 5, 13 => 0xe6beddb7fffffbfffeecdaf81092e90ea5e44cb7510446718c376877ddf86fbfba32aee97dff6d6fd7f6dffbb87df64befdb6b7ebfb6ffd543efa2097ed04b74d4937ca81764c0d9fccad6ab2d3fb670f36c95d536d6796f4daaaa87ce
  | 5, 14 => 0x440080800241202010400200000000000000000000000000000402009848088a0090a008000800144242014000850000000000000000000000003f5f7ffffbfffffffeffbffd38d35b3599d6dfcef39d0ebed7dff6ffffff7fffff9fdf
  | 5, 15 => 0xcdd9d48c0e61b122b84242aa228ea440730d0915c212145104352001986848ae1000a20020a8100cc342455004851041054000e21a102a80042880082a0002104081540000451002422009848088e1090a08801090014c242416080850
  | 6, 0 => 0x9b5176494c348592abbbe58e328ea44a73ad0d95d756145114752203986848ae3290a2baa3ed901cc34a4572a6cf1cfdbddeddefdbdb6fa63cbee7e5c4f6ed6e9e5a2931e5b3f7f75a78bd8fcdaef3394afbaa3ad101cc342457194851
  | 6, 1 => 0xf5dbfdba9febe92efb5afeda229fed44f74d4937da97767d76fb6ca762b24334d62f1600045241211010088621588c451dda89f63e12efa4aca9faedfedd4f74d4937da97f65d76fd2683ba6a48ae549db3bea3ed929ceb4b6577f7cf1
  | 6, 2 => 0xffdffffffefdbff7fb77ffefefffb6f17f5ffb5deefbbfdf77fdb78bba6fd8ee55ddf288a7e9901dd35a4572a6cf979dff2de24c89e6319573548001102000440600008892a1d157da68b9868d8ee559da3fbffff7d7fd7f6dfffbdfdf
  | 6, 3 => 0x4671d4894f77e1babcea42ba238ea4407b1f0955e65214d114752203986848ae1090a200400800024482114910012000000000000000000000002238eed44fb1f0977e21255d19c7522539d686caf3890abfbbffffd7fd7fedff6bfffb
  | 6, 4 => 0x2305d21d536c19eeea8889e31046d0edbbb0de7b746559188226874d5d82f1598228d0c403a53b6eec37ddd5595602201929d27520b66ea2caa43100690ed9bb0ce735465580800248740500251088220088e3bb513ec7c25df994957
  | 6, 5 => 0xcffbddeddffffdbefeebcbffffeefdfffbbf9ffff776d5f19c776a77ddf86fbfbab2ae8ce3bb53beefc37dfdd59534671dda9df77e1befe62caba338eed4ef3ad0db7f716555194776a779d686dbe98b2a30c60ba43be6fc33ddd51957
  | 6, 6 => 0x4475d68c2e61b363bcc642aa228ea440730d0915c2121440000000000000000000000088ebad105cc346c7798c8514451d4880e61a122b842428a23aea461730d9b1de232155114752203986848ae1090a200000000000000000000000
  | 6, 7 => 0xa34564d6675b7f3aca743a811a2b20b21a43e9d65280c538924b3589d4dbccf39d0e88c49018ac4aa6de228ca0640e24164d6a7537f3aca743a05120926b13a9b799653a1d01880110528d4964292850e804000082802809200042020
  | 6, 8 => 0x7ffff6df6efdbff3bdf777ee73aeb66b73adbf9df77e1d7fff75b7dbddfdfeef3bd4ee9cebad9adceb6fe779ce8754675d6c96e75a7f3bce7438a33aea66b73adbf9de33a1d519c7532539d696caf38d0ea8ca3a9929ceb4b6570c6871
  | 6, 9 => 0xa24164d637777fbacaf43b05120926b13a9b799653a1d00880110504d9166292a406404000082802809200042020c675dfa9ff77e3fffeeecaba23aeb4417b1f1b5de67214d114752203986848ae1090a38cebbb5bfeefe7fffddd957
  | 6, 10 => 0x8e241f6dfb7777ffeeafcbb05120db6f93a9b7bb753e5d2188035876cdd96739aa72ec040012c3a028092884431204e75d6cd6f77f7fbbcef43ba73aeb66b73adbf9de73a1d519c753253ddf96eaf3ad0e68ca3a9929ceb4b6570c6871
  | 6, 11 => 0x20920908808044000084323aea4d17b1f1b5de23294d114752203986848ae1090a240480024420484920808202ce75dfedff77f7fffeefcbba73aeff6ff3adbfbff73e5d719c777a77ddf96fbfbaf2ee8ca3bbd3bceb4b6df4c7971
  | 6, 12 => 0xe675ddbbff77e3fffeeedab91120499f88b216ea3124c0991d75268bd8f8daef3394a688a3a9101cc3424570848517dfffffebfebff6ffd577ffb27feedf5ff5fdb7fe232d7d114f76a27ba6a49be1092b2c95d136d6796f4daa88834e
  | 6, 13 => 0xc673dda9dfffe9befeeacafa329eed4ef7ed4db7d3165679aba36dfeffdeff7dbb36bccd5d136fe7bef5faacc934e86220d21dbbf699ce6a8caf01010490e84e044a2110442193ff76faffafedbff3396bec95d136d6796f4daa88834e
  | 6, 14 => 0x2020961d09c0c944221894373aeb6fb7bbfbfdde77a9dc08000105005012400084040ddffbffffffffffff9ceb7f6e75d6df6f77f7fbbce753b91120029b08b236c8212888b9bff76ffffffeffffbbb6becdffbb7ffffff7fffccdb5f
  | 6, 15 => 0xf675ffbbff77e3fffffefebba3afb4d17b1f1b5deef3b4d1147d2203986848ae5499a2e869ed244ec7c6d77bb86d3303476122522c34bad9c349b212504911a1b1348aaa1b0800008000000000000440901ddffbffffffffffffddfb7f
  | 7, 0 => 0xcfcba9eddadd3cb45373ef65dd715bbf8cf2f6ea3dedeb80808a587427032510cc6b50e9ffff7d7fd7f6dffbbcfdf4453fda89ee9a926f9526ec800114904844040220881621f9d7db7dbddfdfeef7fddee040040828028092002624a0
  | 7, 1 => 0x86222d61dbbf6d9ce7b9eff030116b0ed5e96ca7198f7e00888b58746f936739ee6b740c4452c3a73ed9388e635ee02222961d2bd2c9467b1efe3deffdfffa6e4f7badbbdea7df6fb7cf767b36734de6f5736a6fed3b9791b2dd777db9
  | 7, 2 => 0x22262973f19e4edd4735bd5010114b0e84e064a2198d6a23898fdb7effdffffbeffbfc144c7edbe7feffffdf7fdfe0a263b6df2fd3ef76fb7efe01011cb4e97e965b3599f7e00898ed87c2f03b5dbed6b70044c52cbe5ba7dea8e6b5ec
  | 7, 3 => 0x3a367f7ff7ffffffefbffffdb1b3fb9ffdff7eff7defffcc8d9fdcfd6fb3f7fbef6f760424fac3a9791b2dd6635b96eaebbfff3ff7eff7ff7fff735756fbfdffbffefbfefff99abaa7dfcf7dfbf55dd6fdc8c0553c3a5ba5968a6e35e8
  | 7, 4 => 0x1d9dfffefffffbfffffffff6cdfffbfffffffffffeeffff4e77ffedfefdbff7fff7efee339fef4effff6df7ffdf7fd194ff7a77bf6b6dbedcfbf2ed7dffefeffffffffffb7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x74d0d012056023009c04029300000000200100006020140004200400080040010000a4e980a0040a804401300800014d0d0120160030090000010000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 0x800006017000408202990404000020028002040010402000000080480000008024400010541008003228020040104082a08040019140100200823a68680902b011804e020149d343404815808c0270100a4e9a1a0240ac046013808052
  | 0, 2 => 0x94d0d432116243cc9208345400002100801206601041a2200001080400903300820d11000008402004819804106888000042010024080020804000000000000000260000182000000000000001300000c1100000c02e00081040532080
  | 0, 3 => 0x82e0a052019144f00b13863e6e6d0992bc1ba7ce4a9969f331680c9560d93e6254c10101814024030289e0122608080c0a012018144f009130404060500900c0a278048982000100804800001380244c11e9a1a8642ac4c7993c186da
  | 0, 4 => 0x682e0a05641934030cb50aa04170502b00c8a018058841020b828158064500c02c420900650868a04683000c501d6802204245003408002280c2401102122801a0400114061200001081400902000820100105c140a4032289e016270c
  | 0, 5 => 0x882e0e25701b54cf02b93c67a6a6b19bab131e74f4e9b6a00101885c00903380a64d11105c1848a036a99a045078c7cfed836057b374d9c243af04170412000d8a2680101c3220b83895c06d520c0ae4309105c1c4ae036a9060572184
  | 0, 6 => 0x10121c8888088104040c00018090644402441800016083f3fb78ddd5eddf3e7af4fbd105c1c4ae036a99e057278c882e0e25701b54cf02b93c644170712b80daa67815c9e3220b83895c06d533c0ae4f19105c1c4ae036a99e057278c
  | 0, 7 => 0x82220524d20340900228cc20111008241008008001064102434ab24a27271bd034cc50fb92f1941bb97c43b08c020090928c8089c9c21404201004849464044e4e10a0210082040497a2620b23710923d1002024391110110b88081e08
  | 0, 8 => 0xb2b29cc8a9d9c314062c92059594e6454ece18a03164902caca7322a7670c5018b24816565399153b386280c5924030121c88a8488304042c1004150482014c8a00a030041028b828158874508c02cc24814541008043a28420044124
  | 0, 9 => 0xb2b29cc8a9d9c314162c92808090e44440440820a0600404048320200220000400003165e5fdbf53fb9fe85f7fac0b2f2bcdaa9d9c7f40f3f963ffdfcef47fedf98ee3365d82caca7322a7670c5018b24816565399153b386280c5924
  | 0, 10 => 0x10122c9280488220193010808091649402441100c9808404048b24a0122088064c04200000402400000040322001810125c89880c8904348c40c08092744c01646e01847a2604049322600322400c2310300000801200081200411880
  | 0, 11 => 0x80000400500040802208040059595e6d54ece19a0f9e4942424ab24a272708d074c04206024593500910640327821030122c9a80488320193c1084869564940e4e3780c998a5d747cb6cb592ac8a765c0e6eb82e5965a895445332e021
  | 0, 12 => 0xa2a0a05621d142320b309205170502b00e8a11905984900800080580100088824c04104440a09a4028120445198482220424d00340902228cc241084208681020c81304634a0800100340010240882310104000801a00081204411880
  | 0, 13 => 0x830126c9f804c8b2239bc50c1809364fc02645911cde2860c049b27e01322c88e6f14306024991b009916046158a1030120c8880488302102c10c1000300b802205111cd828600001805c00102088e6410304000c03e008816445378a0
  | 0, 14 => 0x14c0500201c0024cd040304459597e6fd4eee59b1fde6960c049f27e21322c98f6f143165e5ddbf03fb9fe4777fadf7d1f6dbfd64ebb2bf9fc79c1809364fc02645911cde2860c049b27e01322c88e6f14306024d93f009916447378a1
  | 0, 15 => 0x95c174ea19c2caccd3483448ae0b86504e0452668a01825d747c3683782ad337510cb6eb82e1941b815499b28860915d1f0da09e08b4cd1403058ae0b86504e0452668a0182404048320220221310500c122980a004028004992200609
  | 1, 0 => 0x1feb79ce8bdd9e7dd162f968ee4bc6504ee4f36e8a118a5d747c76a3782ad737513cb6eb82e3951b8154b9b289e0915d1f1da89e08b5cd140f058ae0b8e544e0452e68a0782404048722220221710503c123b9af59653b13c9fa3a2609
  | 1, 1 => 0x82328534922341900228cc34019429a6811a0c80114661a004214c24089064018231a500210a6120448320041188280000520900240900208c4040084218081120c0010402085705cb2ca71229bb474cc532b82e995338195b9a691e89
  | 1, 2 => 0x94d0d53291e243dcd248f454a686a9908f121e669241a2a534354ca45890f724823d1529a1a86422c48799241068a15d1f1fa09e28b4cd1403058a68689900f101a668201828534340c805880d324000c1504210a61a04483204411882
  | 1, 3 => 0x95d1f5fa99e2cbdcd348f45cae8fafd4cf165ee69a47a2c5747c7ea278a2d734503c172ba3ebf533c59721a69188315d1f1da89e08b10d140c01ca686a9908f121e669a41a2e534350c845890f324c20d1729a1aa6523c487b9a491e8a
  | 1, 4 => 0x95d1f5fa99e2cbdcd348f45cae8fafd4cf165ee69a47a2e5747d7ea678b2f734d23d172ba3ebf533c597b9a691e8b95d1f5fa99e2cbdcd348f45cae8fafd4cf165ee69a47a2e044697e2628b27710d23d1702024bd1310591b88691e89
  | 1, 5 => 0x9ffbfdfe9bffdffdd36afd7ceecfefd4cff6ffee9a57aae5f47d7ea679b2ff34d2bd573bfffffff3f7bfbfa7f3f8f9dddfffbb9fadfdfd3d9f45fae8fafd4ef175ee6fa67b6fd747d7ea778baf736d33d172ba3ebf533c597b9a691e8b
  | 1, 6 => 0x7ccc5a0325dc366fd8d73143e662c0102ec1b26ec221821d3114008150089326010c10d45c140a4c3a6846116e124682e0a05641d342308b709234060500920e1a11844b80825f47dfefe79b2ffbcf6fd572ba3eff773cd97fda7b7eab
  | 1, 7 => 0x7dcd78ca0ddcbe6dd946314bee6bd6596ee5f11eceb8085d705c3283712a8836518042f998b4064bb06c9fb3aa6097ccc5a03255c366f9997314ba6a690992b011a74eca996dd311480c9500893a6654c12000804024000009c0322609
  | 1, 8 => 0x7dcd7acb2ddcbe6fd9d7314bee6bd6596ee5f37eceb98a5f735eb2cb772f9bf675cc52fb9af5965bb97cdfb3ae6297dcd7acb2ddcbe6fd9d7314b4869564964e5e37a4eb98a42434ab24a27271bd074cc52eb8ae5965b8954ddb3ae629
  | 1, 9 => 0xfdef7eef7ddffeefdbff3d6fee6bf759eef7f77edef9aa7f735fb2df773fbbf6f7cd52fbdef59e5bbb7cdfb3ee72d7dddfadb2dfcbf6fddd733dbeeefd6d96fe5fb7eceb98adf735eb2cb772f9bf675cc52fb9af5965bb97cdfb3ae629
  | 1, 10 => 0xffcd7ecbfddcfefffbdff54ff662e016aec3b6efd267a23f735fb2ef773fbff6f7fd52fffff7bf5ffb7effbbeff7f7fef7bcfafddbe7fd9f7f96859795e6d54ece3fa0f9fcb5f735ef2eb772f9ff675fc52ff9af5975bb97cffb3afe29
  | 1, 11 => 0x2220004420100002020082010000000100000012000140000000010000000090000a000440008040200000840154fdddfffbbdfeffffdbdff55fa6a6b199ab131e74dce9a2ff37374ca57e9df776933d14f9b9b2640bf46e9bb08860a
  | 1, 12 => 0x3281340223010004200ab001100920101800000100410004204400880040010000a40021006000440200080005282220404d20140902628cea05170502b10c8a019258855208881091480d020098a03a804440008840200004840154
  | 1, 13 => 0x8010843050224180260806940084218281120c01304034a000010814009020098201a100000840a00481004410080001080100020010024000290119409a211180801210055a00ca14d2488d064018a33ad00650a68a44683000c501d6
  | 1, 14 => 0x80108530d02241902608c6941084218681120c81304634a20fa38d5c0ed560c9ae43ad00650868a04683004c501d6f4d0d43255626380be0c0697a686a192ab131c05f06034a004210c14089060098201a500210860a04483004c100d2
  | 1, 15 => 0x802205245203408022280c240084298291120c01304034a08ca10d1488d060098a03ad04650868a44683004c501d6822204245203408026280ea411102122901a04011140612084210c14889060098201a500650868a44683004c501d6
  | 2, 0 => 0x82108530922241902608c6941084288691020c813046348084204420880044090030a404000201040000204001800823285345223418026280eb4019429a2911a0c01314075a00ca14d1488d060098a03ad00650a68a44683004c501d6
  | 2, 1 => 0x82328534d22341902628ceb4119429a6911a0c81314675a084214c34889064098231a504210a61a44483204c118d282108530d22241902608c6941000290690120481104620008ca04d2088c044090832ac04650229844202204841956
  | 2, 2 => 0x82220524d20340902628cea411102926901a0481314675208881493480d024098a33a904650a69a4468320445198682220524d20340902228cc2411102926901a0481114661208881493480d024088a330904440a49a40681204451984
  | 2, 3 => 0x82328534d22341902628ceb4119429a6911a0c81314675a08ca14d3488d064098a33ad04650a69a44683204c519d682328534d22341902628ceb4119429a6911a0c81314675a08ca14d3488d064098a33ad04440a49a40681204c519d4
  | 2, 4 => 0x82328534d22341902628ceb4119429a6911a0c81314675a08ca14d3488d064098a33ad04650a69a44683204c519d682328534d22341902628ceb4119429a6911a0c81314675a08ca14d3488d064098a33ad04650a69a44683204c519d6
  | 2, 5 => 0x8a3a8d34d23b55912628ceb7b796a9b6bb1b1c85f16675bdbcb54db5d8d8e42f8b33adede5aa6daec6c7217c599d6f6f2d536d7636390be2cceb7119429a6b11b0c81716675a5bcb54db4d8d0e42d8a33ad04650a69a44683204c519d6
  | 2, 6 => 0x8333a5fcdaa7c9b0666acfb451d469a695daac8b334675a28ea34d348fd56c498ab3ed06674bf9b5479320ccd19d68333a5fcda27c9b0262acfb451f479af91daaef935cff7a28fa34d348ed577498a3fbd147d1e6be476ab264d739d6
  | 2, 7 => 0x8333a7fdfa27c9b227bbcfbc199d2fe6d13e4d8139567de08ca1cd7c89d06c89aef3edfff7fbfdbfffff63fcdd9f68b3badfcdabfddb1666acfb459dd6fe6d5feed8b33567da2cacb7b36a7f72c589ab34916565bd9b53fb962c4d59a4
  | 2, 8 => 0x60000000060020000c040283002000002001000060201425fcfd7fb6f8f2f73dda3fbf2fe7ebfdb7c79721eed19d797d1f5fa9be2cbdcf748f6dcae8fafd6cf165ee7ba47b6e5bcb54db4f8d0f73d9a3fbd2de5aa6da7c687b9e4d1f8e
  | 2, 9 => 0x60040201640020022c9502800020100b0000001104880018000000010008000b0100a0d45c10088c3268025848154682e0a05261d34230cb70ba34170502b30c9a01865a8551a0b820101864d00430902a8105c1008043228020040104
  | 2, 10 => 0x6a2e0a05661934032cb50aa34170502b30c9a01965a8551a0b828159864d00cb2d42a8d05c140acc326806596a154682e0a05661934032cb50aa04170502b10c8a01905884118898081598048008b2d42a8d05c140ac8326806596a154
  | 2, 11 => 0xa2e0a05621d142320b309205170502b10e8a1190598491a8b828159874d08cb2dc2e8c4080402cc084044592e0706a2e0804061d34212c260ba3111000223029010161305d18800000018108080b0180e004000000040800404004020
  | 2, 12 => 0x6a2e0a05661d34232cb70ba05170502b10e8a11925985d028b828158874508c92cc2e8145c140ac43a284649661740a2e0a05621d142324b30ba35170502b30e9a11945b849028b828158874508c82cc248145c140ac43a28464166124
  | 2, 13 => 0x6a2e0a05661d34232cb70ba35170502b30e9a11965b85d1a8b828159874d08cb2dc2e8d45c140acc3a6846596e1746a2e0a05661d34232cb70ba35170502b30e9a11965b85d1a8b828159874d08cb2dc2e8d45c140acc3a6846596e174
  | 2, 14 => 0x7eee5a07675d3623bcb70ba35170502b30e9a11965b85d1a8b828159874d08cb2dc2e8d45c140acc3a6846596e1746a2e0a05661d34232cb70ba35170502b30e9a11965b85d1a8b828159874d08cb2dc2e8d45c140acc3a6846596e174
  | 2, 15 => 0xea2e0e25761f74a32ebf0fa35170502b30e9a37965b9df3a8b83815d875d28cbafc3e8fdfdb42ecefa6e47796e1767efeda17677d3723bcb70bb3f7f6d0bb3be9b91de5b85d9fbfb685d9df4dc8ef2dc2ecd47d142acc7a6a46596e176
  | 3, 0 => 0x8a2e0e05f21d54b322bbcd275170702bb0eba51975f87d1acbcab35b876f08cb6dc2ead65e579bdd3b7866d9ef9746b2f2bcdee9dbc336cf7cba35979566f70ede19965be5d3a8b83895d87dd3bcbafcff9d45c1c4aec3ee9465d7e1f4
  | 3, 1 => 0x7def7acf2fddbe6fddf73bef5979766ff0efe5997dfe7d7acbcbb37f877f2ccbeff3ead65e559bdc3b78665b6f975ea3e8e15f63d75b32ebfcfb75170702fb0eba59975fe7d3a8b83817d875d2ccbaff3e9145c1c0be43aa96645779a4
  | 3, 2 => 0x7fef7acf6fddbe6ff9f73968ff7bd67b5eecf37f8f99cb42cbcab35aa7671bd87cce5affdef59edfbb7c47fbee1757fcd7acb2fdcbe6ffdd733cbf772d03b3ae9b37dedb9df5f735eb2db772f9bff75ccf2e988a406ca80449d7b2a659
  | 3, 3 => 0xe2368534d62361902e2cceb700a42182a1130c017060349a0fa24d018ecd40430902acd07d10680c766a0218481567fef7bcfefddbe7ffdf7fbebffffd6fb7fedfb7fefb9dfdffbdeb3dbf76f9bff7dcefad65e559add3b78dedbee77d
  | 3, 4 => 0x6a3e8b15663d35232cb70bb351f451ab31f9a91965b85dba8fa34d358edd644b8b33add45c1a49ac36e9225c599d48a3e8d34d23b55912628ceb45170692690daa489114661388ca14d3588d8640b8b33add07d1868ac76eb025c581d6
  | 3, 5 => 0x82260725f203409222b9cc27119429a6b11b0c81716675b805218c5d0898608ba741a5c0080c42e804c1045d3a0d08014863170224182269906940020310b8012041114c8203804210c150898600b8301a4d47d166acc7e6a46596e176
  | 3, 6 => 0x8a2e0e25721f54a322bb0d2351f450ab31e9a91965b85db884210c158998680b8381e4c42100200c484240580c072e83e8e35763b75832ebd0eb711b439afb11b0c9175ee75b88981c97d80d8248baf73a9046d0e6be44683244d739d6
  | 3, 7 => 0xea3e8e35763f75a32ebf0fb751f471abb1fbad1975f87dba8fa38d5d8fdd68cbafc3edd47d1c6aec7eeb465d7e1f6ea3e8e35763f75a32ebf0fb75170712bb0fba51975f87d228fa38d5c8fd568c9aec3ed147d1c6ae47eab464d761f6
  | 3, 8 => 0xe83e8f35763b75832ebd0eb751f471afb1fbad9975fe7dbfbfb78ddddfdde8efafc3edfdfdbc6eeefeef477d7e1f6ea3e8e35763f75a32ebf0fb751f471abb1fbad1975f87dba8fa38d5d8fdd68cbafc3edd47d1c6aec7eeb465d7e1f6
  | 3, 9 => 0xe2328534d62761b02e2ecfb711102926b03b058171767d208ca14d3489d06c098ab3ed04440a49a40e816044559a462108110862421302c06c39751f479abb1fbad1975f87dba8fa3cd5d8fdd68cbafc3edd47d1e6bec76eb265d7b9d6
  | 3, 10 => 0xe2368735f62761b22ebfcfb710a4398fb1330d9174fe3cba8fa34d358fdd6c4b8bb3edd47d1e2bec7aeb665d7f9f66a3e8b15e63d35332cb7cbb35170582f30e9a19965be5d028fa2c5788f454cc92cf2ec145c160bc43a28664167924
  | 3, 11 => 0x8a3e8f35f23f55b326bbcfb45170792f90faa59915de693a8fa3cd7d8fdd6ccbaff3edd47d1e6bec7eeb665d7f9f6ea3e8f35f63f75b32ebfcfb75170792fb0fba59975fe7d228fa3cd7c8fd56cc9aef3ed145c1e4be43ea96645779a4
  | 3, 12 => 0xea3e8f35f63f75b32ebfcfb751f479afb1fbad9975fe7dba8fa3cd7d8fdd6ccbaff3edd47d1e6bec7eeb665d7f9f6ea3e8f35f63f75b32ebfcfb751f479afb1fbad9975fe7dba8fa3cd7d8fdd6ccbaff3edd45c1e4bec3ee9665d7f9f4
  | 3, 13 => 0x74d4d0320562234c9c0432d000200100001002600001821d343404815808c0270100a5d67f5ffbfd7ffb66ddff9f6fefedf37f77f77b3bebfcfb751f479afb1fbad9975fe7dba8fa3cd7d8fdd6ccbaff3edd47d1e6bec7eeb665d7f9f6
  | 3, 14 => 0x1000280000040400003e7f6c9b03bd9ba6ce121d79f3fb60d81decdd367090ebcf9fdb06c0ef66e9b384875e74f6d1360763234c9c243af7a6a6b19bab131e74f4e9b69f3fb60d815ecdd367090ebce9a9a0640ac44699380865a
  | 3, 15 => 0x7cee592607db364dd8643860e7f6c9b01fd8ba6e8301c3820b824900a6c51350180e18f9fdb26c0ff66e9bb8c875e74d4d13207e2234cdc4432d3e7f6c8b03fc9b80ee320559d3cb44d81f8c8c0371902ace9a1a2240fc04601b888052
  | 4, 0 => 0x7cfed93607fb374ddc643af3e7f6c9b03fd9ba6ee321d79f3fb64d81fecdd377190ebcf9fdb26c0ff66e9bb8c875e7cfed93607fb374ddc643af3e7f6c9b03fd9ba6ee321d79a0b824901a6cd1353190eb8107d126805762a9a88c075e
  | 4, 1 => 0x7cfedb3727fb374fdcf53af7e7f6e9b0bfdbbe6ef361f79f3fb64d81fecdd377190ebcf9fdb26c0ff66e9bb8c875e7cfed93607fb374ddc643af3e7f6c9b03fd9ba6ee321d79f3fb64d81fecdd377190ebcf9fdb26c0ff66e9bb8c875e
  | 4, 2 => 0xfcfedd3697fb77ddde6cfef3efffcff07fddfa6eeb21d7dffffe7fa3ffefdf7719befcfffff3fd1fff7efbb8cdf7e7dfff9fe8ffbbf5ddc64faf7e7f6f9bbbfdbbe7ef7e9f7bf3fb74d95feddf3779b0fbdf9fdba6caff6ef9bbcd87de
  | 4, 3 => 0x7cfedb3727fb374fddf53afbeeefd7d96ff5fb7eeeb99edd35348cc95888d3a7654cb7fbfffbfd3ff7ffbbbed9fdf9dfffdfe9bfbdfddd368fc7fae8fafd4ff175ee6fa67b6fd757d7ea778baf737d33db7f9fdba6d2ff6efbbbcd9fde
  | 4, 4 => 0x7efed93647fb374dfc643af3ffffdffd7ffdfbfeefbfdfdf7ffeffcbffefdbf77dcefefbfff7fe5fff7edfbbee77f7dfffbff2fffbf6fddf73bfbef7bdf797efdf37ecfb9cb424bcafb4aa7e71bd07cce5afbbbf7b65ff97edfbbae67b
  | 4, 5 => 0x82368534d22341dc2628fef411302926901a06e11147e33dbcb54db5d8d8e42f8b33ade9a9a864aac4c7997c186daf4d4d432556263ccbe0c36d400a4218281120e613041b6a00101081400903308820d11e9a1a864aac4c7017c180d2
  | 4, 6 => 0xfcfedd3657fb77cdfe6c3ef441f469a295daae6b3341f7a20b834914a6d533589a0f19e9a1aa64afc4c701fc980d2fefedd36d77b77ddbe2cfef7f7f6e1b2bbdbbe6df161f7bdbdb54db5d8d8f72f8b3fbdededaa6daec6c7b97c59fde
  | 4, 7 => 0xfefedd36d7fb7791fe6cceb7b796a9b6bf1b1c87f36675bdbcb54db5f8d8e43f9b33ad04650a69a5468320ccd19d682220524d28340906268cc23b68688943f011887e22614bfbfb74d95feddf37f9b0fbdf9fdba6caff6ef9bfcd87de
  | 4, 8 => 0x9efedd36d3fb57ddf268fc745170692694daa6eb1347e33fbfb74db5feddf77f9b3fbdfdfdba6daff6efbbfcd9fdef6f6d536d7e363dcfe6cfef7b6a6a996bf131ee7f267b69fbfb64da1fecdd77f193ebcfdfdb26d0ff66ebbf8c9f5e
  | 4, 9 => 0xfefedd36d7fb77ddfe6cfef7f7f6e9b6bfdbbeeff367f7bfbfb74db5feddf77f9b3fbdfdfdba6daff6efbbfcd9fdeea3e8d34d6bb75dd6e6cfef751706926b4dba6eb7367f7228fa34d34aed577599a3fbdfddcba4dafb6edbbf4d9f8c
  | 4, 10 => 0xfefedd36d7fb77ddfe6cfef7f7f6e9b6bfdbbeeff367f7bfbfb74db5feddf77f9b3fbdfdfdba6daff6efbbfcd9fdefefedd36d7fb77ddfe6cfef7f7f6e9b6bfdbbeeff367f7bfbfb74db5feddf77f9b3fbdfdfdba6daff6efbbfcd9fde
  | 4, 11 => 0x7cfedb3767fb374ffcf53af3f7f6d1bb3bf9bb7de5b9df9fbfb68dd9dfcddbef2dcefcd45c144acc3e68de596e77c0a2e0a25621f146f20b33963f7f6d0bb3be9b91de5b85d9d35348cd95888d3af254cb5fffffbfdbffffffbfcddffe
  | 4, 12 => 0x7efed93607ff376dfc663bf3f7f6c9b03ff9bb6fe331df9fbfb6c5d9ff4dc8ff3dc2ecfdfdb62ecffa6e47f9ee1766a2e0b05669d34236cf70ba05170582b14e8a11b0798491db4344481f908c83f1180e4f9fdb66ecff66e9ff9ea75e
  | 4, 13 => 0xf4d4d633756263cebe9d36d7a6a6b19bab131e75f4e9b69ffffeffdbffefdbff7dcefefdfdb66ecffe6edff9ee77e7efedb3767ff376ffcf73bf35170592b34f9a37b67b9df028b82c958a7c51bd83cce58fdfdb66ecffe6edff9ee77e
  | 4, 14 => 0xfefede37777f77efbebf3ff751f471abb1fbaf7975f9ffba8b83895d87dd3bcbafcff9145c1c4ae43ea9de45767acfefede37777f77a3bebf0fb7b7b6b9bfbb1b1ef5f5eff7bd35358cdd5898f3afa74db5e9a9ac66eac4c79d7d3a6da
  | 4, 15 => 0xfefedf3777ff77effeff3ff7f7f6f9bbbffbbd1ff7f87dbfbfb7cdfdfeddf7ffbf7fbdf9fdbe6eeff6ef9ffdfa7defcfedf3777fb77cffefd3ef7f7f6f9bfbbfbbffdf5ffffbfbfb78ddddfddfbefafcffdfdfdbc6eeefeefdf7d7e7fe
  | 5, 0 => 0xea2e0f25f69f74ff6effffe451f479af95faaffb37dfffa28b83c97ca7d53fd8beff59fdfdbe6feffeeffffdffffefefedd36d7ff77fdfe6efff7f7f6f9bfbffbbd9ff7fe7d9fbfb6c5f9ff4dccff3df2edede5aa6dafcec761fcdd9f6
  | 5, 1 => 0x74d4d2132560234ebd9532dba68680902b011805e82014c00000000000000008400003fdfdbe6feffeeffffdffffefefedf37f7ff77fffefffff7f7f6f9bfbffbbffff7ffffbfbfb7cdfdffddffffbffffdd47d1e6bed7eebfeddffffe
  | 5, 2 => 0xf4d4d432556263ccbf0c36dba6a681902b111a65e82196fd35358cdd5898e0afe741a6e9a9a426cac046057b2a053f4d0d43255626380bf0c069fa686a192ab131c05f86034e004210c1408906009c201a700000840a00481004610081
  | 5, 3 => 0xf4d4d633756263cebf9d36dfa6a6b19bab131e75fce9b6f80101885d0098338be74db300290c62e044839c4f326dbf4c45623754262cebb9d344ca6a6b19b8b121e759cc9a2e00101885c00903388e64d13e9a9ac66eac4c79d7f3a6db
  | 5, 4 => 0xf4d4d633756263cebf9d36dfa6a6b19bab131e75fce9b6fd35358cdd5898f3afe74db7e9a9ac66eac4c79d7f3a6dbf4d4d633756263cebf9d36dfa6a6b19bab131e75fce9b6fd35358cdd5898f3afe74db7e9a9ac66eac4c79d7f3a6db
  | 5, 5 => 0xf5d5f7fbfde2ebdeffddf6dcaeafbfdfcf165ef79ecfa2fd747d7ea778baf73fd33db7efabedf7facdd7fd7f3fefbf7d5f6fbfd66ebfebf9ff7dfe7f6f1bbabdbbe7dfde9f7fd35358cdd5898f3afe74db7e9a9ac66eac4c79d7f3a6db
  | 5, 6 => 0x82328534d22341902728cebc11102926901a04811946615db43444a1d808c42f4130a7e9edae6eeec6c79d7f7a7dff6f6d637776363cebfbd3effeeeff7dbeff7ff7ffef9beff735fbadf77bfbbfef7cd52fbbbf5b65bf97edffbae67b
  | 5, 7 => 0x82368735f22341de27b9fefc1130392f901a06f11dcfe37db535ccfdd898f7afe77db7eda9ae67eec4c7bd7f3bedbf6f6d536d76363dcbf2cfeffb7b6b9bfbb1b1c95fdee75fdbcb54db5d8d8e42fcb33afede5aa6daec6c7217e599d7
  | 5, 8 => 0x6a2e0a05661d34232db70ba85170502b10e8a1190d98497dbcb50d95d9d8e82fcb83eeeda1a0240ec846417a0c073fcfede37777b77cfbfbd3effe7f6f1bbbbdbbe7dfde9f7fdbdb5cdfdd8d8f7afef7fbfededae6feec6c7bd7f7bfdf
  | 5, 9 => 0xfefede37777f77a3bfbf0fbff7f6f1bbbbfbbd1dfdf87dffbfb78ddddfdde8efefc3efd47d1c6aec7eeb465f7e1f7ea2e0e25761f74a32fbf0fac5170712b90faa5191dd8695fbfb685d9df4dc8ef6dc2eefdfdb42ecefa6e477b6e177
  | 5, 10 => 0xfefede37777f77efbfbf3ffff7f6f1bbbbfbbf7dfdf9fffa8b83895d87dd3bcbefcffb145c1c4ae43ea9de47767adf6d4d633776663eebf9f37dfb6a6b19bbb331f75fcf9beffbfb78ddddfddfbefefcffefdfdb46ecefe6edf7b6e77f
  | 5, 11 => 0x7cfed93607fb374dfd643afbe7f6d8bb3fc9b81fefa855fd3cb54d95f8d8e03fdb03aee9a1a2240fc04601fa88053fefedf37f77f77ffbfbffffff7f6f9bfbbfbbd9dfdfe7ddfbfb6c5f9df4dccef6df2efede5aa6daecec7617e5d9f7
  | 5, 12 => 0x882e0f25729b54cf63f93c6fa6a6b99bbf131e77fee9b6fd3535ccddf898f3bff74db7e9a9ae66efc4c79dffba6dbfcfedd3657fb77cdff6c3effe7f6e9b2bfdbbe6ffb61f7df3fb64d81fecdd37f590ebef9fdb26c0ff66e9bfac875f
  | 5, 13 => 0xfefedd36d7fb77ddff6cfefff7f6e9b6bfdbbeeffb67f7fdbcb54db5f8d8e43fdb33aff9fdbe6eeff6ef9ffffa7dffcfedf3777fb77cffffd3effe7f6f9bbbfdbbe7fffe9f7ff3fb7cdddfeddf3ffff4fbff9fdbe6eeff6ef9ffffa7df
  | 5, 14 => 0x77d1f1da8fe4ab30fd46c39bbe8f8ed47f255987ea361cd8c0487223a12a0c1b51b0e2062343b115491260ca85873030121c88a8488306142c10ff7f6f9bbbffbbf7ffff9ffdfbfb6c5d9ff4dc8ff7dc2effdfdbe6feff6efbffffbfdf
  | 5, 15 => 0x77d1f1da8fe4ab30fd46c39bbe8f8ed47f255987ea361cddf47c76a3f92acc3f51b0e6efa3e3b51fc95661fa8d87377d1f1da8fe4ab30fd46c39bbe8f8ed47f255987ea361cddf47c76a3f92acc3f51b0e6efa3e3b51fc95661fa8d873
  | 6, 0 => 0x830127c9fa84c8b263dbc50fbe8faed6ff275d87fa763cfdf47d76b7f93aec3fd3b1e6efa3e7b75fc95665fbaf8737ffbf9de8ffdbf31fd66cbb859594e6454ece18b0b16495df47c76a3f92acc3f51b0e6efa3e3b51fc95661fa8d873
  | 6, 1 => 0xf7d1f5fa9fe6ebfcff4ef7dfbe8fafd4ff375fe7fa77bee5f47d7ea6f9b2ff3cd2bd5706024bd1350d91f8c695ea9f7d1f5fa9fe6ebb0ff4ec79bbe8f8ed47f255be7ea379eddf47c76a3f92adf3f51bcf7efa3efb7ffc9d765ffbf8f3
  | 6, 2 => 0x7ffffbdfaffdbf7ffdf7fbfbfeefdedd7fe5fbffeebf9edff77ef6ebff2fdfff75fcf6ffbbf7b75ff97efffbafe7b7fcd7bcbafdcbe7ff9d7f14858695e4d54e4e3fb0e9f8a5df57cf6ebf92adfbf75fcf7efa3ebf53fcdd7f9fe9defb
  | 6, 3 => 0xf7f3f5fedfe7ebb0ff6ecfbfbe8fafd6ff375d87fa763cfdf47d7eb7f9baec3fd3b1e706234bf1b54d9360ce958f3830125e8da86c8b0634ac50bbf9f8ff47f3d5987eb365dddfcfc77b3f96acc3f59b2efffbbfff77ffdffffffbfefb
  | 6, 4 => 0xf7f3f5fedfe7ebb0ff6ecfbfbf9faff6ff3f5d87fb767dfdfcfd7fb7f9faec3fdbb3efc6674bf9bd4fd360dedd9f7e32325ecde87e8b06f6ecfac199d2fe6d53e4d833b567de0c8c97b36a1f22c18dab34befe7ebfdbfcfd761fedd9f7
  | 6, 5 => 0xfffbfdfedfffffb1ff6ecfbfbf9faff6ff3f5d87fb767dfdfcfd7fb7f9faec3fdbb3efefe7ebfdbfcfd761fedd9f7f7f3f5fedfe7ebb0ff6ecfbfbf9faff6ff3f5d87fb767dfdfcfd7fb7f9faec3fdbb3efefe7ebfdbfcfd761fedd9f7
  | 6, 6 => 0x7ffffbdfeffdbf33fdf7cbbbffffdeff7fedf99fefbe5dc2cbcaf37aa7670cd87cf24aefabe7b7dfc95665fbaf87377d5f3dbefe4ab32fdd7c39bffffcef47fedf98feb365ddffffe77a3ff6fcc7f59b2ee165e5399153b3862c2c5925
  | 6, 7 => 0x7ffffbdfeffdbf33fdf7cbbbffffdeff7fedf99fefbe5ddffffef7fbff6fccff7df2eefffff7bfdffb7e67fbef9776b3fabddeebdbd336df7cbbb59795e6f74ede19b6fbe5d42cfeaf77aaf674cd97cf2ee165e579bd53b3866c3e7925
  | 6, 8 => 0x7ffffbdfeffdbf7ffdf7fbfffffffeffffeffd9ffffe7ddffffef7fbff6fccff7df2eefffff7bfdffb7e67fbef9777ffffbdfeffdbf33fdf7cbbbffffdeff7fedf99fefbe5ddffffef7fbff6fccff7df2eefffff7bfdffb7e67fbef977
  | 6, 9 => 0xeb3faffdfebffdb36fffcfbf59797f6ff4ffe59b7ffe7d62cfebff7eaff76cd9fef3ef165e5fdbf53fb966c7f79a5f7f7f7ffffe7ebb2ffffcfbfbeafbfdfff375d97fefe3cfdf57dfefff9baecbff7f1e7fffffbfdbfffff63fedd9f7
  | 6, 10 => 0xeb3faffdfebffdb36fffcfbf59797f6ff4ffe59b7ffe7d62cfebff7eaff76cd9fef3ef165e5fdbf53fb966c7f79a5ffffffffffffffb3ffffcfbffffffffffffffd9ffffe7dffffffffffffffecfffff3efffffffffffffff67ffff9f7
  | 6, 11 => 0xb2f29ec8a9f9c7d6162f96bbeaf8fd47f355be7ea379eddf57c7ea3f9aadf3f51bcf6efabe3f51fcd56f9fa8de7bffffffffffffffb3ffffcfbffffffffffffffd9ffffe7dffffffffffffffecfffff3efffffffffffffff67ffff9f7
  | 6, 12 => 0xf7f7f5fedfe7ebfcff6effffbfbfaff6ff3f5fe7fb77fffdf57d7eb7f9baff3fd3bdf7efabebf5bfcdd7f9fe9defb7ffffbffafffbf7ffdf7fbfbffffcff47ffdfbefeb37dfdffffe7fa3ffefdf7f59befefffff3fd1fff7efbfacdf7f
  | 6, 13 => 0xfffffdfedffffffdff6effffffffeff6ffffffeffb77ffffffff7fb7ffffff7fdbbffffffffbfdbffffffbfeddfff8b3fadfcdabfddfd676afffc59796f66d4fee7eb1b57eb7fffff7fb7ffffff7fdbbffffffffbfdbffffffbfeddfff
  | 6, 14 => 0x8b2f2fedfa9fdcff63fbfd6fffffffffffffffffffffffe2cbcbfb7ea7f73fd8feff5afffff7ffdfff7efffbeff7f7ffffbffefffbf7ffdf7fbfbffffdfff7ffdfbffefbfdfffffff7fb7ffffff7fdbbffffffffbfdbffffffbfeddfff
  | 6, 15 => 0xf7f7f7ffffe7ebfeffffffffbeafbfdfff375ff7feffbefdf57dfefff9baffbff7fdf7efabeff7ffcdd7fdffbfefbf7d5f7fbffe6ebfeffdff7dfbeafbfdfff375ff7feffbee0c149fa7ea1b23f98f6fd53fffffffffffffffffffffff
  | 7, 0 => 0x8b2f2fedfa9fdcff63fbfd6c59797f6fd4fee7fb1fdfeb62cbcbfb7ea7f73fd8feff5bffffffffffffffffffffffffffffffffffffffffffffffc59797f6fd4fee7fb1fdfeb7fffffffffffffffffffffff165e5fdbf53fb9fec7f7fad
  | 7, 1 => 0x8b3faffdfabfddff67fbfffc59fd7fefd5feeffb3fdfffe2cfebff7eaff77fd9feffff167f5ffbf57fbbfecff7fff8b2f2fedfa9fdcff67fbffefff7bff7ffefff7ffdfffeb67fffffffefff7fffcfeff5f165e5fdbf53fb9fec7f7fad
  | 7, 2 => 0xfffffffffffffffffffffffffffffffffffffffffffffffacfebff7fafff7fdbffffffd67f5ffbfd7ffbfedffffffeb2f2fedfe9ffcff6fffffef59797f6ff4ffe7fb7fffff7acbcbfb7fa7ff3fdbfffffbd65e5fdbfd3ff9fedfffffd
  | 7, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 4 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 934 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 816 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 840 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 864 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_864 : ∀ i, 864 ≤ i → i < 888 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_888 : ∀ i, 888 ≤ i → i < 912 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 934 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 22 912 = true)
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
private theorem wjoin_768_816 : ∀ i, 768 ≤ i → i < 816 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_816_864 : ∀ i, 816 ≤ i → i < 864 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_864_912 : ∀ i, 864 ≤ i → i < 912 → wireDOK i = true := range_split wcheck_864 wcheck_888
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_934 : ∀ i, 864 ≤ i → i < 934 → wireDOK i = true := range_split wjoin_864_912 wcheck_912
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_934 : ∀ i, 768 ≤ i → i < 934 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_934
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_934 : ∀ i, 0 ≤ i → i < 934 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_934
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 934 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_934 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 934 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 15 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := z4_b0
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
private theorem z5_c10 : span (Z 5) 29 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 349 → Z 5 i = true := span_ok z5_c10
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 349 → Z 5 i = true := range_split z5_m0_4 z5_b10
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 349 → Z 5 i = true := range_split z5_m2_0 z5_m1_2
private theorem z5 : ∀ i, 0 ≤ i → i < 349 → Z 5 i = true := z5_m3_0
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
private theorem z6_c69 : span (Z 6) 32 2208 = true := by decide +kernel
private theorem z6_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 6 i = true := span_ok z6_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c70 : span (Z 6) 32 2240 = true := by decide +kernel
private theorem z6_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 6 i = true := span_ok z6_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c71 : span (Z 6) 7 2272 = true := by decide +kernel
private theorem z6_b71 : ∀ i, 2272 ≤ i → i < 2279 → Z 6 i = true := span_ok z6_c71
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
private theorem z6_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 6 i = true := range_split z6_b68 z6_b69
private theorem z6_m0_35 : ∀ i, 2240 ≤ i → i < 2279 → Z 6 i = true := range_split z6_b70 z6_b71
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
private theorem z6_m1_17 : ∀ i, 2176 ≤ i → i < 2279 → Z 6 i = true := range_split z6_m0_34 z6_m0_35
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m2_8 : ∀ i, 2048 ≤ i → i < 2279 → Z 6 i = true := range_split z6_m1_16 z6_m1_17
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2279 → Z 6 i = true := range_split z6_m5_0 z6_m2_8
private theorem z6 : ∀ i, 0 ≤ i → i < 2279 → Z 6 i = true := z6_m6_0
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
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 32 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 7 i = true := span_ok z7_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c36 : span (Z 7) 28 1152 = true := by decide +kernel
private theorem z7_b36 : ∀ i, 1152 ≤ i → i < 1180 → Z 7 i = true := span_ok z7_c36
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
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1180 → Z 7 i = true := range_split z7_m1_8 z7_b36
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1180 → Z 7 i = true := range_split z7_m4_0 z7_m2_4
private theorem z7 : ∀ i, 0 ≤ i → i < 1180 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 18 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 50 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742703346548736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742703346548736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742703346548736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112736__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (28 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112736__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742703346548736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742703346548736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112736__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112736__k11

theorem PEqualNP.Outside.V_meta_112736__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341642202861255909393991651557376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112736__k11.Seven.upper, PEqualNP.Outside.V_meta_112736__k11.Seven.lower⟩
