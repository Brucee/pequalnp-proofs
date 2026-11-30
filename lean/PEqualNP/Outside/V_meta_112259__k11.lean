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

namespace PEqualNP.Outside.V_meta_112259__k11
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
def goal_63 : Nat := 0xfffffffafff0c880fffffffafff0c880fffffffafff0c880fffffffafff0c880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (3, 7), (3, 11), (3, 35), (4, 20), (4, 36), (5, 7), (5, 21), (5, 37), (6, 7), (6, 14), (6, 22), (6, 38), (8, 24), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 36), (32, 40), (32, 48), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [1, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 8, 8, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 13, 13, 13, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 32, 34, 34, 34, 34]
def r2sG : List Nat := [33, 7, 11, 35, 20, 36, 7, 21, 37, 7, 14, 22, 38, 24, 40, 11, 25, 41, 11, 14, 26, 42, 14, 28, 44, 15, 29, 45, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 36, 40, 48, 35, 38, 42, 50]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [37426666936360, 20917063524615, 20916659427348, 37439398422561, 21036969238832, 37426446607400, 20946775188504, 11077293712395, 20946775771915, 6640340829966, 21036850947105, 6653123365639, 11077293704971, 20947128561684, 37409484386340, 20972544989191, 14439999545640, 14439781639192, 11076822239000, 14375425936916, 37426446599947, 20917063790616, 20946659315224, 6653223841806, 21036920215600, 6743319381796, 6678892709639, 11021207017486, 37465101305611, 14439781183521, 6678842837780, 11076822045720, 14375424235553, 6679246938379, 37465168219696, 37439331505176, 20947129082887, 14439782032417]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 422
  | 6 => 1725
  | 7 => 1003
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4f9c63a6
  | 4, 0 => 0xf46ada91e908d591dc48f29ed9d84f49d0986a65b9c944b79fd531b54b2b6b0043c56ef93daae39d36cae34f2e8c06cf280dfbed
  | 5, 0 => 0x259c2a8e2590b22b2447dd1223d37fed2378aba82353de6f225419d72204144a21eb3a06210111c120b699c31fe052c81fcacef91fbb8dfc1f44884e1f36aec91f139f521e9013b51e44b70a1d0b77881cf129281bd456131b7ce87019e713b418c799fc181b4d62173a445f1612728f15e68d471523be9d1437e4d01431dedb1425fa5413993f361342fd541335892812ecf5b512e45e6012b6d5f2117a933d114e5e4410637c5c0fdbf8460e3702290dc820720d777d400d52e2130c19b6da0bc249370bbcbba10aa762890a29b1bd098012db07f04977076ed1080524cb0404391207041c5978040dc5420300865902d548cf0208b0e300da57b70093692f
  | 5, 1 => 0x4e26d0f84d18a40e4cc1366b4c0a7d254b5936a54abd08af49042f1d48ea7d8248d9af5b489c49a34828d31f481dd1b14770f2ed4629f7ba45fe81d4454ea1a44469100c43d7d690439d1ec54379718b435f4d594345857942875d61408447803f7dd1b93ee503113e400e993de6e3b93d46b0343ccdc3343cae9b063c5cbf843c3c27ee3969429738ba38d038b31f03385c9ae038470c0b38052d3d3695024d36522a833644a60f360db7c83519c97735195cfc34d7b49b349615ee3365aa763357eda933334ae1327c9d8631ee2b64314c1ffd30f81d903048a06e2e4964322e34c3e22c8ec91d2b7c40ea29a1b2ed297dd49428f353ba2882393527d74021
  | 5, 2 => 0x7344c1347281d432723fbe5372247a8670a6bc15700d18096f7e805a6f1c68f96eca41676b56f85e6b2997a56a96724e6a47154b695702da685639f1673a7f2767128887670a9b0d66d5c5706684de4165b42e9e65a975aa657c986965566333654c635d648d21f9647798dc638a2b2a6327190262851f1a62531cc861ef5f4761d76a6861ae0a0260d78b985fe86c7f5fd9e9c25fc81d8a5fc3e1215e56b7345d8508695b6924295adebc8c5ad456085a6a6e37596204c75927943b57bccbeb56217bb755f98f6555ae2d5555141a2e5321afd952b5295f5241fc9a521f259f519f39d9515079bc50c16c734f80bea14f5069864f29cdb14f15e5d24e357723
  | 5, 3 => 0x99f6a41098d9d0fb98859369988263589822f122979fb4c9971365cc96f87c9996938721964192c99548b9879471d3c99425dbff934b544092b94ea091c9f10f907f0ec0901e0a2d8f66eca58f25cca48ec803208e837c848de3a0ef8d8c46238c3d17618c34378e8c2ec19c8bcc6c4d88c2368988a53af187df3d2b87d90bee871ffc4186be66cf869a8cae85b0bbc884d994178389c1d783864a9582cf60c5827dd66c823c736b81d4a82a80f080bd80d8940780b8d96280994cb87eec73d57e0612dc7d6661d27cd79ffe7bda0d087adcb6217ad7f61b79ec66d777fe660177abfcaf77231dba76c5464b768fa8aa7659f05b76052eee74b1ce7674451508
  | 5, 4 => 0xbfe50779be72e73fbd23c980bd020958bad89b5fb91878cdb8fc4184b87f2a64b7d063b9b64c508ab5b69631b4b3f835b497d92bb461e134b39f4275b2f1ac83b22d99f9b1d06033b0b68054affecd05afe83e5baf894e35af52e794af500badae15097dacc0d828ac5dc691ac1a0a43abfdfd87abc47fc4ab732be0ab3f1031a9a8504aa9646c5aa905a175a89cc66ba86dd56ea84ab352a81f6da2a80b78b4a7b8f3f3a6ce0505a6a72dd5a6834f7ca660ec5ca6484f29a5a93844a4d755d0a3870988a3840c4ea2cd227ea1bca41da0cc953ea0c2ce55a07e908ba04bf28d9fceaefc9f50d3879ecacafd9df50f009d81d6ce9cabeaf79c9b465999fe4d20
  | 5, 5 => 0xe8f6b39ee8a8fc0ae86a0f92e7710f4fe727e803e561c884e46931cee4116a1be2b9a986e1fd4f8ae1528627df5e37fbde2c3144ddcad95edd8eadb6dcc282c7dc45903fdb6a9479daa5199ad9fde2b8d92843d6d8c458cbd874982ed86165fed80b27c4d7e3bc48d7996a11d769ce4bd6e420cad639f36ad5288a90d4dcc89ed4959074d40d697dd3654274d319c920d2ff0a4dd2c9e12bd2bad0b0d1be7e5bd1902d24d097312dcf477782ce639d04ce015a9ccc119302ca8d105dc9fa6ad9c94f82c2c8291d0fc7cfb0d5c7ce1594c780be11c543c346c50eb80fc45106bcc35649d2c3158424c2ec782cc1c6d95ec106cef2c0ee3ec5c0e147c6c0660a54
  | 5, 6 => 0xff41ee53ff3a8b08fe3df926fcf3676ffcd88b12fcce0818fcbe428afc9c3d9bfb00a3fafa839bbaf98a2dc2f7c37ef6f7b431cff79ee729f75f0f62f64de045f5de0b87f5a671b1f57a27ebf38828d5f2f2f485f2f2dc26f2b0ca33f27c9ef6f2477bf1f1f09968f1377f62f0a3249cef74fd7eef45393bedf6f04eedd658b8ed433ec3ec67f67cec558534ebbef9e8ea6fab38e9cf8e89
  | 6, 0 => 0x7ad4529076ed108071e4940070c8bda06fc084b06aa428206a973f705fc1f8e05ebc56405d7837405d132ca05518964050a1fca04e74cd204c24e3a04acf974046db57b045a31c50435a025041fddb2041ed5b40411e618040db7df040a378504031eb703f7a40b03b9e4ca03b633bb03a46c02038203d6036df54303521989033d4fa7032c26c102e750dd029909dc028e06ff0276de4e02620266025e50840237746a02235e5601f6967501d1a7a201cfc98501ca443901bb34810170127f015e878b015e2b91015814690148469b0135469601339fc101050fb400da659300d2cec2009da5a00083fc0b0080785a006e7ed50052a1b20044de7a00151d28
  | 6, 1 => 0x108d6dfb107ccc2b1077df5e105afeac10583fa81045747f0ff7d9990fc7d50a0f41559b0f3e842d0f1d4f220ec461db0e7a64700e74747d0e696beb0e62efad0e5f270a0e3db8130e38b01a0ddef9b40dd920b80dd5ef0e0d8980780d6eb1d20d5989820d3b0df90d17f10f0d148d530cee109c0ce0e7820cb26ec30c8aade10bf81c5b0bed97cd0bbcbba10b62303d0b3908650adffa400adc92340aae8dce0a857b820a7240570a608e050a25592709c5901d095cae8a0954f881094735c209447f51093cf1d70939224609308a850900ea4a08d010fd08c24c0a0892d6c1088fc13e0885999c087600ac0864c5f2084de90c084b23b00846951a082aa6b3
  | 6, 2 => 0x196e1c9b195ba19d18fae46918f7901a18a57000184038d51800765a17e82fef17b577ad17a4fc3a178dd16617871e101785649b177c84401768039c17616bc0172c9edc17239c5216e00b6316ca781316c82cb916b44192169a44a5168272041672af001642b0ca15e5469f15c7d8c515a70e4f156585c315499e6c152f5ae51501900414b67c2e147e6882147ca2171478c2a51462f10f146043fb1452de96144353ac14421bd713fea104139bfebd1379f3a4133c75d6131c54d312e4520812d702dd128f11a5128d22c3128c736712718a341252992811e3c7fe11647fb01162bd6b115c2ea11145ac6911352c3f10db8f9d10ce1ec310b44504109504cc
  | 6, 3 => 0x2251ff68224712a02226ea7e22094a8b220256a921f09a2a21d9f9f7215bed4a2146b70f21128b9c20ee334f20d7e9da20d1bd89209e212c208757682050636b204229972012dee12001fb171fa9db7a1f92d0461f84781b1f5043851f1208151f01a0ae1eac8e6b1e8f0a861e61c7a21e397f181e2da6641e19c6431e19118e1df8574c1dec99e31de9dcf51db044e81d9998ed1d6f3fd21d5b138f1d41fc761d3d93121d35b1b81d3209da1d25ea6d1d2094811d1b904d1cf129281cb907321c7200081c37c9811c2f22aa1c1b380d1bd456131bc500281b7ce8701b4d7ffc1aea0eee1a7543dd1a5f56881a3bbaf119e713c81980755219801457197777e0
  | 6, 4 => 0x2ba593ef2b9218bf2b704ac02b2d316e2b0586a02afeb9f82ae09e972aac4f872a7002102a5e4fbe2a5e33db2a5da1ce29faa0ef29e98c4a29d6dfe129a1b2ed2988b0dc297dd49429765569293ab39028b2c6c828a600a2287524372858e29d27d50a4027c40d3b27b7198727966615273d8d5f271c0af92718399426b68635269a6070264d853d262c23dc2597436b259485e125826ef3255d20cc252ff46c25215de524eaf54e247d35e9243361de242390d32418bf8f2415d40623fcbb1023e6eb2c23d9172123c3623923987b3d2391042423844d18235f77532332018e232a4e3122ed074d22e474b722e0a3b922cbf1f5227d76022261f17a2261a085
  | 6, 5 => 0x353bf20634fe32c534c87da234abb36034477e94343038db33cd5b8233bb875633b14036339ae0f83334e2be33334ae1333277b333292e07331d4d4f331a168c32b9a8cf32b4607a325d230a323d8cf03223c904321213ce31fe0d0531f93b9e31f109a731edca9031e1f39b31e189b731d40cca31992162315a4b08312fa3cc30cf848730cbe07c30a56afb3093d183308c36d730843acc3058c065302d05d03022c05f2fdaeecf2f927d0e2f7ab92d2f6f14e72f3f17542f085c782ec96e142ec09e212e672da42e61a2d32e5ce8c32e34c3e22e1e3c662df5eb342dd3b0c72da6a7942d80fbe62d7c113b2d1d49992d15b2c82c6fcbe02be3f8892bc607db
  | 6, 6 => 0x41dcf89741d952c741a53ef741889975417e354b4158260c411f39114114ea4140cf7f4240bcd0e140bba6ab4047fb7a400524533fa6ae2d3f6dc2573f4e57b23f4d2ac13f48cc143f349da03f1a3d093eeb2bb73ecf576d3e5889e93e3740d13e2197f13e1787fc3d36f8e03d0964093ce31c9c3cc863823c9b23ae3c998df33c5ea9663b8a72603b5d6a603b4b41b53b1828e53b1789a53ae911df3ae7d0a73ae393553ad0183e3aa20b103a8941343a3ec4f9395720a438e03cc63882791f381b1671380a297437f3088337866f11377047753751054e3738c8fc37334e0e372947ae370d76eb36c3ffbe36ba137536a75b3735bd6091355c5a49353ea5f8
  | 6, 7 => 0x4c0777b84bdf93bd4bc75c214bb5395d4b86fea84b8008ec4aef72714ae52d904a9d18b04a5bf5944a3793cc4a2e116649d8cf4949d4a192497971f74968567a4948367349205320491b744b49109226490a157348dc2ce348becf094866a60f484bc5634823ebfc47e9c95d47e8a62f47e56b6647d145eb47a138654768e364476695b3475fb523472f1f1d46c276fb46ae4d4b469df1564699c590464e58e3462fc52f46073f5146061df84573b3e9455ae285455665ca44d3bb3144c8905d4462cc2044011c5c43d8a73743d4f3af43c9b7c643c6392d43a44fc643a22aaa42f8305b42decf6042dd0bfc42cdcce942adb75742a671fb41f6af7241eccbc2
  | 6, 8 => 0x54a151715485cacc546e32485448f617543736905415a57f53da739953d9e84553d94a1b53cb1d3b539b2a71538b609b535f4341535cc9e3532b5a9f52f0d9d752e5fe1d52d83cd952c2bfe95295d8ff527a70b8525724835241fc9a52218abd520b9c7851fdf42c51e7ed3f51d9883e51c8501851aedb335162cd5051572cdc50f3d63550e8ac9750e74ddd50d2440450a658f4500ec92a4fb82bfe4fa25b594f845e224f6cd6a04f4d4ca74f42b8674f3fb9f84f00383b4ed554144ea3ff434e7817e84e6a39784e42eec64e11a42f4d9404604d8f04614d701e354d6d785c4d5425494d4ed8184d38f8184d093abf4cfcaaa14cf673834ce105324c41a547
  | 6, 9 => 0x5d8b21915d73752c5d2125cc5d0ada5e5d06d9565c7be4695c2d3d165c22b63d5c151b2f5be77e025b6021595b419de15b0f21b05b0b15e75abdb0d15a9fccc95a7fbe6f5a6a24635a57b7e95a4a351359ddaddf59c8b497599d3098598f40cb5979cd845948ee2a592e0344592bda1e591c32c0591381dd590cf89559041b8858caa110589f88a7586058f45826b888581235c857ba7bd7578e269a578abe425782090f57701574576df88e575fb4d9575865e756bf066156b8adc2569dbf215694a4925672e7af564bdec556301aa355f98f6555f3d46d55d024dc55c183e455b8aa2d55b48776557ba261557a1c47550abdec54d6aa0e54d5521f54d31b00
  | 6, 10 => 0x65e581fb65b42e9e65a6801c6581a161657d22846564cbee6561460d654c635d65489c2465342028652973c36518378f64eb5e8464e4416864cf1649649790ec648dba396486675a646784596403955063cf922163a95cdc63a265c163a192d263767e4c6361f676635c27d36357e7446354f8426344cb666325d7b262d7517862d0424562cb50a962ab79106269df1162697a546216db626216b46a6200a49d61e2753e61db0043615ffae861313ef860c3e962609cecfc60920c14605f8d49602495885ff46bb55fce5da45fc9a70c5fb4ab965fab7b9f5f8a77b65f83559f5f3efd5b5f17fec25efa38285e32b7215e1deb845dd7ea465dc0b3195d9d2f0e
  | 6, 11 => 0x723fbe53722d6bcc722597be7206a3bd71f9717171d8ab047173f73d715b5fcd71571922712cef8170fd1bbe7094df4c705b80cb701b844b6ffa38ea6f8047b06f7e805a6f0136706ef6271c6ebaee2e6ea524106e75901b6e67fb316df5ac916db828076d69a7036d07e3fc6cc07d0d6c73f9c46c6c52136c6352d66c2c1ea26bdd55766bdaeb756bb848276b8e682c6b56f85e6b50fa1b6b1badfa6b1a74a96b11d6936adfeef66a9ec9ab6a937e0a69c6c71a69ba27f2692d3cc6692ce4c468f336c768d60ea468bc4c5e6895534968851bef68681ce7681424566806c50167e78b1667e1041767804c4c6704624e66f5f47466c6b028664c1a9c662d86e8
  | 6, 12 => 0x7bbb6f457bb4f0b37b78f9ed7b65cfdf7ae098ff7abafbee7a9a8e2f7a808d847a2ddffc7a0d9b9679fd4a7279dc086c79da817f79cbbf4879c8215079baccb279b706c17995a453798b1401791436eb78eaae9c78c8c111788e6d49785198ad7848c61c78154b3677e38f9b77c9e2ae77b4fdfc775fc391774b8d4c7745fe3d773177ad7730f7cf76ed538b76dffcb676bfe6e57692163976836e8b7657c5cc76178598760d33a875f1962675c9bd8f754016d9752b5266750ac3d8750a9f4875033b5d74c1541f74a90597749da2637461430f740cf7b873aa2f2d738a315a7362fa85735d04fa734368da7317f4c472e4e7ad727e8ec5727664647259383c
  | 6, 13 => 0x8401e90e83cd53da833ea17782e5648582e1393682b5cbb582b1dc988266e30f823c736b81f8d22381e036f781c3e80d81831c8581759f6081403e3e8132d4728115ff06810f19d181029ce380bf5fb2808bda1d8082700e8057d6ee8028cfdc802683fb7feb22e87fc909d57fb6138e7f9264fd7f86d2dd7f33bddd7f17fb6c7eff31c87ec66b487ec0d3d37e8958137e7cbed17e758d677e7129a27e5c28fa7e0ffb5d7dfe098b7de4a6ad7ddbc63f7dce46727dc26e057d72073c7d36d36a7d09026f7cf6ccf47cef36237ce4607a7cd6dda47ca64ce07c7314597c6eacef7c696c817c6735be7c26f14c7c1be95c7c12dce87c0c76ca7c0231e97bfa956d
  | 6, 14 => 0x8bf354c18bdc89f78bcca44d8bbcd1228ba2c4018b6b33ab8b0dc3298afcd1078af03ffe8adb69f68ad38ec68a9c28a38a90f35789f38b8489e2b31789e039c289b7e9ab88f8e66888f08adb88b3ab0c88a54dd5888d19cd88659a438847cad287b7621e87b2772887a82b518799548b8792c475877d98558768782687613c02875c9fc48759805b87516d7e871a62ca8719c60587006abe86ee53f286bcf2eb86771454865c3ab28620702486188c4c85f987dc85e9caac85d58be585add12885a6dfa285a0a7a9859c4fc985972e5d8587a68e853821a185266f5f850f113a84f622e584bd147584a4658f84941dc18474fd3c84748e778427d92284027fa7
  | 6, 15 => 0x949861fc945f04c8945ed843944c28d99440a7979408951b93efc70b93e3dbb1939094e2938889679387f313936cdbdd936636a193002bab92f8097f92e3794a92e0ef929294944c9282c7b69274261d92509aa3923b4d4391d4638191d44de091d1ef2c91d02bb9918b802a913376dd90fadd7790f4a3c290dff35d90dc59609062c28d90571a8c9044301c901276279007662890057e1c8fec72038fe549c78f867e048f5b1dec8f4a881d8f124cd18ef934e88eee96fb8ee7445a8ebfe1518e8edc1e8e74c8688e5fd7478e58451b8e03bf888dbd9d078db5344e8db529bc8da71d3a8d9a7fb48d827fa68d7d9de38d1134728cc53a928c85ebdc8c22ca0a
  | 6, 16 => 0x9e7a808a9e687bc49e5ae8eb9e05654b9dc7a6309dc0ab519d922a1b9d7d37fe9d704a089d6fc8f59d5ddd8e9d21a3719d204a039ccb56669c64f7779c45082f9c3e1d799be5e6819bd6f89f9b718e509b5960639b349b979b1f412b9b0878569af6e1a49aefcbe29aafbc649a91fdfd9a4f519b9a11fa269a0a3a4a9970388c996f2f4d995ce73b9941429c993d5a9198af36199876d16698594b849848b0499838bfd697eb23e5978fe3ee9771d4e3976e907c974d63ae974441f3974135d996f87c99969b2c7d969ade58967d50c8962ced2c9629fe669616d9eb95e9ad8b95ab6de89569885d956870619545b3bd952d84f89526b55494f5fefd94de5f82
  | 6, 17 => 0xa84515efa791a954a7876473a76dfdbda7402b2ea7362f47a719dc19a6fe2c77a6f54e85a6f02346a6d91a4fa6d8fdfaa6ce0505a6a9c46ca659fc6ba6402e78a60e9a5ba5fefe1ba5f4f3baa5e78c65a52d92a2a50cd2f3a4d755d0a4ce7f55a4a152f5a46cdf88a46b03f0a42185e1a3fb46d0a3ea6925a3d3b762a3a2a797a38efe62a37abde8a34c049aa2f7c798a2845312a2822732a264a4c8a21e70c9a1d55886a1706661a138dcc6a137a7d3a12156fca109bfc6a0c0e1c5a0b97275a05598a7a04686a9a02a6812a01af7619fc0eaad9fac492c9f90bdbe9f5d440c9f550afc9f4c8d889f15bd259ed1fe9e9eccec0a9eb399dd9eaceaa39e873dfe
  | 6, 18 => 0xb2a3dd4cb29f1eb8b280836fb2709512b24fa736b20e0fe8b1acf4cfb18b9d34b184f7d2b1072594b092d712b07b80feb0651da6b053bdd7b050c236b04949e8b043c4f8b01037e0b00776ebafe6c120af8d2de0af894e35af78856eaee7049faebf4213ae8c9dd7ae761a3eae208999ade6a943ade5756fadd15b64ad832244ad5e3b4dad2e43a2acf202e9ac44923cac3dd80eac0ec2d1abffa768abfeec37aba085baab8d5b6fab6263abab3aa168ab3a2647ab32ee62ab31f666ab2d3a89ab0c0567aad92bafaabbbd70aa9e0b5faa5d14c6aa4d5ccaa9f65c2ca9f38682a9c271cda9a32e8ca95b6d0ba91c932fa8d2438ea8afdbc7a88a4c38a8860ce2
  | 6, 19 => 0xbc2a1707bc0d4457bc094b10bb9e01f2bb3aff1fbb2499b5bb1d02e4baf6df54baed8d9bbae1668cbae11e44bacc37daba5e10acba3f65f1ba0da37eba07fc03b9f80dc2b9e5d7d3b9da0c3fb99a8280b9829e9cb8d98466b8c2e8eab8b723fbb8b6a6f7b8381679b7ed4b8fb7eb4abdb7d870d8b7b2ee1cb77da585b76c5235b76b0813b75871e0b755253db74203acb6f73497b6d1d354b6bc6415b66923f1b638163ab6149ba4b60eabb1b6043ba0b58cd43cb587f407b5610122b500ceaeb4f3c0b6b46aa33fb4568036b415a8f4b4124c57b3d5a87bb3d2d00eb38e569bb3878608b34301f1b33b6ccfb2f301d6b2e55436b2d771ebb2ad723fb2ac420d
  | 6, 20 => 0xc75b27e6c73176f6c71c2625c709aed7c6e0ea3bc6b52c41c69b0de9c65dbe9ec6505fefc606effbc5f2b573c5eb77fec5cbebe2c5a352c3c5938cacc4f14d59c4cc410ec4cb4fdac452d2e9c452bcf6c444b9b7c4300942c415573ec3a52e3ac396df4cc31a1bf7c3112af3c2e24138c27fb580c26fd132c267f43ec23f2b72c237e3f0c211958ac183ea12c1778f6fc11f18b5c10baab8c107291bc1024e20c04fae0ec0365962c009e08fc003e921c0039cb5bfd040cabfa8de80bf818b26bf2582a5bf17dff2bed4785ebed20191beb38c78beb38962be934fb4be4b8b82be4b7f02be1a6529bde7f81dbcbad3a3bcb88929bc730fdabc526b07bc3bdb62
  | 6, 21 => 0xd0ef8261d069b8bfd05a0b20d046bf35d01c1e58d0169b68cff0f89bcfbece85cf85801dcf764727cf4c7383cf3c2a5fcf2d77d2cf257720ced6efc8ceb416f0ce9abd74ce7d85b8ce451f82ce3aa3d6ce2d2e4bcdfd96b0cdc6ced8cdbf8c0bcd98333acd4d26edcd380d04cd03c5cbccd6a789cccb968fcc679555cc5fb16fcc3a7a0ecc0eaa63cbe8159ccbdf713acb72cf32cb6d6a53cb521ba7cb386321cb31c3ebcb2ab6e6cb112c55cac03323cabd5f0aca9bbd7dca30b0e2c9e53fd7c9dda500c9b8260ec987f087c8f46d55c8e55ee7c8d6c0e0c8ce6585c891b1a9c861adecc857506ec828ca87c7f0881dc7b194f6c7a76919c79fc339c7838ac0
  | 6, 22 => 0xd9984439d951d175d90bf833d8f6c28dd8eefa6bd8af0c8ed8997d34d884918bd84718c9d833f3e3d801cf71d7ff134ed7ecf578d7b0afd5d7a547b1d7a24d7dd7806947d775e161d775d268d75d32d1d72bda60d6e942bbd694bbb3d64bba7dd61aff2cd5c70b38d5becfc7d5620d4dd5218509d503671cd4fd6b31d4e18fded482891bd46c1991d41a0212d4071022d3dd6a0ad3ca4879d3b30d2cd3af3fd6d3988779d33bb7c2d308298fd2ed4bbbd2e49aafd2ce36d3d2b9bc7bd2a4f09bd2a19f05d29ce071d27b0670d276c3c5d2534c70d201972cd1d895e8d1a36cc6d17dc8abd17c0583d1729d00d1348cf6d123383dd1194668d102c2cfd0fec72e
  | 6, 23 => 0xe27afa40e235a5a9e21c3aa4e2044deee1f565bfe1e09a37e1d2be43e1933521e16d968be12d3c39e1091038e0e14cb2e0d50d09e0d059afe0c0f6e3e09fe3e7e07c5f0fe0580566e047c9dbe0456902e03dd0ede03a1d16e0196f43e0062f94e0055f76e0015e6edfebf982dfd0ebd2dfa6a039df662fe0df580298df31e557df28d2e2df1453f0df0a453fdea0269dde14210fddecb329dde681ddddc8c5fbddb835e9dd7a362cdd2e1100dcfa0dd1dce4d3b5dca9a128dc94a494dc8c2deedc711ea0dc509933dc404a56dc331ca6dbd5f4c0db8c67d2db617a1adb15c103db0cbae0dacb6f56da85435ada80909dda45ffc3da2e3b0cd9bcaa44d99fdf10
  | 6, 24 => 0xedef1a14ed28660eece57c22ecda33f6ecbb064becbac019ecb4ad0aec793d68ec31db96ec1fc9b0ebf5631aebedbbdfebc46f2cebb054daeba47f2aeb6d7619eb4c49feeb418217eb15121beaff8708eaf3507eeaead4afead0603cea973e5aea715d8cea0a409dea04092de9ffccc4e9eff5dce9dac0f7e945fffbe923f4c0e8ee5800e8e2d05ee8ac5fd4e758e99fe754bd06e724024ae6fe4692e6dc491ce6a3e1f4e689cb6ce65b3ebbe6380eb1e632b7aee5c296c6e598f35be56025d5e546899ce507d126e4d2a496e4c5bc9de430127ce3b47929e3abc146e38ef6b1e34adae3e33301d0e3120e08e2b9a986e2aad864e29091b2e28b9622e27d7739
  | 6, 25 => 0xf8ce71c0f895666df88ed988f842771cf821d21ff7e8d76ff7ce6ac3f794ffadf786a4aaf7759eb3f737036ef719df12f6d32e34f6561caff609a54af60545d0f582fd0ff55a79e4f5516cfcf5392904f50128d5f496cb4af48d1ed8f3ff4591f3dafe7ff38dfe05f38cd58bf38566fef3521ca4f2f0a9fff2ef1263f2ecd598f2e7d9b3f2b21c19f2a2b254f27da12cf208b645f202efb8f1ff462df1c8d2f0f1b57346f148371cf123be55f118a607f10e0b4bf0e324a5f0e30667f0defd91f0afaa15f08fac42f0627fe2f047b2c6f02f1c02f021fbecf009edeef0026914efeea7d8efcc3f19efbc91e9ef924ed6eec1b166ee2db70dee086729edfae1cd
  | 6, 26 => 0xffef6679ffe9bb3bffd548e9ffc422c2ffbed04cffacf1c7ffac19c1ff6cf4caff63f199ff62afe9ff34939efee8feb7fed977edfebdea76fe3526a8fe1b79eefe1b4fd5fdf889b6fdf16d60fde91847fdc28486fdb58106fd996371fd5c955afd5427f5fd337163fd22d2c8fd09dd3bfcf7cf8afce9afccfccb5bb4fc7ca44efc7258b5fc606629fc31e6fdfc24eccafc194883fbe00b78fbb00253fb9d8c9ffb7326b3fb3bb51ffb2c1695fb1985e3fb0411dcfae2a7b8fad2fc9dfac7ecb7fa4e3850fa407ab6fa3df938fa2bfcc5f9fc18f5f9ba6bfdf98a2dc2f97d1e85f95ea9c3f945cee0f9398525f92c6c34f8e35ce1
  | 7, 0 => 0xee46b7e0eaedc2b0e7021fb0e6bec110e239eb20df434990dd5ef0e0d4d711c0cfc97570cee109c0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0b3298160ac395b80ab417a50a4423ee0a376628092efea2090f95ba08b8aa74089f33cb086460ee084bb7c307fa652907ca88f7076ac122072cc77206fc084b06edc88306beed7b068b88000675dea205fd5b9805c16e28058ab1610580a2f7050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a4503b9e4ca02e185c1027df79d024753ff01f021ef0170127f0143c50100fce9f100d2cec200c6acbb00bf5a2e00a9b6ee009da5a000472e2600276699
  | 7, 1 => 0x2050636b20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1e19c6431dcb9ee81dc4750a1d96888e1d2c03951cbeb3591c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac251a3bbaf118fbccf418723762184038d517035d2d16be2ba416a993be1660a9ab14d5f4d614ba503714b33fef148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212c8614412718a3412518a1a12143a1811f189ee11cf33d111bc967a117ac0b1117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d6109504cc108d6dfb107e9cd91073d4a3106456270ff961120f1d4f220f13f97e0efed390
  | 7, 2 => 0x2e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c08f66c2be3a8ff2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd28a7513d2844556e27f476ae27ce15be27bd9fd72783a8672777f9d2271c0af926e9630d269d98d625f1c52f255d20cc2527789824fc49b024de89592458c7552452cdc424342e36243361de2427675d241d4e53241544ca240359d3237d110b236ae559233e2fb222e70b582284770822641004224712a021bd913e216e0155216351582151742e20c46e742061d50f
  | 7, 3 => 0x3f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413d31d5783cc7d9b33c9f70d03c87552c3bca0a203bb48dc83b4b41b53b2b78583ae7d0a73aca590b3a90ed8d3a2c9a1339e381c639a0948538ed93633882791f3800e7bd37f376e337b4e8fd3751054e3741a9933728610b3726a6e3369da75035ee7aef35a0434c359a0ff735847f2a3542839334ee3c5033cfe40333c0338b33ab47e9337bd49d33645858331a168c32f0feb832dbd398328c7aad3237c4543221249f31fb38f831e189b731b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f1754
  | 7, 4 => 0x50c8629350b4682e507949fc505828d05040efe95004196a4fed32064ec2265e4eaf84f14e81372a4e0075444dbd02604cf333df4ce293504c8ba7404c7f67984c2c42b44c06b8254b4314be4a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948509f2348476cbe4844a42a47cd49bb47b89e9c4769b00847262b3a46e268c946aad186469ca85b468a39f045dd3277455ae285453eb0fa45315ed0453133a9443626984421c37643839dd5437ad2c4435117054318d0d44312891f42d74538425fb333425f623e41d1bbf641a8a422416bc30e4114ea4140f7b01940cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf9
  | 7, 5 => 0x600317915fa7d13f5f91d6cf5ee98ae25ea5d7675e32b7215e23e5ff5e099f4d5df407db5da4bd725d1606c25cf912485c9d32895c8b14615c74a7ca5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bf09d825bb4500b5b419de15b0c83c65acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c359faba28598f40cb58f343c758e8093e58c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e14755a748a75597d1b05547b9d8551cf06a54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d52d4c1bf5283cb5c5208bc6f51f3fa1b51940cc75153fc53513ad299511aab2450ce3317
  | 7, 6 => 0x70d38ba1709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6efad82d6e69b79a6e67fb316e1475e36da6c4016d7bfd536d2c97716c8f8fb06c72d7106c6028536bdd55766bd916aa6b61244d6b528ff76b51130e6af728886a7a24be6a108697698ccbd569312ed567e78b16672bcafc6645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b42e9e65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063f86b9f63e804d863cf922162ec02f962c48a1a62bc7e7262ab7910624424396222d9da61e3275261ae995461959945613ba461613b70c66104fc9760f571d2608d6d446059882c6058469f60507374603a407f
  | 7, 7 => 0x804e352d800c08e37f49f9f97f29db1a7f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5796a7afb793b92217925775679039b2278ed8fab78e5caf778d5a2f578247a4177c869c377a4d5ec7778a69a7733446677169a3a77161f99769f3080765bb55375a50a60758f91987562ec51753e177d75033b5d74cbf73074bf20bf73c9d6b4738a315a735d04fa734110bf7333f1ae72b011097220167d720dae277202970771c04099717442d67147ddb0
  | 7, 8 => 0x901a8c9090127627900c538b8fdbfeaa8f8d75078f8d1c798f2ae6e28ee8e5178de180848dc45a808dc125a48d93f9448d69d10f8cd53c3c8ca504ad8c2ce74c8c2983ba8bd40c478bbdd7668bbcd1228b5ee6068b5e8acf8af4ea418aba633689b7e9ab899b077d898ed1d7896d46be893bd29b88a54dd5884a1a7e87d0b47b879233e5871cce66871a62ca86dc1fab868fea9e867326368654e00086304c0485a4aeb3859ba7a1856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f58843804988402cd1183cd53da83b40fc9831d3b79831a15d582c5682982859975823479d081e036f781c9af7b81752d298164d2ff8115ff06
  | 7, 9 => 0xa1537116a13c7f5ea05598a79fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e70e56c9e5a405f9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d2d330c9cd679fa9cc9eb919cb62c479c172ec79afd85b69acb4d9c9ab8b7ce9a8677eb9a14481b99eeea2499cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff4983672d69831b2f19791fea4978f8c23974d63ae9716e5d696d76d9f96a2744c9616d9eb95fd810195267c5e9507b50994f982ed94f7acee94f0857b94c9b8e9945f04c893d864889387f3139306df0193002bab9274261d9239bfcd922d4f2d9224dfdb91201bea90fadd7790ec1f3a907c51c6904ea41b
  | 7, 10 => 0xb4f3c0b6b43a8cbdb4368c92b38e569bb32ec8b4b1928328b151fdb6b0d55eebb07b80feb01eb719b01037e0afa94676aec04cbbae9f33ceae9abaf8ae8c9dd7ae7dab5fadeb8e97adbee75dad8192d2ad78ba00ad4d1a65acfc9db3acfa5fb3ac724a76abd1ce00abadfb45aba085baab280454ab083cc7aaca9169aab824efaaa2fa5eaaa2ac27aa427bafa9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea732e9f7a6e9585ba659fc6ba5e78c65a5bbe715a5499956a547fd17a52eefeda50cd2f3a4ce7f55a49b422ba45ad57fa3f986d0a3eb3e0ca33d1ad6a33b3f73a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dd
  | 7, 11 => 0xc4421c25c40e18f6c3f5a761c3c4d2fec34a5386c33703dec32c5e84c3210f03c2605d6dc2374599c216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc003e921bf569422bf1e0518be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bca33401bc67b668bc434c84bc39383cbc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba72233dba07fc03b9fe2550b9f4cfacb9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb8b0067bb7f033fdb7d43899b7760c77b7604e59b756617ab74b3e38b74203acb6d677fbb6c4d658b645ef01b6149ba4b511a1d5
  | 7, 12 => 0xd5067746d4a036c4d443aeabd3c8b82fd37a265ed3460116d2d8c274d29d4c98d29ce071d2975de6d228d5a5d1fce127d1f178f1d1729d00d14559c6d08c09add04b8feecff0f89bcfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60cea4683ace5e7691ce1679b9cdffe65ccdf37e53cd974070cd5739facd44cd80cc898f34cc576b08cbc63ce5cba5222acb54035dcafd6bbdcaf3b50fcadffcb6caae8294ca9bbd7dca472c2aca3c7572c927175ac9202378c8fa9c71c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc60e06e4c5f2b573c5dfd410c5c1d921c5c14d79c551dce4c54ce7a6c54bd80dc5475b0fc51cb283c4cc410e
  | 7, 13 => 0xe26bf825e235a5a9e2355674e1ca123de1933521e17d8ef4e16a1d4de15485dbe1470e65e12d3c39e1077c27e0015e6edf033558deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dd161bfbdd034941dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbfc72eadbacb6aadbab524fdb44c7a0db399693db233980db0cbae0dafbf2fedab80af6daa1994bda895b9fda86b7b4da7de24fda1fed82da1744e0d9a4faf1d9a2ad71d9984439d93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d78e28cad70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d541c232
  | 7, 14 => 0xf2bf0bd8f2b3260af2aa8548f2a2b254f26366b0f226975ef2184e9af1ca359af1b57346f1a5004df101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf04a5a4cf002dfd9f0026914efea776eefe7f471efa6e514ef9981c2ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed9cf992ed877d3aed80b709ed66da21eced04d8ecb4ad0aec8750edebfb57f7ebedbbdfeb734685eae4bbcbeaddbe6fe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e5a2d375e4bbaa12e4716d0fe3b8f07de34b1fe9e334c597e27d7739e26f020f
  | 7, 15 => 0xffe9bb3bffbd0a64ff9b4bc7ff7b92f2ff63f199fdd9a797fdb58106fd53b015fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f9ba6bfdf978b0ddf9771726f91bc0fbf8e49492f8dd09adf8d00aecf874f9abf85d6e15f7d55f41f78bea83f76d0a1af6dedd7af6a2d07af672b767f65560c0f62e76c6f54dc236f5013eedf50128d5f48b452bf33eb280f2efe03b
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000f0fffff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff000000000000cccc0000000000003333
  | 0, 1 => 0xffffffff00000000ffffcccc00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa0000000055555555
  | 0, 2 => 0x333300003333000011110000111100000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff
  | 0, 3 => 0xaaaaaaaaaaaa0000aaaa0000aaaa00007777000077770000555555555555000055550000ffff000055550000777700005555000055550000333333333333
  | 0, 4 => 0xffff0000cccc0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc
  | 0, 5 => 0xf0f0f000f0f0f000f00ff000f00ff000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff
  | 0, 6 => 0x5f005f005f005f005555550055555500550055555555550055005500ff00ff0055005500550055003333330033333300330033333333330033003300330033
  | 0, 7 => 0xf000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa
  | 0, 8 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff0000ffff000000ff000000ff000000f0f0f000f0f0f0
  | 0, 9 => 0x50505050f0f0f0f0505050505050505033303330333033303033333030333330303030333333333030303030303030300ffffff00ffffff00ffffff00000000
  | 0, 10 => 0xaaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555050f050f050f050f05055555050555550505050555555555
  | 0, 11 => 0xf0f0000ffff00000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c
  | 0, 12 => 0xff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 13 => 0x22222222222222221313131313131313113311331133113311115555111155551111333311113333111111113333333311111111111111110fff0fff0fff0fff
  | 0, 14 => 0x33333333000000003333000033330000333033303330333033223322332233223300330033003300323232323232323230303030303030302222aaaa2222aaaa
  | 0, 15 => 0x3333333377777777333333333f3f3f3f3333333333ff33ff333333333333ffff3333333333333333333333333333000033333333330033003333333330303030
  | 1, 0 => 0x33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc
  | 1, 1 => 0x50505050505050504444cccc4444cccc44444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff
  | 1, 2 => 0x5555555544444444555555550000000055550000ffff0000555500005555000055005500ff00ff00550055005500550050f050f050f050f050505050f0f0f0f0
  | 1, 3 => 0x55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa55555555ffffffff55555555aaaaaaaa55555555777777775555555555555555
  | 1, 4 => 0x880088008800880080808080808080807777777777777777777700007777000066666666666666665f5f5f5f5f5f5f5f5f005f005f005f005a5a5a5a5a5a5a5a
  | 1, 5 => 0x88aa88aa88aa88aa8888ffff8888ffff8888cccc8888cccc8888aaaa8888aaaa88888888cccccccc888888888888888888888888000000008888000088880000
  | 1, 6 => 0xa0ffa0ffa0ffa0ffa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a
  | 1, 7 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5
  | 1, 8 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0
  | 1, 9 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0000aaaa
  | 1, 10 => 0xaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaaaaaaaaaa0000
  | 1, 11 => 0xb3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaaf0faf0faf0faf0faaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaa
  | 1, 12 => 0xc000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaabbbb3333bbbb3333bbaabbaabbaabbaabb33bb33bb33bb33babababababababa
  | 1, 13 => 0xc888c888c888c888c3c3c3c3c3c3c3c3c0f0c0f0c0f0c0f0c0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000
  | 1, 14 => 0xcc33cc33cc33cc33cc00cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c0c8c0c8c0c8c0
  | 1, 15 => 0xcccc3333cccc3333cccc0000cccccccccccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc80cc80cc80cc80
  | 2, 0 => 0xcccccccc0000cccccccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0cccc8888cccc8888
  | 2, 1 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333
  | 2, 2 => 0xccffccccccffccccccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccffffccccccccccccccccffffffffccccccccffffcccccccccccccccccccc
  | 2, 3 => 0xdddd5555dddd5555cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccf00cf00cf00cf00cdcdcdcdcdcdcdcdccffccffccffccffccffccffcccccccc
  | 2, 4 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccddddccccddddcccc
  | 2, 5 => 0xeecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececccccccccececccccececcccc
  | 2, 6 => 0xeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eecceecceecceecceecceecccccccccc
  | 2, 7 => 0xf00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 8 => 0xf0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0
  | 2, 9 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000
  | 2, 10 => 0xf0fff0fff0fff0fff0fff0ff00ff00fff0ff00fff0ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 2, 11 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f333333333f3f33333f3f33333f3f0f3f0f3f0f3f0f333f333f333f333
  | 2, 12 => 0xfaaafaaaaaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 2, 13 => 0xfafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaac888c888
  | 2, 14 => 0xfafafafaf0f0f0f0fafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafac8c8fafac8c8
  | 2, 15 => 0xfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00fbfbfbfbfbfbfbfbfafafafafafafafafafafafafafaaaaafafafafafaf0faf0fafafafafaaafaaa
  | 3, 0 => 0xfcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfccc
  | 3, 1 => 0xfefeccccfefeccccfefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0
  | 3, 2 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ffffffffff000000ff000000ff00000000000000fefefefefefefefefefefefecccccccc
  | 3, 3 => 0xff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000
  | 3, 4 => 0xff30ff30ff30ff30ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00
  | 3, 5 => 0xff88ff88ff00ff00ff80ff80ff80ff80ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 3, 6 => 0xffaacc88ffaacc88ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88
  | 3, 7 => 0xffaaffaaff00ff00ffaaffaafaaafaaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaa
  | 3, 8 => 0xffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffbbffbbffbbffbbffaaffaaffaaffaaffaaffaaffaaaaaaffaaffaaffa0ffa0
  | 3, 9 => 0xffccffccffccccccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffcccccccccccccc
  | 3, 10 => 0xfff0f0f0f0f0f0f0fff0ccc0fff0ccc0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeccccffeeccccffeeaaaaffeeaaaaffccffccffccffcc
  | 3, 11 => 0xfff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff0ffa0fff0ffa0fff0ff00fff0ff00fff0ff00ff00ff00fff0faf0fff0faf0fff0f0f0fff0f0f0
  | 3, 12 => 0xfff3fff3fff3fff3fff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0fff0fff0fff00000fff0fff0ffa0ffa0fff0fff0ff00ff00fff0fff0faf0faf0
  | 3, 13 => 0xfffcfffcfffcfffcfffcfffcccccccccfffcccccfffcccccfffafffafffafffafffafffaff00ff00fffafffaf0f0f0f0fffafffaaaaaaaaafffaaaaafffaaaaa
  | 3, 14 => 0xffff0000ffff0000ffff0000fff00000ffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 15 => 0xffff1111ffff1111ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffccccffff0000ffff3333
  | 4, 0 => 0xffff8888ffff0000ffff8800ffff8800ffff8080ffff8080ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff3333ffff0000ffff333333333333
  | 4, 1 => 0xffffaaaacccc8888ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888
  | 4, 2 => 0xffffc000ffffc000ffffbbbbffffbbbbffffaaaaffffaaaaffffaaaaffff8888ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaafafaaaaaffffaaaaeeeeaaaa
  | 4, 3 => 0xffffccc0ffffccc0ffffcc88ffffcc88ffffcc00ffffcc00ffffcc00ffff0000ffffc8c8ffffc8c8ffffc888ffffc888ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 4, 4 => 0xffffeeeeccccccccffffccccffffccccffffccccffff0000ffffccccffccccccffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000
  | 4, 5 => 0xfffff0f0ffff0000fffff0f0fff0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffcccc
  | 4, 6 => 0xfffffafaffff0000fffffafaf0f0f0f0fffffafaaaaaaaaafffffafa00000000fffffaaafffffaaafffffaaaffffc888fffff3f3fffff3f3fffff0f0fffff0f0
  | 4, 7 => 0xffffff00fff0ff00ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffcfcffffccccfffffcfcccccccccfffffafafffffafafffffafaffffaaaa
  | 4, 8 => 0xffffffaaffffaaaaffffffaaffff0000ffffffaaff00ff00ffffffaaaaaaaaaaffffffaa00000000ffffff33ffffff33ffffff00ffffff00ffffff00ffff0000
  | 4, 9 => 0xfffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccffffccccffffffccccccccccffffffaaffffffaa
  | 4, 10 => 0xffffffff0000ccccffffffff00003333ffffffff00000000fffffffafffffffafffffffaffffaaaafffffffaff00ff00fffffffaf0f0f0f0fffffffa00000000
  | 4, 11 => 0xffffffff80808080ffffffff55555555ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff00f000f0ffffffff0000ffffffffffff0000f0f0
  | 4, 12 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88008800
  | 4, 13 => 0xffffffffcc00cc00ffffffffcc000000ffffffffc8c8c8c8ffffffffc8c0c8c0ffffffffc888c888ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000
  | 4, 14 => 0xffffffffeeeeeeeeffffffffeeeeccccffffffffe0e0e0e0ffffffffccccccccffffffffcccc8888ffffffffcccc0000ffffffffccc0ccc0ffffffffcc88cc88
  | 4, 15 => 0xfffffffff0f0f0f0fffffffff0f0c0c0fffffffff0f0a0a0fffffffff0f00000fffffffff0c0f0c0fffffffff0a0f0a0fffffffff000f000fffffffff0000000
  | 5, 0 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffcfcccccfffffffffafafafafffffffffaf0faf0fffffffff3f3f3f3
  | 5, 1 => 0xffffffffffff8888ffffffffffff3333ffffffffffff0000fffffffffff0fff0fffffffffff0f0f0fffffffffff00000ffffffffffccffccffffffffffcccccc
  | 5, 2 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2558c9e63
  | 4, 0, 0 => 0x9561467d504956488e626799400955f7799684002558c9a05410009561a798d240025592226765000956146814f40028692a4754100095633899e640027f8ee386810009561a799694002558e6267710009561567d4f4
  | 5, 0, 0 => 0x226681504d00f50027f8bda0440d2595615805a054110600255921f77651050027c9d230680d25002677dda05dd395002557ddc25b1105002557dda0440b85002557ddb35ec7b5956397dde67091060025589a15681775002557dda0440a05002799d1f7798d25001f766950440d2500285905b6541105002558fa26855505
  | 5, 0, 1 => 0x2558e62668146500215681504440f500255851a0540f4500274955f76cd7b500255821a0540695002558ae26798d250028d8fa0e5411059f65589a1568150600274955a05401a595626855a05406960028690150440985002859d241540d25942157dda05411069562685602681506002557dddc5ed10500291855a05400f5
  | 5, 0, 2 => 0x2557dda0540b15002557dd9f540d1500255899d1681505002557dde65a4fa50028d8b5a0440d25002919561568150500255899a054134500208681504ec0f5002157e5a05400f500255851a067150500274851a054106500255855a01841750028d8f9504409850028d931a0440d2500288a1641540d259fe617dda05ed106
  | 5, 0, 3 => 0x28d8d9a0440d2500255855a05406b59564e855a054110600255855504d8445001f76cd7b4400f500255855a05411150027f9d1f7784d25a36558e1a05411060027499df76817750025568150440c3500291a362d680d2500255855d2681505002557dda0540a35002558a215681505002557dd3f440d2500255855ed681505
  | 5, 0, 4 => 0xa468d9fe30680d26002557ddb35ed105002557dde65ecf95002557dde6708f1500255681504401a5002919560f681505002869d1f76f15050027f8be156811050028590550440d25002558995011019500255855a05c150500255821a05413b50027c8c1a0440d259ae557dda0540d2600255855f9681505002557dd50348875
  | 5, 0, 5 => 0x23e54110348025956488e5f7799106002677ddbf541395955f77096c4407b6002919561568061500255851a054139500255899a04d0615a3655855a0540f9600286901503487b59561368150440e6600255681504ec1d500255855d6681505002557dde25ed1050025589a156fd505002557dde65a4ef50027c8c1a05bd105
  | 5, 0, 6 => 0x2869d1f777cd25002557ddc25b0f95956537dda054110600274995f7709505002556815006417500255851a05407b500274851a05400f5002557dde65a47b50028d8b615681105002918821568150500255681504409c5002558a6086815050025589a157715050025585de6440d250028d541103481250028d8f9503487b5
  | 5, 0, 7 => 0x25589a15765a05a4655855a05407b695626681504d07b60027c8c2156811050028d9d23e540d250028590510348615002557ddc25e5105002557dd10348675a3655855e1541106a3e55855a05411060028d8da156811050025589a1567d5050027f8bda0628d2500255821a04ec615956157fda0541106002869d240540d25
  | 5, 0, 8 => 0x27f8e22f68110500226855a05400f500255899a05406c500255899f77096c50025588a156815050027499df76fd5050027495614681505a367f8c2156811069be6a7dda0540d260025565550440d25002859061554110500274955f7799695a36558da156811060025568150348835955f779958440d26a362d681103487b6
  | 5, 0, 9 => 0x27f939a0440d2500255851a0540ea50025592a156815050025587a15681505001f768150348805002557dde66f9105001f7799694400f5001a054110348295002558c22676cd25002557dda053cca500255851a054007500255869a0540d250027f8bde1440d250027f8be26680d250028d93550440d250025554110348475
  | 5, 0, 10 => 0xa3655855e55411069562685a1568150600255821a05dd105002557dda05a15050025589a1568150500291955a0540195955f76a959440d26002557dde64911050028690150440d25a3655855a0540016955f76cd7b4407b6a367f8e6156811060025589a156cd50500214681504400f50025568145440d250026784da05dd105
  | 5, 0, 11 => 0x956488e62668150600226855a01840f500255851a0541105002557dde64405350025589a157993e50028d8b621680d25002557dde65a510500291a363e540d2500274956146806150028d8f950440d2500230681103480650028d8b626680d25002557ddb35ecf1500255851a05414c500255916268555050027f9d1f7681755
  | 5, 0, 12 => 0x27f7dde1628d259563989a15799a0600255922266595050028590626540d259aa557dda0540ca60025589a0f681505002558a2146815050028a8c1a0440d2500286901bc5411050027c8c226680d259b2557dda0540d260025585550110175001f7681504409a50029195614681505955f769d5d440d2600285905d8440d25
  | 5, 0, 13 => 0x28589a15681505002569561568150500285905c9540d250027f8dda0440d25a367f9d2156815060022f681103480559d255851a05407b6a3e74956146815069fe7499df76817b60025589a156806150028690110348615002557ddb34404e500255899f76cd7b50025589a156816c5002557096c440285002558e5f7771105
  | 5, 0, 14 => 0x255855b768150500291956106815050025586e156815059ae557dda05a550600255851a044061500255821a05413950028d8fa15541105002558e2266815050028d8b9a0440d250025589a1577da059fe557dda0530ca600286901df440d250027f8bd1034844595652855f75411060028d8f9103486150028690215541105
  | 5, 0, 15 => 0x28d8b5103484450029195615540445a3655855a05dd10600255899504d044500255855a05413a500255821bf54110500215681504d80f595626855a05407b60027c8c1db440d25a3e5589a15681506002557dd694402b50028d8fd50440d25002558cdf779910595626855a0540e660026784dbf5411059b2557dda05b0d26
  | 5, 1, 0 => 0x2557dd9f53cd2595614681504407b6a3e55851a05411069561578da05411060025592a47681505955f7799694407b60025590626760d25a366a855a054110600226681500640f50027f8bda05d5105a367d855a0541106a3655855a0540206a3663855a0541106002557dde0709105a363e541103487b60027c68110348135
  | 5, 1, 1 => 0x291956156814f50027f8ee2f680d25002557dd503dcd25a468d9fe156815060028554110348105002557dda03b8d25a469095615681506a3643855a0541106a3655855a0540fa600255855a054136500255821504ec4450027c8c1103484450025592e1565d505002557dde65e11050025591e26681505a367f855a0541106
  | 5, 1, 2 => 0x2558b626855a0595653939a0541106001f754110348455002557dd9f540ca5a32557ddbe54110600255899a054019500255681504d0175001f768150420d250028692a40540d25002867ddcd6f1505002556cd7b4402850028693950440d25002557dd7b4403750025589a15761a05001f168150440d2500255905d8724d25
  | 5, 1, 3 => 0x25589a146815050028d8fa21540d2500255899f779969595651855f7681106002558da26855a050027498df76817b50028d8fa26540d25002557dd6c4403350028d8fa2d440d250027f8bda0440985002558ee156815050027695615681505955f768177440e660025589a15785505002617dda05dd1050028690226540d25
  | 5, 1, 4 => 0xa3655855bf541106002156815003c0e5956487dde65ed1060028691e405411050028d8b5a044098595615681504407a6002557dda03488a50028d8b60e68110500255855a04d8615001f768150440c950027f7dda062975500286901cd540d2500255869a05a5505a3655855a0541046002867dddf734d259aa55821a0540d26
  | 5, 1, 5 => 0x2557ddc05ed1050027c8c1a044098500255851a05413b50028d91550440d2500226855501100f50025589a1576d5050024154110348045a3655855dc5411060027f89a15681495002557ddc24405250027495614540445002557dde63bcd25002558ce2668150500255899a01841950025587e15681505002557dda053cd15
  | 5, 1, 6 => 0x955f7681504e4e66002687dde6440d2500255899a06395050025589a106815050028689a156655050028590550440985002557ddc25b07b5002558f215681475002405411034803500255855a05400e5002558c1db618d250025568110348645002557ddb35ecf859fe558e626855a060028d68110348155002557ddd9709105
  | 5, 1, 7 => 0xa1a5592226855506002557996944028500255821a05412e500274955f77096c500255681503fcd25955f76fd50440e66002617ddbf54110500255855a05400050025589a155404450028a90550440d25002557dd50440be5002839f230680d25a1a7f9d1f7798d26002557dde65cd105002558ee386815050027f8bda03487b5
  | 5, 1, 8 => 0x27f68110348145a367f89a156815060028691950440d25a367f855a05ed1060027c8c1a0618d2500255681504d819500255821a054127500255851504404450028d8b5a03487b50022d681103480250028a855a05411050027c89a1568150500286541103481150027f9d22f680d250029089a0d681505002156815005c0f5
  | 5, 1, 9 => 0x1f76814a440d2595626855a0575506002557ddc25b0f050027c8c1a03487b500255855a05401759564889a15799506001f77096c4400f5a3655855b35411060027795614681505a42559222668150600255855a063d5050028d91615541105002557dde66e11050025589a156814f5001f768110348625002557dd504409e5
  | 5, 1, 10 => 0x25589a1518444500285905503487b5002919561567d5050028d9d22d680d2595626855aa681506a365591615541106
  | 6, 0, 0 => 0x255855a0540c21ed8009d2557dda053cd269fe557dde6680fa349e557dda0541103486b7955f7681503e4d21edc009562684da0540d26002557ddbf5dd1034980089a15681503480f6001f7541103484403d800955f776d50440d2600255681503d8d20a1a557dda0629503487b7002557dde554110349a8d9fe747dda0540d2700255855a05407b0a18009d2557ddc2540bc6
  | 6, 0, 1 => 0x2557ddcf68150349800956217dda0348616002557dda05dcd21ed800a16267dda0540d26002558b6157dda0441800955f76818d51cd26002557ddcd6f1a05418009fe2c7dda0440d2600256955f76815034980095626855c2681506002607dda05411034980099df76815031c7b600255741503d0d20a1a7f955f76817b440aa700255939a054110349800955f7681503480a6
  | 6, 0, 2 => 0x2557dda0440db349800955f774197540d2600274956047dda0541800956157dd501ec446002557dda054139261800955f7681503488669fe558e5f768110349e86956157ddc25411070028d8f9a054110349800955f768150440e060025589a157dda05418009564a901a0540d260025589a157c1a0541800955f768110374d26a36558e61568150441c00a1a407dd50440d26
  | 6, 0, 3 => 0x255899f777da0349800002557ddc25b110500274955f76817554180095615681504d9106002867dd995411034980099df768174541106002557dda0540d216580095626855a0635506a3655855a054149441c0095626855a0541006002557dda061950261a869fe557dde6440d27956157dda054110129c00956266815026028600255855f778550441800955f7799694f9106
  | 6, 0, 4 => 0x2558c1d5681103498009d255680d2184286a36557dda05d550441c0095621855f7681506002557ddc254110301800955f768150440d8600255899f75409811180095640899a0540d26002557dda05fd5034980068150440280780f6002557ddc9680d2185800955f77ad50440d2600255925f768150349800955f76815044cd26002557dda0540e5349800955f7799a05a5106
  | 6, 0, 5 => 0x2557ddb7681503498009560e7dda05407b6000009fe2f6811034967f955f7681504e4d27002558da157dda04418009561b7dda0540d26955f7761a0440d21ede74955f76a9a0540d27002557dddb5bd50441a74955f76815d540d2700274956107dda0541800955b354110348286002557dd50440d20dd800a363e7dd50440d269fe558fdf754110349c00a363e7c150440d26
  | 6, 0, 6 => 0x2747dda05409803d8007dda03486103c0a60025590550440d21258007dda0540fe3480f6002557dd50440da0e18009d2557dda0540ca6002556817b440b50a1a80955f768150440d27002857ddc968150349800955f76fd5044098600274955f734861111a7f955f768186540d270025d955f768150349800955f7681504cd1060025568150440d20a1800955f7735a0348616
  | 6, 0, 7 => 0x2557dd50440d2111800955f77999d440d2600291955a0540d20a18009d255855a0540c26001f770950440bc03d800956147dda05411060025589a0c6815034980095626681504401960027495615681500a1800956417d550440d26002557dda0540981eda55899f768150398d2700255855f7725a0541a557ddc968150348327002749563e7dd50349800955f775da0440d26
  | 6, 0, 8 => 0x956157dde670950441c00956157ddcd681506002557dde4681103498007dda0541363480f6956267dda0540d21edc00956046815044094600274955f768177349800955f75ed102d4446002557dda0440d2245a8d95615681504402879562d7dda0440d21edc0095626855a0659506002747ddcc681503498009d2677dda0540c76002557dda05412544180095626855a0540d26
  | 6, 0, 9 => 0x2557dda968150349800955fe681103485e69fe557ddbf54110349c00955f768150440566002047dda05411003da8d9561568150440aa700255821a0540f4349800a46557dd50348446002627dda054110349800855f76815003c0a6a36557dda05dd10349c00955f7681504e8d26955f778550440d21edc00955a0540ec34828600274956157dd501118009fe558bda0440d26
  | 6, 0, 10 => 0x2557dda0541102b1800955f754110348a160027498df768150349a86956487dd50440d270025582da054110349800a3655855a0440616002556816f541100a1800955f777dcd680d26002557dda0540ca01d800955f7681694406160025589a0a68150349800a360e7c1a05411060025590626855a0541800955f768150470d2695634855f768150441e7f95630855f7681107
  | 6, 0, 11 => 0xa36557dda0540d2081c00a19f76f199541106a36637dda054110349c00a35f0681504409860025e7dda054110259800955a0541100a01e69fe557ddb668150441e55885f7681503487b7002557dda0541102d9800955e64f910348286002558c215681434418009fe5589a1568150600255681503482809d8009fe2f68149440d2600255901cd681503498007dda05d5504400f6
  | 6, 0, 12 => 0x2557dda0440610658009564d7dd50440d2695626809a0540d21edc00955f7541101101e600000a4655855a054168d9a9f768150440d270000095626681504d1674956027dda0540d27002749560e7dda0541800955f75bd50440446002557dde65a5103498009f1f768150440d269fe557dda05410b349c009561568150440d06001a0440d21842803d8009561d855a0541106
  | 6, 0, 13 => 0x2557dda0348610298009560868150440986002557dde162950349a7f955f7681504d1107002557dda0540fe34980095647901a0541106001f7440d21844403d800955f7681503a8ca695654855f768150441e557dde368150440d27955f7725a0540d21edc00955f776d1034861600255851a054110349a8d95630899a0540d2700000a362d6811034967f9c9f768150440d27
  | 6, 0, 14 => 0x25589a157dda0185800955f770950440bc600255825a054110349800955f768150440976002557dda05409805d800855a0541100a00f600255689a054110349800955bc6815044028600255861a0541103498008f9f7541103480f69fe557dda05c910349c00956337dda05411069d2557dda0540d21a5c009560668150440d2600274955f7681502618007dda0541103280f6
  | 6, 0, 15 => 0x2557dda0440d20fd800955f7681504d8d26001f768177440d203d800955f770965541106002557ddc266d504418009fe157dda05251060025592df765d50349800955f76814f440d26955f7735a0540d21edc009c2557dda0540d26002557dda05412f349a55855f7681504401679d26a955f768150349c00855a0541103080f6002557dd50440d2171a8d9fdf768150440d27
  | 6, 1, 0 => 0x9fe667dda054110349e8b955f7761a0440d27002557dda0540d20c5a91a42557dda0540d27002557dda054110389800a19f766510348616002157dd504404403da8d955f7681503e8d2700255855f776d50441800955f76f1504404460025584da0541102a980095626855a0541466002557dda05412e2a9800955f76816b440d26a4274956157dda0541e7499e557dda05ed507
  | 6, 1, 1 => 0x9fe558e6157dda0441c007dda054110354096002557dda05411033da55921f779950440d27002558dda054110349800955f768150440c869fe74955f768150349e7f9560868150440d2700291955f76814f349800955f768150530ca6002557dda054110391800956047dda05411060027c7dda05bd50441800a36558b5a0440d26a468d9fdf768150349c00956157dda05400a6
  | 6, 1, 2 => 0x286855f7665504418000027c8c1a0440d250025d955f7680d2185800955a0440d2184286002557ddbf541393498009562f54110348446002557dda0540e61bd800955f769d50440d269fe557dda0440d20f9c0099e5589a15681506002556816c440d20a18007dda0540d20800f600255899f7761a0349800955f7681755411060025589a15681504ed800955f768150260076
  | 6, 1, 3 => 0x2557dda02607b185800955f75b110348446a3655855a0541101edc00839f7681504400f6002557dda063950441a557dda05a5504407b7002557dda054110371a557ddaa68150440d27955f76815d54110349c00956107dda054110600274955f7680ca185800955f7681503484b600279955f7799103498007dda0545103480b6002557dda0541272a980000255821a05413b5
  | 6, 1, 4 => 0xa367f7dde668110349c009563e7dd50440d260028690199541103498007dda0541102600f600000a164154110349400a15a054110348286002697dda054110349800955f768150440ca6002558b6267dda034980095550348440a0206002867dddf6651034980095626855a0348616002557dd10348611118009564164d504409869c6557dde668150349c00955f771150440d26
  | 6, 1, 5 => 0x2557dda05a91034980099df768150440c760027c95630681103498009561354110348446002557dda0540d21c9800955f76817854110600255855a0541103098009da557dda0540d26956267dda0540d2129c00956267dde1540d260028d9fe306811034980097655855f768150600274955f7681503398009561568150440286002867dddd5411034980095626855a0665506
  | 6, 1, 6 => 0x25589a15835a0541a557dda0540d21ec0a7002557ddc054110349a8d9fe4168150440d279fe74955f76814c349c00955f76a950348736002557ddd8725a0349800a15f7541103484460028da1a4154110349800955f76811c348616955f776d50440d21edc00955f768177440d260025589a1568150419800a46557dda0540ca6001f7681503e8d203d8009563b7dda0540d26
  | 6, 1, 7 => 0x955f768150440e01ede5589a157dda05407b7002556811018428079800955f76cd503e0d260025554110260440a1800956156d1a05411069fe74955f7799a0349c00955f77a5a0541106002557ddbf540d21ed800956306814e440d26002557ddd0540f4261800002557ddb35ed1050025577da0440d20a1800955f76c950440d26002558b6217dda0349800956157dd50440446
  | 6, 1, 8 => 0x2557dd57440d20f9800955f7681593487b60025590150440d2111800956307d1a0440d260025592226855a0541800955f768150348206002557dda0540f8349800955f76d9a05407b6001fa68150440d2035800955f777d103484460027c7dda0440d2185a8d9fe558c1a0440d27002557dda054135349800a19f754110348466002859564154110349800955fd7dda0440d26
  | 6, 1, 9 => 0x26d955f768150349800955f76cd50440986002558a626855a0541a55809f768150440d270027f7dda062949349800955f77096c440bc6002557ddb5681504418009560e7dda0541106002557ddc6540f4349800a420d7dda054110600274955f7680981858009d1f7681503480a6002557dda0541101c1a8695648855f7541107955f7799a057510349c009d1f768150418d26
  | 6, 1, 10 => 0x1f068150440d2009a557dda057510348717002558bda05d550441a74955f7681503287b7002557dde659510349800955f768136348616002557dda0540d2169a557dda054110348697002557dda0540d2061800955f7681504409860028da1a156815044180095626540fd348446002557dda0541341ed8009f2157dda0541106002557ddc2440bc185800955f7681504eca56
  | 6, 1, 11 => 0x291955f768150261a5589a15681503487b700255855a054110311a557dda0541103484d70025568150440d217d800955f76bd50440d26001f768150418d201d800955f7681503e8d269aa557dda054110349e557dda0541103487a700255811f768110185a7f95630899f7680d27956427dda054110349c00955f7681605411060028d7c1a0540d21eda7d955f768150440d27
  | 6, 1, 12 => 0x255821a0540d21ed800a36556815044019600255821a05413b2a9a557dda057150440d27002557dde068110349800955a0540f1348286002557dda05d5101858007dda0540d203c0e60025589a1554110111800955f7681500801e6a367f855f768150441e7f955f76cd50440d2700274955f76fd5034980095630899a050cd260025568150440d2045800a46557cda0540d26
  | 6, 1, 13 => 0x25588df768150349800956267dda05a550600255899a0540d2081800955f668150440d26a4255921f768150441c0095625855a0541106955f768150440e3349c009d2557dda054099600274955f76d9a05418009d25d7dda0540d260025587df768150349a5589a157dda05401779fe557dda054110349c00955f7681504c0d2600255855f7681504d9a8d955f76fd50440d27
  | 6, 1, 14 => 0x2558ee2f68150349a919fe557dda0540d2700255681503e4d20a180099e557dda05dd106002557dde64f910261800955a0541143482069fa55899f768150349c00955a06295034828600255855a05407b1d9a55922157dde65411079fe74956157dda0541c009564668150440d26a3655905e654110349c00a365589a15681506002557dd503c4d2111800955f768110370616
  | 6, 1, 15 => 0x2557dde64f8fa3498009d2557dda054134600255855a0440610a1a7f955f768188440d27001f768186540d203da7c7dda0541103487b7002558f9f7440d21858007dda0440981840f600226681503482803d800955f768110328616002557dda0440d213d800955a054110348a46a3655855a0541103a9c007dda0541393480f60027f955f778510349800a0e557dda0540d26
  | 6, 2, 0 => 0x2267dd503484403d800a36747c1a0540d2600255899f776d503498009fdf778549440d26002557dda05411015d800956267dda0540196002557dd50440d22dd800955f770950440cd6002677dda0440c7185800955f7681502a8696956157ddaa68150441c009fe267dda0524d26956157dda057550441c00955f7540f934844600255855a0440c2185800955f762950348446
  | 6, 2, 1 => 0x2558fa157dd50441a7f955f7681504401e7956417dde65ed10349c0099e1368150440c76002557dda057950441a557dda0541103487d7a367f855a054110349c00956157dd1018444600215681504400f035800955f768150440ce6002558b9f768110349a7f955f76816f5411079aa557dde668110349e557dda056d50440d27002557dda063150349800975f768150348076
  | 6, 2, 2 => 0x25590593540d21ed8009e1f768150440d2600255761a0440d20a1800955f7681503483d60025589a15741a0541800955f76817b440c06000009d255851a054167f955f76814c440d27956487dda05ed50441c00955f77096c5411060025584da05dd10349800955a0634ea34828600255899c76815034980095615681504d8d2695645855f768150441e557ddc2541102f07b7
  | 6, 2, 3 => 0x286899f766550349800956416d99354110600255855f7681774418007dda05413b2a80f600255809a0540d20a18009d1f768150348816002558f1f768147349800955a0540fd348176002557dda034861081a7f955f7799a0440d27002558560468150441a557dda0541363487b7002749560868150349800955f7681503480e6a3655855e668150441c007ddbf541103480f6
  | 6, 2, 4 => 0x2559059e541103498007ddb6681504400f60027f8bda0541103498009562f681504409860000089a156815003d4009d2557dd9f540d26002557dda0540d20c9a557dda0541103907b700255821a05411031d800955f7634ea348446002557dda0541100e9a8d9560868150440d27002747dda0418d2185800955f7705a0541106955f768150440e21edc007dda0540d21ec0f6
  | 6, 2, 5 => 0xa3655855a0541102d5c00955f7681503bcd26955f768175541101ede7499e55855f768150700255809f7540d2111a7f955f76f1a05411079fe557dde670910349c00955f7541102bc446002558fdf7541103498009560e7dda044061600286955f76f1504418009563c89a15681506956007dda054110349c009fdf768174440d26002557dda056950349800955f776110348446
  | 6, 2, 6 => 0x2557dde652110349800956266815034819600255899a0540d20a1800955f768150410d2600255855f7681500818009561568150440176955f769d50440d21edc00955f7681504e4d26001f768150440d2011800991f768150440d26002677ddbb681504418009562d68110348286002557dda05b1102618009b9f768150440d26975f768150440d21dde557dde768150440d27
  | 6, 2, 7 => 0x2558c226855a0541a7f9562f68150440d270025589a156815003d800955f7440ed348446002558b5f7440d2111800955f7709503e4bc6956157dde66817b441c007dda0541344400f6002919d255855a05418007dda0541103480660025578550440d20a1800955f768186540d2600274855f768150419800955a0540980a020600255540d21ec440a1800955f768110260616
  | 6, 2, 8 => 0x255821a05ed50441800955f76818d3488b600255885a0540d20a1800955f768150440516002557ddd0540d2221a558f9f7541103487b7002557dda0540d2001800a15f76815044098600255855a054110035a557dda0541103287b7002557dda054121261800956267dd503484460025584da054110261a55856027dda0541107002557dda059950441800955f7680fa348616
  | 6, 2, 9 => 0x2557dda06297554180095608681503a8d26002557ddbf5411034980095615681504c91060025589df7681503498009563076d43440d269fe557dda05410e349c00955f76cd503487b6002749564164d50349a7d956157dda05411070027f7dda0440d218d80095615681504409d6956157dda0541101a5e8c955f767550440d2798e55855f768150441e7f955f76816c440d27
  | 6, 2, 10 => 0x2557dda0540d21ed800956397dda051910600255849f768150441800955f7681504ecaa6002747dda0540d203d800956217dd503484460020868150440d203d800956157dda0540fa6002867ddcd66550349800956447dda05411069aa55855f768150441e7f956117dda0541107002557dda05411f4418009562b7dde6440d26955f768177440d21edc00955f76811e348586
  | 6, 2, 11 => 0x255899a0540280798000025589a15681505002687dda054110349800955a050d1034813600255901a054110261800955f76817b2d47b69fe5584da054110349c000028690150440d25001f7681503481703d800a35f468150440d26002557dda06196f541800955c96815034828600255821c268150441800a363d68150440d26001f768150440c7021800955f777da0440986
  | 6, 2, 12 => 0x2557ddc9540d2111800955f76e550440d260028a7dda054110349a557dda0540d21ec207955f768150440e5349e869fe747dda0540d27002557dda05410b349800955f7681735411069fe55855f768150441c009f2267dda0540d260028d8b5a054110349800955f768159440d260025589a15681503d1a859fdf768150440d27002557dda054110265800955f76d9a0541106
  | 6, 2, 13 => 0x2557dda054134441a7f955f777da0440d27a06557dda054110349c00a1a557dddf440d2600000a363e54110349400955f76815044050695643855f768150441c00955f777150440d269fe55905f779910349c00681503482803c0a600265955f77095044180095626681503f49869d1f768150418d21edc009d255540d2110286002557dda054117349800955cd68150348286
  | 6, 2, 14 => 0x955f779969441400956267dda053cd26002558e626855a05418007dd503484403c0a6002557ddd168150441800955f76816f5407b60028d7c1a054110349a8d9fe267dda0540d2700255899f7709502f1a8d9fdf76817b440d27002557ddcd540d2111a7f9564068150440d270028695640541103498007dda0540d203c0760025580df768150441a55839f7681504407b7
  | 6, 2, 15 => 0x9561468150441400a468d7c1a0540d260024164d50440d203d8009563050d103484469fe617dda054110349c0095626811f76815060025589a15681505258007dda03487b1840f6002557dda063d50349800955f75411b440d2600274955f76cd5034980099e0d7dda0541106002557dda054120261800955f7681501ec1e60025592e26855a0541800955f77993e3487b6
  | 6, 3, 0 => 0x2557dda0540d205d800956267dda05d5506956317dda054110349c00955a0541102f428600274955f76817b2d58009f23068150440d26002557dda0541183498009d2557dda0540d26002557dda05413b3118009560868150440d2600255905d554110349a8d955f76cd50440d270025568169541100a1800a36558f950440d269fe74955f76817b349e557dda0540fa3487b7
  | 6, 3, 1 => 0x28d95615541101118007dda052510348056002557ddbc681501ed80095626680d2184286002557dd6954110111800955f768150348ad6002557dde650110349a7f956157dde6681107002557dda04e4d2185800955f7681503484c6002557dd9f54110349800955f778575541106955f76a5a054110349c00955f7681503c4986002558e9f7681503498009560768150440d26
  | 6, 3, 2 => 0x291955f767d5034980095613681504e4d2600288955f768150349800955a0541100a0196001f7741503d0d203d800955f77a1a05411060027f68149440d20a1a55899f76a9a0540d27002558a5f7681502a9a55899f76815d540d2700257955f768150349800955f768186348616002557dda0440d2149800855f7681501ec0f69d25d7dda0540d21edc009561568150440766
  | 6, 3, 3 => 0x255899a0541344418009f23068143440d2600255899f76815032980095626855a0540446002558fa2d7dd10349800956267dcd2184446002556815034828029800955f7681503e49860025568150440c2065800955a0541103481b600150440d21102803d800956266815026094600267955f76fd50441800955f76818a5409860025576d50440d20a18007dd9954110348036
  | 6, 3, 4 => 0x9ee557dda054110349c0095626855a0540196002557dd504404406580095626855a054028600255855f7681504118009562f681503487b699e55921f768150441e7f955f7681503c4d270027f7dd49440d21118009d2557dda0540d16002557dda0540d201d800956157dda05413960029195615681504418009563e899f7540d26002267dda05409803d800955f7765a0440d26
  | 6, 3, 5 => 0x28d9560e68150441a557ddd06a950440d2700255809a0540d205d80095615755a054110600274955f77993e349800955f7540d21100a600267899f76815031d800955f76815041cd26a1a74955f779950349c0095626855a0540c26002557dda0541100d9a557dda0541103487f700255855f768186541800955f76cd7b54110600274955f76816f5418009562668150348846
  | 6, 3, 6 => 0x2557dda03487b185a7f955f76818a540d270025568150440d707980095626855f7540446002557dda04ecaa185800955f76a1a0540d26002747dda03486103da557dda06355d440d270028666550440d20a180095626855a0540aa60025568150440d2075800955f76e1a0541106002557dda05b0d21ed800956267dda05dcd26002557ddbf440d21858009d2557dda05401e6
  | 6, 3, 7 => 0x955f768150440d20c5c007dda0541103480f6002557dda0634ea261800971f7681103486060028e955f768150349800955f76d9a04406160025584dbf54110349a74955f7681503483070000095626855a0185400955f7681504b1106002559059354110349a7f955f7681503e4d27002558fa217dd50349800955a054113348286001f76cd50440d203da8d955f7681504401e7
  | 6, 3, 8 => 0x2557dda05b9504418007dda065150440d2600255809f768150261800955f7681504b5106002557dda061550349800956157ddbf541106002557dda0540d2239a8d9d255855a0540d270025589e157dda0541800a35a0541103482a6001f76817b440b503d80095613681503487b60027f7dda053910349a7f955f768150440cc7002557ddd868110261a7f955f7709a05ed107
  | 6, 3, 9 => 0x2557dda03a8d2129800955f7681503d8d260027c7dddb54110349800956157dda05407b6002557dda0540f03498009d255681503282860025b7dd50440d210da81955f76816c440d27a428d9561568150441c009d2157dda05400f6956017dda054110349c009765568150348286002857dda0540d21ed8009d2557ddbc681506002557dd50440d81118007dda0541103500f6
  | 6, 3, 10 => 0x25554110348440a1800955f768150458d2695626809f768150349e557dda0541103986f7002557ddd0540f434980095626839f7681506002557dda04d110185800955a0540981ec286002557dd5654110349800a19f767950440d26002558a5f768150311800a15f76d9a0541106002917dda0540d203da55899f768152540d27a3655855a05411031dc009562d839f7681106
  | 6, 3, 11 => 0x255901a0540d21eda55899f76815034869700255899f368150349800956267dda0540986002749562f68150349a7f955f7761a0440d27002557dddf680d21eda8d95615681505391070028d7c1a0440d21858009d2557dd50328446955f7681504e4d21ede557dda0541103484b7002558b5f768110261800976557dd50348446002557ddc55411034980095608681504ed106
  | 6, 3, 12 => 0x274955f76816c349a6a956267dda0540d270027f955f768175441a558e5f7709a0541107002558860e7dda0541a8d9562f68150440d27002557dd1b440d21858007dda05bd504400f600255855f777150441800956268555034844600255899a054132349800955f77419c540d26002799d1f768150349800955f778550440986955f768186540d21edc00955f7540981ec446
  | 6, 3, 13 => 0x962557dda054110349c00955a0541102b0286002557dde6540f93498009d2557dda0348616955f7681504d8d21adc00955f7541103483460025589a20855a05418009560868110348616002557dda05411d3498007dda0541100780f60025589a15681503118007dda0541113480f6002557dda05413b3298007dda054144440d26002558a9a0541103498007dde64f9103480f6
  | 6, 3, 14 => 0x2557dde254110349800955a054110348146002557dde67097b441a7f955f76817b440d27955f76a950440d21cdc00955f76817b440a26a3655855a05ed50441e7f9562d7dda0440d27002557ddb35ed102d5800955f754110348256002557dda03486105d800956217dda0540986002557ddb354110349800a36157c1a05411060025568150440b60a1a8d955f76817a541107
  | 6, 3, 15 => 0x2557ddc868150349800955f76817b440b56002558c1a0440d2199800955f76815f541106001f97dda0540d203da7f955f778550440d27955f76fd50440d21ede557dda0541103486e7002749561368150349800955f779910348686002557dda054110349a557dda0541103487c70027c68150440d20a1a7f956267dda0540d270027f7dda05d549441800955f7699103485b6
  | 6, 4, 0 => 0x25589a15681501eda8d95615709a054110700274881f768150349800955f7725a0540986001f76f1a05411003d800956457dd50440d2600274956157dda054180095615821a0541106a365584da054110349c00955f7709504409f6002557dda05411035180095550440440a01e6002557dda059d504418007dda054110348656002859d1f768150349a55859f768150440d27
  | 6, 4, 1 => 0x2557dda05412834980095626855a0540bc600255855f268150441800955c2541102f0286002557dda03486101da7f956217dda0540d2700255899a0541343f5a557dda0565103487b7002557dda0440d2055800955f77099654110600255855f76815005da557ddb6681504407b7002749561468150329800a46557dda0540d2600274955a0540980a18009f1f754110348446
  | 6, 4, 2 => 0x255809a0540d21d98008bda0541103480f69fe557ddbe68150441c00955a054136348286002557ddd268150349800956287dda0540d2600274955f754098111800955f76817b440cb600288a15f7681503498009d255901a0540d26002557dded68150349800955f7735a0540986a3655855a054110401c00955f7681503b0d2600274955f777da0349800955f768150440396
  | 6, 4, 3 => 0x2557dde64f9103498009564164d10348616002557dda0540d209da557dda0619503484c7956157dda054110205e7f955f7725a0540d27956307dde670910349c00a360d68150440d2600255811a054110065800955f76816f54110600255811a0541100a1a557dda0541344407b7002558ae2668150349800955f7681503486a6002557dda0541103458007dda05409803c0a6
  | 6, 4, 4 => 0x1f7681103486103d800955a05d55044028600291955f768150345800955f7709a05b11069564e7dda054110349e8d7c1a0541103487b7002558c1a050d10261800955f772950440d260025568150440d6349800955f754136348446002557dda0541100798007dda05b1103480f6002557dda054111349800956157dda05400760025568150440c80a1800956157ddd9681106
  | 6, 4, 5 => 0x2557ddae54110349a557dda054110398c77002859059354110349800955f76817b501106002557dda0540d20f1800985f768150440c76955f768150440d20c1c00955f76816c3c0d269fe557ddcd68150349e7f956267dde6680d2700255811f754110111800955f768177440aa69d2557dda0540e6349c00955f7681503486b6001a0540d20a02003da557dda0540f9348867
  | 6, 4, 6 => 0x2557dda0541101b1a557dda05411037cd270027495626855a0541800955f76f1a0541106002557ddd03d0d2185a8d9561568150440d270028d9fe1568150441a74955f7681503487b79560868150440d21edc00956418559354110600255855a0540d205d800955f75d550440446002557e5f768150349a8f9560868150440d270021368150440d203d800956157dda01ec616
  | 6, 4, 7 => 0x255899f7680981858009563e54110348286001a0541102602803d80095626855a0540176002557dda061d10349a55855f7775a0541107002557dde653510349800955a054110328286002557dda05c150349800955f7695a0440d26002557dda054126441a557dda0541103487870000095615681504d940097df768150440d26002157dda05411003d8009551034861110286
  | 6, 4, 8 => 0x25568177440d20a1800955f754110328446002557dd503d0d20c1800955f7761a03487b6a3655829a054110349c007dddf681103480f60026768150440c70a18009fdf7681494409860027f8bdf768110349a7f99e557dda05ed107a3655921a054110349e55855f768150440777a468d9561568150349e557ddc368150440d2795615681504407b1d9c009d1f7681504dcd26
  | 6, 4, 9 => 0x25585550440c2111a8d9561568150440027002557ddad541102498009561554110110286002557ddd86d9a0441800955f76811d348616002557dda054098029a8d9fe55855a0541107002558bda054110349a7f955f768169541107001f7541102604403d8009d25583df7681506956397dde668110349c00901a0541103480f600255855f7741503d1800955f776d50440986
  | 6, 4, 10 => 0x2557dda05410e349800955f768110348616002557dd50440d2175800a1a5589a1568150600255815a05411034980000255899a0540195a36749563068150349c00955f75dd10348446002557dda05e950441800955f76816c440d26002557dda05410234980096655855a0541106955f76817b54110399c00956307dddb440d26002677dd50440c7111800955f76cd10348616
  | 6, 4, 11 => 0x274955f7681503318009d255855f7680616002749561468150441a7f955f776d50440d27002557ddc25b110349a8d955f7681503e4d270027468150418d20a1800a19f76655044098600255845f7681504418009562d7dda03487b6002557ddd668150349800955a0540d20a0206002557dd50440d9349a7f955f768164440d2700255899f76fd50349800899a0540fd3480f6
  | 6, 4, 12 => 0x2857dda054110349800955f768150484d26002557dd5034844081a61955f76817b54110700255839a0541100a1800a46557dda034861600255899f76d9a05418009561368150440d2600255855f76cd50441a7f955f7681503480a7002557dde1540d21ed8009de557dda0540ca60025968150440d2099800955f768163440d26955f7709a054110399c00955f76817b52d106
  | 6, 4, 13 => 0x95616855f768150441e8d9561568150519107002557dda0541102c1800955a054110260286955f76815a54110349e557dda0541103487e7986557dda0540ea349e7f9bdf768150440d2700226855a05411003d800956157dda0541106955f768150440d20c9c00955f76ada05411069fe5589a157dda0541c009d1f7541063484460025589a15681503a9a7f956157dda05ed107
  | 6, 4, 14 => 0x2557dda05bd10185800955f779998440d2600291956157dda05418009d2557ddd8680d2600255899f7681504d1800955f768150348216002557dda05411a349800955a05411034842600255916157dd50441a8d9561584da054110700255839f75411011180095626855a0541436002557edf7541103498009d2557dda0540d360025d955f7681502618009561468150440ca6
  | 6, 4, 15 => 0x2557ddc2681503c5800a36267c1a0540d2600255681500a020079800955f7681101841e6002558a2136815034980095626855a0540986002557dd5044098111800a362d7dda0440d2600255901a054110349800a362d7c1a0440d26001f7681503c4d203d800955a054110348ae600291881f768150349800955a0540fa348286002557dde65a550441800955f777da0440d26
  | 6, 5, 0 => 0x2747dda06255034980095615681504d8c26955f76817c54110349c00955f768169540ef60025589a15799a0541800955f7779a0540d26002557ddc96d9a0541800955f754110348936001f768550440d2031800955f7540fa3484469fe557dda0440d2089c00956306818650cd26002557dda05ed503e5a8da19f770950440d27002557dda0540d21d1a8d99e55855a0541107
  | 6, 5, 1 => 0x274955f778550349a7f955f768183440d270028d885f068150349a557fdf768150440d27955f768150440e6349c00955f76815044035600255855f77993e44180095626821a0540d26002557dda0540d301d8007dda0540f93480f60028d8560d6815044180095626681503f4d26002749562d7dda0349800955f7681503488d69fe74955f768150329c007dda0629503480f6
  | 6, 5, 2 => 0x955f768150440d21edc009f1f7681504409860025589a15681502d5a8d955f778550440d27002557dd3e440d20ad800955f77b9a0540d26a3e557dda054110349e55922397dda054110700255899f767d50349800956266815035cd26955f7681504e4d21a9c00855f7681101840f69d2557dda0540d2129c00955f76f1a04406169fe5589a1568150349e557ddb3541103487b7
  | 6, 5, 3 => 0x9d255855f7681501ede8d95615835a0541107002557dda05f9503498009561768150440d2600285905a054110349800a4655855a0540d26002557dda0540d222580095626681504d0d26955f76818a540d212dc0095630681433487b60025589a1568150441a557dda054110348797002557dda054120349a557dda05ed102d47b7002557dda05411007da55855f768150440307
  | 6, 5, 4 => 0x1f7761a0440d203d800a465589a156815069fe557dda05ecf1349c007dda0634ea3480f6002557dda0541392a9800955f7681504a4d26002557dda058910349a91955f7681503487b7002557dd50464d20ed800955f776d86540d26002558bda0440d21858009564176193440d26002556815354110349800956087dda05413b600255855a0541144418009f2307dda0440d26
  | 6, 5, 5 => 0x285905f754110349a7f9f1f768150440d27a36559221568150441c00955f76cda05ed106002557dda05ecf12d5800955a055110348226002027dda0540d203d8009560f7dda05411060028d95615681501ed800955f76f5a0540d2600255855a054110009800955f7681695407b6002679561368150441800955f7681503c4d26002557dda0540d21d58007dda0540d22ac0f6
  | 6, 5, 6 => 0x255889f76815034980095615681504401e6a1a557ddc25ed50441e55855f77b1a0541107002558be1568150441800681503487b0a00f695639855f7799a0441c00955f7691a0440d26a367f8c1f768110349c00956406f1a054110600255921f765950441800955a0348610a0206002557dda05413626180095626855a0540616002557dddf6f1a0441800955f768110378546
  | 6, 5, 7 => 0x2557dda05407b0658009fdf7681493487b6955f7681504407b079c008b5f7681103480f6002839f1f7681503498009561368110348616002557dda0540f9349a557dde64f9103487b7002559062664d50349a8d9563068150440d2700255899a0540d2251800955f76818a540d26955f768150440e1349c0099df768177440c76002557dda0540f4329a557dda05bd504407b7
  | 6, 5, 8 => 0x2557dda054110331800956157dda0440616001f778550440d203d800a26557dd9c540d26002868f5f754110349800955f76fd50440aa6001f7540d21ec4403d800955f776d503487b6955f768150440d21b5c00a15f768110348616002267dda0540d203d800956247dda0540d26002557dd50440bc0cd800956157dda05b110600255855f768150409800955f768181440d26
  | 6, 5, 9 => 0x255821a05413b349800955a0619503482869fe557dda054136349e6d955f76817b540d27002557dda0440b0185800955a044098184286002558d5f768150441800955f76819c540ca6002557dda060910349a91a36558c1a0540d2700255855a054028081800a35f568150440d2600271955f7681503498009d1f768150418ca600255681504e4d20a1a7f9d2558c1f7680d27
  | 6, 5, 10 => 0x285855f768150441800955f7681614408f600255901a0440d218580095626540d2110286955f76f1a0541101edc00885f7681503480f6002557dd504e4d2111a557dda0541103484c70025585613681504418009563e839f7541106002557ddac68150441800955f768171440d26002557dda0541101558009d2558c1a050cd26002557dda0540e01eda75955f768150440d27
  | 6, 5, 11 => 0x2557ddd868110349a557dda056150440d27002557dde6680f13498009563e7dd504409869fe557dda05d550441c00955f76818d3a8d2600255899a061150349800955f768190540d26002557dd86540d21118009564c7dda0440d26002867dd99540d21eda7f955f768150440cf70025568d50440d2091800955f768150440d36002557dd1026061111a557dda05413b440e67
  | 6, 5, 12 => 0x2557dda05dd102618009564a7dda0540d26002557dda0440d20bd8007ddc9681503480f6002556fd50440d20a1800955f774da0540d2600255879f7681503498007dda0540eb3480f600255809f76815034980095626855a064d506002557dda0541102bd800955f768150454d2600255905c964d50349800a36749561568150600274955f768169541800955f768150348ab6
  | 6, 5, 13 => 0x25589a156815051da55809f768150348207002557dda0574d21c5800956267ddb3540d26002557ddb35ed10349800956387dda0541106a36558c1e668110349e8b955f768150440d2700255681503487b0a180095640855a054110600255681504ecaa0a18009d1a0540d20a00f69562f68150440d21edc00955f76815034885600255855f777da044180095626680fd348616
  | 6, 5, 14 => 0x955f7735a0540d20c5c00955f76818d530d26001f7735a0540d203da7f9d2677dda0540d2700263955f76817b441a7f9563e7dd50440d279fe55899f76817b349e8d955f768150348017002557dda0440ed3498009562d7dda0440d2600274955f768150065a557dda05b1103487b79fe557dda054110329c009fe747dda0524d26002556d9a0541100a1800a362c68150440d26
  | 6, 5, 15 => 0x25589a1568110185800955f778550440d26002557dda0440b5139800956267dda05ecb560027c7dda061950349800955f7681502602069aa557dda0540f4349c00955f7540d21ec44600255901df68110349800956267dda0540d26002557dd504ecaa111a8d9563968150440d27002747dd503484403d80095619855a0541106955f76a1a054110349c009d2557dddb540d26
  | 6, 6, 0 => 0x23068143440d203d800955a0541344402869561368150440d21edc009fdf7775a0440d269fe557ddc054110349e7f955f768177440d27956157dda054110399c00956268560868150600255899a054100349800955f76d950440446002747dda0541062618000025589a155404450025589a156819754180095626855a0540fd6a36557dde554110349e557dda0541103484a7
  | 6, 6, 1 => 0x2557dda05410d349800955f754134440446002558d9f768110349a55855f7681504407b7002558bda062950349800955f7680f1348616002869d1f766550349800955f76c550440d2600255885f768150349800955f7681504401c6002557dda0540e3349a857dda0541103487b7002557dd5045cd2111800956156816d541106001f768150448d2029a73956157dda0541107
  | 6, 6, 2 => 0x955f777da0440d21edc009f1f7681503487b600255899f76816f541a557dde66a950440d2796a557dda054110349c0095626809a0540d26002557dda0540eb3498009d2657dda0540d260028d855a05411003d800956267dda0540d16002557ddbe681504418007dda05a5504400f6002557dda05413b401a61956157dda054110700255681501ec28079a7f955f768150348207
  | 6, 6, 3 => 0x2557dda0590ea349800956157dda0540f160025568150440d2255800955f77991039cd2600255899f768150079a7f9560e7dda054110700274955a0540d20a1800955f7680f93486169564068150440d21edc00956267dde64f8d26001f7681503d4d203d800955f7725a0540d26002557dda0628d2185a7a955f768150440d27002557dda0540fa261800a35f054110348446
  | 6, 6, 4 => 0x2557dd50460d21118009d2557dd503484460025582150440d21118009d255851f7681506001f7681504401903d800955f768179440d26956267dda0540d20c1c00955f7735a0540d26002557dda054122231800955f7681103489060025568150348ad0a1800955f768150491106002557dda056d50349800955a0540d20a0176002677dda05411026d800899f7680d21840f6
  | 6, 6, 5 => 0x9fe557dda0540fa349e8d95626855a0540d279fe558c1f768110349c00956157dda0540f96002557dd503484405da8d95630855a05411070029095626855a0541800956157dda0629506001f7681503480f029a55899a0540fd3487b7002557dd50440d20b9800955f7709502f07b600257955a0540d20a1800955f768176540d26001f776d50440d203d800956417ddd8440d26
  | 6, 6, 6 => 0x2557dda0540e41ed8009561c68150440d2600255681503482801d800956047dda05407b6002558c1a050d10349800955f7681503887b6002557f150440d210580089a157dda05400f6002557dda0541393298007dda05411034848600255899f76f1a0541800a19f76ed50440d26002557dda05410534980095626855a0540c76002557ddda54110349800955f76817b519106
  | 6, 6, 7 => 0x25d7dda0540d21dda7f955f668150440d2700284955f76814c3498009d255681500a01e6002557dda05d5501ed800955f7681774e4d26956157dda05411005dc00956027dda0348616002556815041cd20a1800955f7541103482c695626855a0541101edc00956007dda0540d26002677dda05413931d800955f7681103482360025591df768150441800956388bda0541106
  | 6, 6, 8 => 0x25589a15681504f9a557dda0541103488279aa557dda0540d22a9c009562f78550440d2600255680d21ec610a18009f2747dda0540d260028d9561568150441800955f7798f43a8d26002557dda05a55044180000255855a0540175002557ddea68110349800955f769d503487b6002558be2668150349a7f956237dda0540d27002557dd503484401d800955f7681103482d6
  | 6, 6, 9 => 0x2557dd5554110349800955f7681103484069560268150440d21d9c00955f7681503ecd26002557dda05411014d800956267dda05b0d2600255855f7761a04418009559354110348106955f7681503c4d21edc00955f7681503d4d26a3655855a054110341c00955f768150440bd600255855f76818d3a9a6f955f7681503a8d279fa557dda054110349c00a15f7761a0440d26
  | 6, 6, 10 => 0x2557dde1440d2185800956297dda0541006002557dcd21ec611118009d1f7681503280f600286901a054110349800a468d95615681506002557dda0540d200580099a55855a054110600255899f7680d218580095615809f76815060025589a156817b541800955f87dda0540d260025d7dda0540d203d8009d255851a0540d26955f768150440d21a9c0068150440d20a00f6
  | 6, 6, 11 => 0x99df76fd50440c76002557dda054110065a909d2557dda0540d27002557ddb0540f4349800955f754110348126002557dda060cea3498009d2557dda0540976002558f9f7540d21ed8009fdf768149440d26001f7681502607b03da8ba15f768150440d27002558c1a05bd43441800955f7681503287b6
  | 7, 0, 0 => 0x255905f779950440d270000095626855f7681506a36557dda054110348c78002557ddf0681503487b7002557dda050d10348617a428d955f768150440d2800000955f7681503480a6002557dda054110348637002557ddc2681503487b7000007dd50440d21100f600274955f768150348c77002557dda054140440d27001f768150440fd3480f700000955f776d50440d2600286956157dda054110700267955f768150440987
  | 7, 0, 1 => 0xa19f766550440d26002557dda0541224409879fe557dda05413b440d280027f955f768149440d27a36557dda05414e440d28002557dda0541103486f700255855f768150440ea799e55905f768150440d28002557dda0440d22606179d2557dda0541103487b8002557dda0635503487b7002557dda054110260967002557dddf68150440d27002558c1a0541103482870025568150440d20a00f70025e955f768150440d27
  | 7, 0, 2 => 0x25589a207dda0540d2700274955f76817b540d2700255899f768150348c47002557dda0440de348617002557dda054138440d27002557dda054110418987002557dd50440d2110387002557dde66811034861700274955f7681504f8d27002557dda064d50440d27002558c1f75411034844700255855f76815050d107002557dd50440d21100f7002557dda0541103486079fe67955f768150440d28002557dda066550440987
  | 7, 0, 3 => 0x2557dda05413b348aa7002557dda0440d22d46179fe557dda066550440d28001f768150440d203c0b700286955f766550440d270025568150440f4348287000009d2557dda0540ca6a36557dda05ed50440d28002557dda054147440d2700000976557dda0540d2600000955a0541103482860028d7ddf068150440d2700255809f7681503487b7002557dda0541103485e70026f955f768150440d2700255855f768150440987
  | 7, 0, 4 => 0x9fe557dda054110418d2800274955f77c1a0540d2700255821f768150440d27002557ddb668150440d27001f768150440d231c0f70025568150440d20a0207001f7685a0541103480f70000095626855a0540d2600000955f754110348446002557dda065d50440d27002557dda05414b440d27002557dda0541103f4d2700274955f7709a0540d2700000955f7681502607b600255855f7799a0541107a1a557dda0541103487b8
  | 7, 0, 5 => 0x2557ddf268150440d2700255855f768150440b5700255905f7681503487b7955f768150440ea3487b8002557dda0440d218458700274955f76818d540d27002557dda05412e440d27002557dda05411035cd27002557dda054110348b279fe55855f768150440d2800255899f7681503487b7002557dda0541103482b7a36557ddc268150440d28002557dda054110348b97002557dd50440f434844700265955f768150440d27
  | 7, 0, 6 => 0x2557dd5052510348447002557dda054110348c67001f76817b541103480f7002557dda054127440d27002557dda064950440d2700255905a064d50440d27955f768150440d22607b8000009f1f768150440d26001f7681504f9103480f700255681505251034828700000955a0541100a01e6955f76815050d103487b8002557dda054134440d27002557dda0541103f0d270027f955f7681503487b700255899f768150348bc7
  | 7, 0, 7 => 0x28d9fdf768150440d2700255899a0541103f4d27002557dda054110348bb7001f7709a0541103480f70028d955f76815044098700000955f770950440bc600255905f764d50440d2700290955f768150440d27002557dda054110348947002557dda0541103480b7000009d2557dda0540986955f7799a0541103487b8002557dda054110348687002557dda058550440d2700255855f768150440617002557ddc26817b541107
  | 7, 0, 8 => 0x2557ddba68150440d27001f76818d541103480f7955f768150440d21ec76800274956417dda0540d27955f768150440d22d47b8002557dda0635503a8d2700255899f768150348177002557dda054123440d270025568150440d211028700000955f7681504d8d26001f77c1a0541103480f700274956267dda0540d270027c955f768150440d27002557ddd0681503d0d27002557dda054110348c77002557dda168150440d27
  | 7, 0, 9 => 0x2557dd50440d21102870025593df768150440d27a367f955f768150440d2800000955f7681755411060025568150440d22a828700267955f7681503487b7002557dda05413b3487b70027f9d2557dda0540d27002557dda064d103486170025568150440d2308287002557dda368150440d27002557dda05414e440d27002557dda0440d2184607955f768150440d21ec71800000956047dda0541106002557ddd868150440d27
  | 7, 0, 10 => 0x2557dd50440d22a8447002557ddaa68150440d27002558b5f768150440d27002557dda057550440d27002857dda064d50440d27002557ddb368150440d2700259955f768150440d2700000955a0440d2184286002557dda061150440d27002557dd50440d2308447002557dda05413e440d27002557dda0440d21845e7a36557dda054110348028002557ddf468150440d27002558f5f768150440d27956307ddc268150440d28
  | 7, 0, 11 => 0x9563e7dd50440d26000007dda0541102600f600000955f768150440ca6002557dda0665503487b700000955f7440d2184446002557dda0440fd348617002557dda064550440d27002849d2557dda0540d27955f768150440d21ec618002557dda05412a440d2700286956267dda0540d27002557dda054110348a87002557dda05ed50440d2700255855f768193541107002557ddd068150440987002557dda0541103c4d27
  | 7, 0, 12 => 0x2557ddc668150440d27002557dda0541103488c79fe557ddd068150440d2800255855f7681503487b700000955f768177440d26002267dda0541103480f7002557ddf068150440d27002557dda05414d440d2700255899f7681503a8d270000099df768150440c76002557dda0541063487b7000009561568150440c26002557dda0541103e4d27002557ddc268150440d27002557dda062950440d27000009561568150440286
  | 7, 0, 13 => 0x2557dde66813e440d2700255899f768150348987002558c1f7681504409870027f7dda0541103480f70027499e557dda0540d27002557dda0541102600f7002557dda05412b440d2700274955f7681504ecd27002557dda063550440d27002417dda0541103480f7002557dda054110400d27002557dda668150440d2700255899f76815050cd2700000956157dd5044044600255855f768150440fd7002557dda05d550525107
  | 7, 0, 14 => 0x255809f768150440d270025568150440d20a0267000009560e7dda0541106002557dda0541103ccd27002557dda054136348c2700255899f7799a0540d27955f768193541103487b8002557dde66817b440d27002557dda0635103a8d27000009d1f768150418d26002557ddcc68150440d2700267955f768150440c77a3667955f768150440d2800000955f768150348206955f768150440d21ec6f8002557dda062d50440d27
  | 7, 0, 15 => 0x2557dda0541103d0987002557dda05ed10348b57002557dda065950440d27002557dda0541103486970025d955f7681503487b700000955f76815044098600263955f768150440d270025568150440d21ec287002557dd50440d21103e7002557dda0440d231c6179fe558c1f768150440d289fe557dda0541103480f800274955f768199540d27002557dda0541103489f7002557dda054110428d2700292955f768150440d27
  | 7, 1, 0 => 0x2557dda054114440d27a3655855f768150440d28002557dda0541103488f700290956157dda054110700267955f76817b541107002557dd50440d21ec447955f768150440fd3487b800255899f768150440d2700000955f7681503e8d2600274956157dda0540d270026a955f768150440d270025584da054110348c770025568150440d22f028700255899f768150348b5700274955f768150418d27002558c1a054143440d27
  | 7, 1, 1 => 0x287955f768150440d2700267955f7709a054110700255885f768150440d270028d955f7681503487b79fe557dda0541103d0d28002557dda054110348027002677dda0541103480f70027f955f768150440d27002557dda04f910348617001f7681504ed103480f700291956267dda0540d27002557dd50440d22f0447002557dda066150440d27002557dda05411043cd2700255905f768150440d2700255855f768150440c77
  | 7, 1, 2 => 0x2557ddc968150440d2700284955f768150440d2700255855f7681504f9107002557dda054110348a67002557dda0541103481e70027f7dda054149440d27002557dda054149440987002558bdf768150440d27002557ddbb68150440d27002557dda059150440d27002557ddd468150440d27002557dda05bd50440d27002557dda05411034843700255899f768150348617002557dda0541103482a7002557dda05ed10348617
  | 7, 1, 3 => 0x2557ddbc68150440d27002557dda054146440d27002557dda054110348037002557dda063510348617002557ddcd68150440d27002557dda668110348617001f768150441063480f7002557dda0540f4348aa7002557ddd868193440d27002557dda0540d20a0207002557ddf06811034861700255855f76817b54110700274955a054110348287001f768199541103480f79fe557dda067550440d28002557ddc268110348617
  | 7, 1, 4 => 0x2557dde6541103d0d27002557dda05413b440d27000007dda0540d21ec0f600255855f77c1a0541107002557dda054110348b470027f955f7799a0440d27002557dda054110260447002557dddb54143440d2700255855f7709a0541107955f768150440d231c7b8001f768150440d203c0a70025584df768150440d27002557ddd0681503487b7002157dda0541103480f79fe557dda054149440d2800274955f754110348447
  | 7, 1, 5 => 0x255901f768150440d27002779d2557dda0540d27002557dda054110368d27002557dda0541102a8987002557dda0540d21ec77700286955a054110348287002557dda05411040cd27002557dda054110348227002557dda05411030898700255855f76818d54110700255899f768193540d2700255855f768150441007002557dd50440d21104170028d9d2557dda0540d2700267955f768150440d27002557dda054110260287
  | 7, 1, 6 => 0x25568150440ea348287002557dda054122440d2700255865f768150440d27002557dda0540d21ec0f7955f76a9a0541103487b8955f76815d541103487b800000955f768186540d269fe557dda054110348448002557dda060d50440d2700286955f75411034844700255899f76815051cd2700000955f768110260616000009562668150348286002557dda054110348967955f7681504f9103487b800000955f7681504e4d26
  | 7, 1, 7 => 0x255905f768110348617002557dda054110418d279fe557dda054110348aa8002556815050d10348287002557dda0541103483b700000956267dd5034844600255899f768197540d2700255899f7681503f4d2700255899f7681103486179fe557dda054110348c28002557dda054110430d2700293955f768150440d27002557dda066550440d279fe557dda054110348288955f76817b541103487b8002558c1f7681503487b7
  | 7, 1, 8 => 0x955f77c1a0541103487b800000955f76fd50440d26002557dda05ed503c4d270025568150440d22602870027f955f768110348617002557dda0541103480a700255855f768196541107002557dda05b550440d27955f7709a0541103487b8002557ddc968193540d2700255855f768150440d2700255835f768150440d270025c955f768150440d2700255831f768150440d2700274955f7741a0540d27002557dd50440ea348447
  | 7, 1, 9 => 0x2557dd50440d22604470028d7dda0541103480f7002557dda0540f43487b7000000025589a1568150500255799a05411034828700255921f768150440d27955f76818d541103487b8002557dda0540d21ec73700000955f7681503487b6002557dda054141440d2700000955f7681504ecaa60025589a157dda0541107002557ddad68150440987000009d1f7681503480f6002557f1f754110348447002557dd5050d10348447
  | 7, 1, 10 => 0x2557ddc2681503e4d2700000955f7681504d1106002557dda05411034888700274956307dda0540d27002557dd57541103484470025568150440d22d428700274955f7681503480f7002557dda0541103488b7002556815454110348287002557dde654110348447002558a5f768150440d270027f956157dda0541107002557dda05411034854700255829f768150440d2700000955f76d9a054110600255906157dda0541107
  | 7, 1, 11 => 0x25589a1568150440d27001f7741a0541103480f7002557dda0541493487b7002557dda0541102607b7002557dd50440d22d4447001f768150449103480f7002557ddbc681995411079fe557dda05411034805800255899f768150348c7700000a35f068150440d2600274955f768150440ca7956417dda054110348108a36558c1f768150440d280025d955f768150440d27956027dda0541103487b80027c7dda054143440d27
  | 7, 1, 12 => 0x2557dda05411026092700000955f76815034817600274955f7681503d0d27956417dda0541103487b80025568150440d2184287000009d2557dda0540d26000009560868150440d2600255855f768150519107002557dd5046510348447956267dda0541103487b800267955f76811034861700272955f768150440d270025b955f768150440d27002557dda0541102f0987002557dda04ed10348617002557dda054110348a97
  | 7, 1, 13 => 0x9fe557dda054110348bc8002557dda0541103484e700277955f768150440d2700255899f76817b540d2700267956157dda0541107002557dda0541103c8d27002557dd50440d218444700255855f7681504ed107002557dda054131440d27a36557dda054110348d08002557dda05411039cd279fe557dda0541103487b800255899f7681504f8d270028d955f768150440d270028d955f068150440d27a1a557dda05ed50440d28
  | 7, 1, 14 => 0x2557dda054110348a77002557dda04410634861700000955f768150348076002557dda054110348c17002557dda0540d21ec287002307dda0541103480f7002557dda054110348817002557dda054110348bf7002557dde168150440d27002557dda0540d21ec447002557dda060150440d2700274955f76819c540d2700255811f76815044098700291a36557dda0540d2700266955f768150440d27002557dda066510348617
  | 7, 1, 15 => 0x2557ddd068150440d27002557dda054110348b3700274955f768150524d2700255855f76819954110700255899f77c1a0540d27002557dda054112440d27002557dda0540d22a87b700274955f768150440987002558b5f77c1a0440d2700255899f7709a0540d2700255855f768110348617955f7709a054110348338002557dda0541103482470025c955f768110348617002557dda0540d23087b7002557dda05dd50440d27
  | 7, 2, 0 => 0x2557dddd68150440d2700255885f77c1a0540d27002557dda0540f43a8d2700255901a066550440d27000007dda0541103480f6002557dda0440d2184547002557dddf68199440d27002558560d7dda0541107955f76818d541103484a8002557dda054136440d2700255855f768150441067000009564164d50440d2600255681935411034828700255899f76818d540d27a36557dda054149440d2800000955f7680d21ec616
  | 7, 2, 1 => 0x28d9564168150440d27001f768150440d203c09700000956157dda05407b699e557dda0541103487b8002557dda054110348777a0a7f955f768150440d28002557dda054110348a57955f7681504ed103487b8002557dd93541103484479fe74955f768150440d28001fa7dda0541103480f7955f7709a054110348988002558f1f768150440d27002557dda054110348667001f768150440f43480f7002557f9f768150440d27
  | 7, 2, 2 => 0x2557dda05411034838700274955f768150348c27002558a6157dda054110700000956267dda0540986002558c1f768150440d27002557dda054110348467002557dda0541103480f700274955f7681503482870000095550440d2110286002557dda0541103480870025568150440fd348287002557ddcb68150440d2700274955f76815034844700000955f7741503d0d2600286955f76815044098700255922157dda0541107
  | 7, 2, 3 => 0x2557dda05411031caa7000009d2557dda0348616002557dda054142440d27a36557dda054110348aa8a1a7f955f768150440d28001f768150525103480f7955f7741a054110348308002557dda05a5504f9107955f768199541103487b8002557dda0541103a898700274955f768150348aa700255821a054110348aa7002557dd50440fd348447a36557dda0541103482880025568150440d7348287002557dda05413d440d27
  | 7, 2, 4 => 0x255875f768150440d27002557dda0541103d0d2700000955f76817b440b56002557dda05411034873700000955f768150440d26002558c1f768143440d270027f956267dda0540d270027f955f76817b440d27956157dda0541103487b80028d955f768110348617002557dda0540e63487b700255906267dda0540d2700000955f76cd50440d26955f768150441063487b89aa557dda0541103a8d28002557dda054143440987
  | 7, 2, 5 => 0x2557dda0541103a4d27002747dda054110418d27002557dda0540d22f07b70028d956157dda05411079fe557dda054143440d28002557dda05411034820700000a46557dda0540d26002557dde668150440987002557dda054110348097002557ddef68150440d27000009d255855f7681506002557ddf568150440d27002557e9f768150440d279fe557dda0541103a8d28002557dda054110348d07002557dda054110348497
  | 7, 2, 6 => 0x955f76816f541106002557dda0540ea348aa7002557ddd068110348617002558e5f768150440d27002557dda0541102d4987001f768150440d23080f7001f768150440d20a00f79fe557dda054110348988002557dda067550440d27002557dda05ed50440aa7002557dde6681503e8d270025568150440d231c287002558c1f7799a0440d27002557dda067150440d27001f768150440d21100f7002557dddb68150440d27
  | 7, 2, 7 => 0x2557dda0541103e8d27002557f9f768110348617000007dda0440d21840f6002867dda066550440d27002557ddce68150440d27002557ddc268150440aa7002557dda054149440d2700000955f7681504401e600000955f77993e440d26976557dda0541103487b89fe557dde668150440d2800286955f779950440d270025568da054110348287001f768150440d22a80f70025592df768150440d27002557dd50440d231c447
  | 7, 2, 8 => 0x2557dda0541102606170028d9561568150440d2700274955f7681503487b7002557dda05a550440d27002556817b541103482879fe557dda054110348b58a327f955f768150440d2800267956267dda0540d27002557dda05f550440d2700255855f7741a054110700259955a05411034828700255899f7681504ecd27002557dda054110348307002558b1f768150440d27002557ddc768150440d2700255681504f910348287
  | 7, 2, 9 => 0x9fe557dda054110348cb8002557c1a05411034828700255899f768199540d27002557dda05411e440d27002557dda05411034844700255709a054110348287002557dd7b54110348447002558c1f768110348617002557dda0440d21840f700274955f768150348bc7a36557dda0541103487b800000855f7681504400f600000955f76f1a0541106002557dd504f910348447002899d2557dda0540d27002557dda054110424d27
  | 7, 2, 10 => 0x2557ddf054110348447002558c2157dda0541107002557dda054110348aa700255855f7681504400f7002557dda06195050cd2700255899f768150418d27002557ddc254110348447002556818d541103482879fe557dda054110348618002557dda054110348c27002557ddec68150440d27000009562f68150440d26a1a55855f768150440d2899e557dda054110348988002557dda054110348197002557dda054110348287
  | 7, 2, 11 => 0xa15f768150440d26002557dda0540ea3487b700279955f768150440d27000009561368150440d26002557dda064d50440987955f7741a0541103487b8002557dda0440f4348617002557dd8d5411034844700000955a0540d20a0206002557dda054110348c0700000955f768110348616002557ddb468150440d2700286955f7681503487b70025e955f7681504409870025589a157dda0540d2700000955f76816c440d26
  | 7, 2, 12 => 0x2557ddcd68199540d27002557ddc268150440bc700274955f768150348ca70028da19f768150440d27002557dda05413c440d27955f768150440d21ec778001f768150440d22f00f7002558bda054149440d2700255855f768150440f47002557dda05c950440d2700000955a054110260286002558a6267dda0540d27002557dda0541433487b7002557dda0541100a01e700000956157dda0541106001f768150440d21ec0f7
  | 7, 2, 13 => 0x955f768150440d21ec0f800274955f77cda0540d27002557dda054110348ba700285955f768150440d27002557dda052510348617002557dda061950440d2700000955f754110260446002557dda0541103f4987000009564068150440d2600255899a0541103482879fe557dda064d50440d2800000955f777da0440d26002557dda0540d22607b7956157dde668150440d28002557dda054139440d27002557ddad68150440d27
  | 7, 2, 14 => 0x255905f7541103484470000095626681503f4d26002558e6157dda0541107002557dda05dd10348c770027f955a05411034828700255899f75411034844700255881f768150440d27002869d2557dda0540d27002557dda054110348107002557dde6681503487b7002557dda054110348057002557dda054110348c4700255905a054110348287956307dda0541103487b800274955f768150348077002556815045110348287
  | 7, 2, 15 => 0x2557dda05413b440aa7002747dda0541103480f7002557dda0540d21ec717002557dda0540d21ec7670028d956267dda0540d2700274955f7681503a8d27002557dda0540d22d47b70025568150440d20a01e70027f955f7541103484479fe557dda0541103f4d2800255895f768150440d27002557dda05411034826700255855f768150525107001f768150440d203c0c7002557dda054110398d27002557dda0541103483e7
  | 7, 3, 0 => 0x2557dda05855044098700261955f768150440d27002557dda0440d2184287002557dda054110348bc7002558f9f768150440d27955f768150440f43487b80000095626855a0541106002557dda047910348617002557dda0440d218444700274955f76815050cd27a36557dda0541103a8d28002557dd50440d2110437001f768150440d53480f700289955f768150440d27955f768150440d21ec738002557dda0541103487b7
  | 7, 3, 1 => 0x274955f7799a0540d27002558f9f77c150440d2700255855f768150440447002557dda0540d21ec617002557dda05411031c987001f768150440d203c0d7002557ddc254110348bc700274955f768150530d27002557dda05411034892700000955f7681503c4d26002557dda0440d22a8617002557dda054110260947002557dda059550440d27002557dda066d50440d2700274955f768150348987002557dda0440d2308617
  | 7, 3, 2 => 0x255855f768150440aa700000955f7681503e4d260025568150440d20a0227002557dda054137440d270028d9563068150440d2700000955f76818a540d2600255811f768150440d2700267955a054110348287a36557dde668150440d2800255855f768150440c2700255681504ed10348287002867dda0541103480f700255899f7741a0540d27002557dda05411034884700255855f76815044019700255855f768150440287
  | 7, 3, 3 => 0x2557dda054110354d2700282955f768150440d27a36557dda054110348b5800274955f768150440d27001f768150440ea3480f7002557dda05413e440987002558f2267dda0540d2700267955f75411034844700000956157dda04406169fe557dda054110348c7800274955f768150348b57002557dda05d550440d27002557dd504ed1034844700000899f7681503480f6002557dda0541103480c7955f768150525103487b8
  | 7, 3, 4 => 0x1f768150440d22600f7002558c2267dda0540d27002557dda05411034841700255839f77c1a0541107002556815044106348287002557dda054110348ca700000955f76818d3a8d2600255899f7681503480f7002919d2557dda0540d27002557dda0540d21ec6f7002557dda0541103485b7001f76815050d103480f7002557dd50440da348447002556819954110348287002557dda05ed50440987002557dda054110348177
  | 7, 3, 5 => 0x2557dd50440d21103b7002557ddb66819354110700255855a054110348c27956417dda05ed50440d2800000956027dda0540d26002557dda062950524d27002557dda0541103480d700274955f7681503486179fe557dda05413e440d28002557ddc268150440987955f768150440d21ec44800255855a0541103482879fe557ddf468150440d28002557dda064d503487b7002557dd995411034844700000955f7761a0440d26
  | 7, 3, 6 => 0x255855f754110348447002557dda054132440d2700286955f768150440d2700000955a0540d21ec286002557dda067950440d27955f768150440d23087b89fe557dda05ed50440d28001f7799a0541103480f7002557dda0541102608c7002557dd5044106348447002557dda0541103489d7002557dda054110348077002557ddf368150440d27002557ddf068150440987955f768150440d21ec288002677dda054110348c77
  | 7, 3, 7 => 0x1f768150440d22d40f700000955f778550440d26002557dda05b110348bc79fe557ddc268150440d2800000955f7540d21ec44600286955f770950440d27002557dda0540fd3487b7002557dda0440d21ec617001f768151541103480f700000956267dda0540d26002557dda054110348337000009562d7dda0440d26955f768150440d22a87b8002557dda05ed50440b57002557dda063550440987002557dda0541103489b7
  | 7, 3, 8 => 0x2557dda0541103a0d2700255855f7681504407b7002557dda054139348c7700000956217dda0540d26002557dda062550440d27002557f1f768150440d2700255839f768150440d27002557dda054143440d279fe557dda063550440d28002557dda054148440d27002557dda062150440d27002557dda0440d22f06179fe557ddf068150440d28002557dda0541103a8d27002557dda0541103484a700255899f7681503d0d27
  | 7, 3, 9 => 0x2558adf768150440d27002557dda0541102608f700255899f768150524d27000009d25568150348286002557dde668150440d2700255899f76815044098700000955f7725a0540d260025592e267dda0540d27001f768150440d21840f7002557dda05414c440d2700255855f768150440bc7002557dde65413e440d27002557dda054110348987002557ddd0541103d0d27002557dda054134440fd700274955f768193540d27
  | 7, 3, 10 => 0x2557dde670950440d27002557dda054110348a2700000955f7735a0540d260027f955f768150440987002557ddbf54110348c77002557dda05bd5050d107002557ddb354110348b57002557dda054110404d270025b955f7541103484470028d955a054110348287002557dda055d50440d27002557dda054110378d2700255905f768150440987002557dde154149440d279fe557dda054110428d28a4a7f955f768150440d28
  | 7, 3, 11 => 0x2557dda054110348767002557dda0440d21845b70028d955f7541103484470027f956307dda0440d27955f768150440e63487b8002557dda054110348b570028c955f768150440d27002557dda0540d231c7b7000007dda0540d203c0a6002557dde6681103a8d27002557dda054550440d27002557dda055150440d27002557dda054110348c57000009d2557dd5034844600274955f7681503f4d2700274955f768110348617
  | 7, 3, 12 => 0x955f768150440d22f07b800255899f768150348287002557dda05411034858700291955f768150440d27002557ddb068150440d2700255899f768150348447002557dda05d150440d270025568150440d20a024700274956157dda0541107002557dda054119440d279fe55905f768150440d2800286956417dd50440d27000009563068143440d26002557dda054110348cd79fe55899f768150440d28002557dda054110348717
  | 7, 3, 13 => 0x2557ddaa681503487b7002557dda0575503487b700255899f768150348aa7002557ddbf68150440d27002557dda05411034861700286955f76811034861700000a3655855a0541106002557ddd568150440d27002557dda05413e3487b700000955f76816954110600255741a05411034828700255899f768150348c27002557dda05b150440d27001f768193541103480f7002557dda0540d203c0a7002557dda054110348cb7
  | 7, 3, 14 => 0x955f768150440196002557dda0440ea348617955f7681504ed10348698002557dda05413b440987000009fdf768149440d26a127f955f768150440d2800000956267dda0348616002557ddd0541103484470000068150440d20a00f6002557dda05ed503487b7002557dda054110348137
  | 8, 0, 0 => 0x99e557dda054110349e557dda05413b440d279fe557dda054110349e55905f768150440d27956267dda054110349c00955f768150440986955f76818d54110349e557ddf068150440d27955f7709a054110349e557dda05ed50440d27955f7681504f910349e557dda054110348c77002557dd50440d2111a557dda0541103f4d270025568150440d20a1a557dda064d50440d27
  | 8, 0, 1 => 0x955f768150440d2309e557dda054110348287955f768150440d2111e557dda054149440d27955f768150440f4349c00955f768150440d26956307dda054110349e557dda0541103480f7001f768150440d203da557ddd068150440d27a36557dda054110349c009d2557dda0540d26002557dda0540d21eda55855f768150440d27955f76815044106349e557dda066550440d27
  | 8, 0, 2 => 0x955f768150440d2185e557dda054110348b57955f7799a054110349e557dda054110348987955f76815050d10349e557dda0541103a8d2700255899f768150349a86955f768150440d279d2557dda054110349e557dda054110348bc7955f768150440d21edc00956157dda0541106002557dda0440d2185a557dda054110348aa7
  | 9, 0, 0 => 0x955f768150440d26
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
  | 0, 0 => 0x3ffc3e1f100ffffffffff00fff03fe00f00ffffffffff00fff0001fff00000fffffff0000003c1e0e00000fc3e1f1
  | 0, 1 => 0xffffffffff00fff03c1e0e00fff000000000000fffe00000000fc01ff000fc003c1e0e00e38e0381cf001c71fc7e30
  | 0, 2 => 0xf000fc3e1f10f0001c06030fffff03fe00fff000fffffffff00003fe00ffffff0001fffff000fffffffff0000001fff
  | 0, 3 => 0xe38e0381cf00000e0381cfff000ffffff1ff1c71fc7e30ff000fffffffff000ffffff1ff0001fc7e300f03ffc3e1f1
  | 0, 4 => 0xff00003c1e0eff000000000000000fffe00000000fffe00000000fc01ff000000fc01ff0f0fc003c1e0ef000003c1e0e
  | 0, 5 => 0xfffff03fe00ffffff0001ffffffff03fe00ffffff0001ffffffff000000ffffffffffffffffff0000000ff000fffffff
  | 0, 6 => 0xfffff0001e3fff1c71fc7e30ff1c71fc7e30fffff0001fffff1c70001e300f03ffc3e1f10f03ffc3e1f10f03f00001f1
  | 0, 7 => 0xfc01ff0000000001ff0f0fc003c1e0ef0fc003c1e0ef0fc00001e0e00e38e0381cf00e38e0381cf00e3800001cf
  | 0, 8 => 0xffffffe000ffffffffffffff000fffe000fffff0001fffff000000000000fff000000000fff000000000000fc01ff0
  | 0, 9 => 0xfffff03fe00fff1c703c60000f03f003e1f10f03ffc3e1f10f03ffc3e1f10f03f003e001ffffffffffffff0000000000
  | 0, 10 => 0xe3800381cf00e38e0381cf00e38e0381cf00e38003800fff1c703c7e30fffff03c600fff1c71fc7e30ff1c71fc7e30
  | 0, 11 => 0xfff000000000fff000000000000fffe00000000fffe0000000003fe000f0fc003c1e0ef0fc003c1e0ef0fc003c000e
  | 0, 12 => 0x3ffff0ffffffffffffff000000000000ffffc01ff0ffffffffffffff000fc01ff0fffff03fe00fff0000000000
  | 0, 13 => 0x38e0381c10f03f1c3e0310f03f1c061f1ff0071fc7e300f007fc3e1f10f03ffc3e1f10f0071c06030fffff03fffff
  | 0, 14 => 0xf00000000000003f000000000000fc3e1f000038fc3e1c100000fc3e00000038fc381f100000fc001f000038e0381cf
  | 0, 15 => 0xf1ffffffff10fffffffe1ff0fffffc3ffff0f03ffffffff0f03ffc3e1f10f03f00000000f000fc3e0000f000fc001f0
  | 1, 0 => 0xf0fc0fc3fe0eff1fffc3fff1ffffffc3e1ffff03fffffffff003f03c1e0eff03ffc3ffff0fffffffffff0ffc003c1e0e
  | 1, 1 => 0x1c01e30f01c003c1e0ef0fc003c1e0ef01c003c1e00ffffffffe1fff0fc0ffc01feff1fffffe1f1ffffffc3ffff
  | 1, 2 => 0xff1c003c1e00ff000000000000fff0000000001c7000000000000fffe000000001fc6000000001c01ff000000fc01ff0
  | 1, 3 => 0xfffff1fc7fff00e381fc61cfff1c7fffffff001c7e0381cfffffffffffffffe38e0381cfff1ffffffff1ff1c71fc7e30
  | 1, 4 => 0xff1ffffffff1001ff0000000f01f8e3f9fc1fffff1fffe3f000001ffe00000e381c39e3f
  | 1, 5 => 0xe3800001cfffe00ffffffff0e0003c1e0e00e00e0381cf00fc003c1e0e00e00000000e00000000000000e000000000
  | 1, 6 => 0xfffffe001fff00000e0381cf00000e0001c000000000000000000000000000000e0000000fe071c0603e00e38003800f
  | 1, 7 => 0xe00e03800eff1c7e039e3000000e0381cf00000e03800000000000000000000000000000e00e0001ceff1c7e3c61c0
  | 1, 8 => 0xe38e03800000e38e0001c000e38000000effe381fc7e3000e38000000000000000000000000e0381c0
  | 1, 9 => 0xe0381c000e00e03800e00000e03800000e00e0001ce00000e0001c000e00000000e001c71fc7e3000000e0381cf
  | 1, 10 => 0xffe38fffffffff000fffffff00ffffffffff00fffe0381cf00e3ffc3e1ff00e38e0381cf00e38000000e00e380000000
  | 1, 11 => 0xf03ffc3e1f1fffffe3fe1cffffff03fe00f00fffe0381cffffffe3fe00ffffffe039ffffffff0001fff00fffe0381cf
  | 1, 12 => 0xfe3ffc3e1ff0f03ffc3e1f100e3fe0381cf0fe3ffc3e1f100e38fc3e1cf0f03ffc3e1f100e38fc381ff
  | 1, 13 => 0xe00000000e0f03f003fe01000000001ff0f000003c1e0e00fc003c1e0e000000001e00000000000000000000000000
  | 1, 14 => 0xf03f03c01f1f000003c1e0e00fc003c1e0e0000003c000000000000000000000000000000e000001e0e000000001e00
  | 1, 15 => 0xffc0fc3e1f100fc003c1e0e00fc0000000000000000000000e0003c1e0e0000003c1e0000e0003c000e0000003c0000
  | 2, 0 => 0xf000003c1e0ef0000000000000fc003c1e0000fc003c000e00fc003c000000fc00001e0e00fc00001e0000fc0000000e
  | 2, 1 => 0xf0fc00000000f000003c1e00f0e0003c000ef000003c0000f0e000001e0ef00000001e00f0e00000000ef003ffc3e1f1
  | 2, 2 => 0xf0fff03c1e0efffc703c1e3efffff03c1e0ffffc0ffffffffffc003c1e0ef0fffffffffff0fff03c1e0ef0fc003c1e0e
  | 2, 3 => 0xfffc71fc7e30fffff03ffe0ffffc003c1e0ef0fff03c1e0e0000003fe000fffc703c7e0efffff03c1ffffffc003c1e0e
  | 2, 4 => 0xe38e039fcf00e38e0381cf00e38e0381cf00e38e0381cf00000e001fc0fffc71fc7e3efffc003c1e0ef0fc703c1e0e
  | 2, 5 => 0xf0fc003c1e0e00e38e3f81cf00e38e0381cf00e38e0381cf00000e3f8000f0fc0e3c1fcef0fc003c1e0ef0fc003c1e0e
  | 2, 6 => 0xf00000000000f0ff803c1e0ef0fc003c1e0e00ff8e0381cf00e38e0381cf00ff80000000f0fc0e3f9e0ef0fc003c1e0e
  | 2, 7 => 0xffffffc0000f00000fc00000000000000000000000000000f0ff8e3f9fcff0ff803c1e0ef0fc003c1e0ef0e38e0381cf
  | 2, 8 => 0x1e0000000e0001c0ff00003fe00f00ffffffffff00000000000000000000000000000fc01e0000000fc001c0
  | 2, 9 => 0x1e0000000000000000000fc00000000000001e0000000e0001c000fff03fe00f00000000000000000fc00000
  | 2, 10 => 0xffffffc01ffffffff0001ffffffff0001fffff000fffffffff000fffffff0f000fc3fff100ffffffffff00000fc01ff0
  | 2, 11 => 0xff1c71fc7e30ff1c7ffc7e300f03ffc3fff10f000fc01ff00f03ffc3e1f10f03ffc3e1f100000fc3fff00f03ffc3e1f1
  | 2, 12 => 0xe38e0381cf00e38e0381cf00000fc3800000e00fc01ffe00000fc01ff000000fc01ff0ff1c7ffc7ff0ff1c71fc7e30
  | 2, 13 => 0xe38e0381cf00e38e0381cf00e38000000000000fc39ff000000fc01ff000000fc01ff000e38fc381cf00e00000000e
  | 2, 14 => 0xfc01ff000e000001e0e00e38e0381cf00000000000000e38fc381cf00e38fc01ff000000fc01ff000e380001e0e
  | 2, 15 => 0xf0fc003c1e0ef0fc003c1e0e00000ffc00000fe3ffc3ffff00e38fc39fff00e38e0381cf00000fc39ff000e38fc381cf
  | 3, 0 => 0xfc01ff0f0fc003c1e0ef0fc003c1e0e00fc0000000000000ffc1ff000000fc01ff000000fc01ff0f0fc0ffc1e0e
  | 3, 1 => 0xf0ff803c1e0e00ff8e0381cff0fc0ffc1ffef0fc003c1e0ef0000fc01ff0f0fc003c1e0ef0000000000000fc0fc01ff0
  | 3, 2 => 0x3c000000000e038000ff0000001fff00ffffffffff000000000000000000000000f0ff8fff9ffff0fc003c1e0e
  | 3, 3 => 0x3c000000000000000000000fc000000000003c000000000e03800000fff0001fff00000000000000000fc00000
  | 3, 4 => 0xfffe1f0ffffffffe00ffffff03fe00ffffff03fe00fff000fffffffff000fffffff00ffffffffff00000fffe000
  | 3, 5 => 0xfffe00000000fffe000ff1c7ffffe30ff1c71fc7e30ff1c71fc7e300f03ffffe1f10f03ffc3e1f10f03ffc3e1f1
  | 3, 6 => 0xe3803c000e00e38e0381cf00e38e0381cf00e38000000000000fffe1c000000fffe00000000fffe00000e00fffe00e
  | 3, 7 => 0xfffe00000e38fc381cf00e0003c000e00e38e0381cf00000000000000e38fffe00000000fffe00000e38fc381cf
  | 3, 8 => 0xfc0000000000000ffffe0000000fffe00000000fffe0000fe3ffffe1ff00e38fffe1cf00e38e0381cf00000fffe1c0
  | 3, 9 => 0xf0fc003c1e0ef0000fffe000f0fc003c1e0ef0000000000000fc0fffe00000000fffe000f0fc003c1e0ef0fc003c1e0e
  | 3, 10 => 0xfc01ff00000003c1e00000000000000f0ff8fffffcff0fc003c1e0ef0ff803c1e0e00ff8e0381cff0fc0ffffe0e
  | 3, 11 => 0xfc01ff00000003c1e0000000000000000000fffe1c000000fffe00000000fffe00000000fc39ff000000fc01ff0
  | 3, 12 => 0xf03fffffff100000ffffff000000fffe00000000fc01ff000000000000000000fffe1c000000fffe00000000fc39ff0
  | 3, 13 => 0xf0fc0ffffffef0fc003c1e0ef0fc003c1e0e00e38fffffff00000fffe00000000fc01ff000e38e0381cf00e38e0381cf
  | 3, 14 => 0xfff000000000000000000000000000000000000000000000fc0000000000e38000000000000fffffff000000000000
  | 3, 15 => 0xffff1c06030fffff03fe00ffffff03fe00ffffff0001ffffffff0001fff00ffffffffff00fff03c1e0e00ffffc3e1f1
  | 4, 0 => 0xfff000000000fff000000000fff0000000fffff1fc7e30ff1c71fc7e300fffffc3e1f10ffff00000000f03ffc3e1f1
  | 4, 1 => 0xfc0000000e00e38e0381cf00000000000000fffe03800000fff000000000fffe0001c000fff000000000fff000000e
  | 4, 2 => 0xfff00000000fffffc3e1ff00fffe0381cf00fff000000e00fff000000000e38e0381cf00e38e0381cf00ff8e0381cf
  | 4, 3 => 0xfff03c1e0000fff03c000e00fff03c000000fff000000000fff0001e0e00fff000000e00fff0001e0000fff0000000
  | 4, 4 => 0xf0fc003c1e0ef0fff03c1e0ef0fff0000000f0fc003c1e0ef0fc003c1e0ef0ff803c1e0ef0fc003c1e0ef00000000000
  | 4, 5 => 0xfff000000000000fc01ff000000fc01ff000000000000000ffffc0000000fff0000000f0fffe3f9fcff0fff03c1e0e
  | 4, 6 => 0xfff000000000000fc01ff000e38e0381cf00000000000000ffffc381cf00fff000000e0fffffc3fff100ffffc01ff0
  | 4, 7 => 0xfffe00000000fffe000000000000000f0fffffc1ffef0fff03c1e0ef0fc003c1e0e00ffffc39fff00fffe0381cf
  | 4, 8 => 0xfffe0381cf00fff000000000000fffe00000e38e0381cf0000000000000fffffffe1f100ffffffe00000fff0000000
  | 4, 9 => 0xfffffffff000fff000000000000fffe00000000fc01ff0f0fffffffe0ef0fff03c1e0ef0fc003c1e0e00ffffffe1cf
  | 4, 10 => 0xff00003c1e0eff000fc3e1f1ff000000000000ffffffffff00fffe0381cf00000fffe00000000fc01ff0000000000000
  | 4, 11 => 0xff0000000000ff1c71fc7e30ff03ffc3e1f1fffff03fe00ffffff0001fffff0000001ff0ff000fffffffff000fc01ff0
  | 4, 12 => 0xffe38e0381cfffe380000000ff000e038000ff0000000000ff000e0001c0ff0000000000ffe00000000eff0000000000
  | 4, 13 => 0xff00003c0000ff0000000000ffe000001e0eff0000001e00ffe00000000eff0000001e00ff0000000000ff0000000000
  | 4, 14 => 0xffff8e3f9fcfffff803c1e0eff000e001fc0fffc003c1e0efffc0000000efffc00000000ff00003c1e00ffe0003c000e
  | 4, 15 => 0xff000fc01ff0ff0000001e00ff000e0001c0ff0000000000ff000fc01e00ff000fc001c0ff000fc00000ff0000000000
  | 5, 0 => 0xffe38fffe1cfff000fffe000ff0000000000fffc0ffc1ffefffc003c1e0effe38fc39fffff000fc39ff0ff03ffc3fff1
  | 5, 1 => 0xfffff000000effffffc3e1f1fffff0000000ff000ffffff0ff000fc01ff0ff0000000000fffc0ffffe0efffc003c1e0e
  | 5, 2 => 0xffffffffe000ffffffc01ff0fffff03c1e0efffffe0381cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b48120900049225da64600492015a0040024924c8ed6002490000ad20000024c86460000024c8646000000000000
  | 0, 1 => 0x6db6ddaed6006db6ddaed6006db4912890004926dda404002496c80ed2006c025c8e460061860582c6000c30d82c10
  | 0, 2 => 0x7000902412106000100402055492037e00d5500026ec64f55000026c00d332490001bfb3300024c976f33000000136b
  | 0, 3 => 0x11618e0783cf11000a06834f6700096a5521660c31f87c306600036cd6666600016854206600016854200701bd8361b1
  | 0, 4 => 0x77000b6ed76f77000922512944492fffe40444000b6ec40422249fc81ff222000b481762706c027c9e4e7000026c964e
  | 0, 5 => 0xdd924026c00dbb924000136b99db6015a00d99b6d0000adb999240000009776dbfffffff776dbdb379b977000b6ed76f
  | 0, 6 => 0xbb9650001839ee1451685c30aa1c70d83c30aa34d0001af2aa14500018300f02d90241b10b03f48121b10b02d00001b1
  | 0, 7 => 0x222496c81ff2222490001bf2f0b4026c9e4eb0fc025c9e4eb0b400001a4a11a28a0683cf11e3860583cf11a2800003cb
  | 0, 8 => 0xccb6db6ecc94bbfff6ddbfffbbdb66ddb52dbbb6d0001bfbbb924000112988fff491289088b6d000089022249b481ff2
  | 0, 9 => 0xcc596035e004cc18603060000f03f00361b10f03690361210d03f48360910d0360036001ffb6db6edfffff9249225129
  | 0, 10 => 0x11e3800783cf11c30a07834f11e3860782cf11c30007800dee1c70307830dd9a60306009ee1861787420cc1c70f86c10
  | 0, 11 => 0x88fff491289088db6011200044492b7fe404444926ffe40444492037e004f0d8027c964ed0fc027c8e4ed0d80034800c
  | 0, 12 => 0x666db037fbf6ffdb6b7ff76fff9249225129aadb6b593762ddfff6ffeedfddb6d6ea4edbdddb6037e00ddd9240224009
  | 0, 13 => 0x1038c0301810f03718360310f02f18061b16e0071e874300f00798261310e01f58160b00e0071806030fffff037fbff
  | 0, 14 => 0xf02490241210803f48120900601bd8361b00503ad83618104012d83600003039d8301b102009d8001b011038e0783cf
  | 0, 15 => 0xf0ffddb6db10f4bfd97e1b50f27fd836bf30f03ffcfe7f70f03fd8361b10f03fd8361b10f036d8361210f02dd8241b1
  | 1, 0 => 0xb4b52d837a4aaf17fd8379b19f93fd8361b97f03ffeff7ff7803f6edb6de3f03fd8373fb0f6fffdfeff70f6e4b5ecf67
  | 1, 1 => 0x220411c81c30f01c027c9e4ee07c027c9e46e01c00781c00dfdbfdb7e1bdd2d89db481bccf1bfdb361b1bfb7fd837bfb
  | 1, 2 => 0xee1c41785c20ee1041205020887df4912890881c70902810444927fde404440821f86400222491c81ff2222497c81ef2
  | 1, 3 => 0xffbef1f87ffb55aaa1f867cbff1c7bfeff7f991c7a96ab5fee7df7fdfef6ee71c725d2e6ee1df5f97cb0ee1c71f87c30
  | 1, 4 => 0x4002048004002002000242ef1ffdfb7db1881ff4912890e11f8c7b1d81ffdf71fffc3d444921ffe40433c711cf9c3d
  | 1, 5 => 0x11e2820483cf77e00b6ed76f70e0026c964e11e00a06834f10ec025c8e4e10e00204824e10800000000800e000000000
  | 1, 6 => 0xbbb6de001bfb11208e0683cf00208e0003c200000800010000208400008000000e0000001ee07384e27e11e30207824f
  | 1, 7 => 0x10e10e07824eaa555e07983411410e07834f00410e07800400000802000000410401000010e08e0483cecc38ee3063c2
  | 1, 8 => 0x11820802010900e38e07808400e38e0103c210e3860582ce66e3856954a000e38401008000820000000000618e0783c6
  | 1, 9 => 0x11e38e0783cf11e30e07834f11c30e07810d11e28e0683cf11a28e0203cb11e20a06834f118e38da2d1911820a06834f
  | 1, 10 => 0x77e38f6fd7ef77820b6ed76f11efbedfafdf11efbe97abdf11e3be87a3df11e38e0783cf11e38e0783cf11e38c030189
  | 1, 11 => 0xf23ff8363f3ddfbee37e3cfdddb6837e10d99fbee17a3cfdddb6e37e00dbbf7de079bffbbb6d8021bfb99f7de078bdf
  | 1, 12 => 0x24804001fe3ff87e3ff1f83fd8361b919e3fe87a3df0fe3fd8361b115e3af87e3cf0f43ff87e1b513e39f8783ff
  | 1, 13 => 0x10e0024c864e2d27624b7e43222492481ff27024026c9e4e206c025c9e46202402481e42200000001000002400000800
  | 1, 14 => 0x4b4ad27c85b57048027c964e406c027c8e464048027c840440000020000000480010000030e4024c9e4e2064024c9e46
  | 1, 15 => 0x87fc0912492180fc025c8e4680fc0010080080900000000070ec027c9e4e606c027c9e4650e8027c864e4068027c8646
  | 2, 0 => 0xf090026c964ef09000201008e0fc027c9e46d0fc027c8e4ec0fc027c8c04b0fc025c9e4ea0fc02581e4290fc02148a4e
  | 2, 1 => 0xf0fc00301808f0fc027c9e4ef0f8027c964ef0d8027c940cf0f4026c9e4ef0b402681e4af0f00224924ef091b4a13098
  | 2, 2 => 0xf8fed27c9edefafc527c9e7ef9fe427c9e4ff7fc0b7edf6ff7fc0b7edf6ff0fdb6fdbedef0fdb6fdbedef0fc027c9e4e
  | 2, 3 => 0xeefc71f87c30fdff627ffe4ffdfe427ede4ff8ff627dbe4e4449227fe404fcfc627cfe4efbfed27c9ffffbfe427c9f6f
  | 2, 4 => 0x31e78e4f9fcf31e38e0793cf11e78e078bcf11e38e4f87cf20248e481fc2fefc73fcfe7efefc437cde6ef8fc72fcbe5e
  | 2, 5 => 0xf0fd067d9e4e51eb8e7f87cf51e38e2783cf11eb8e1783cf40490e7f8404f0fc8e7c9fcef0fc0a7c9f4ef0fc867c9ece
  | 2, 6 => 0xf19208221109f0ff867d9ecef0fe027c9e4e91ff8e178bcf91f38e0783cf80ff84110880f0fd0e7f9e4ef0fc0a7e9e4e
  | 2, 7 => 0x99924fc8040900000fc80400000009000000000004800000f1ff8e7f9fcff1ff8e7f9fcff1fe0a7e9f4ff1f38e2793cf
  | 2, 8 => 0x202496c81ed200249e800bd2552494a6c89d006db6ddaed600249480089000000000000020240fc81e4200208fc807c2
  | 2, 9 => 0x22249fc81ff222249d8019b022000fc8152022240b481f6222208f0013e222492915b12422000900112000249fc80c90
  | 2, 10 => 0xbbb6dfc81ffbbbb6d9001bfbbbb6d4801bfb77249feedfff77000b6ed76f27249fca5ff3226dbfddbff622249fc81ff2
  | 2, 11 => 0xee3cf5f87cb0ee1c7ff87c302f27ffcb7ff32f26dfca5ff32f03fd8371b10f27fd8369b12625bfcb7ff20f03ffcb65b1
  | 2, 12 => 0x11e38f0783cf11e38e8783cf00410fcf840432e49fcc9ffe32a49fc81ffa22649fcc9ff6ee3cfff87ff2ee1c79f87d30
  | 2, 13 => 0x11e79e878bdf11e38e0783cf00e79481089022659fcf9ff622249fca1ff222659fc91ff211e38fcf87cf11e20b4e874f
  | 2, 14 => 0x33a69fca1ffb33e60b4e9f6f33e38f0793ef33820902112911e79fcf8fdf22e79fc91ff222a69fc81ff230e796cd9ede
  | 2, 15 => 0xf0fc0b7c9e4ef0fc06fc9e4e40480ffc84043fe7ffcfffff33e79fcf9fff33e79f879bff33e79fcf9fff33e38fcf97ef
  | 3, 0 => 0xa2b49fc81ff2f0fc96fc9edef0fc027c9e4e80fc94900890626c9ffc9ff662249fe81ff2226c9fd81ff2f0fc0ffc9e4e
  | 3, 1 => 0xf0ff96fd9ede91ff9e978bdff2fc9ffc9ffef2fc9ffc9ffef2b49fe81ffaf2fc0b7c9f6ef29009201128a2fc9fd81ff2
  | 3, 2 => 0x404926fda40400492e97a00433492491336b006db6ddaed6004924912000000000000000f3ff9fff9ffff3fe0b7e9f6f
  | 3, 3 => 0x44492fffe40444492db3600044000fea440044480b7ec40444410f27c004442499224ad244000922400000492fd92400
  | 3, 4 => 0x4649bfffe5b4dddb6fffe40ddddb6937e00ddddb64b7e00d77492ffff76f77000b6ed76f446dbfffeed644492fffe404
  | 3, 5 => 0x54c92fffe40c44692fffe646ee5d7ffffc34ee1c79fa7c30ee5d75f97c304f4bffffe5b54f03fda361b10f4bfd9361b1
  | 3, 6 => 0x50eba6fda6ce11ebae97a3cf11e38e0783cf00eba49120804469afffe7c644492fffe5044469afffe48454e92fffe64e
  | 3, 7 => 0x55cb2fffe50d55e38fefc7cf55ea0b7ec74f55e38f27c3cf55820922410944ebafffe48444cb2fffe40411ebafdfa7cf
  | 3, 8 => 0x80fd24912800646d2ffffe4664492ffff404446d2fffec045febffffe7ff55ebafffe7cf55ebafb7e3cf55ebafffe7cf
  | 3, 9 => 0xf4fd2ffffe4ef4d92ffff40cf4fc0b7ede4ef49009225008c4fd2fffec04c4d92fffe404f0fd26fdbe4ef0fc027c9e4e
  | 3, 10 => 0x22249fc81ff2606db6fdbed6006db4912890f5ffafffffcff5fe0b7edf4ff0ffa6fdbece91ffae97abcff4fd2ffffe4e
  | 3, 11 => 0x66249fea5ff2666c0b7edf66660009225120446dbfffefd6446dbfffec9444492fffe404226dbfdfbff6226dbfd93ff2
  | 3, 12 => 0x6f6ffffffff7666dbffffff6666dbffffdb4666dbffb7ff2666dbdb379b06669affff7e666492ffff52466659fefdff6
  | 3, 13 => 0xf6fdbffffffef6fc0b7edf6ef0fdb6fdbede77efbfffffff77cb2ffff52d77a69fea5ffb77e38f27d3ef11efbe97abdf
  | 3, 14 => 0x88fff491289088fff491289088db6491200088b6d480089088fe4010080088f3c40100808892424c8646889240000000
  | 3, 15 => 0x8efff59168b0ddfff4b7e89ddddb6037e00dbbfff4913bfbbbb6d0001bfb88fff6ddaed688fff6ddaed688fff4912890
  | 4, 0 => 0x98fff491289888fff695a89488fff6912ad2eefff5f97cb0ee9e71f87c308ffffd9369b18ffffd9369b18f93fd8361b1
  | 4, 1 => 0x99fe4a168b4f99f3ce0783cf99924802010988fffe97a89488fffc93289088fffe912bd288fffc91299098fff695aade
  | 4, 2 => 0x88fff6d92c909fffff97ebff99fffe97abdf99fffe97abdf99fffc93299999fbee97a3cf99f7de878bdf99ffce178bcf
  | 4, 3 => 0xe8fff6fdbed6d8fff6fdaedec8fff6fdac94c8fff4b12890b8fff6ddbede98fff6ddaedea8fff6d93ed2a8fff4913890
  | 4, 4 => 0xf9fe4a7e9f4ff8fff6fdbedef8fff4b13898f8ff66fdbe4ef8fed6fc9edef8ffc67d9ecef8fe427c9e4ef89240201008
  | 4, 5 => 0xaafffd9139b0aaffffd93ff2aab6dfc81ff2aa924900112088ffffd92c9088fffd912890f9fffeffbfdff9fffeffbfdf
  | 4, 6 => 0xbbfffd9339b9bbb6dfca1ffbbbf3cf0793efbb924902112999ffffdfafdf99ffffdfafdfafffffdb7ff3aaffffd93ff2
  | 4, 7 => 0xccffffffec94ccdb6fffe404cc9249224000fafffffdbffefafffffdbffefafe4b7c9f6ebbffffdfbfffbbffff97bbff
  | 4, 8 => 0xddffffb7ebdfddfffdb36999dddb6fffe50dddf3cf27c3cfdd9249224109cfffffffedb5ccffffffec94ccfffdb36890
  | 4, 9 => 0xeefffffffff6eefffdb379b0eedb6ffff524eeb6dfea5ff2fcfffffffedefcfffffffedefcfe4b7ede4eddffffffefdf
  | 4, 10 => 0xff924b6ed76fff9249225129ff9249225129ffffffffffffffffffb7fbffffdb6ffff52dffb6dfea5ffbff9249225129
  | 4, 11 => 0xffb24b22536bff9e79fa7d39ff93fda371b9ffdb6937f12dffb6d9225bfbffb6d9225bfbff924b6ed76fff924b6a576b
  | 4, 12 => 0xfff3cf27d3effff3cd2351a9ffd34f27d12dffd34d235129ffb2cf2253ebffb2cd2251a9fff24b26d36fffd24b26d12d
  | 4, 13 => 0xffda4b7ed52dffda49325129fff64b6edf6ffff64b6edf6ffff24b6ed76fffb64b6a5f6bffb649225929ff924b6a5529
  | 4, 14 => 0xffffcf7fdfefffffcf7fdfefffb6cf6a5febfffe4b7edf6ffffe4b36db6ffffe49325929fffe4b7edf6ffffa4b7ed76f
  | 4, 15 => 0xffb6dfea5ffbffb6dfea5ffbffb6dfa25bfbffb6dda259b9ffb64fea5f6bffb2cfea57ebff924fea5529ff924da25129
  | 5, 0 => 0xfffbeffff7efffdb6ffff52dffdb6db37129fffedffedffffffedffedffffff7dfefdffffff7dfefdfffffb7ffeb7ffb
  | 5, 1 => 0xffffffb7fbfffffffdb379b9fffffdb379b9fffffffffffffffffffb7ffbfffffdb379b9ffff6fffff6fffff6fffff6f
  | 5, 2 => 0xfffffffffdbdfffffffb7ffbffffffffffffffffffb7fbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 660 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 660 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 12 648 = true)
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
private theorem wjoin_624_660 : ∀ i, 624 ≤ i → i < 660 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_660 : ∀ i, 576 ≤ i → i < 660 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_660
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_660 : ∀ i, 384 ≤ i → i < 660 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_660
private theorem wjoin_0_660 : ∀ i, 0 ≤ i → i < 660 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_660
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 660 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_660 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 660 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 13 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := z4_b0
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
private theorem z5_c13 : span (Z 5) 6 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 422 → Z 5 i = true := span_ok z5_c13
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 422 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 422 → Z 5 i = true := range_split z5_m1_2 z5_m0_6
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 422 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 422 → Z 5 i = true := z5_m3_0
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
private theorem z6_c53 : span (Z 6) 29 1696 = true := by decide +kernel
private theorem z6_b53 : ∀ i, 1696 ≤ i → i < 1725 → Z 6 i = true := span_ok z6_c53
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
private theorem z6_m0_26 : ∀ i, 1664 ≤ i → i < 1725 → Z 6 i = true := range_split z6_b52 z6_b53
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1725 → Z 6 i = true := range_split z6_m1_12 z6_m0_26
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1725 → Z 6 i = true := range_split z6_m3_2 z6_m2_6
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1725 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1725 → Z 6 i = true := z6_m5_0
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
private theorem z7_c31 : span (Z 7) 11 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1003 → Z 7 i = true := span_ok z7_c31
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
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1003 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1003 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1003 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1003 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1003 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 1003 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744052233717888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744052233717888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744052233717888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112259__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (32 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112259__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744052233717888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744052233717888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112259__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112259__k11

theorem PEqualNP.Outside.V_meta_112259__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463149779957083233370112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112259__k11.Seven.upper, PEqualNP.Outside.V_meta_112259__k11.Seven.lower⟩
