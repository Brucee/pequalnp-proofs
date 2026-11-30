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

namespace PEqualNP.Outside.V_meta_114029__k11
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
def goal_63 : Nat := 0xfffffff0eeeaec00fffffff0eeeaec00fffffff0eeeaec00fffffff0eeeaec00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (2, 10), (3, 11), (3, 19), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 10), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (12, 13), (12, 14), (12, 44), (16, 17), (16, 48), (18, 19), (18, 22), (18, 26), (18, 50), (20, 21), (20, 22), (20, 52), (24, 25), (24, 26), (24, 56), (28, 29), (28, 30), (28, 60), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 12, 12, 12, 16, 16, 18, 18, 18, 18, 20, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [17, 10, 11, 19, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 10, 40, 11, 13, 25, 41, 13, 14, 44, 17, 48, 19, 22, 26, 50, 21, 22, 52, 25, 26, 56, 29, 30, 60, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [38521681481000, 7774480379926, 10016166843917, 30816508449034, 30936801552432, 38603285858856, 19911620233750, 19941651253770, 7817311359249, 30936769238576, 7735823962381, 7816992590384, 30907055082024, 7817143585320, 7847210391076, 7817428797974, 30816693458445, 10046048308490, 30936803053860, 30816978668045, 10046048307752, 9926257288209, 38513275187240, 19821425922326, 7816994097686, 7735825674253, 30936952542756, 19941652046858, 10046231162920, 7735539534349, 38603318168086, 7847207907364, 38603320200484, 19941651255600, 30936769236264, 7816992598038, 7817145094413]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 225
  | 6 => 1316
  | 7 => 900
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4ff42fdf0782f24e5637c4de53c5c5d976b4daf531e387a3cb087ce3980232922f63824
  | 5, 0 => 0x4469100c43f2dc1b431ea82c423defec41f423ac41240d3e4114d89f40acdd033e400e993a0212f7399302c33802f0e63784475636a810bf3420319733d2aea032db85ac32741b31301c40b82ee1974c2d3d23c02a3f2c572803402827d74021271dae90270ec7b223df0e8b22ebc410225419d7210111c11fcacef91f44884e1f139f521ea18cbb1aaf805118263ccc17c741fd179d87441558fb6c1462e118146277a4131023e812b6d5f211c2a689116d01a70fdfbf430fb098780f94bb550e3702290df8297b0bc84622098012db054bdea20524cb040300865902d548cf0285a7ea0208b0e30190dafc015767e900f7345d00e6b2760065d7f80025200a
  | 5, 1 => 0x90b630928e37b3d08c569e9c8bce25ef87d5c36a868aded1828600cd81b9278d80ae2d03806037cf802c6a7e7e0612dc7c7b6bcc7b95da347a71dbd777abfcaf778a990276c66b177659f05b7600540b75287c7073bd4a6d72cc0c6870a6b8ff70334684700d18096fceaa236bfb59316a084fd469125f24690bb01d680c21bf67b24b23679dbd3c6753abc566c422b2660e617463341c1362531cc86122c9a95fd9e9c25f9af85e5e56b7345d181ba15bd4a5a75980e3ff57ecdd6e57bccbeb55814d82546db47e52d94765515079bc50d8cf01507ffc4b4fe0b0b34f9b4db44f29cdb14b5936a548ea7d8248be8aa54770f2ed46c1857d4563cc51454ea1a4
  | 5, 2 => 0xde2c3144dd48f911dc6e1da9daa3d906d769ce4bd6bde892d62162aad5fa42bad5e5f376d5e291d1d2e49aafd23f55f8d209a95acfcf1620ce9cc65bcd9e2dcfcd1258f1c88e4fd3c6ec7371c57520c2c53f153ac50eb80fc4a36d62c45106bcc39995afc36f84a2c3158424c284bf09c244bc1dc1c6d95ec0e147c6c09d1b16c011f5a8bf7ff776be72e73fbdeb2073bd02a643ba6f542cb963c9e5b5c97788b5847601b5088364b0b68054af500badaf482bafadda1b95ad3223c7ab732be0aab00eeba9d00edfa905a175a870de54a84ab352a785c907a5415381a21c18f39f50d3879eb739ec9baa36099644dc60956ff55d950188339344e3ad9244add2
  | 5, 3 => 0xfecd5d75fd68dc4efd288082fcf3676ffcbe428afbeb2ff2fa3df938f9757ccff7ceec56f5fdc2ecf5127161f3ec0399f312622ff2f2f485f2f2dc26f293082af1ef14a6f13f15fdf0b6834bf0531d3befe1fd8aee842306ebbef9e8eb094e67ea2b5407ea13a31ee727e803e48fc11ee1528627e0e58669e09fe3e7e070bd1cdfa2964a
  | 6, 0 => 0xbed97cd0bb5193e0b38ebe60b3298160adc82990a92bfd90a7240570a1ee8aa09d1bac3098ce866094735c209447f51093cf1d708e47bb5088fc13e0885285a087edc3e0854beec084de90c084b23b00846951a084693b507beb4b107a51b5907317183071e494006fc084b06aa428206a973f706563d05055c00da05518964050458f2049ba3aa0496347f048fdbd9045dd3cc045b059c0429a5a404250de5041ed5b403e3b57903ce0a4503b6595c032c26c102b1f7500286b54f02620266025e508401f6967501d1a7a201cfc98501bb34810170127f01658f9f015e878b00d31b4700d2cec2009da5a0008406df006e7ed50052a1b2003c3fae00151d28
  | 6, 1 => 0x167d50aa15dd518d15c7d8c5153d1232153c516f1501900414b67c2e144353ac14390a691426d7f9141710ed140ebc74139bfebd1388ab8e1373141c135011bc131023e81300680312e4520812948a1e128eb8f4128d22c3128c73671252992811647fb01158060310e1b16d10db8f9d10ce1ec310b44504108d6dfb107ccc2b105afeac10583fa8103ea618102913a90fdfbf430fce385e0f3e842d0f1d4f220ee4c90c0eb90e770ea682bf0e696beb0e62efad0e5f270a0e3db8130e38b01a0e19d7be0dff27980de3c6b80ddef9b40dd920b80da72ba50d8980780d24a9ba0d17f10f0cee109c0ce0e7820cb26ec30c8aade10c4e1af20c3f18220c303144
  | 6, 2 => 0x209e212c20929613208757682080c8032079e931203d63f7201d58f42012dee12001fb171fd1521d1f5043851f2117ee1f1208151f01a0ae1eac8e6b1e647e261e2da6641e2b10ba1e19c6431df8574c1de9dcf51dc621271dc13c901d9b67cf1d9998ed1d96888e1d5b138f1d35b1b81d26423b1d25fe9b1d25ea6d1ca390a31c37c9811bdcedd71bcc48671bc627961bc53cee1bc500281afd12b41aea0eee1a30478719801457195d11de195ba19d18ff53d018fae46918f7901a18a57000189f1aee18739f7318206c8b1801d73117febdff17ccae0f17a4fc3a177c84401768039c17616bc0174baffd172a9f5216f2b71316c82cb91692fa0816827204
  | 6, 3 => 0x2d15b2c82c6fcbe02c1706cb2c06c3442be3f8892bc607db2ba593ef2b2d316e2add4adb2a7002102a5da1ce2a348fdd29faa0ef29e98c4a29b13d06297655692953f1dc293ab39029136dc029122fd028ea49a228a600a228787444287524372852dd6a2841f54c280a073a27bc766a27855f70276dae87271c0af926b68635264d853d264576d025ef2e3425d1c9d725939c47255d20cc254d64432512cf27241d190b2418bf8f24031d0023e1773223c3623923844d182332018e22ed074d22d9837f22c31707227d76022261a0852251ff68224712a0220256a921b5ccde21635158215529a2213410be2122149e211e794c20f4f61620ee334f20d1bd89
  | 6, 4 => 0x3823fe85381b167137f3088337866f11377f6bda372947ae370d76eb36ba137536a75b3736a66a16363250b43629ec0a361317c83600bce335f0aea235bd609135a90238355c5a493543c088353ea5f8351d819b34c590fd348f7f2d3460a2d134477e9434343c2533cd5b8233bb875633a554dc339ae0f8339aa85d337fee773334e2be333277b333292e0733232184331d4d4f330d652f32d7000632367de43223c904321213ce31e1f39b3198182a316bb4ff316ac360315a4b083123e9c130cf848730cbe07c30b6a67530a56afb306914e63058c065302d05d02fbfa9252fbb95322f7d3f242f085c782e672da42e61a2d32e5ce8c32df5eb342d7c113b
  | 6, 5 => 0x45c0774645af99cc45963613455665ca454a8f0c444ca6ac4444bb3744270e364400deb943d4f3af43a44fc64319c2e04239853341f6af7241eccbc241d0b38c419f0a7f417e354b413de2a8411f39114114ea4140e4399240de6abc40cf7f424069bbff405039564022c6b93fc061a43fa6ae2d3fa33fce3f6dc2573f658c073f4d2ac13f48cc143f446f073f349da03ecf576d3e2197f13e1787fc3dc1e23a3d0964093ca2acba3c9b23ae3c998df33c8c293b3bbd1b223b87cfc43b1828e53ae911df3ae7d0a73ae393553ad007833aa20b103a89413439d94ba639761b0f3974e3e6393106fe3900bc4838c5fb86389259c7388b2fbb3882791f38752823
  | 6, 6 => 0x5415a57f53d9e84552e5fe1d52d9476552c2bfe95290449e52163a0151fb89b951d9883e51d53b5d51aa1af1518c985250cd2aad4fe0b0b34fb1818e4fb10c654fa8ae874f7b00dd4f4d4ca74edf59054ed27bb44ea3ff434e6a39784e11a42f4dd581524d793c804d5425494d4ed8184ce105324cbe595b4c7515574c41a5474c341d964c0777b84bf13adc4bed4eb54b558ce54b4823bb4b32ea604aef72714ae52d904a5d6e934a3c0acd4a2417a449d4a19249d3340549bb831c497971f74974297e490a157348dc2ce348d5c2c74884d02b4866a60f4827a5e4481a46ba47e56b6647abf32c475c17ea473e91e646d93eaa46919bc846073f5145ecefed
  | 6, 7 => 0x5ee1a3815e875e815df0df425deb3b935d9f470c5d9d2f0e5d73752c5d06d9565d017bdb5c89eaf45c8091a95c76ef205c72eb225c1c1f025bbfac375b8cab0a5b6021595abdb0d15aba925b5a9fccc95a7fbe6f5a7c800d5a6ee2675a6d8e545a4a35135a064da759deb6dd59daff7259d783b5598f40cb5948ee2a59417320592ec8b7592e0344592bda1e5918e547591381dd59041b8858c3bd3f585ba3995843f2b0581edb6c5810537057fe87b157e4acff57da19725782090f5770157456b2438e569dbf215694a4925691abf856301aa3560e10b755b4877655b13bb6556673e855418241550abdec54d31b0054a71777548d40e6545d2aa35448f617
  | 6, 8 => 0x6b7366416b61244d6b50fa1b6b11d6936afa25aa6adfeef66aafcc266a937e0a6a5b304c69fd30a169ba27f2692ce4c468fcfad568fc125968d9236068d60ea468d3848068b4214d68681ce76846f5ca67f910bb66f62a3366be3a6866aa094c65bbb8a065aebaaf65a6801c6581a161657d22846564cbee6521132164e4416864cf164964a54ffb649790ec648dba39647b2ffa6403955063cf922163a95cdc639bd41963767e4c6361f6766344cb6662d7517862d04245627534ba62697a546216db6261ea43c461e2753e619b7ecf615ffae8615a6a8f61313ef86124c25e61104d2d6023d3335ff46bb55fce5da45fb4ab965f634dc05f23304a5efa3828
  | 6, 9 => 0x79baccb2794c0a4078eaae9c788e6d497832ed4f7827cc857801950377a01c5577313de87730f7cf76ed538b76e864f6766b6d2c7617859875c9bd8f75b70d8475b1bfe575812e52750ac3d874fb71a5748df5c57461430f73f04a3773aa2f2d73a18254738a315a737d9e1e737be1037362fa85734368da73091d48727e8ec57259383c722597be7213fbba7206a3bd71dac97b71642a39715b5fcd70caec6670be493a7094df4c707ed3ad707dbe046ff6330b6fe3e2c56fde726c6fa29ee66f8047b06ebaee2e6e9c42ba6e67fb316e0726606d07e3fc6ce044256cbc1b146c73f9c46c6c52136c6352d66c1e5d556c0345aa6c02236f6bbc49556b8e682c
  | 6, 10 => 0x855bc94d85266f5f84f91ec584d4a58184bd147584a4658f8478f1b3845f2ae78427d9228401253f83eb238383cd53da83b2c971833f4fdc833ea17782e5648582902cbc8256b78f8215202f81f8d22381f63ee681e036f781db4401819baf67818f83b581831c8581759f608155af5d814ce7848115ff0681029ce380fb55b980bf4ed8808bda1d8057d6ee8028cfdc802683fb801a3dd87f8677f87ea944997e7cbed17e758d677e0ffb5d7dc0b02f7d92c6597d4e4dd27d36d36a7ca64ce07c696c817c26f14c7beb928d7bbcc2a87bb688c17b1cc27d7afe9a907ae098ff7a9a8e2f7a8f08de7a74ad4e7a2ddffc79fd4a7279d15f0379cbbf4879c82150
  | 6, 11 => 0x91d02bb991c45f669183b672913376dd911defc49054a369901276278f867e048f516c018ef934e88ee7445a8ebfe1518eb6088c8ea7fd8e8e9c40878e7903e58e24b6c48e03bf888d827fa68d7d9de38d5331338d4421008d1134728cc53a928c66b7398c22ca0a8bf8ad168bf354c18bcca44d8bb0398c8ba2c4018b9c93a38b7127fa8b0dc3298af03ffe8ab939c98a90f35789f38b8489e2b31789bfa00589b7e9ab89867d52896921c88943042988a54dd5889730828847cad287fd623e87bb583487b7621e87668b7e87613c02875c9fc48733c81787253b7a86ee53f2868aded186188c4c85e9caac85ac7c6885a6dfa285972e5d859703a08587a68e
  | 6, 12 => 0x9e7a808a9e687bc49e278f869d8c520f9d686a899d4c0f8b9ccb56669c9d303b9c45082f9c3e1d799be5e6819ba7fa229b718e509b6f75cd9b5d5b049b1f412b9afc5c499aefcbe29a9475c89a91fdfd9a6f9d909a0a3a4a99cf20bc9970388c996f2f4d9941429c993d5a91990f3f6698af3619984507759838bfd6979dde0e9799a5ed974d7c7f974441f396cdb80d969ade5896855558962ced2c9601fc7395b72b5d9581e8fc9569885d95367d1f952d84f894f5fefd94ec91b794e8850394b0f8be94a0a44b949861fc945f04c8945ed8439408951b93e72e81938889679387f3139355f9bb9306338592f8097f92e3794a9294944c9241cc57923b4d43
  | 6, 13 => 0xacf202e9acb904a5ac9ed1a0ac0ec2d1abffa768abbc4a41aba085baab6263abab32ee62ab2d3a89aabbbd70aab6fb82aa9e0b5faa5d14c6aa4d5ccaa9f65c2ca9f38682a9cc55cea99e073fa88be59ca8860ce2a7f96cc7a791a954a7876473a76625afa7417e96a7402b2ea719dc19a6f02346a6dedfa7a6d91a4fa6d8fdfaa688a08aa64154b5a6402e78a5e78c65a587e359a52dee66a52d92a2a500f4f5a4eb6bf4a42185e1a34e9104a2a03069a2845312a258083ca252df2ba234c135a1f45cc2a17a6438a122c067a109bfc6a107b81fa0e6f21aa0937c39a05598a7a04686a99fd456449f94e70f9f90bdbe9f8d83379f5d440c9f4c8d889edb8b33
  | 6, 14 => 0xb99a8280b98710abb96a05f2b8d98466b8b723fbb87a67e5b7ed4b8fb7e9bb8ab7db88b2b7d870d8b784a116b77da585b74203acb6f73497b6952d75b5a988f9b5a724e5b587f407b53cc585b53c229cb510f3bdb5058be7b4ff49ecb4a2750bb47b17fab46aa33fb4124c57b342a566b33b6ccfb2f301d6b2e55436b2c4808eb2ac420db1deeef6b1acf4cfb18b9d34b15b0173b143508ab115da14b1072594b0fe292bb0c28d96b0908551b078d468b0655dbeb04949e8b043c4f8b02b4f8bb01f3788b01037e0b00776ebafe7dc87afbff875afa76aa1af78856eaf25c968aef86547ae6c2068ade5756fadd15b64ad7e17d8ad5e3b4dad41bf5ead3f4249
  | 6, 15 => 0xc8d6c0e0c8ce6585c895b15fc861adecc83637e1c828ca87c7f09675c7f0881dc7b194f6c7af3e81c74b3492c73f404fc709aed7c6b6768ac6a3b830c606effbc5f083ddc5c14d79c5938cacc54edd83c53f153ac4bde859c4bce472c473ab56c4573584c444b9b7c43dfe9ac4300942c33703dec2f26ad5c2cf8e29c26fd132c237e3f0c183ea12c10baab8c07d2ccfc003e921c0039cb5bfd040cabf818b26bf31ed67bf2582a5bf17dff2bf176b9dbebc6f96beb38962be4b7f02be1a6529bdcb9d46bd62c6a2bcff705abcfc5e97bca2df68bc3e367fbb678bc3bb1d02e4baed8d9bbae1668cbace3b01bab9bbc6ba3f65f1ba07fc03b9e5d7d3b9afb235
  | 6, 16 => 0xd5218509d5109f95d503671cd4e18fded3ca4879d3bb1c89d3b30d2cd3988779d31d7242d3011eefd2f21e82d2e49aafd2b9bc7bd2a4f09bd27b0670d276c3c5d2594467d2534c70d24421bfd21c960ad21a8ce1d2086eb0d1d895e8d1a36cc6d19883dbd1678902d15bca1bd1370472d123383dd0fec72ed0e8492ed069b8bfd046bf35cfd891f1cf764727cf3c2a5fceff9216ceab2127ce9cb5d1ce9abd74cdfd96b0cddbe6cdcdc435e4cdbf8c0bcd4d26edccd6a789cc898f34cc807bc5cc679555cc5fb16fcc3660bccc22c925cbf93cb1cbf8d5b8cbd17d7acb7e139acb6d6a53cb222afccadffcb6ca30b0e2c9e53fd7c9dda500c9b2e516c8f46d55
  | 6, 17 => 0xe1110398e1091038e0d50d09e0b018b2e09fe3e7e0580566e047c9dbe0015e6edfd44a7cdfb2d70adf7db92fdf662fe0df31e557df0a453fdeba314fdeabda42ddee4a8cdde681dddde0aa2dddb835e9dd2e1100dcfa0dd1dcf055e8dca9a128dc8c2deedc68c8a8dc404a56dc3bf838db8c67d2db15c103da80909dda660c4dda04a3f5d9e8a541d9e1c5ecd9cf95fed99fdf10d99b76ead9984439d99265b2d91dff42d8f6c28dd8af0c8ed88dc970d884918bd833f3e3d801cf71d7ecf578d7b7d1dfd7a547b1d775e161d775d268d75a51cbd732f190d6ed0d96d6e942bbd694bbb3d634439fd62dfe99d5c70b38d5becfc7d59bfba5d5620d4dd539e455
  | 6, 18 => 0xedb05698ecfed59eece3ed54ecb4ad0aec082a11ebf69771ebf5631aebc46f2ceba47f2aeb856dbeeb82eebaeb6d7619eb3e776aeaf3507eead0603cea973e5aea8e0162ea58f01ae9f56816e9c195fce908ee1ce7e1c67de7d95c07e7aa6fc9e754bd06e731a210e7303016e6fe4692e6dc491ce6c965a6e6bd83fde6a54f96e6a3e1f4e689cb6ce6742d63e66b32cee65b3ebbe5e696c4e5d8ff68e5c9c5e3e598f35be58a3785e546899ce4d0671ae4c5bc9de4995d6ee49872c6e3d0488ce3b897a3e3120e08e2cf14f5e2babcede28b9622e251336be235a5a9e21c3aa4e20f0525e1fe0030e1ed99ffe1d2be43e1933521e16d968be1446d3ee11ef245
  | 6, 19 => 0xfa3df938fa0a95c6f9b38f41f964ae18f93c7ceff92c6c34f8e35ce1f8ce71c0f8c43d05f8c23d90f88ed988f87bb36af821d21ff7759eb3f73066ddf719df12f7122462f6eacf4ff6d32e34f6b8ca74f6782336f6561caff55a79e4f5516cfcf50128d5f4e73e58f48d1ed8f47501aff404802ef3fdc3b5f3eaeba1f3d6cdfbf3521ca4f2ef1263f1b57346f19d343af16f0b5cf123be55f118a607f107c9f2f0e30667f0defd91f0c74ca8f0afaa15f08fac42f07612eaf040e45ff02e2f68f0026914efeea7d8efde14fdef924ed6ef1976a2eee49c29eec703b6eec1b166ee8adc09ee5cba10ee1892baee174f11ee086729ede604ffedd55083edd0674e
  | 6, 20 => 0xffcb45c0ffbed04cffacf1c7ff6cf4caff63f199ff62afe9ff549f7cfef44e7efed6f818febdea76fe94fe9dfe28c991fe1b79eefe08e54afdff2131fdd331f3fdd2ea63fd98c6d5fd337163fcf7cf8afce9afccfccb5bb4fc9d3e49fc7258b5fc6678f7fc194883fbb00253fb872f22fb7b3aa1fb42761cfb2c1695fadbde29fac186e1fab7042cfa4e3850fa407ab6
  | 7, 0 => 0x1073d4a310645627103ea6180ff961120f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990d4d711c0cfc97570cee109c0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b3298160ad3837a0ab417a50a4423ee0a37662809559fcd092efea2090f95ba08b8aa74089f33cb086460ee07fa652907ca88f7076ac122072cc77206fc084b06edc883068b88000675dea205fd5b9805d7fa550580a2f704d5ab2904b5c5ac04971f270496347f048961b6041f65f1040f9ee503ce0a4503b6595c027df79d024753ff0238f22e0170127f0143c50100fce9f100d2cec200c6acbb00bf5a2e00a9b6ee009da5a00096d2140028900600276699
  | 7, 1 => 0x224712a021bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21fce3c3a1face0891f5a9b5a1e268b4a1e19c6431dd1a5151dcb9ee81dc4750a1d96888e1ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3cac2518fbccf41872376217035d2d16d3b44a16be2ba416a993be1660a9ab15ecfb5014ba5037148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a11f189ee11cf33d111ce637311bc967a11806bee117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9
  | 7, 2 => 0x30ad9865308d52963058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32da2f9af2d15b2c82cec9af42cc816092c7a8afd2c08f66c2be958a62b832bec2b60b1d12b5a38e42b3059cf2b1e838b2addca162ada44522ac462452aac4f872a9081922a70021029c0cf4729a703d029999734293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a8672777f9d2271c0af926e9630d269d98d625ffd44e25f1c52f255d20cc2527789824fc49b024de89592458c7552452cdc424342e362427675d241d4e53241544ca23e17732237d110b23758ab3236ae559233e2fb22284770822641004
  | 7, 3 => 0x42d74538425f623e42401eb941f7bc0441d1bbf641b38e9741a8a422416bc30e4114ea4140f7b01940cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c9f70d03c87552c3bca0a203bb48dc83b51c5b73b4b41b53b2f7a493b2b78583ae7d0a73aca590b3a90ed8d38ed936338a530ae3882791f3800e7bd37f376e33728610b3726a6e33702131135ee7aef35a0434c359a0ff735847f2a3542839334ee3c503499b06f33cfe40333c0338b33ab47e9337bd49d32dbd398328c7aad3237c45431fb38f831b123d5317830773155c7bc30cbe07c
  | 7, 4 => 0x5597d1b05547b9d854ebfe0954d31b005474257c53d9c15753cb1d3b53c9293d539eb8de5358ec9352d4c1bf51f3fa1b51940cc75153fc53513ad299511aab2450ce331750c8629350b4682e507949fc505828d05040efe95004196a4fed32064f7b00dd4eaf84f14e0075444cf333df4ce293504c7f67984c2c42b44c06b8254afeec724a3abaf449f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c479702754769b008473ddc2347262b3a46e268c946aad186468a39f0467a579345ecefed45dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c44318d0d4
  | 7, 5 => 0x65fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063e804d863cf922162ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e099f4d5df407db5d1606c25cf912485c9d32895c89eaf45c74a7ca5c64ad2c5c5f41475c5e339a5c49674a5bfab1675bb4500b5acdc93c5ac0007d5aa9db335a9fccc95a2630c359faba28598f40cb592ec8b758f343c758e8093e58c48c98589acb7d584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755a748a7
  | 7, 6 => 0x7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5793b92217925775678ed8fab78e5caf778247a4177c869c377a4d5ec7733446677161f9976d6d9ae769f308075a50a60758f9198753e177d74cbf73073cc3af873c9d6b4739a6d77738a315a7333f1ae7306f3a572b011097220167d7213fbba720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d86fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316d7bfd536d2c97716cbc1b146c1b06786bd916aa6b711eeb6b61244d6b528ff76b51130e6b50e7f46af728886a7a24be6a154a566a108697698ccbd569312ed568d38480672bcafc6645b3a5
  | 7, 7 => 0x8b5e8acf8af4ea418aba63368ab939c98a778e518a5dd6a789b7e9ab899b077d898ed1d7896d46be89404f1a893bd29b88a54dd5884a1a7e879233e5871cce66868fea9e8654e00085ac7c6885a4aeb3859ba7a1856bdd2585678de28533794e851cbea0850f19b08505f60184b43a9184a986b684941f58843804988402cd1183cd53da83b40fc98325922d831d3b7982c568298285997581e036f781c9af7b8115ff0680a0c4e680830641804e352d800c08e37f49f9f97ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7bbdec157bbcc2a87ba446cd
  | 7, 8 => 0x9e0905099e0448249dcdfd5f9dc9e95c9d4c0f8b9cd679fa9cc9eb919cb62c479c7a309e9c172ec79afd85b69afc5c499acb4d9c9ab8b7ce9a190d909a14481b99eeea2499cf20bc99a208f7997ef51b9949cbf999330d2b98c0fff49847b04f983672d6978f8c23977d3d9c9716e5d696d76d9f96a2744c95fd810195b1eee395267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994ae89c3945f04c893d864889387f3139327a5489306df01922d4f2d9224dfdb907c9566907c51c6904ea41b9014d36690127627900c538b8f8d75078f8d1c798dc45a808dc125a48d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8bd40c478b7127fa8b5ee606
  | 7, 9 => 0xb676c421b511a1d5b43a8cbdb4368c92b32ec8b4b1679528b151fdb6b0d55eebb01eb719b01037e0afa94676aed44ea8aec04cbbae9f33ceae972f8aae7dab5fadbee75dacfc9db3acfa5fb3ac724a76ac107241abf8c158abd1ce00abadfb45aba085baaaca9169aab824efaab6fb82aaa2ac27a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea732e9f7a66b02e7a5e78c65a5bbe715a5499956a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3bb02e7a33b3f73a2c412e4a291472fa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea0ca0feca05598a79fa82ea49f58456f9f47bbb29e7a808a9e0dbd16
  | 7, 10 => 0xc5c14d79c551dce4c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c003e921bf8b44f0be855e35be713df6bdc03678bdbef785bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bca33401bc770586bc67b668bc434c84bc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b6952d75
  | 7, 11 => 0xd9984439d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed878299ed78e28cad70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5917888d541c232d5067746d4a036c4d443aeabd3c8b82fd37a265ed3460116d29d4c98d228d5a5d1fce127d1f178f1d14559c6cfcea77fcfab6502cf764727cf3c2a5fcf14380ccec24d60cea4683ace5e7691ce1679b9cdffe65ccd974070cc898f34cc576b08cba5222acb9fab22cb54035dcb222afccafd6bbdcaf3b50fcadffcb6caae8294ca472c2aca3c7572c927175ac9202378c8fa9c71c85a12cdc8261d77c7dc267fc74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921
  | 7, 12 => 0xeaf7c09eeae4bbcbeaddbe6fe909a3aee8f85e2ae8e3d4aae8a17212e8937318e6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe45e43e0e3b8f07de3638e9fe334c597e27d7739e26bf825e235a5a9e1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de04f2be7e0015e6edeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dda8e490dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb399693db233980dafbf2fedab80af6daa1994bda86b7b4da7de24fda1fed82d9a4faf1d9a2ad71
  | 7, 13 => 0xfcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8dd09adf8d00aecf82c9525f7d55f41f78bea83f76d0a1af6eacf4ff6a2d07af6782336f672b767f62e76c6f5ef3d0af54dc236f5013eedf50128d5f4e98e04f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1b57346f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf002dfd9f0026914efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21ecb4ad0aec8750edebfb57f7ebf69771ebcf3f33
  | 7, 14 => 0xffbd0a64ff7b92f2ff63f199fd53b015
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa000000005555ffff00000000555555550000000033ff33ff0000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc
  | 0, 2 => 0x555500005555000033ff000033ff0000333333333333000033330000333300000fff00000fff00000f0f0f0f0f0f00000f0f0000ffff00000f0f00000f0f
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 4 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0xaa00aa00aa00aa005500ff005500ff0055005555555555005500550055005500330033333333330033003300330033000f0f0f000f0f0f000f00ff000f00ff
  | 0, 6 => 0xff0000ffff000000ff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa
  | 0, 7 => 0x303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00000000
  | 0, 8 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a05050f0f05050f0f05050505555555550505050505050505030f030f030f030f
  | 0, 9 => 0xf0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000ffff00000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff000f000f000f000f00
  | 0, 10 => 0x111111113333333311111111111111110fff0fff0fff0fff0fff00000fff00000ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f00f0f0f0fffffffff
  | 0, 11 => 0x22aa22aa22aa22aa22222222aaaaaaaa222222222222222215151515151515151313131313131313115511551155115511113333111133331111111155555555
  | 0, 12 => 0x3333330033333300333330303333303033330000333300003330333033303330330033003300330030f030f030f030f030303030303030302a2a2a2a2a2a2a2a
  | 0, 13 => 0x3333ffff3333ffff3333cccc3333cccc333333ff333333ff33333333ffffffff33333333cccccccc333333333333333333333333303030303333333300000000
  | 0, 14 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff0000000033ff000033ff000033cc33cc33cc33cc333f333f333f333f
  | 0, 15 => 0x55505550555055505500ff005500ff0055005500550055005050f0f05050f0f050505050505050504c4c4c4c4c4c4c4c4444cccc4444cccc44444444cccccccc
  | 1, 0 => 0x55555555ffffffff55555555aaaaaaaa555555555555555555555555505050505555555500000000555555005555550055555050555550505555000055550000
  | 1, 1 => 0x5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555ffff000000005555aaaa5555aaaa55555f5f55555f5f555555ff555555ff
  | 1, 2 => 0x88888888888888888888888800000000888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f
  | 1, 3 => 0xa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000999999999999999988888888cccccccc88888888aaaaaaaa
  | 1, 4 => 0xaa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0f0a0f0a0f0a0f0
  | 1, 5 => 0xaaaa5555aaaa5555aaaa2222aaaa2222aaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0aa88aa88aa88aa88
  | 1, 6 => 0xaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa000aaaaa000aaaa8888aaaa8888
  | 1, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 1, 8 => 0xaaff00ffaaff00ffaaff0000aaff0000aaaaffffaaaaffffaaaaffffaaaaaaaaaaaaeeeeaaaaeeeeaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffff
  | 1, 9 => 0xbbbbbbbb33333333bbbb3333bbbb3333b3b3b3b3b3b3b3b3afafafafafafafafafafafafaaaaaaaaafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaffaaaaaaaa
  | 1, 10 => 0xc0c0f0f0c0c0f0f0c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaa
  | 1, 11 => 0xcc00ff00cc00ff00cc00cc00ffffffffcc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3
  | 1, 12 => 0xcccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0cc00ccc0cc00cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc00ffffcc00ffff
  | 1, 13 => 0xccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccccccccccc0000cccc0000
  | 1, 14 => 0xcccccccccccccc00cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000
  | 1, 15 => 0xccffccffcccccccccceecceecceecceecccfcccfcccfcccfccccffffccccffffccccffffccccccccccccccffccccccffccccccccffffffffcccccccccccccccc
  | 2, 0 => 0xddddddddccccccccdddddddd55555555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccf0fcf0fcf0fcf0fccffccffccffccff
  | 2, 1 => 0xececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 2 => 0xeecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ececececececececececececcccccccc
  | 2, 3 => 0xeeeeececeeeeececeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeeaeeeaeeeaeeeaeecceecceecceecc
  | 2, 4 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeaaeeaaeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 5 => 0xf0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000fffff000fffff000f000f000f000f000f00000000000f0000000f0000000
  | 2, 6 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f00000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f00000c0c00000
  | 2, 7 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0f
  | 2, 8 => 0xf0ff00fff0ff00fff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0
  | 2, 9 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f333333333f3f3f0f0f3f3f0f0f3f33333f3f33333f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0ff00ff00ff
  | 2, 10 => 0xf8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f0f5f0f5f0f5f0f555f555f555f555
  | 2, 11 => 0xfafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00
  | 2, 12 => 0xfafafafaeaeaeaeafafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaeaeaaaaa
  | 2, 13 => 0xfcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccfcccccccccccfc00fc00fc00fc00fafafafafafafafafafafafaf8f8f8f8fafafafaf0f0f0f0
  | 2, 14 => 0xfcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0
  | 2, 15 => 0xff000000ff000000ff00000000000000fefefefefefefefefefefefeccccccccfefefefeaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcecececec
  | 3, 0 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ff
  | 3, 1 => 0xff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000ff00ff00ee00ee00
  | 3, 2 => 0xff55ff55ff55ff55ff55ff5555555555ff33ff33ff33ff33ff33ff3333333333ff33ff00ff33ff00ff0fff0fff0fff0fff0fff0f0f0f0f0fff0f0f0fff0f0f0f
  | 3, 3 => 0xffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff00ff88ff00
  | 3, 4 => 0xffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 5 => 0xffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 3, 6 => 0xfff00000fff00000fff00000f0f00000ffeeffeeffeeffeeffeeffeeccccccccffeeffeeaaaaaaaaffccffccffccffccffccffccff00ff00ffccffcccccccccc
  | 3, 7 => 0xfff0ff00ffc0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0ff00ccc0cc00fff0ff0000000000fff0fcf0fff0fcf0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 3, 8 => 0xfff0fff0ffc0ffc0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff0ff00fff0ff00
  | 3, 9 => 0xfffafffaaaaaaaaafffaff00fffaff00fffaf0f0fffaf0f0fff3fff3fff3fff3fff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0fff0fff0fff00000
  | 3, 10 => 0xffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcccccccccfffcffccccccccccfffafffafffafffafffafffaeeeaeeea
  | 3, 11 => 0xffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000ffff0000cccc0000
  | 3, 12 => 0xffff5555ffff5555ffff555555555555ffff5500ffff5500ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ff
  | 3, 13 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa000ffffa000ffff8888ffff8888ffff8800ffff8800
  | 3, 14 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaa
  | 3, 15 => 0xffffeeeeffffeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffcccceeeeccccffffccccccccccccffffcccc00000000
  | 4, 0 => 0xfffff0f0ff00f000fffff0f0fcfcf0f0fffff0f0fafaf0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 1 => 0xfffffc00fffffc00fffffafafffffafafffffafaaaaaaaaafffff5f5fffff5f5fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fff0f0f0
  | 4, 2 => 0xffffff00ffaaff00ffffff00ff00ff00ffffff00f0f0f000ffffff00cccccc00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfccccccccc
  | 4, 3 => 0xffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaaffffff00ffffff00ffffff00fffff000ffffff00ffffcc00ffffff00ffff0000ffffff00fff0ff00
  | 4, 4 => 0xfffffff0fffffff0fffffff0fffff0f0fffffff0ffff0000fffffff0fff0fff0fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000ffffffccffffffcc
  | 4, 5 => 0xffffffff55555555ffffffff50505050ffffffff33333333ffffffff0f0f0f0fffffffff00ff00ffffffffff00f000f0ffffffff0000ffffffffffff00000000
  | 4, 6 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888ffffffff88880000ffffffff88008800
  | 4, 7 => 0xffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaaa000ffffffffaaaa0000
  | 4, 8 => 0xffffffffcccccc00ffffffffcccc0000ffffffffccc8ccc8ffffffffccc0ccc0ffffffffccc0cc00ffffffffcc00cc00ffffffffcc000000ffffffffc8c8c8c8
  | 4, 9 => 0xffffffffeeeeeeeeffffffffeeeeccccffffffffeeeaeeeaffffffffeeaaeeaaffffffffececececffffffffeaeaeaeaffffffffe0e0e0e0ffffffffcccccccc
  | 4, 10 => 0xffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffafa0000fffffffff0f0f0f0fffffffff0f0f000fffffffff0f00000fffffffff000f000
  | 4, 11 => 0xffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0fffffffffff00000ffffffffffccffccffffffffffaaffaaffffffffff00ff00
  | 4, 12 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x941dd708bf49223c775ca50940090e0b700bf48a21c82dc22fd4008a201708bf40025180d8c3e12288720372cf850022880dc03e10008e60172cf84
  | 5, 0, 0 => 0x2579221c508bf59223e7758c508bf692228775a7508bf6002519220b630bf5002287758a4e8bf5002287758c3e0a15002287758c3e08f500250921dd72cbf58a1dd701bc508bf6001dd615423e0bf500242775ae508bf592a488a1dd6314269222876d8c508bf6922287758c59d3b60022882cf82fc2850020b700f82fc0c5
  | 5, 0, 1 => 0x2287758c5089a50022880d8c4c4f858a20172cf82fc8569223c8a1db6314260022882dc0390bf58f228775ca508f86962538f1dd72cf86922287758c5091969223c7758c5093e68a21c82dcb3e0bf60025d859f0508f850023c8958c508f85946488f1dd6314260022882dc03e0bf50022882dca3e0bf5976539220b630bf6
  | 5, 0, 2 => 0x2488a21c6e4bf59762882d8c394bf600228871b93e0b45922288298c508bf68f1dd7218c508f868f2288720b72cf868a219701423e0bf600228775422fc7158a1dd70dc03e0bf60023c8a20b700f8500228871b92fc6a5002538f209630f8500253921dd718bf500228631423e0af5002287758c508915002287752c3e0bf5
  | 5, 0, 3 => 0x258921dd70cbf5912427758c508bf60021c6e4f82fc0c58f1dd7058c508e560025d8f205630f858a20b700f82fc6a69763a82d8c508f86002518f20b630f8500228631423e08a5002508f1dd72cf85916287758c508bf692228775bf508bf692228861dd508bf6002287758c58d1f50025d8f204630f859222882ddd631676
  | 5, 0, 4 => 0x228870f82fc2958a1dd749c0508bf600228871b93e0bf500228601423e0bf5002287758c5c11959222882d8c578bf6922287758c5090d6912287758c5c0bf600228631422fc6e50025d92216508bf500228774f82fc53596e487758c508bf6002538258c5dcbf5976538f20b630f86002578f21c508f850025892219508bf5
  | 5, 0, 5 => 0x94e28775ca3e0bf6002288720b394bf594648775c0508bf6002288620b3e0bf58f2288298c508f86885dd63142394bf600228631323e0bf500228871ba3e0bf5001dd631422fc6b500258921dd714bf50018c508f82fc2358a1dd701b0508bf6002427ddb2508bf5002538f1dd718f859763c871cb508f8600228508f82fc3c5
  | 5, 0, 6 => 0x228775874f4bf500258775c368cf85001dd631423e08658a21c82dcb3b4bf600242775b25c0bf5912287758c50919600228805cb394bf500228775c24a8bf590e287758c508bf60025d811f9630bf500228805cb3e08558a20b775c2630bf60023c8a21c6e4f8500258775c2508bf5002437758c508bf5885dd631423e0b26
  | 5, 0, 7 => 0x94a487758c508bf600228805cb3e0b15002287758c5c10d500228871c93e0bf590a287758c5090d6922287758c59d4260025d8f216508f8500258851dd508bf5002427758c5090d500228700f82fc1059122882ddd630bf600253775c65dcbf5002588f219508f85002588f1dd70cf85922287758c50923600258865a3508f85
  | 5, 0, 8 => 0x242775a9508bf50025d8f217508f850022877542384bf50022876d8c4e4f85002287758c360bf59464882ddd630bf6002488a20172cbf592228775d0631426002538258c594f85002287c9a15091e5002488f20963142500228805cb2fc6a58a1dd6f18c508bf69222880ddd63142692228775ce508bf6952487758c508bf6
  | 5, 0, 9 => 0x2287ddb2509155976488f20b6314260025d859f9508bf50025d84d8c508f850022883dcb3e0bf50022882dc03e085500228871cd3e0bf500228871b93b4bf50020172cf82fc0c50022886dcb3e0bf5001dd508f82fc3a5001dd631423c4bf58a22563142394bf6976447758c508bf6002398058c508f85001d6631423e0bf5
  | 5, 0, 10 => 0x2286e4f82fc0d500228872083e0bf58a21c80d8c508f868a21c82dcb3e0b2600228805cb3e0bf5002287758c2fc75500228829cb3e0bf50025d811f0630f850022872cf82fc1358a203775cb630f86001dd631423e0b850022882dce3e0bf50022882dc03e0b2500258865b0508bf500258775c36c0bf58a21c82dcb394bf6
  | 5, 0, 11 => 0x96253921dd72cbf690e28775c0508bf60023c8a20172cf850022875d8c4fcf8500228630f82fc515002478f1dd63142500243775c0508bf58a21c775c2508bf600253775c6594f858f228775c2631426912287758c508bf6002488f1dd719425922287758c581426002387c98c58cf858a223775423e0b2600228871cb3e0b25
  | 5, 0, 12 => 0x2397758c508f85922287758c5090b68a21c82dcb3e0b46002488a20b700bf5002387c9a1508f850025392209630bf500228804f82fc25591228871dd508bf69123c8a1dd63142600228631423a8bf5002488eddd63142500228775423e0a750022882dc02fc6a592228775c0508bf692228775ca508bf6002589221a508bf5
  | 5, 0, 13 => 0x228871b93e08559222882ddd6310d60025d92204630bf5001dd631383e0bf5002387b18c508f85946487758c508bf6002287758c58d1159223c8a1dd701426002387b98c508f850024888ddd508bf5936448a1dd631426922288720b72cbf6001dd630f82fc4f500228775423e08d59763c775ca508f860025d80d8c508f85
  | 5, 0, 14 => 0x2387758c509115
  | 6, 0, 0 => 0x253809dd630f82fd8008c1dd631423e0bf60023c7758c508b71a98008a1b2508dc2fc226002288958c508f82fd8008a1dd631422fc086946488a1dd631422fdc008a1f2631422ac6a6002387758c5091e2fd800775423e0bf0e40c600228775c0508f82fd8007758c5c0f82fc0c600228775ca508f82fda5d94e487758c508bf78a21c82d8c508ed2fdc0092228775a6508a56
  | 6, 0, 1 => 0x23c8a2057758c3e18008a1a1508f82fc226002427758c508f82fda538a21c82d8c3e0bf7002487758c509213c1a488a1dd631424f8bf792228775b9631422fde3a8a20b7758c508f87002287758c509222158009223c8a18c5082268a21c775cb508f82fde3c8a1dd72d8c508f87002287e5dd630bf1398009763c775423e0396922287758c509092fdc008a1dd6c1a3631426
  | 6, 0, 2 => 0x2287758c3e04e01d8008a1dd6314247cbf60022887ddd631422fd8008a1dd631423ecbf6002287758c508cf2fda488a1dd7698c508bf7002488f228775420e5a488f2287758c5093970023c8a1dd6c18c509800922287758c5954260025877584508f82fd8008f1dd63164508f86002287758c508bf11d8008a1fc631423b4bf600228775b25c0dc2fda5894e28775cb3e0bf7
  | 6, 0, 3 => 0x2287c1dd631421a98008ee287758c508f86002287758c558f82fda488a1dd6316a508bf7922287758c508d92fde488a2047758c508bf7922287758c53d422fde3c8a1dd631423e061794e3c8a20b7758c3e1c008a1f2631633e0ab60025d859d5508f82fd8008a20b6dd8c3e0bf6002488a18c2fc4e0898008f1dd63142030086002287758c5b1422fd8008a1dd70142390bf6
  | 6, 0, 4 => 0x23c8a1f7631423e18008a1dd631423e05c6002287758c4ecf82fd8007758c508e92fc0c600228775423e0c90bd8008f2287758c508ed6002286316a3e09e089a288658c509313e0bf7002488a1dd2fc4e0e58008b6287758c508bf6002287758c5091b3e18008a18c508f82fc22600228775b0630bf1398008ea287758c508f868a1dd70d8c4c4f82fdc008f22882d8c4c4f86
  | 6, 0, 5 => 0x2488a1f2631422ad800775a6508f82940c6002287758c5c0f82fda488a1dd63143508bf7000008a20b700f82fd4008a20172d423e0bf600228871dc508f82fd8008a1dd631422146a6002387c98c508f82ad80093a387758c508bf6885dd72d8c508f82fdc0092228859dd508bf600228775b8630f82fd800921dd631422140c6001dd630bf1380c0218008a21c508f82fc3d6
  | 6, 0, 6 => 0x2288720b72cf82fd8008a1dd630ed2fc4e6002538a209630f82fd8008a1dd508f82fc2e692228775a9631422fdc008a1dd7258c3e0bf6001dd63142478bf0318008a1e7631423e0806002287756a3e09e0e5a488a1dd631424f0bf7002287758c5090d371800921dd6bd8c508bf6002488f1dd631422dd8008a1dd6314242cf8600228775423e0bf0e58008a1dd72d893e0bf6
  | 6, 0, 7 => 0x9763c7758c5093e3e1c00975f07758c508f860025d7c1d5631423e1a28899dd631423e0bf700228631423e0c62fd8008a1dd6518c508bf6002287898c3e0bf12d8008d1dd631423e0bf600228775a1508f82958008f18c508f80880c60023c8bddd631423e1a2888e0b775423e0bf7002287758c509262fd8008a1f7631423a0bf6002287dd8c3e0bf139a28775bd631423e0bf7
  | 6, 0, 8 => 0x23c8a1dd631420218008a201631423e0b16002287758c404f82fd8008f1dd508f80e40c6002287758c5e9092fd8008f228775c0508f860022872d2a3e0bf08980094e09631373e0bf600228865b0631422fd8007758c595423e00c6002287758c58cf8215a488a1dd63179508bf7002287758c508b21a98008a1ed631423e0bf6002538f1dd631373e18008a1dd70db0630bf6
  | 6, 0, 9 => 0x22888ddd508f82fd80090a1c775423e0bf6922287758c508f32fde3c8a1dd70d8c508f87002428f1dd631423e1a5d8fddd631423e0bf78f228871dd72d423e1c00922287c1dd63142600228775a15091e2fd800630f82fc4e0880c6002287758c508f82cd800961dd68d84508f8600228775cb5acf82fda5d8d5dd631423e0bf70025d7558c508f82158008bddd631423e0836
  | 6, 0, 10 => 0x2287a18c508f82fd8009623c77584508f86002488a1dd631422158008a1dd630bf13808600228775c65dd422fda488a20b7758c508b27002287758c530f82fd8008a1dd631423e0c26002287758c508e92fda287758c551423e0bf7001dd3e0bf13839031a28775c8631423e0bf70022882ddd6310d3e1a3f8a1dd63142434f8700228775c03e0bf1398008e1dd631423e0856
  | 6, 0, 11 => 0x1f2631423e0ab031a287758c509112fc85700228775423e0bf1258008a201631422fc6a6002287758c58cf8279a488a1dd631424c0bf700228631423e0bf0598008a1dd699423e0a56002287ad8c508f82fda28871dd63142434f87002286398c508f82fd8008a1dd631633e0b260022868d8c508f80898008a1f4631423e0bf600216775423e0bf0318008a1dd661423e0bf6
  | 6, 0, 12 => 0x922287758c508bf1ede28889dd631423e0bf7002287758c570f82fda488f2287758c5a9427002287758c3e0bf0d18008a1dd63142478bf600228775a6619423e1a488a1dd6316a509277946287758c508f82fdc0092a287758c508f86002427758c508e82fd800921dd631422fc386002427758c3e0bf1398008a1db631423e0bf6002287758c509162fda488fe287758c508bf7
  | 6, 0, 13 => 0x1dd631423e0c001da2882d8c4c4f82fc6a7002488a1dd631422c98008e1dd631423e09e6002287758c508f8205a53922287758c508bf7002287758c508f83218008f2287758c4ecf860023c8b6287758c509800976288118c3e0bf600258921dd61d422fd8008f228631423e0226002287758c508bf0ad800961dd610f82fc4e6976287758c508e52fdc008a1dd68d423e0396
  | 6, 0, 14 => 0x2487758c508bf0058008a18c3e0bf138226002287758c509242fda488a1dd63157508bf7002288719d508f82fd8008a209508f82fc396002287758c3e0bf1f18008a1dd631423445d6922287758c585422fdc008a1f2685423e0ab6976287758c508f82c9c008f228775423e039600228871dd5c0f82fd8008f2287758c5c0f86002287758c595423e18008a1dd63142214036
  | 6, 0, 15 => 0x228774f82fc4e0e58008a21c5fd423e0856002287758c508f8161a28775cb631543e0bf791228775cb631422fdc008a1dd69d423e0bf6002287758c2146a1398007c1dd631423e00c6002287758c508d01a9a287758c53d423e0bf7002287758c508bf0fd8008be287758c5086a6002508a1dd72cf82fd8007758c510f82fc096002287758c508f82b98008b6287758c2fc4e6
  | 6, 1, 0 => 0x2287758c56cf82fd8008f1dd631423e0b76922287758c509332fdc009462882d8c3e0bf6002287758c509211a98008a1f2631423e0ab60024e8a1dd631422fd80096248631422fc226002287b98c508f82ad800922288058c508bf600258775c1508f82fd8008a216775423e0bf60025886584508f82fd8007758c508f82140c60023e7758c508f82fd800961dd70d843e0bf6
  | 6, 1, 1 => 0x228775b2508dc2158008a1c3630f82fc226002287759b508f82fda448a1dd631423e0bf700228811f97758c2fd800961dd6c18c508bf692228775c0509312fde28775c163142394bf794e488a1dd6313a2fdc008a1dd655422fc6368a1dd701423e0bf1a9e5d8a201631423e0bf7922287758c59d422fdc009463c7758c508f86001dd63142394bf031a488a1dd63166508bf7
  | 6, 1, 2 => 0x2287b18c508f82ad80095e28871423e0bf6002488a21a631422fd8008a1e17758c3e0bf68fa287758c508f82fde3c8a1dd63154508f87002488a1d9631422fd8008a1dd63142464f8600228508f8214390898008a21c63142478bf694e488a1dd72d8c2fdc008a1dd73d8c508f86002287758c508bf16d8008a20b6313e3e0bf600258921dd508bf0e5a28775cb631423f4bf7
  | 6, 1, 3 => 0x23c8a1db631423e18008a1dd524f82fc33600228865423e0bf0e58008a20b7698c3e0bf6976538f1dd631423e1c007798c508f82fc0b600228775c33e0bf0e5a5d94e2882d8c3e0bf7002287758c5091d2fda488a1dd631422fc1d7001dd631423e0b20318008a1423e0df2fc2268f228775cb631393e1c008a1dd685423e0856002487758c508f42fd800961dd508f82fc3b6
  | 6, 1, 4 => 0x2287759e631423e18008a1f07758c508f8600228775a9508dc2fda488a1dd63170508bf7002488a1dd63085139800921dd631422fc086002287758c509151a98008f2287758c5091e6002598a1dd619423e18009222f8a1dd6314268a204775cb630f82fdc00922287758a508bf69463c8a1dd631423e1c008a1dd63142444ab6002487758c508f02fda488a1dd631424ecbf7
  | 6, 1, 5 => 0x1d5631423e0bf001a287758c53cf82fc6170022886d8c508f82fd8008a20963165508f86002287758c478bf1398008a1dd631422fc156002287758c508f82158008a1dd631632fc6a6002287f1423a0bf0e5a2889a19631423e0bf700228775a63e0a51398008a1dd6314249c92694e488f2287758c509e28899dd70d8c3e0bf78f2287758c5093e3e1c0094ddd631774dcbf6
  | 6, 1, 6 => 0x8f2287758c53d423e1c008a18c508f82fc4c6922287758c579422fdc007758c508f02fc036002287758c508e52fd8008a1dd631424346a692228775c0508f82fde3f8a1dd631423e0bf70023c8a18c3e04e089a28892047758c3e0bf700228775cd630f82fd8008058c508f82fc0c6002287758c549423e1a287e5dd72d8c508bf70025d7558c508bf1a9800922287758c509216
  | 6, 1, 7 => 0x2287758c508cd2fda4f922287758c5a94270023c8a216775423e18008a1dd6314245cbf6002337758c508f82fd8008a18c509112fc2260023c8a1dd3e04e0e5a488a1dd631424b8bf70025877587508f82fda287758c539423e0bf7002287758c594f81398008e1dd631422fc6a68a1dd6c18c509312fdc008a18c508f82fc0e60025f8a1d8631422fd8008a1dd631422d06a6
  | 6, 1, 8 => 0x22f7758c508f80318008a1dd72d2a3e085600228631423f0bf06d800922287758c5091568f2287758c5093c3e1c008a18c5dd422fc2260022877542444bf0e58008bddd631423e005697628871cb508f82fdc008a1dd6cd8c508f868a20b775cb630e52fdc008a20f631423e0bf6002287758c508f8225a2882ddd7018c3e0bf7002488b5dd631422fd8008a1dd631423e0b26
  | 6, 1, 9 => 0x8a20b775cb630f82c9c008a1dd72d2a394bf68a2077758c508f82fde488a1dd63142500bf79622882ddd72cf82fdc008e1dd631633e0bf60023c631423e0220858008a216774f82fc4e6001dd630f82144e031800922287758c4f4bf692228819dd631422fdc007758c5080c020076001dd63142488bf031a28871dd6a5423e0bf78f228775a9631423e1c0094e28775c63e0bf6
  | 6, 1, 10 => 0x1dd63142484f80318008a201631423e0bf600228821dd630f82fd8008a20a631423e0bf6962288720b508f82fdc008b5dd631422fc0360025d921d5631422fd80094ddd719373e0bf600228631423e0bf04d8008a1dd630f835cbf60023c7758c3e0b71398008a1dd6314225c566002287c98c3e0ab139800922287758c58cbf6946487758c509312fdc008a1dd5dd422fc396
  | 6, 1, 11 => 0x2487758c508bf1b18008a18c508e82fc146002288717f508bf1a980000228871b93e0bf5002286e58c3e0bf0898008a1dd63142438bf6002488e1dd631422fda5d8a1dd63142434f87002286317a354bf0898008a18c508f82fc5460025d75d8c508f82fd8008a1dd631423e0606002488a1dd631422d1800922287758c5090d6002488f1dd631423c1a288720b631423e0b27
  | 6, 1, 12 => 0x25d8f1dd631421a98008a1dd6e4f82fc396002288718b508f82fd8008f1dd631423e0006002288258c508f8215a28775c0508f82fc857002287757a354bf0e58008a217775423e0bf60018c508f80880c01d8008a21a631423e0bf6002487758c3c0bf1398007758c508bf1a80c68a2027758c508f82c9c008a1d9631423e0bf600228775cb630f82c98007758c5092725c0c6
  | 6, 1, 13 => 0x22f8a1dd631423e18008f1dd6898c508f86002288118c3e0bf0898007758c509153e00c6002417758c508f82fda28775cc631423e0bf7002287758a508f82fd8008a21c77542394bf60023c8a1dd6314239580097a2875d8c508f86002287dd8c509272fda3f8f2287758c508f8700228631423e0220158008a21c631423e0b2600228861dd508f82fd8008a1f07758c3e04e6
  | 6, 1, 14 => 0x228719423e0bf0898008a1422fc6a0e42268a22572d8c508f82fdc008a1dd630f82144e600228775cb4d8f82fda51921dd631423e0bf70022882dc0508f82fd8008a20172d2a3e0bf6002287758c508ee2fda3c8a1dd631423e07b7002287758c5080801d8008a1f7631423b4bf6002287758c508f83418008a1dd63142488bf6002367758c508f82fd800775423e039030076
  | 6, 1, 15 => 0x1dd631423e09f031a488a1dd71d8c508bf700228775b2509153718008a20172d8c3e0bf68a21c82dcb508f82fdc008a1dd630e52fc4e694e288258c508f82fdc008a204774f82fc396001dd631633e0bf031a538f2287758c508f87002287758c508f82c58008a1dd685422fc6a6922287758c5a1422fdc00956287758c4e4f8600228775423e0390158008a1dd6314249cf26
  | 6, 2, 0 => 0x22882dc04c4f82fd8007758c508f82fc046002488a21c5fd422fd8008f1f17758c508f86002537758c3e0bf1418008a1dd64d422fc6a6002287c98c508f8231800962487758c508856001dd631423e0b40318007758c5090d3e00c6002287758c5e8bf1d98008a1f9631422fc22600228775b2508bf1d18008a1dd63142484f86002288717f508f82d18008a1dd6314241c856
  | 6, 2, 1 => 0x1dd631423e0b70158008a1dd685633e0bf600228775c3630f82158008a1dd631422fc6a6002488a1dd621422fd8008a1dd6314249c976002487758c508bf0318008a1f9775422fc396001dd631423e0bf22d800961dd6c184508bf600228875dd631423e18008a201775cb3e0bf6002287758c40cbf1198008a1dd63177595426002287758c3e0b21398008a1fe7758c508bf6
  | 6, 2, 2 => 0x2287758c509153e18008a1dd685423e0b4696253921dd631422fdc007758c508f82b00c6002427dd8c508f82fda28831dd631423e0bf78a21c775cb508ed2fdc008f2288058c508f86002427758c509272fd800976488f1dd6314260023d7758c508f82fd8008a18c4c4f82fc106002288658c508f82158008a1dd6316a2786a600228631423e02201d80097612631423e0bf6
  | 6, 2, 3 => 0x2488a1dd685422fda488a20b7758c508bf7002287758c508f8109a538a21c775cb3e0bf794e3c8a1dd72d8c3e1c00631422fc220300868a1dd6316a550f82fdc008a1fc631423a0856002287758c4f4f82fd8008e1dd685423e0bf6002488a1422fc390898008a1b0631422fc226001dd631423e0bf1cd8008a1dd508f80e40760025d8f1d7631423e18008a1dd681423e0bf6
  | 6, 2, 4 => 0x228775cb4a8bf1a9800775422fc39030086002287758c508f827d800975d5631423e0bf6002287758c508f83118008a1dd6c1422fc3960023c8a217775423e18008a1dd631633e0bf6002588a219508f82fd8007758c508bf03003600228799dd631423e1a608a201631423e0bf7002288058c3e0bf1398008f1dd631421a80c60023c8a1d9631423e180096228775c33e0bf6
  | 6, 2, 5 => 0x8a1dd63142394bf1a9c008717f508f82fc0c6002387758c508f82fd8008a20b4c4f82fc396002287758c544f82158008a1dd6317049cbf6001dd630bf1a84e0318008a1dd631423e0b460023c8a1dd631424898008f1ef7758c508f869222882ddd630d52fdc008a20b6315e3e0bf6002287758c5e1422fda5b8a1dd631423e0bf7002287758c5090d3e18008a18c508ed2fc226
  | 6, 2, 6 => 0x2287758c509112158008a1dd3e0bf28039600228841dd631422fd8008a1dd631423e0cb600228775a6508f82d1800922287758c5a89e6002287dd423e0bf0e58008a1dd631423fcbf6002287dd8c5c0f82fd800922287758c508bf600228775423b4bf0e58008a1fd7758c508f86002287758c509272c18008a21c6dd423e0bf69222882ddd631312fdc0097628859423e0bf6
  | 6, 2, 7 => 0x1dd611423e0bf005a488a1dd7018c508bf7001dd6c942370bf03180094d8c4dcf82fc22600248775b1631422fda488a20b7758c4e8bf7002287758c508f82b180092228775a46314268a1dd631423e0b21a9c007758c4dcf82fc02600228775a3631421a980096248775cb508bf6002317758c508f82fd8008a1dd631222fc4e600228775c6595423e18008be287758c3e04e6
  | 6, 2, 8 => 0x253775373e0bf0e58008a1dd631422fc036002287758c484f81398008f2287758c5086a6001dd685423e0bf031800922027758c508bf6002488f1dd631420318008a216811dd3e0bf600228631422fc22021a288720b631423e0b470024c8a1dd631423e18008a18c508f82ac176001423e0bf0e422031a488a20b775cb630bf7002287758c5dd422158008a1c0508f82fc226
  | 6, 2, 9 => 0x8a201631423e0bf1a9c008a1dd6312725c4e6002487758c2fc4e031a287758c5e94f3e0bf700258611423e0bf0898008a21c77542454f860024f8a1dd631423c98008a21c631633e0bf6002488a1dd72d2a2fd8008a1dd508bf0e4086962488a1dd72d422fdc009098c508f82fc226002328a1dd6314249da488a21c82d8c508bf7002287f18c508bf1bd8008a209631422fc6a6
  | 6, 2, 10 => 0x9223c8a20b7758c509e287758c550f82fc7b7002468f1dd631423e18008a1dd6314244cf86986287758c4f8f82fdc008a21c5fd423e0bf69762882d8c508f82c9c00909dd508f82fc396002287758c508fe2fd8008a2167e5dd508bf600228631423ecbf089a488a1dd63142394bf7002427758c5c0f82fd8008a1dd630bf1a84e600228631423e0c50658008a2137758c508f86
  | 6, 2, 11 => 0x2287758c454f81398008a1dd631422fc796002287758c508bf19d8008a1dd631423e0c360025d631423e0bf0918007758c5a8f82780c60022877588508f82fd8008a1e5631423e085600228775b9630f82158008e21c631423e0bf60023c8a1dd631633e18007758c508f82fc0c6002287758c508bf1e98008a1dd6316349cf86002287758c5e8d52158008b1dd630f82fc4d6
  | 6, 2, 12 => 0x2287758c508f817d8008a1dd521423e0bf68a216775cb508f82fdc008a2047c1dd630f86002287758c354bf0f98008a18c5092b3e0bf60023c8a1dd631785098008addd508f82fc386002488a1dd631675098008b628631422fc226002488a1dd68d8c5098009763c7758c508f86002287758c57d423e18008a1dd63142450f860025d8f1d5631423e18008a1dd63172508bf6
  | 6, 2, 13 => 0x228775a1508f82fd8008a1dd70d8c2fc6a60025d7558c3e0bf1398009223c8a1dd63142600228811dd630f82158008b628775422fc39600228775a8508f82fd8008a21c609423e0bf600228508f82fc390898008a1dd63142494f8600228631703e0bf0898008f2387758c508f8600228775b2508dc2fd8008e1dd6314249cf8600228631422146a08980093e287758c508976
  | 6, 2, 14 => 0x228775a6509123e18008a1f97c1dd631426002287f18c5091a2fd8008a1dd6c987508bf6002287758c3e0b41398008a1dd5c0f82fc39600250921dd631422fd8008a1dd719423e0856002287758c434f81398008a1dd508851a8396001dd631423e0bf2b58008a219631422fc6a6002287f1d8631422fda488a1dd7458c508bf7002488a209631422fda538a1dd6313e3e0bf7
  | 6, 2, 15 => 0x228775423e0bf0818008a1dd6b942370bf6002287758c3e0cb1398008a1f97758c50885600242775b2631422fd8008a1dd64d423e0bf6002488a1dd630bf1398008a1dd63142408bf6002488f1dd631424dd8008a1dd6314249cb96002288018c508f82fd800775cb4a8f82fc0c68a224859dd508f82fde287758c508f82fc667002387758c3e0bf139a518a1dd701423e0bf7
  | 6, 3, 0 => 0x23c775c1631423e18008e1f27758c508f8600228775ab631422fd8008a1dd6316a3e09e60022882d8c3e0bf149a538a1dd719423e0bf78a1f0775cb631423e1c008a1dd72cf82fc556002287758c508f82fd8008f2287758c508036002287758c5a8f82c980094ddd631654dcf8600228775923e0bf1218008a18c508f82fc11600228508f8318bf0e58008a1dd6316a3e0906
  | 6, 3, 1 => 0x25d8f21c631423e1a488a1dd63163508bf7002488a18c508850898008a1dd6317a394bf6002487e1dd631422fda287758c508e52fc857001dd68d8c508f80318008a1dd631423e8bf600228775423e0bf1f9a488a1dd63169508bf700228775a6508f8239a287758c5090d3e05c7002287758c565423e180095e487758c508bf6922287758c5093d2fdc008a1dd63142388856
  | 6, 3, 2 => 0x23c7758c508f8031800922288658c508bf6002287758c508bf1b58008a1dd6c18c508856002287758c509233e180092228775c3630bf68a20b775cb630f82fdc008a1dd631423e0306002287758c5090f2fd8008a1f275d8c508f8600228699423e0a50898008f2288717f508f86002287758c2fc4e00d8008f2287758c1a84e6002287758c3e0bf0498008a1dd6918c508f86
  | 6, 3, 3 => 0x228775cb4a8f82fd8008a21c5fcf82fc4e600248775422fc390e18008a1dd630f82fc62600228871b9508f82fda288720b631423e0bf7002287758c508bf15da408a1dd631423e0bf7001dd631422140c0218008a1e4631422fc65600209631423e0bf0318008f22877588508f860022863142478bf0898008a1dd63142390bf68a1dd631423e0b2215c009222877542214396
  | 6, 3, 4 => 0x228775a1509273e18008a1f7631423e08568a1dd63142434f81a9c008a1dd631422fc596002287758c508ed2158008f228508f80e4226922287758c508bf0cdc007758c3e0bf1380c60022863165508f80898008f228775b2508dc6962538f1dd631423e1c008a20b631313e0856922287758c5090d355c008a1dd6b5423e0bf60022877542478bf0e5a287758c529423e0bf7
  | 6, 3, 5 => 0x2287758c59d423e1a2e8a1dd631423e0bf7002283e0bf138390898008a1dd68d8c508f868f228775c4631423e1c008f1de7758c508f8600228775b2370bf1398008f1dd631423e0bc68a201631423e0bf215c008a1dd595423e0396002287758c509043e18008f228775a1508f86002287758c508bf0c98008a1dd6313f3e0bf600228775423e0c80e58009763c7758c3e04e6
  | 6, 3, 6 => 0x2537758c4dcf8215a5d8a1dd631423e0bd700228631423e0e02fd8008a20b7018c3e0bf6002487758c509202fd8008a1dd684f82fc4e600228859423e0bf089800631423e0850880c60022882d8c4c4f82c98009223c8a1dd6304e6002287758c5d0f82fd8008a1dd72d3c3e0bf60022877591630f82fd8008f1dd631423e0076002287758c5090c3e1a287758c508f82fc697
  | 6, 3, 7 => 0x22877597508f81f58008a1dd631423e0826002287758c508f81698008a1dd631022fc4e6002287758c50885021a288720b72d8c3e0bf7002288258c508f82fd800775423e0850e40c600219631423e0bf0318008a1dd701423e08560022877542370bf0a98008f2287758c508f8600228775b9630bf1a9a5d8a1ec631423e0bf7001dd70d8c3e0bf0318008f18c508f82dc226
  | 6, 3, 8 => 0x922287758c5090d3e1c008a1dd630f82fc4e600228775423e0bf1298008a1dd6317a5090d6002287758c5086a0158008a18c508f82fc726976488a20b631422fdc00909dd631423e08568a219631424d4f82fde589220b7758c508bf70022882ddd700f82fd8008f1dd508f82dc3968860b7758c508f82fdc008a1f2508f82ac396001dd631421a80c01da5d8a1dd63142444bf7
  | 6, 3, 9 => 0x2287758c5a9393e1a2882ddd70d8c3e0bf700248631423c0bf089800961dd611423e08568a21c775cb508e52fde3c8a1dd72d8c508e578a21c82ddd72cf82fdc008a2047758c2fc6a68f22882ddd72d8c3e1c007758c508f82980c68a21c775c0508f82fde3c8a1dd7018c508f878a1dd63153508f82fdc007f18c508e82fc0c6002287758c508f52fda608a1dd631423e0bf7
  | 6, 3, 10 => 0x2217758c508f82fd800921dd508f02fc3969623c8a1dd72d423e1c0092228775c5630bf68a2157758c508f82fdc008a1dd6317a434d560022880ddd631423e1a55922287758c508bf78f2288720b631423e1c008a1dd6314241cbf6002287c18c508f80898008a1dd739423e0bf600228775c6508bf1a980093e287758c508b9600229631423e0bf085a288660b631423e0bf7
  | 6, 3, 11 => 0x2488a1dd6e58c2fd8008f2287758c4fcf86952287758c508f82fdc008a1dd631422fc1c600228631423e0bf0dda488a20b7758c5a8bf7002287c1dd508f80e58008a1dd6316a50911694a287758c508f82fdc008a1df775423e0bf60023c7758c3e04e0318008b6287758c50885600228631423e085089a287758c52d423e0bf700258921dd631422fd8008f228775cb4a8f86
  | 6, 3, 12 => 0x2287758c5c0e52fd8008a21c60d423e0bf600228775423e0df2fd8008a1dd631421a8076002287758c508f82d9800921dd63142030076001dd63142444bf0318008a1dd508f8214396002288658c508f82fd800976047558c3e0bf6002287758c5c0f82158008a1dd6314247cb260022863142394bf0898008a1dd70d8c3e0bf600228775cb60cf82fd800975dd631423e0056
  | 6, 3, 13 => 0x2488a1dd719422fd800975f97558c508bf6002287758c508f80b58008a1dd631423e0a66002287f18c508e82fd80092228811dd630bf6002287758c508bf1e18007758c5dd422fc0c6002587758c508bf00d800921dd63176508bf6002287c98c5091e2ad8008a18c508f82c8226002488a1dd631420158008a1dd7098c508bf6001dd635423e0bf0298008a1dd508e52fc396
  | 6, 3, 14 => 0x8a1dd701bb508f82fde488a1dd631424c4bf7002287758c508f8069a287758c5090d3e0857000008a20172cf82fd6488a1dd631424d8bf7002287758c5a9093e1a488a1dd63175508bf7002287758c508f82f98008a1dd4a8f82fc256002508f1dd631423e18008a1dd74d8c508bf6922287758c508d52fdc008a1dd508f82c83960023c8a209631423e18008a1dd68d8c3e04e6
  | 6, 3, 15 => 0x2287758c509102fd8008a1dd631553e0bf6922287758c508d32fdc008a1dd509002fc316002287758c509272898008a209630f82fc4e6002287dd8c508bf1a98008a21c6e57f3e0bf60022863145508f82fd8008a1dd631423e0bd6002287758c544f82fd8008f2287758c3e04e6002287cd8c508f82fd80091e287758c508bf600228630f835cbf0898008a20b631312fc6a6
  | 6, 4, 0 => 0x228775c368d8c3e18008a1dd630f8330446002287dd8c509153e180095e3c7758c508f86002287758c5a911279800922287758c508076956488f2287758c509e287758c509112fc5b700228631463e0bf0758008a1dd63142444bf6922287758c5093a2fdc008a1dd631422fc646001dd631422fc99031800775b9630f82fc0c68a1dd70184508f82fdc007758c5e8d52fc0c6
  | 6, 4, 1 => 0x2047758c3e0bf0318007758c508f8378bf69762882d8c508f82fdc008a1dd63177508bf6001dd631423e00c015a518a20b7758c3e0bf792a3f8a1dd631423e1c008a1fa7758c508bf60018c508bf1a82203180096248871dd508bf6002589223c7758c5098008a1dd6418c3e0bf600228865a3631423e18008a1dd6314247885692228775cb631422fdc008a201508f82fc396
  | 6, 4, 2 => 0x22f8a18c508f808980096212775423e0bf6002287758c508f82218008f2288658c508f86972488a1dd631422fdc008f1dd631423e0216001dd508bf1a8390318008a1dd701422fc6a68a1dd631423e0bf211e287758c508f82fc7f7002287758c508f82d58008f228775c3630f8600228775423e0a50b18008a1dd6316e3e0bf6922287758c519422fdc0094ddd631372fc6a6
  | 6, 4, 3 => 0x2287758c508f8115a2889ddd63142394bf7002488a20b631312fda498a1dd631423e0bf700228630f82144e0898008a1dd631423b4b4600228835dd631423e18008a1dd6316f3e0bf600258921dd630bf1398008a1dd631413e0bf6922287758c508bf185c00912287758c508bf60022863142488bf089a539222882ddd630bf7001dd719423e0bf03180096a2877587508bf6
  | 6, 4, 4 => 0x8a20b7758c53cf82fdc008a1dd3e085138396002287758c550f81ed8008a219630f82fc4e600228851dd631422fd8008f2287f18c508e86002488a1f7631422fd8007e5dd631422fc0c60022877542488bf0e58008be28775423e0396002287758c508f81798008a2167c1dd508f860022877596631423e1800909dd631422fc6a6002287758c588f82fd8008a1dd7158c3e0bf6
  | 6, 4, 5 => 0x92228775b7631422fde2889ddd631423e0b27002427758c509153e18008a1e5631423e0bf6002287758c508bf2658008a1dd63142414f8600228775b9630f82fd8008a1dd72d8c444bf6922287758c575422fdc008a216775423e0856002287758c5e8d52fd8008a18c509213e0226002287758c5f1422fd8008a2227758c3e0bf60025877584508bf1a98008a18f508f82fc1f6
  | 6, 4, 6 => 0x2287a98c508f82fda5d8a20b72d8c3e0bf7922287758c59d424e9c008a18c508bf1a8226002286314249c970898009218c508bf0880c69223c8a1dd631424c5c008a1dd631422fc706002287f18c3a0bf1398008a1dd509213e0396002287758c3e0bf0a58007758c508f803007600228775b4631422fd8007758c508d62fc0c6002287758c508fd2fda488f2287758c508d57
  | 6, 4, 7 => 0x8a21c775cb508f82d1c008a1dd5092725c39600248775422fc39031a448a1dd63142394bf7002488a1dd701422fd8008a1dd6317a4e8bf6001dd6c18c508bf0318008a2047758c3e0bf68a20b775a9630f82fdc008f1dd63142480f860025d8f20b631423e180094e487758c4dcbf60025d8098c508f82fd8008a1dd6314f2fc616002287758c508f8015a5d8f1dd72d8c508f87
  | 6, 4, 8 => 0x9223c8a1dd72d8c509c00921dd631423c08560024b8a1dd631422fda5d8a1dd701423e0bf797628775ca508f82fdc008f2287758c50911600228775c6508f82fd8008a1dd630f82784169223c8a1dd631424e9c008a18c509153e0226002287758c50919395a3f8a1dd63142370bf700228775422fc6a0e58008a21970d8c3e0bf6002287758c5c0bf1a98008a1dd6314249cd96
  | 6, 4, 9 => 0x2287e5dd631422fd8008a1dd631423e0186002287758c5092738d8008f2287758c5dd426002287758c508ce2fd8008a18c58cf82fc2260022877542454f80e58008f2287e9dd631426001dd631423e4bf0218008a1dd63170454f860020b631313e0bf0318008a21c5fd423b4bf600253775c1630f82fda488a1dd70d8c508bf700248909dd631422fda488a21c775cb508bf7
  | 6, 4, 10 => 0x228775423e0c72fd8008a1dd63142388bf600228631423e0b40898008a1dd58cf82fc3960022863142434f80898008a1dd6e98c3e0bf68a20b775b0631422fdc008a1dd631112fc4e6002288258c5dd422fd8008a18c508f8310226001f7631423e0bf0318009624877584508bf6002287759a508f82fda488a1dd63167508f87001dd631423b4bf031a5d8f22882d8c508f87
  | 6, 4, 11 => 0x8f1dd72dc1631423e1e488a1dd631424d0bf70022877542434f80e580092228631422fc226002287ddb2508dc2fd8008a1dd631423e0076001dd63142374bf0318008a1dd631772fc4e6002287758c508e52158008a21c6e58c3e0bf60024c909dd631423e1800975d5508f82fc39600238631423e0bf089a2a8a1dd631423e0bf7002287758c508d62fd800922377758c508bf6
  | 6, 4, 12 => 0x228775b0631422fd8008a1dd631424207760023c8a1dd6317a3558008a1dd63142428f8600238775423e0bf0e58008a1dd630f82fc436002287758c530bf1a98008a1dd6314d508bf6002287758c3e0bf1018008a20b7758c394bf6001dd631423e098031a3f8a20b7758c3e0bf70023c7758c508f821d800922287758c4ecbf600228815dd630f82fd8008a1dd508f82d0396
  | 6, 4, 13 => 0x2287758c508ef2fd8008a1dd6f9423e0bf6001dd631422fc0c0218008a1dd631423e0c16002287758c509063e18008a1dd508f82fc28600228775a6508a51a9a28871dd63142394bf7001dd701423e0bf0318008a21c775b93e0bf60023c8a1dd6e58c3e18008a1dd508ff2fc396002488a1dd508bf0e5a488a1dd631424e4bf7002488a1dd631702fda28861dd631423e0bf7
  | 6, 4, 14 => 0x1dd631423e0bf0198008a1f7631423e0bf60023c7758c509222dd8008a1dd630f8328bf6002287758c508ed2fd8008a1dd630f82fc1e6002287d98c508f82fd8008a18c508bf0880360022882d8c4c4f82fd8008f228631421a822600228781423e0bf0d9a28775c36d98c3e0bf7002427758c508d52fd8008a20b631363e0bf68a1dd72d2a3e0bf215e28891dd631423e0bf7
  | 6, 4, 15 => 0x251921dd631422fd8008a201631423e085600242775b2508dc2fd8008f228775c6508f86002487758d631422fd8008a1dd508bf0e4036002287758c3e0bf09d8008b5dd631422fc686001dd630f81380c01d8008f228775421a8396002568a1dd6313a2fd8008a1dd630f82fca06002287758c595421a98008a1dd508f82fc2660023c8a2047758c3e18008a1e37758c508bf6
  | 6, 5, 0 => 0x22877547508f82fd8008a1dd630f82fc356002287758c5ed423e18008a1dd63142398bf68a1dd63142444bf1a9c008a17f508f82fc0d6002287758c508dd2fda287758c541423e0bf7002287758c58d1e2fd8008a1dd630f813805690a287758c508d52fdc008e1dd631423e0a56922287758c5090d2fdc008a1dd631422b86a600228825c6508f82fd8008a18c2fc6a138226
  | 6, 5, 1 => 0x2537758c4dcf82fd8007758c508851a80c6002287758c55d4249da488a1dd7098c508bf70025d8f18c508f80898008a1dd718f82fc4e600228775423f8bf0e5a488a1dd631422fc09700228774bf1a84e0e58008a1dd631423dcbf600228631423e0c30898008a1dd631423e09860023c8a1f97758c509a488a1dd63154508bf70022d7758c508bf031800631423e0bf0880c6
  | 6, 5, 2 => 0x92228775c5631422fdc008a1dd508f82fc0f6002287758c5c0d52fd8008a216775422fc6a6
  | 7, 0, 0 => 0x228871dd72d423e0bf70023c8a1dd72d8c508f8700228775d5631422fc6a7002287758c4c4f82fc4e78a1dd72d8c508f82fc398000008a1dd631422fc086002287758c508f82fc50700228775a6631422fc6a700000775423e0bf0e40c6002488a1dd631422fcb77002287758c5092d3e0bf7001dd631423e0e82fc0c7000008a1dd701423e0bf600228775cb630f82fc9e78a1dd631423e0bf2142280023c8a1dd631423e0857
  | 7, 0, 1 => 0x94e3c8a1dd631423e0bf8002287758c611423e085700000961dd611423e0bf6002287758c509083e0857002538a1dd631373e0bf7976287758c5093e3e0bf8002287758c508f82fc5d7002427758c508f8370bf7002287758c3e0bf2144e7002287758c5e9422fc6a7002287758c508f821483700228775c3631423e0bf700000909dd631423e0bf60022882d8c508f82fc22700228631423e0bf0880c70022f8a1dd631423e0bf7
  | 7, 0, 2 => 0x2287758c508f82fc4b7002428a1dd631423e0bf7002287c9dd631423e0857002488a1dd6316a508bf7976287758c5092a3e0bf8002287758c3e0cc2fc4e7002287758c509213e0bf7002287758c508f83c08570023c8a1dd631423e09e700228775423e0bf0e42f700228775cb630f82fc4e7002488a1dd631424a8bf7002287758c5fd423e0bf70022882ddd508f82fc39700228775423e0bf0e40c7002287758c508f82fc4d7
  | 7, 0, 3 => 0x2287758c509393e0bf7002287758c508f83a0bf7000008a1dd631703e0bf6002488a1dd6998c508bf7000008a1dd631422146a6002287758c509272fc977002287758c3e0bf2784e7001dd631423e0bf030097002588a1dd611423e0bf700228631423e0dc2fc227976287758c5a9423e0bf8002287758c509343e0bf7000008b6287758c508bf6000008a18c508f82fc2260025d775d5631423e0bf700228791dd631422fc6a7
  | 7, 0, 4 => 0x2287f1dd631422fc6a7002287758c508f82fc257002287758c508f82fca2700228775423e0dc2fc3970023c8a1dd631423e04e7002378a1dd631423e0bf7002287758c5c0f8370bf7002488a1dd7558c508bf7002287a5dd631423e0bf7002287759f631423e0bf7001dd631423e0bf2dc0c700228631423e0bf0881b7001dd6358c508f82fc0c78a1dd6316a508f82fc418000008a1dd508f82fc396002287758c609423e0bf7
  | 7, 0, 5 => 0x1dd631424a8f82fc0c700228631424dcf82fc2278a1dd631424c4f82fc6a800258921dd631423e0bf7002287758c5091c3e0bf7002287758c508f839cbf7002538a1dd631422fc6a7976287758c5e9423e0bf800228775d7631423e0bf700228871dd631422fc6a78a1dd631423e0d52fc6a8002287758c3e0bf138467002488a1dd6317a508bf7002287758c509153e0bf7002287758c508f8314bf7002287758c508f82fc9b7
  | 7, 0, 6 => 0x2287758c508f82fc8078a22782ddd631423e0bf8002287758c508f82fc09700000922287758c5088569865d8a1dd631423e0bf88a1dd72d8c508f82fc6a8002287758c508f82fc557002287758c551423e0bf78a1dd631423e0bf29485800228775424dcf82fc397002287758c508f82fcb47001dd6316a508f82fc0c7002287758c5090d3e0bf7002287758c5f9423e0bf7002288718c5fd423e0bf78a1dd631423e0bf2146a8
  | 7, 0, 7 => 0x8a1dd63142478bf6001dd7558c508f82fc0c7002488a1fc7758c508bf7002518a1dd631423e0bf700228775b263142370bf7002287758c508f82fcb7700228871dd631423e0b47002287758d631423e0bf7002287f18c508f83a0bf7002287758c508f82fca47001dd6998c508f82fc0c70025d8a1dd631423e0857000008a1dd699423e0a5600228871dd5fd423e0bf70025e8a1dd631423e0bf70023c8a1dd6317f508f87
  | 7, 0, 8 => 0x2287758c5fcf82fc4e700228631423e0bf2ac227002287758f631423e0bf7002287758c5093e3e0bf7002287758c3e0bf1384d78a1dd631423e0bf1a861800228775b9631423e0bf700228775a1631423e0bf7001dd6317a508f82fc0c7000008f228631423e0226002488a21c7758c508bf7922287758c508f8354bf88a1dd631423e0bf2786a8002287758c5e942354bf7002287758c509093e0bf700228631423e0bf0e4227
  | 7, 0, 9 => 0x2287758c5092a3e0bf7002287758c3e0bf1384b700228775da631423e0bf700228849dd631423e0bf700228775423e0bf0e4227000008f228775423e03960023c8a1dd631424e4f870023c8a1dd631423e0e870022889ddd631423e0bf7976538a1dd631423e0bf8000008a1dd63165508f8600228631423e0bf25c2270023c8a1dd631422fc6a7922287758c509313e0bf8002287758c509272fc6a700253922287758c508bf7
  | 7, 0, 10 => 0x2287758c509113e0bf7002287758c508f82fc957002287758c5a9423e0bf7922287758c5093a3e0bf800228775b2631423e0857002287758c508f8364bf700228775423e0bf25c3970022877595631423e0bf700228811dd631423e0bf7002287758c53d423e0bf7002287758c509112fc9e7002287759c631423e0bf7002298a1dd631423e0bf7000008a18c3e0bf138226002287758c5c5423e0bf700228775423e0bf2ac397
  | 7, 0, 11 => 0x2287758c508f02fc6a70025d8f1dd631423e0bf7000008a1f2631423e0ab6002287758c508f838cbf700228775a6631423e0bf7002287758c5dd423e0bf7000008a216775423e0bf6000007758c508f82140c6002287758c611422fc6a7000008a1dd3e0bf138396002287758c3e0e82fc4e792228775cb631423e0bf8002287758c5f5423e0bf700256922287758c508bf70023c8a1dd75d8c508f87002287758c509213e0f07
  | 7, 0, 12 => 0x2287758c508f82140c7002287758c509123e0bf7002488a1dd6314249cbf7002287758c508f82aca57002287758c5e9423e0bf70021c7758c508f82fc0c7002287758c508f83acbf70022877592631423e0bf7002287758c595424dcf8700228775a9631423e0bf7002287758c508f82fc777002287c9dd631422fc6a7001fc7758c508f82fc0c700228775d5631423e0bf7002287758c5093c3e0bf7000008f1dd631423e0b76
  | 7, 0, 13 => 0x8a1dd631424c4f82fc85800228631423e0bf088217000008a1f07758c508f86002287758c508f836cbf7002287758c5091e2fcab7002287758c5e8f8354bf78a1dd631423e0d52fc85800000921dd631423c0bf600228775af631423e0bf70023c8a1dd631423e0b77002287758c5e5423e0bf700228775cb6312a3e0bf70025e8f2287758c508f870022882ddd631423e0857002537758c508f82fc0c7002488f2287758c508bf7
  | 7, 0, 14 => 0x2287758c5a8f82fc9e7002287758c605423e0bf7002287758c508f82fc5670022d8a1dd631422fc6a7000008a1dd631423e0856002358a1dd631423e0bf700228631423e0bf1a82270022882ddd631423e0b2700228775423e0bf0e4337002287758c3e0bf2dc4e7002488a1dd63184508bf7002287758c508f82fc8e7002287758c508f83ccbf7002618a1dd631423e0bf78a21c82ddd631423e0bf800228791dd631423e0bf7
  | 7, 0, 15 => 0x2287758c508f82fc7b70023c8a1dd6316a508f8700228775cb6317a3e0bf78a1dd72d8c508f82fc85800228775423e0bf1a8397002287758c5a94249cf878a1dd631423e0e82fc6a8002287f1dd631423e0bf7000008a1dd63142394bf6002488a1f27758c508bf70023f8a1dd631423e0bf700228631423e0bf2942270023c8a1dd631424a8f87002488a1dd631423c0bf70022882d8c509313e0bf7002287758c508f8370857
  | 7, 1, 0 => 0x228871dd699423e0bf70023c8a1dd6998c508f87002287e5dd631423e0bf70025d8a1dd631422fc6a7002287758c508f82fc00700228775a66314249cf87000008a1dd631423e0b260023c7758c508f82fc0c7002538a1dd631423e0bf7002287758c4a8f82fc4e7001dd6314249cf82fc0c700228775423e0bf294397002287758c60d423e0bf7002287758c508f83d8bf700228871dd631423e0bf7002287758c508fc3e0bf7
  | 7, 1, 1 => 0x23c8a1dd6317a508f87002287758c508f82fc937002287758c508f82fc197002537758c509373e0bf7002287758c509373e085700228825dd631423e0bf700228775a2631423e0bf7002287758c55d423e0bf700228775b5631423e0bf70023c8a1dd7558c508f87002287758c585423e0bf7002287758c508f82fc387002287758c508f82fc247002287758c5a8f82fc4e78a1dd631423e0bf278858002598a1dd631423e0bf7
  | 7, 1, 2 => 0x2488a1dd508f82fc39700228775a3631423e0bf7002287758c509333e0bf7002287758c508f82fc017002287758c5e8f82fc4e700228775b0631423e0bf70022877592630f82fc4e7001dd631423e0f02fc0c7000008a201631423e0bf600228775b96317f3e0bf700228775d5630f82fc4e7002488a18c508f82fc227001dd63184508f82fc0c700228775a6630f82fc4e700228775ac631423e0bf7002568a1dd631423e0bf7
  | 7, 1, 3 => 0x23c8a1dd631423e0bf7002287758c508f8214227002287758c509273e0bf7000007758c508bf1a80c68a20b7758c611423e0bf8002287758c508f82fc9d7002538a1dd72d8c3e0bf7002287758c508f82143978a1dd72d8c508f82fc4e800228871fc631423e0bf700228775c0509313e0bf7001dd631423e0bf030087002287c5dd631423e0bf700228775b2631422fc6a7001f27758c508f82fc0c794e287758c509373e0bf8
  | 7, 1, 4 => 0x2287758c508f82fc8378a1dd631424a8f82fc6a8000008a1dd63142488bf6000008be287758c508f8600228865dd631423e0bf70024f922287758c508bf7002287758c508f8324bf70023c8a1fc7758c508f87002287758c508f825c857002287758c508bf1a8687002588a18c508f82fc227002287758c508f83b4bf7002287758c508f82fc1d7002287758c508f82ac85700228775423e0bf0e43670025d922287758c508bf7
  | 7, 1, 5 => 0x2287f1dd630f82fc4e7002287758c508f83d0bf7002628a1dd631423e0bf7002287758c611423e0bf7002538f2287758c508f878a1dd6316a508f82fc6a80022882ddd631422fc6a700228631423e0d52fc227002287758c509083e0bf7002287d5dd631423e0bf7002287758c508bf1a80c78a1dd6314f508f82fc6a8002287758c5c1423e0bf7002588a1dd508f82fc3970023c8a21c7758c508f87000008a1dd630f82144e6
  | 7, 1, 6 => 0x2287758c508f82fc087002287758c579423e0bf7002287c9dd631423e0bf7002287bddd631423e0bf70022c8a1dd631423e0bf7002287b9dd631423e0bf7002488a1dd6c98c508bf700228775423e0d52fc39700228871dd630f82fc4e7002287758c508f83c0bf7002287758c508f82ac9e7000008a1dd63142484f8600228631424c4f82fc227002287758c508f82fc317002598f2287758c508f87002287f1dd631423a0bf7
  | 7, 1, 7 => 0x228775423e0bf2143970025d7758c508f82fc0c7002287758c508dc2fc6a70022872d8c508f82fc22700228879dd631423e0bf78a1dd6317a508f82fc6a8002287758c508bf1a8637000008a1dd631422fc6a6002287758c5092e3e0bf7000008a1dd6314249c9760022877597631423e085700000921dd631422fc0c600228781dd508f82fc39700228775424c4f82fc39700228631423e0bf214227002538a1dd630f82fc4e7
  | 7, 1, 8 => 0x23c8a1dd6314249cf87002287758c508f82fc747922287758c5a9423e0bf8002488a20b7758c508bf70022877549508f82fc39700228631423e0bf2782278a1dd72d8c508f82fc258002488a1dd631422fc0c7002287758c508f82fc767002287758c509153e0dc70022863146508f82fc22700228775cb508f82fc397002287fddd631423e0bf7000008a1dd63142454f86002287758c508f82fc447002287b1dd631423e0bf7
  | 7, 1, 9 => 0x22b8a1dd631423e0bf7002287758c508f8294857002287758c49cf82fc4e7002287758c508f82fc967000008a1dd631423e0b46001dd6c98c508f82fc0c7002287758c509372fc6a7000008a1dd63142434f86002287758c508f82146a700228775423e0bf278397001dd631423e4f82fc0c700228775a363184508f8700000975d5631423e0bf69762882ddd631423e0bf80022d8a1dd631423e0bf7000008a1dd631633e0bf6
  | 7, 1, 10 => 0x23c8a1dd631423e0f0794e287758c508f82fc6a80025d8a1dd631423e0bf70025d8a1d5631423e0bf7002287758c508f82147d7002488a1dd63142370bf70023c8a1dd63184508f8700228631423e0bf138227946287758c509313e0bf800000922287758c508bf60022877542400f82fc3978a1dd63154508f82fc8588a1fc7758c508f82fc6a80023c8a1dd630f82fc4e7000008e1dd631423e0bf6002468a1dd631423e0bf7
  | 7, 1, 11 => 0x2287758c508f82fc6c7002287758c508f82fca8700228775c6631423e0bf7002287758c508bf1a8397002287758c5b5423e0bf7002488a1dd63187508bf70022879ddd631423e0857002388a1dd631423e0bf7002287758c610f82fc4e7002287758c508f82fc4170024f8a1dd631423e0bf70023c8a1f27758c508f87002287758c508f8368bf700228775423e0bf138397002287758c509183e0bf7002287758c508f8348bf7
  | 7, 1, 12 => 0x2488a1dd631423e08578a1dd631424a8f82fc85800228811dd7558c3e0bf7002287c9dd630f82fc4e78a1dd6998c508f82fc2c8002287758c508f82fc1f70022c8a1dd630f82fc4e7002287758c508bf2ac6a7002287758c5a1423e0bf7002287758c508f82fc947002287758c3e0f02fc4e7000008a1dd631422fc036002287758c508f82fcaa7002287758c508bf1a8227000008f2287758c5086a60020b7758c508f82fc0c7
  | 7, 1, 13 => 0x7758c508f82fc0c6002287758c3e0bf1384478a1fc7758c508f82fc14800228775c3631843e0bf78a1dd6317a508f82fc3e8002287758c5091e3e0bf7000008a21c5fd423e0bf6002286317f508f82fc227000008a1dd630bf1a84e68a1dd6316a508f82fc8588a227775cb631423e0bf800228775b2631423e0bf7002287758c508f82fc9c7002488a1dd631424dcbf7002287758c508f93e0bf7002287758c508bf25c6a7
  | 7, 1, 14 => 0x2287758c508f82fc687002287758c508f82fc927000009763c7758c508f86002287757f508f82fc39794e488a1dd631423e0bf8001de7758c508f82fc0c78a1dd6998c508f82fc85800228845dd631423e0bf7002287758c508f82fc527001dd631423e0dc2fc0c7002287758c58cf82fcab700228789dd631423e0bf700228775c1631423e0bf7002287e5dd7558c508bf7002287758c508dc354bf7002288658c611423e0bf7
  | 7, 1, 15 => 0x2287758c508f82fc3b7002287758c508f82fc0c7002488a1dd631422fc227000009223c8a1dd6314268a1dd755cb631423e0bf8002387758c508f82fcab7000008a1423e0bf0e4226002287758c508f82fc05700228631423e0e82fc22700228775ae631423e0bf78a1dd6317a508f82fc858002488a1dd631422fc397000008a1dd6c942370bf6002588a1dd631423e08570025d8a21c631423e0bf7001dd631423e0bf030077
  | 7, 2, 0 => 0x2287758c509313e08570024f8f2287758c508f8700000922287758c2fc4e6002287758c5092f3e0bf7962538a1dd631423e0bf8001dd631424dcf82fc0c7002287758c508f8354857002488a1dd631422fc97700228775423e0e82fc3970025d8f2287758c508f8700228631423e0c52fc227002287758c509293e0bf7002287758c508f82fc2f7002488a1dd631422fcab7000008a1dd685423e0bf60022882ddd631423e0bf7
  | 7, 2, 1 => 0x228779dd631423e0bf7002287758c508f82fcbc7002287758c508f82fc3d7002287758c5e94249cbf7002287dddd631423e0bf7002287758c508f8370bf78a21c7758c509363e0bf8000008a1dd6316a3e09e6002287758c508f82fc637000008a1dd631423e0bf68a21c7758c508f8354bf80022882ddd631313e0bf70025d8a1dd630f82fc4e7002287758c508d12fc6a70022882ddd630f8354bf78fe287758c508f8354bf8
  | 7, 2, 2 => 0x228631423e0bf2dc2270022882ddd72d8c3e0bf7002287758c61d423e0bf7001dd631423e0bf0e40c700228775c0631423e0bf7002287758c508f8350bf7002487758c508f83c0bf78a1dd631423e0bf2147b8002287758c508bf2946a7002287758c508f82fc1b70023c8a1dd6c98c508f8700228775cb631423e0857002287758c508f82fc07700228775d4631423e0bf700228775dc631423e0bf78a21c7758c509313e0bf8
  | 7, 2, 3 => 0x22863d8c508f82fc227001dd631423e0bf25c0c700228881dd631423e0bf700228775423e0bf2dc397002288720b631423e0bf700228775b2630f82fc4e700228839dd631423e0bf7002287758c508f82788578a21c775cb631423e0bf8001dd631423e0bf2ac0c7001dd631423e0bf0880c7000008f1dd631423e00c694e287758c508f82fc858002287758c625423e0bf78a20b809dd631423e0bf800228775cb63142394bf7
  | 7, 2, 4 => 0x2287f1dd6314249cbf70023c8a20b7758c508f87002287758c508f82fc2a700228809dd631423e0bf700228775aa631423e0bf70023c8a1dd631423e00c700228631424a8f82fc227002287758c508f8394bf700228789dd630f82fc4e70023c8a1dd631423e0057000007758c3e0bf1380c6002587758c611423e0bf700228775b1631423e0bf7002287758c509373e0bf7000008a1dd72d2a3e0bf6002588a1dd72d423e0bf7
  | 7, 2, 5 => 0x2287756a508f82fc3970022882ddd630f82fc4e7002287758c3e0bf1380c7002488a1dd631422fca5700228871dd631423b4bf7000008a1dd68d8c508f8600228775424a8f82fc3970025a922287758c508bf7002287758c508f83c8bf7002287758c508f82144e7002488a1dd631422fc6a7002287758c569423e0bf7002286316a508f82fc22700228775a1508f82fcab7002287758c5ad423e0bf7002298a18c508f82fc227
  | 7, 2, 6 => 0x2287758c508f82fc97700228775a6508f82fc397002286317a508f82fc22794e287758c508f82fc4e800228871dd508f8370bf70023c8a1dd631423e0dc7002287758c508f82fcab700228775d1631423e0bf7000008a209631423e0bf6002287758c508f82fc177002287758c508f82fc227000008f2287758c508f86002287558c508f82fc227002287758c509033e0bf7002287758c508f82fc397002286998c508f82fc227
  | 7, 2, 7 => 0x23c8a1dd631424dcf87001dd631423e0bf1a80c7002287758c508d52fc6a7002508a1dd631423e0bf7002287758c5fd423e0857002287758c508e8370bf7002287758c3e0dc2fc4e7002287757a508f82fc397002287758c508f82fca97000008a1dd630f82fc4e6002287759d631423e0bf78a1dd63184509313e0bf8002588a1dd631422fc6a70022f8a1dd631423e08578f228775cb631423e0bf800228775d5508f82fc397
  | 7, 2, 8 => 0x8a219631423e0bf6002287f18c508f82fc227000008a1dd70d8c3e0bf6002287758c508bf2146a7002287758c509223e0bf70022877597631423e0bf700228775b063184508bf700228775a6631423e0a57002488a1dd631422fcb97002287758c509283e0bf7001dd631423e0bf2940c7002288258c509373e0bf7002287758c58d423e0bf7000008a18c508f8214226002287758c509312fc6a700000962487758c508bf6
  | 7, 2, 9 => 0x2287758c508f82fc0d700228775cb631422fc6a7002287758c508f82fc027002287758c508f82fcb07002288718c508f82fc2278a20b7758c508f82fc6a80023c8a1dd631423e0f27002488a1dd631422fc03700228631423f0f82fc227002488a1dd7618c508bf7002287758c508f82fca37002578a1dd631423e0bf7002287758c4dcf82fc4e7002287758c5cd423e0bf7000008a1dd508f8214396002287758c508f83a0857
  | 7, 2, 10 => 0x2287758c509273e0ab7002287eddd631423e0bf7002287758c508f82fc2170023c8a1dd631423e0227001dd631423e0bf0300a7002287758c508f8344bf7002287758c508f82fc33700228871dd508f82fc3970023c8a1dd631423e0397000008a1fc631423a0bf6002287758c5090d3e0d57002538a18c508f82fc227002287f1dd508f82fc397002287e1dd631423e0bf7002288718c508f82fcab700258922287758c508bf7
  | 7, 2, 11 => 0x2488a1dd631424c4bf7976287758c508f8354bf800228775423e0bf0e4387001dd631423e0c02fc0c70025a8a1dd631423e0bf70023c8a1dd631423e0977002287758c508f82fc6a7002287758c509273e0977002487758c508f82fc0c7002287758c508bf1a8617002287758c508bf1a8657002488a1dd63142354bf7002287758c508bf2786a700228631423e0bf0881970023c8a1dd631423e0ab7002538a1dd508f82fc397
  | 7, 2, 12 => 0x2287758c508f82fc7d7002287758c3e0bf25c4e7002287758c508f8214807002287758c561423e0bf7002287758c619423e0bf7002488a1dd631422fc857002287758c3e0bf2ac4e7002287758c551423e0857976287758c509313e0bf8002328a1dd631423e0bf7002287758c3e0bf138227000008f2287758c3e04e6002287758c508f82fca5700228859dd631423e0bf7002287758c40cf82fc4e7002287758c3e0bf138397
  | 7, 2, 13 => 0x22879ddd631423e0bf70023c8a18c508f82fc22797628775cb631423e0bf8002287c9dd631423e0ab7002286314249cf82fc227002587758c508f82fc0c7002287758c508f82fc6f7002488a1dd72d8c508bf700228859dd755423e0bf7002287758c508bf1a84e79222882ddd631423e0bf8002287758c508f82dc857000008a1dd63142444bf6001dd631423e0bf0300b700228775a6508f82fca57002488a1dd631424e8bf7
  | 7, 2, 14 => 0x2287758c508f82fc147002287758c508f8300bf7002558a1dd631423e0bf7976287758c508f82fc9e8002488a1dd631423e0bf7001dd631423e0d52fc0c7002287758c5092a3e08570023c8a1dd508f82fc397002488a1dd631422fc9e7002287758c595423e0bf7002287754249cf82fc397002287758c508f82fc0a700228631423e0bf0881d7002287758c509203e0bf70025d8a20b631423e0bf7000008a1dd63177508bf6
  | 7, 2, 15 => 0x8a1dd6e58c3e0bf6001dd631423e0bf2140c7002287758c508f82fc367002287c1dd7558c508f8700228631423e0f02fc227002287758c508f82fcb97000008a1dd6317a354bf60022882ddd6316a3e0bf70025f922287758c508bf7002287758c508bf1a85d7002287758c508f82fc487001dd631424c4f82fc0c700228775423e0c92fc3970022863184508f82fc227002287758c5a9423e08579622882ddd631423e0bf8
  | 7, 3, 0 => 0x7758c508f803007600228775d8631423e0bf700228775d5631423e08570023c8a1dd631423e06a70023c7758c508f82fcb7700228775423e0bf0e4317002287c98c508f82fcab78a21c7758c5a9423e0bf8002287758c5dd424dcbf7002287758c508f82fc0b7002488a1dd631422fc4e700228775a6631423e08578a1dd631423e0bf1a8398002287c98c508f82fc227002287758c5fd422fc6a70022877584508f82fc397
  | 7, 3, 1 => 0x2287758c5a9423e09e7000008a1dd631423e00560023c8a1dd631423e0a57002287758c5e9423e0857002287758c508f82fc877002287c9dd508f82fc397002287758c5091a3e0bf7002588a1dd631423e0bf7000008a18c508bf1a82268a1dd72dc1631423e0bf8002287758c62d423e0bf7001dd72d8c508f82fc0c7002287758c508f821477700228775423e0f02fc397002287758c508f82fc8c7002287758c508f82fc037
  | 7, 3, 2 => 0x2287758c5d5423e0bf78a20b775cb631423e0bf8002287758c3e0bf2944e7002287758c508f8030077002287758c508f8354bf7002287758c508f82fc3e7001dd631423e0bf2780c7000008a1dd719423e0bf6000008a1dd508bf1a8396002287758c508e82fc6a7002287758c3e0bf1a84e7001dd63144508f82fc0c7002287758c508f82fc2c78a20b7758c508f82fc8580023c8a1dd63186508f87000008a2047758c3e0bf6
  | 7, 3, 3 => 0x2488f2287758c508f87001dd631423e0bf1380c7002287758c5093a3e0bf700228775cb5092a3e0bf7002287758c508f82fc85700228775b2508f8370bf7002488a1dd6317f508bf7002287758c508f834cbf7002287758c509222fcb77000008a1f97758c508bf6002287758c5d9423e0bf700228781dd631423e0bf7002287c1dd631423e0bf7002287758c509313e0bf7002287758c509363e0bf7002288058c5092a3e0bf7
  | 7, 3, 4 => 0x8a1dd6c18c508bf6002538a1dd631423e0857002287758c508f83b0bf70022b8a1dd508f82fc3970025d8a18c508f82fc227002287758c525423e0bf7002287758c508f8330bf700228871dd631423e085700228775c6509373e0bf700228805dd631423e0bf7002287758c508f82147b70000092228631422fc22600228775cb631423e0bf7002287f1dd631423e0857000008a1dd631423e0076002558f2287758c508f87
  | 7, 3, 5 => 0x2287758c508f82fc617002287758c508f82fc657002287758c3e0bf1384870025d8a1dd508f82fc397002538a20b7758c3e0bf7002287758c508f82fc9e70025c8a1dd631423e0bf7002287758c508bf2dc6a7000007758c508bf030086002287758c511423e0bf7002287758c519423e0bf7002287758c508f82fcb270000092228775422fc396002488a1dd631423a0bf7002488a1dd630f82fc4e7002287758c508f82fc907
  | 7, 3, 6 => 0x2287758c508f82fcba7002287dd8c508f8370bf7002287758c508f82fc4670025f8a1dd631423e0bf70022877599631423e0bf7000008a1f7631423e0bf6002287758c591423e0bf7000008a1dd631423b4bf600228631423e0bf0881f7002287758c509003e0bf7002287758c50927370bf794e28871dd631423e0bf8002588a21c775423e0bf7000008a20b631313e0bf6002588f2287758c508f87002287758c508f82fcbb7
  | 7, 3, 7 => 0x631423e0bf0880c60023c8a1dd631424c4f87002287758c5a9422fc6a7002287758c508f82fc1070022877595631422fc6a7002287758c53d422fc6a700228775a5631423e0bf7002287758c508f82fc4e70023c8a1dd631423e0d57002588a1dd630f82fc4e700228775b7631423e0bf7002287758c5092a2fc6a7002286c98c508f82fc227002287758c575423e0bf7001dd6317f508f82fc0c7002287758c508bf030087
  | 7, 3, 8 => 0x2287758c3e0d52fc4e7002287758c509273e08570000094ddd631373e0bf600228775b2508f82fc397
  | 8, 0, 0 => 0x8f2287758c508f82fde287758c509273e0bf794e287758c508f82fde28871dd631423e0bf78a1fc7758c508f82fdc008a1dd631423e08568a1dd6317a508f82fde28775d5631423e0bf78a1dd6998c508f82fde287758c5a9423e0bf78a1dd631424a8f82fde287758c508f82fcb7700228775423e0bf0e5a287758c508f83a0bf700228631423e0bf089a287758c5fd423e0bf7
  | 8, 0, 1 => 0x8a1dd631423e0bf089c008f2287758c508f868a1dd631423e0bf0e5e287758c509373e0bf78a1dd631423e0dc2fdc008a1dd631423e0bf68a20b7758c508f82fde287758c508f82fc0c7001dd631423e0bf031a28775b2631423e0bf7976287758c508f82fdc00922287758c508bf6002287758c508bf1a9a287c9dd631423e0bf78a1dd631423e0f02fde287758c611423e0bf7
  | 8, 0, 2 => 0x2287758c508f82fc4e78a1dd631423e0bf279e28775cb631423e0bf78a1dd631423e0bf215e287758c509313e0bf78a1dd631423e0d52fde588a1dd631423e0bf7922287758c508f82fde287758c508f82fca578a1dd631423e0bf1a9c008a1dd630f82fc4e68a1dd631423e0bf25de287758c508f82fcab7
  | 9, 0, 0 => 0x8a1dd631423e0bf6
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
  | 0, 0 => 0x3ce3b4003fffffffff000ffffc31c48003fffffffff000ff87ff03c400071f8fc00f00003fe00fffc0000007fffff
  | 0, 1 => 0xfff03fe00ffffffc0007ffffffff000000fffc003fffffffff000fffe000000003f007fc000000e381c0ffc000001e003f0e
  | 0, 2 => 0x1c70001c31c4bffc0007fffff03fff87ff03c40fc0007fc0f1fff00003fffffffc71f8fc00ffff0001ffffffffc0000fc00f
  | 0, 3 => 0x1ff00000038e0703ff00000001c0ffc3f0001e003f0efc0000000fc3b8e00000f38ede3800003ce3b471fffff0c712
  | 0, 4 => 0xfff1c7e3f003fffc0ff803ffffff007e00003fffffffffffffffffffe000003ffc0007ffffffff0000000000003f007fc000
  | 0, 5 => 0xe38000000e3b7ffc0ff803fff1c7ffffc31c4871c0ff80071203fff87ff03c40fc0e18000f1fff007e3f003fffc01f803fff
  | 0, 6 => 0xfffe0000000000ff8000000000381c0ffc00038e0703ff0000038000ffc3f0001e003f0efc0007800fc3b8e00000f38ed
  | 0, 7 => 0x3fff87ff03c40fc7018fc001fff03fffffffc0000ffffc000fffffffffffffffff007fc000fff03fe00ffffffc000000000
  | 0, 8 => 0xfc0007800fc3bf0001e00000ee3800003ce3b78e00000f000dfff1c7e3f003c71fffff0c7121c71c7e03000bffc71f8fc00f
  | 0, 9 => 0xfffe381c0ffc3ffc71f8fc00ffff0000000000003fff8000000001c7e0000000007007fc000000fc01ff00000007000fc000
  | 0, 10 => 0x7ff87ff03c401ffe1f0c010fff1ffe3ffffc0007ff8000000001f803fffc3ffc71fffffff0001c7fc0ffc3ffffffffffff
  | 0, 11 => 0xe3800003ce3b40e00000f38ed03800003c038471fffff0c01203fff87ff004471fffff0c71203fff87ff03c401fffff0c712
  | 0, 12 => 0xff87ff0000003fe1f000f0000ff86000000003fe07fc0f0000fc01ff00000038e0703ff0000e381c003c38e00000f00ed
  | 0, 13 => 0xfffff87fffffff03fe1803f0efffff87fffffc0fffffffffff03f007800fc380fffe1ffc0f103fe381c003c00fc000000000
  | 0, 14 => 0x1c00078001c0bffffffffc0fffc0e3f9c003fbfffffffffffffff0000000000003fff800000fc0fc79fffc3bffffffffc0ff
  | 0, 15 => 0xff81c31c40003f007fc000000fc01c300000038e0703ff0000e381c01c43f0001e00070efc0007800fc3870001e003f0e
  | 1, 0 => 0x1c7fffffffffc71c0000f38ed1c7ffffc31c4871f8e07007101c70000000000003ffff0c000000ffffc01c40003fff800000
  | 1, 1 => 0xe38e381fc1c77fffffff0ffffe38fc01c3e3b7fffffffffffffff00000000038e3fff8f38edfffffffff1c7ffffffff0ffff
  | 1, 2 => 0xe00000000e0338000000000000000000000000000000000000000000000e0007fffffffc7f31f800783c1f8fffffffffc71f
  | 1, 3 => 0x3ce3b40000000038e00000000000000000000000000000000000000381ffe1f0f81ce00007800fc3b8000000f38ed
  | 1, 4 => 0x1c703fe3c1c480000000f38ed00000003c000000000000000000000000000038000000038ec1c71c7e03e3880000e0003ff0
  | 1, 5 => 0x1c70001c31c480e00000f00e1000fffffffffc0000000f38ed000000000000000000000000000000003ce3838000000f380c
  | 1, 6 => 0xe3800000000000000000f38e0e0000003ce0300000000f0000e00000000e3b00000000038e0000000000000380000000380c
  | 1, 7 => 0xe3800003ce3b78e00000f0000e38000000e3838e0000000000e3800003c00038e00000038e0e38000000e0338e3ffff0c712
  | 1, 8 => 0xfff03fe00fffc0000ff800000fff0001ffffffffc0000f38edff800003cffbfffc0000ff8effff00003cffff8e3fffffffff
  | 1, 9 => 0xe3fff87ff03c40fffe1ffc0f103fff87ffe3c7ffc71f8ff8effff00003ce3b7ffc71f8fc00ffff03fe3cffffffc0000f38ed
  | 1, 10 => 0x1c0ffc000001e003f0e000000000fc000000000000000000000000000000000000000e3fff87ffe3f78fc0000f38ed
  | 1, 11 => 0x1ff0000003fffffffff000007800fc380000000000000000000000000000000000000e00000000fc300fc7018fff01
  | 1, 12 => 0x3800000003f0c000000000fc00000000000000e00000000e03070001e00070203f03860003c7ffc0007fffff
  | 1, 13 => 0x7800fc0380001e00380c000007800000000001e003f00e00007800e0300fc01e7fc0f1000007800fc3800001e000000
  | 1, 14 => 0xfc00078000003f0001e000000fc0000000fc03f00000000000fc0000000fc03f0000000380cfc0ff87ff03c7f00000000000
  | 1, 15 => 0xfff007800fc3bfe001e003feffff007e00fc3fffc01e7ffffffff007800fc3bffc01e003ffffc0fffffffffff0001e003f0e
  | 2, 0 => 0xfc7007800fc3bf1fffff0c7121c7ffffc31c4871fffff0ff12fff1c7e3ffc3fffc01e003f0efff1c7e3f003fffc0ff803fff
  | 2, 1 => 0xfc0007800fc3bf0001e003f0ee3800003cffb78e00000f38ede3800003ce3b78e00000f38ed000000000ff83f1fffff0ff1e
  | 2, 2 => 0xfc0007800fc3bf0001e003f0ee3800003ce3b78e00000f38ede3800003ce3b40000000f0000fc0007800ffbbf0001e003f0e
  | 2, 3 => 0xfc0007800ffbbf0001e003f0efc0007800fc3b8e001e0f38ede3800003ce3b400001e000000e3800003cffb7f0001e0f3f0e
  | 2, 4 => 0xff800783cffbffe001e003f0eff800003ce3b7fe001e003feeff800003cffb7fe001e003f0eff800003ce3b7fe0000000000
  | 2, 5 => 0x3800703f00000e001c0e383fff81ff0000ffffe001fffffc0038007000000000000000000003800000000
  | 2, 6 => 0x38e0700000000e3800000000038e0003f00000e38000e383fff8e00fc00f000e380000000000000000000
  | 2, 7 => 0xe38000e3800038e0000000000e001c0fc00003800700000000000000ff80000000003f00000000000e38000071f8fc00f
  | 2, 8 => 0xfffe3fe00fffffff8e07ffffffff0001fffffc003fffffffff000ff87ffffc40038e0703ff0000e381c000000038e0003f00
  | 2, 9 => 0x3fff87ffffc40ff8e0703ff003fff87ff03c4003fe1f03ff003fff87ff03c401ffe1f0fff0fffe3ffc0ffffffc0ff803fff
  | 2, 10 => 0xe00e381c0fff00038e0703ff0000e381c0ffc071fffff0fff21c7e381c0ffc071fffff0c712000ff81c3ffc071fffff0c712
  | 2, 11 => 0xe3800003ce3b40038e0000000000e381fcffc00038e0703ff0000e381c0ffc38e38007f38ede3800003ce3b40038007f0000
  | 2, 12 => 0xe3800003cffb78e0000003f0ce3800003ce3b78e0000000000000e381c0ffc00038e0703ff0e38e3803ce3b78e00000f38ed
  | 2, 13 => 0xe381c0ffc00038e0703ff0fc0e079c0fc3bf0001e003f0e000e001c000038e38e07f3ffde38e381c0fff38e38e0703ff0
  | 2, 14 => 0xfc0007800fc3bf00000000000000e3f9c0ffc00038e0703ff0fc0e3f800fc3bf0001e003f0e000e3f80000000038e0703ff0
  | 2, 15 => 0xfc00000000000000000000ff8e3f9fcfffffe001e003f0eff800003ce3b7f038fe703ffefc0e381c0ffc3f0001e003fee
  | 3, 0 => 0xf000000003fe00fffc000000000000000fc01c00000003f00000000000fc003c0003ffff00003fff
  | 3, 1 => 0xffffc01ffffffffc0007fffff000fffffffffc003f007fc000000fc00000000003800700000000e001c000000000000f0000
  | 3, 2 => 0x1c7ffffff1c4871fffff0c71203fff87ff03c40fffe1ffc0f1000ff87ff0003ffff1fffc00ffff1c7e3f003fffff1f8fc00f
  | 3, 3 => 0xe38fc003ce3b78e00000f38ed000fc00000000003f007ff8e0000fc01ff0000003f007fc000e00fc01ffe030003f007fc000
  | 3, 4 => 0xfc01ff00038e3f007ff8ede38fc01ff00038e00000f38ede3800003ce3b78e0000000000000fc01ff0000003f007fc000
  | 3, 5 => 0xfc00000000000003f1e7fc000000fc01ff0003f03f1e003f0efc0007800fc38003f1e000000000fc01fffc00003f007fc000
  | 3, 6 => 0xff800000000038e0000000ff8fc79ffffbffe001e003f0eff800003ce3b7f03f1e7fff0efc0fc01ff0003f0001e003f0e
  | 3, 7 => 0xfc01ff0000003f007fc000000e3800000000000000000000000000000000003fe0703ff0000ff81c0ffc00038e0703ff0
  | 3, 8 => 0xfc01fffc00003f007fc000000e381c0ffc00038e07f3ff0000e381c0ffc0000000003f000000000000000003fe07fc000
  | 3, 9 => 0xe3800003ce3b4003fe07fc000000ff81c0ffc00fffe1fffff1000ff81ffffc0003fe07fc000000ff81c0ffc0003fe0000000
  | 3, 10 => 0x7fffff0000000000003f03ffe7ffffefc0007800fc3bf0001e003f0ee38ff81fffff78e00000f3fed
  | 3, 11 => 0xfff03fe00fffc003fffffffff000fffe000000003f00000000000e3800000000038e0000000000007800000000001e000000
  | 3, 12 => 0x1c7ffffc31c4871fffff0c712000ffffc300000fffffffc0f103fff87ff03c7ffffff8fc00ffff1c7e3f003fffffff803fff
  | 3, 13 => 0xe380000000000003fff8f0000000fffe000000003fff8038e0000fffe000000003fff800000e00fffe00e030003fff800000
  | 3, 14 => 0xfffe000000003fff800000000fffe00fc00003fff800000000fffe0000038e3fff8f38ede38fffe0000038e00000f38ed
  | 3, 15 => 0xff8fffe3cffbffe001e003f0eff800003ce3b7f03fff803f0efc0fffe000003f0001e003f0efc0007800fc3bf00000000000
  | 4, 0 => 0xfc01c000000038fe703ff0000e381c0ffc00038e0703ff0000000000e380000000000000000ffffc00000003fff800000
  | 4, 1 => 0xffffc000038e3fffff3ffde3800003ce3b471fffff0fff2000ffffc0ffc0003ffff00000000fffe000000003fe0703ff0
  | 4, 2 => 0xfc01ff0000003f007fc000000e381c0000000001e00000000000003c0000000000000000fc0ffffc0fffbf0001e003f0e
  | 4, 3 => 0xfc0007800fc3b8e3ffffff8ede3800003ce3b4003fffffc000000ffffc00000003fff800000000fffe000000003fe07fc000
  | 4, 4 => 0xffffffffc0003ffff03ff0000fffe000000003fe07ffff0000fc01ff00000038e0703ff00000000000003f03fffffff0e
  | 4, 5 => 0xfffffffc31c4bfff8e0700710fffff87ff03c7ffc71f8fc00ffff03fe00ffffffc0e0003ff0fff0001ffffffffc000000000
  | 4, 6 => 0xfff00003c0003ffc000000000fff000000e383ffc000000000fff0000000003ffc00000380cfff0000000003ffc000000000
  | 4, 7 => 0xfff000000fc03ffc000000000fff0000000003ffc0000f38edfff00003c0003ffc0000038e0fff0000000003ffc000000000
  | 4, 8 => 0xfff0078000003ffc01e000000fff000000fc33ffc000003f00fff0000000003ffc000000000fff0000000003ffc000003f0c
  | 4, 9 => 0xfff00783cffbfffc01e003f0efff00003cffb7ffc0000f38edfff007800ffbbffc0000f3fedfff000000ff83ffc01e003f0e
  | 4, 10 => 0xffffc00000003fff8fe703ffefffe381fcfff7fff8e0000000fffe381c0ffc3fff8e0700000fffe380000003fff800700000
  | 4, 11 => 0xffffffe00fc3bffffff8f38edffffffe000003ffffe07ffff0fffff80000003ffff1e7fff0effffc01ffe3b7ffff007fc000
  | 4, 12 => 0x3ffffffffc000fffffffc0ffc3fffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x248a5c61b400124c334b260004930810c08000966961269000248258018400030a85400f000019a004924000000334926
  | 0, 1 => 0x249019a00db64924000336db62490000009240001b6eb75b6f0006dba104924001b083749260006190c86d8000124e215b0e
  | 0, 2 => 0xc3000183144896c0005aa4b001b24837a03c406c0005a80b06db000027925924830a8dc00f4920000ef249924800009c006
  | 0, 3 => 0x4920001ef2498925864723ff02490001c8b6c1b0124e217f0e6c0000085b4198609229f38ed61800006ca29030d24c60c712
  | 0, 4 => 0x9240c6e15003e490077801249924004e000025b6db6effffff6db6dbb32db65b6c0007bedb66db0001229241249b087fc926
  | 0, 5 => 0xa28008a00c324d340d50026901454b74811c485140d500061002d26865803c40b40a18000d1db6004e27003edb4013802499
  | 0, 6 => 0x9246ffe1049264900f78012492490391c8ffc09258e4323ff0249039000db42d0125e217f0eb40015800d8228a09229738ed
  | 0, 7 => 0x3634867a01840d85018c8001fff03dfefffff6d80f7fbdb6fb6d6ffeddfffedb5b99376db6b6d03de00db66db4091002490
  | 0, 8 => 0xd804978856c3b60021a01400ec30248a7c61b70c01028d000d596186427001861965d20c302186186403000a4d85138c8009
  | 0, 9 => 0xdb671d4ea6d836d871b8dc00fdb61044220002491f7f8412499241c6e1000252487087fc9264927c20ff24992487080dc006
  | 0, 10 => 0x7b6875a01c401e481408010fff1ffe37db7e4907ff8412496db1fb037db5bffc71bffedbfb6d1c6fd8b6e76d9f7fbfdb6f
  | 0, 11 => 0xa38248a78c3a40e09229f18ed038248278038461e69940c012037960732004451e4d540861001f92056a02c001f6cd60c312
  | 0, 12 => 0x36b6877a01840b6da1d600f1024b68610010406eda05e80f0012b4017a00809268e45236f0009a2814803c30e09229f00ed
  | 0, 13 => 0x6ffb687ffb7ddb92da1a56d4727fb6877a93c40fffefffdbff03fdb3da76e780feda1de80f103fb2856a03c00fe481488090
  | 0, 14 => 0x1c04970811c0b6fefbbdfc0ffd89aae94d03fadfedf7deb6f9b7f9245229242492df7841249b52b5597ad8a24fedb3de80f9
  | 0, 15 => 0xc3db31831c4924b6087bc926082d8218304089270c4722fb0041c311801c4370125e21470e7c0497085bc1870125e215f0e
  | 1, 0 => 0x1c7ffffdf7dfc71edb3d79c7d1c7db75831c4871f4d56087101c7924502104061b6dd60c302145db75801c404136dd000200
  | 1, 1 => 0xc71c71bb41c76fbf6ffe0f7dbaaad8ab83c72df7f6dd7befb67df9245229241c736dd1b2aa45d7db75a71c58f3f6dd60e792
  | 1, 2 => 0xe00000804e0338000000020008000008004021000000010804200000000e0007ffffdfec7f31f86df2f91f8f7df7dfedc71f
  | 1, 3 => 0x208248a5ce3b48208201238e02080000008200000820001040000200048208381e48341b81ce00493885ec3b80092297386d
  | 1, 4 => 0x55527547c38d10409229f186d41024007c209104000008000000024001000038208221338ec38e38e44be3889248e4123ef0
  | 1, 5 => 0x8e3248b93556e0e09229e10e98206dbadd6dbe08092297186d820248a10412608000000000061824807ce3938409021f382c
  | 1, 6 => 0xe3800002082038e09229f38ede30248a7ce1b70c09229f186de28248a5ce3b68a09229638e9820248a5861a788092285384d
  | 1, 7 => 0xe38248a7ce3b78e09229f38ede38248a78e3a78e09228c30c9e3824007ca2938e08201a38e0e38000824e2338e124c286382
  | 1, 8 => 0xb6d27de10db664909f7841249efb248bfff7ffbec922dfbcfdef8248afdf7bfae89229ff8efe79248a7cf3f78e1b6ebf7bef
  | 1, 9 => 0xe3fb6877a83c60feda3de90f923fb6877ae3c7ef8f3b9ff8effbe34ce7ee3b76d8f3b8dd04ff7d27de7cfbf7df49b39f3cfd
  | 1, 10 => 0x2494111c8fec090124e217f0e240411080fc009000000024000004110004800001000200900e3fb68f7ee3f78feda3dfb8fd
  | 1, 11 => 0x4924821ef2499201b6eb75b6f4804938856c392012082149064800000000000001208000000e40411884fc309d9545acbf01
  | 1, 12 => 0x9000040000003b0124e217f0e6c0493085fc1920124c215b06e80482885e43970125c214f064ad4aa685275db6d2087bedb6
  | 1, 13 => 0xfc0497885fc3be0125e217b0ed804978856c3ad0125e203f08f00497804e83246d25e5a92b89004978856c3a40125e001208
  | 1, 14 => 0xfc0497885fc3bf0125e003608fc0497085fc1bf01218216d06fc0415080fc03f00012013c0cfc024c2589187f00010002400
  | 1, 15 => 0xfed4b7c85fe7bfa127ea17fcffe4497e85fc3ff6d25e7bffbefdb4979a7fe7bf2525e217f9efc06dfaddfdbff0125e217f0e
  | 2, 0 => 0xfc7db7d87fc7bf1f6dd60e7125c7db75873c58f1f6dd60ff12ff65d7eb7fc3ffd965f29ff0edb65c6eb7243ffb52ffa17fdf
  | 2, 1 => 0xfc069f885fd3bf01a5e337f2ee78659afcffb79e09229f3cede38659a7cebb78e1922bf39ed2486190c8ff83f1f6df61ff1e
  | 2, 2 => 0xfd04978a5fc3bf01b5e257f0eeb86caafde7bfae09229f38ede386caa7ce3b5241b083f4926fc869f8cdffbbf2125e217f8e
  | 2, 3 => 0xfe86dfaddffbff81b7ea57f4ffe0497885fc3bce1b7e9f3aedf3824ca7ce3b6481b7e841249ef86dbafdffbff41b5e3f7f2e
  | 2, 4 => 0xff86dfafdffbffe1b7ead7fcfff86ceafdf7bffe1a7e3b7feeff865dafcffb7fe125e297f8eff824ca7cf3b7fe0010082480
  | 2, 5 => 0x8200000000903844723f20208e081c8e782493813f209296dbe001efb6d80038007209200008001000000003800000000
  | 2, 6 => 0x24982010092400038e4721b60000e3910049009038e4203f40208e39048eb8124b8e409d246000e3900049000030c4001200
  | 2, 7 => 0x249e39148fbc09278e44036d0249e311c8fec0927880722db0249e391c8ffc09270c4603f90249a28148f3c092638ac5649f
  | 2, 8 => 0xb6de3de00db65b6f8e47bfff66db8201efb6d8927beef77fff249e793d8ffc49278e4723ff0249e391c8ffc09278e4603fd0
  | 2, 9 => 0x27ff797faffc49ffce57abff027fb6877a93c49b7de5f63ff103ff7977a4bc493fce572bff0b6de3dfc8ffe6db60f7c036d9
  | 2, 10 => 0xe49e399ccfff29278e6723ff8649e391ccffd0f3fefd72fff23cff3d5caffc0f3f6dd60e7922cbfbb1cbffc871fedd72cf32
  | 2, 11 => 0xe38a68a7ce3b60839e6841249659e791fcffd19678e47a3ff0249e791d8ffc38e3922ff39ede38a48b7ce3b50439007f0924
  | 2, 12 => 0xe79e79bfcfff79e70c6693f9ce79a68b7cf3f79e6080482490a69e79bd8ffe69a78e4723ff0e38e79a7cebb78e39e69f3aed
  | 2, 13 => 0x6c9e391c8ffc0927aec723ff0fc0e979cdfcbbf0325e617f0e480e821cd249b9e79e6ff3ffde79e399ecfff39e78e47a3ff0
  | 2, 14 => 0xfc9cb7985fe7bf26090402490b49ebf9c8ffe2d278f4723ff0fc0ebf885fd3bf032de217f0e900ebf8004921b27aec737ff6
  | 2, 15 => 0xfc20100000002400000000ff9effbfdfffffe72de697f9eff9a6cb7cf3f7f27afe737ffefc9e3d1c8ffc3f27afe737ffe
  | 3, 0 => 0x492d821a7241924ad005f8824492919b22492524a400488000000fc21d82481203f08254906410fc207c2090927f08042490
  | 3, 1 => 0x6dbfc21ffb6d9b6e4007bedb6492fdbbff6dbd24bf087fc926492fc2132000124be087bc926492f001ea248124bf087fc926
  | 3, 2 => 0x5d7ff75ff3cd975f6dd68c7124bffea7ff27dd2feda1de80f14b6fea7ff259f6dbf1bffc92fdb69c6f37003f6dbf1b8dc00f
  | 3, 3 => 0xe38fcaa7ce3b78e2d229f38ed820fcaa104125a6bf287ff9e669afc21ffa69924bf287fd966e92fc29ffe4bb24bf0a7fd92e
  | 3, 4 => 0x492fd31ff6c9baebf2afff9efebafc21ffa69baebf2afff9efebab48b7ee3b7aea40048a080cb2fcabff65bf2cbf087fc926
  | 3, 5 => 0xfd2904122900364bf5e7fdb2ed92fc61ff249bf03f5e257f0efc0d97885fc3a403f5e0412086d2fd31fffc99b4bf087fed26
  | 3, 6 => 0xffb0104900003ce4001240ffafdfbffffbffeb65e69ff8effab4cb7ef3b7f4bf5e7fff2efd2fc61ffb49bf4b65e69ff0e
  | 3, 7 => 0x492ff31ff6c9924bf887fc926492f39122490124b6cc69db064929201220001b27fec777ff6249ffb1d8ffc0927ce4723ff0
  | 3, 8 => 0x6dbff31fffed9b6ff887fedb66dbfbb1efffd9b6fde47fbff46dbf391eaffc1b6f6cc69ff966db920122924124bfec7fdb66
  | 3, 9 => 0xefbb68b7ef3f72cbfeeffdb6fa69ffbbd8ffe5bfffedfffff76dbffb1ffffd9b6ffec7ffff66dbffb1faffc1b6ffec4cb6d0
  | 3, 10 => 0x924b6ce1041264924913349269249244000003f6fffe7ffffefdbdb79a7fe7bf4b6de69ff0eefbffbbffffffbeffeeffffff
  | 3, 11 => 0xb6d93de00db66493fffb75b6f924fffe104926493f99040000924f7de104926493cf5001240924fffe1049264936df001208
  | 3, 12 => 0x9e7ffff935d6e79f6dd60c7129a6ffff934d2e4fffffde92f993fb6c77a03c76dbfff8dd24fdb69e6e37003edb7fff8436d9
  | 3, 13 => 0xf3c92442082034d3fff9f1a6dd34fffe304926cb3fff963ae9b2cfffe10cb26493fff961a69f24fffe14e937493fff851a4d
  | 3, 14 => 0xda4fffe956d3f693fff841249b64fffe90fd26d93fff843649924fffe906d27cf3fff9f3aedf3cfffe30cb27cf2db39f38ed
  | 3, 15 => 0xffcfffefdffbfff36df297f8effcb6ce7cf3b7f93fffa57f4ffe4fffe10d927f93fffa57f4ffe4db7c85fc3bf92491002400
  | 4, 0 => 0xb6dfe65d8b6c2db7eff723ff8b6df7dfd8ffe6db7cf5723ff0b6db6cf58f3e6db6491402490924ffffd86da6493fffc41249
  | 4, 1 => 0xda4ffffdd6dbfdf7fffff3ffdf7db6cf7cf3f6fbfffff6fffbb6dffffd8ffe6db7ffff63ff9b6dffff10db66db7ffd763ff0
  | 4, 2 => 0xdb6feefff65bf6dbf997fc926db6f3d5ea6d836db6df69db0edb6b6cf7e61b76da491488000fedffffddfffffb76df617f9e
  | 4, 3 => 0xff6db7da7fc3befbffffffbeffbeb6cf7ee3b76dbfffffdb6fdb6fffffa6da76dbfffeddb4fdb6ffff3249276dbffd7fdb66
  | 4, 4 => 0xffffffffffffffffffffebff9fffffff32db67fffffd7ffff6ffffe65ffb6dbfffcf57abff0fff9245229243fdbfffffff6f
  | 4, 5 => 0xfffdb75a39e4bfff4d568a790fffb6c77a93c7ffe79bcde49ffff93df22db67ffe4f548b6d0fff9245efb6dbffe49148a490
  | 4, 6 => 0xfffb6457eb2d3ffed914ca490fffb2c56af3c3ffecb148b4d0fffb2456ab2c3ffe49349bc9cfff924d22d263ffe49149ac94
  | 4, 7 => 0xfffd355a2fe43fff4d548b690fffd245a2b643ffedb3dfbcfdfffb6cf7ef3f7ffedb3debcf9fffb6cf7af3e7ffedb3ccb4d9
  | 4, 8 => 0xfffdb7da7fe7bfff6df48b698fffdb7da7fe7bfff6dd69ff96fffdb75a7fe5bfff69969ed96fffda65229243fff4d769bf9c
  | 4, 9 => 0xfffffffffffffffffffedffdffffffffffffffffffbbfffdffffffbfdeffffbfffdf7ffbffdffff3d5eaffc3fff6df69ff9e
  | 4, 10 => 0xffffe65329243fffeff7bfffeffff7dffefff7fffdf7ccb6d9ffff3d5eaffc3fffcf57abff0ffff3d522db43fffc917aadb0
  | 4, 11 => 0xfffffffb7ff7fffffffdfbefdfffffff32db67fffffd7ffff6ffffff532db43ffffdf7fffbeffffeeffff7ffffff997fedb6
  | 4, 12 => 0x3ffffffffffffffffffffaffe7fffffffebff9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 611 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 611 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 600 = true)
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
private theorem wjoin_576_611 : ∀ i, 576 ≤ i → i < 611 → wireDOK i = true := range_split wcheck_576 wcheck_600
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
private theorem wjoin_384_611 : ∀ i, 384 ≤ i → i < 611 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_611
private theorem wjoin_0_611 : ∀ i, 0 ≤ i → i < 611 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_611
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 611 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_611 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 611 then wireAt i else 0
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
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 1 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 225 → Z 5 i = true := span_ok z5_c7
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 225 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 225 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 225 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 225 → Z 5 i = true := z5_m2_0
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
private theorem z6_c41 : span (Z 6) 4 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1316 → Z 6 i = true := span_ok z6_c41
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
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1316 → Z 6 i = true := range_split z6_b40 z6_b41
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1316 → Z 6 i = true := range_split z6_m2_4 z6_m0_20
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1316 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1316 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 4 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 900 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 900 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 900 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 900 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 900 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744008998448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744008998448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744008998448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_114029__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (10 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (10 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_114029__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744008998448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744008998448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_114029__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_114029__k11

theorem PEqualNP.Outside.V_meta_114029__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365727229298692905112754714574848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114029__k11.Seven.upper, PEqualNP.Outside.V_meta_114029__k11.Seven.lower⟩
