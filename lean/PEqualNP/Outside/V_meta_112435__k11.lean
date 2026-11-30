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

namespace PEqualNP.Outside.V_meta_112435__k11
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
def goal_63 : Nat := 0xfff0ec0080800000fff0ec0080800000fff0ec0080800000fff0ec0080800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(7, 23), (10, 42), (11, 43), (13, 45), (14, 46), (15, 31), (15, 47), (19, 23), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (24, 56), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (34, 42), (35, 43), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 56), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [7, 10, 11, 13, 14, 15, 15, 19, 20, 21, 21, 22, 22, 24, 25, 26, 27, 27, 28, 29, 29, 30, 30, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 44, 44, 44, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [23, 42, 43, 45, 46, 31, 47, 23, 52, 23, 53, 23, 54, 56, 57, 58, 31, 59, 60, 31, 61, 31, 62, 42, 43, 52, 45, 53, 46, 54, 47, 55, 42, 56, 43, 45, 57, 45, 46, 60, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [56264729308472, 33174815452458, 16609330081047, 16682159707949, 31951003331095, 45248337619501, 32053594107188, 56264763125044, 48507848701994, 48546872502829, 56251843745592, 43057906463789, 56204396538420, 45196428915754, 45204785207096, 45247987198509, 33153105734964, 32075322496813, 56264577659960, 29812109158935, 48568232061496, 32105571363351, 45205389842221, 43100688362804, 32062386607917, 48443426346794, 56264561536312, 33110594431511, 43070439036717, 56264727407160, 48507613818168, 32054032476695]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 12
  | 5 => 206
  | 6 => 1225
  | 7 => 846
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf33b86afeaaa7bf8dc95872dc5d85a32b9c42156aaf3dd5e9f52f1159b603b39346d0bfd2a1d42432235bf8920120804
  | 5, 0 => 0x423b8fa04230d56341c5326540dddb253e7115d43e400e993e04ca573d2cd9cb3c753dcd3b821b443ad217bf39c049623900c00538615cef38070ac6357175583525e02234acfa773298c17d32410d08323190403215bf2931b7e9612f9431dc2ca78f932bfaab7f295d55f0285ad35827f7986f27d74021245af0b9227c813a2249b8ef2235bf89212a8ed5210111c11fcacef91f44884e1f139f521de1169e1a80afc11a804a521a616ac41719b46515413ec81344b6ad10b7938710aca8b5104f0ba20d51f9b10cc5f20b0c7120ee068f7f4c0524cb04041930c10403f2e0036a2c060300865902f5ae1f02bdb0870208b0e301e89d4c00cf9f6500510f91
  | 5, 1 => 0xa12b0dc49f21c5d89c96d77c9abf874b991ded8c963121a1943d927693fb258a93b3f2b08f34ed178d278fcb8c4b3e8e8a0cdbb68912fe2983ac1cfc8251c1f4817bd0ff7f7df1da7f56d3487f415a807dfe02057b94720f7a9d3b4079e401b87819c419767ce234767a422e7659f05b74b0c773746cdba87366dc3472b851a972764bc671b3d353705f30b96fd36ea66cc4e2ad69cc509967a89914678cbcd5662fb18965d6d8556599df4163b616306396a9796320c17462531cc8607941a7600683de5fdb16f85fd9e9c25e56b7345c1dbd5c5c05ed625a52694e5a11b16059323e8d57bccbeb515079bc5095765d4f29cdb14a4ec2c1497ae89b48ea7d82
  | 5, 2 => 0xe727e803e6e98225e6b09b48e48ce3c3e3d2965ce332ee09e2f6cc49e1528627de9c15aadd02171adc7213d3db204764dadcfbbcd80e986fd769ce4bd58f595dd3a67587d34a3534d181d968d01bbe9bce1d071ccd1695b7cb3e6104cacac92ec98706a9c6806383c5fdab7cc52b5a7bc50eb80fc3c5f56bc3158424c307a2f6c2a5644bc286ea47c222749dc0ee974abfaba86bbca1629cbbfb451dbb7cd64dbae1e5e2b9071490b7b6626eb745423eb570bb42b46b8606b40eddaeb2cc4cb8b0bff0d2b0b68054afa7c44faf500badaf2557b7ace7d5d2ab732be0aae26511a905a175a84ab352a5c222b7a49c5548a403be15a27c3f95a224c755a16c1586
  | 5, 3 => 0xfecde114fdf754a0fd0222b5fcbe428afb20a0c0fac704aff7e9dc5bf5947398f2f2f485f2f2dc26f0a5d6f0eed4b2e3ebb49d14eb7a5dd1
  | 6, 0 => 0xe77814a0e62efad0e38b01a0e214f060de3c6b80ddbb0630dd920b80dbc8ad60d8980780ce0e7820cb26ec30c2ff2a20bf49c680bed97cd0be45d6c0b3e30af0a32bd4e0a1d7b5709e33d1b0989a6b0091825ab089ac7a60890e91d0885285a087666ab0809d43707e8fdfb077d926007441a2a0742397b06fc084b06aa83e806a4c3ad06a0f18c068c446b0652af260625450a05a0820c05681a4405494816053de0eb048465f5045dd3cc0411e6180401a09603f98dac0342f314032c26c102906046027876f20268e32c021990c1020c917501d1a7a201cfc9850179c445015e878b00f5e29e00e02a6600d2cec200b86086009da5a0005a11b800094a57
  | 6, 1 => 0x195bbb351943efde1939724f190f85b218f7901a18a57000185566df184b88561802f9a117b577ad17a4fc3a1766b2a6173201d6172c9edc170cfb1116f2b713164f46e11628284f1627d0d11612af8715c7d8c515ad4233159f17b1156585c315231f5a14fbe9f214dca63e14b67c2e14ad26c71450c3d014390a691413f80813f8877413ae301d13a0a4171388ab8e1357029e133c75d61333d470130068031265c71612529928117c6c9f116e904711647fb01120eaba10f3629410e4d0ef10cd1130108d6dfb1066bcba10583fa810306e620fba7d9f0f8c5d7b0f4cb4460f3aa9430f2d224d0f25242b0f1fda390f1d4f220f1b2db00eeb19200ec97f57
  | 6, 2 => 0x26bbc30c26b7adad26a38d712686b2d4264d853d262c23dc2606421e25ff44b725c3930125c3638f25939c472592aa48256a41f2254d6443250324b1247d35e9239759de23844d182332c8b522ff1e5d22cbf1f522c9969a228aa4662225c94e21e610cf21c625b8215bed4a21442ef420f75b5a20f4f61620cce04720b95de6209e212c2079e93120232cb22012dee11ffca32d1ff381511fe453301fa9db7a1f87832b1ef4fbe41ed5cce91e94d6421e2ab8551e19118e1e14779f1e080dae1d9d3f6a1d9b67cf1d7e276b1d5b138f1d544d791d5416331d2b5d6f1d25ea6d1a81c5dc1a2642291a00c9e319c2bfe6198ff65619801457197916fb195d11de
  | 6, 3 => 0x34ff4d9c34ecdbd434d3cd2334ce342b34cd8b4b34477e9433905d713334e2be332e55083245439f321213ce31edca9031b7e961315a4b08313fbe6c30d9089d30cbe07c3073fd1f306914e6305a5ddd3058c0652ff0bbd72fef42932fcd0ab62fbb95322f7745ae2e6cbbee2e63948d2e5ce8c32dd3b0c72d60e8a72d15b2c82d0276a82c6fcbe02c1706cb2c07d9562bdc6d1a2bc607db2bbf7a532bb8dd9a2ba593ef2b2d316e2b0ee77d2ae09e972aceb5e62a8547b72a7268282a6b7ecb2a37a9762a24ac5929e98c4a29bfe8eb29b13d062986c81e293ab39028c5c21528b1a475287524372857ee9b28361d3a281185382771742227651b7526e13c53
  | 6, 4 => 0x4114ea4140e7b5f640e41ea940af25043fed9b6e3fd5f3be3faff9223f86683f3f6dc2573f60f5943f4d2ac13f331af23f0f2d2f3ecc08ca3e34a48a3e3495853e275b273e2197f13e1787fc3e13f52c3dfc6d5f3d75b7c83d5525143d1b87e03d1a2b013d0964093d03a79b3c9b23ae3c998df33c9377be3c88317d3c631bf23c585c8b3b737cd33b2b8c203afe19303ae911df3ae7d0a73ae393553ad5131c3a9a58ff3a78491839d5d0ac3990601538df7fc83882791f381b167138167ae63812bc1737e6ab7d378b21f73738c8fc372947ae36a75b37368e5e27367e8188363250b435fe914d35bd609135a9023835a6fa08359e051435676a72354ed709
  | 6, 5 => 0x4d94e8e84d54c2514d5425494d4ed8184d4e38404cfc41ec4cf673834ce105324cca02a64cc978274c90df3d4c4ec5324c4210494c0777b84b6f44bd4b3cfb964aee035f4ae52d904ade30344a75b95e4a6c9adf4a5bf5944a1021ad49a357c5497ae89b4979c31949789ecf49363034491b744b490a15734900d6a348dc2ce348b4a173486b64bf47ba61314768e36447680e00476781d14745c130471dae0346d93eaa46c276fb469a772545fb5cad45f6acbe45ecefed45492157452209ab4509764244bc1bd744a77b0d44a5e0ed445a1ada4423555643d99d0543b92ad9434afcaa42ea2c6741d0b38c41b3ba1841676f024160b7954151da4c411f3911
  | 6, 6 => 0x5a7fbe6f5a4a35135a3058975a2adb4e5a14b5e059a3ccad5951222e59103f3e58c3bd3f58bb75dc58b8db0a589808915890fe3357e86c0c57936a2d57701574575a7dd1575614875722f9d856cf1f1956934c7f55b5fbe655b48776550abdec54d31b0054b5fefb548d40e6546fa0ed5448f6175415a57f541366c4540c6968540072fb53d9e84553b3228f53924461535ea7665346aa8052f41fe152e5fe1d52db19ea5286d61a52384ea751d9883e51b6349851b33ae9515e6cf95135f96451042cd0502fe9645018a23e4fbf89bc4fbb12c84fa8ae874f6cd6a04eedba2b4ed841634ebb874b4eac93ee4ea3d3374e87b7754e4335134def34be4dea550b
  | 6, 7 => 0x671e27a76710b3c066f9fad266ef3cf966797bcc664c1a9c6647b12065ab0aa86581a1616564cbee64cf1649649f5b6c648dba39644cb1436403955063ce05fd63a95cdc635914826343286f633110a763289ee862d7517862d0bb8b627534ba624a6bf46216db6261aa4e786191bb0f615ffae86134f99961313ef8612fbfda61104d2d60c77e4560c1d9826093b99460585bb0605629eb604a91e85ff46bb55fd341775fd17b735fce5da45fb4ab965f634dc05f4090245f23304a5ee1a3815ecbd3fa5ec601e05e3cc9e45d9d2f0e5d5613a35c8091a95c7be4695c6f92b05bfcaf825b8cab0a5b4466685abdb0d15ab9b32d5aaf9ff45a9fccc95a974a72
  | 6, 8 => 0x73b415c773aa2f2d738e49c9737d9e1e737be103734368da7318d351722597be7206a3bd71fe82f271f19c6b71dac97b71ae50c37188ef74717e0495717e035e715b5fcd715462717152866a713e117a710ecc7170f933f070e8ab1970caec667094df4c70744668705b80cb700c30a96fa29ee66f8047b06eb8acbb6e9c42ba6e9074446e80a1196e67fb316de88ffb6dc5ca206d6cc0b86cfcb53e6c6352d66c08eb346be0f61b6bdce0266b9577d26b748c796b679d276b522afc6b50e9c46b324e146ad09ef86a937e0a6a77798b6a726ffa6a5b304c69cc5099695fe4d26924ae7568fc363068eb923c68c1a9c46814245667f43b14679aee0e67961ed3
  | 6, 9 => 0x8285f21b82435bd3821f4db581f7e2f181e036f781a0e25b818c4e238115ff0681029ce380a10d8b808bda1d802683fb7faddf877f56d3487f4fc0ba7eada4507e685c9b7e584ddb7db7515d7d81f04f7d36d36a7cea5cdb7c948efd7c696c817c470c857beb928d7b8035137b78f9ed7b370d257aa3eb637a8400097a808d847a2ddffc7a205e4e7a04431079fd4a7279c8215079baccb279a27f9c78eaae9c788e6d497884f44f7848c61c782a92d077fb0f7d77aeda4d776f8041776634ae7741f7fa7730f7cf76e3448f76b49a0b769216397656090a762b425075f19626758b22c875812e52757b6326757b05b375728f5f754db8f974fb71a573c1b73e
  | 6, 10 => 0x9093fc1290571a8c903c5a948fcc66dd8fbd827f8f4951688ebfe1518e03bf888dd4abe98dc9aa2c8d87724e8d5612568d5331338d37ced38c9e347c8c6cdaab8c65c89f8c22ca0a8c1825a18bcca44d8b2a03508b08e5e68af03ffe8ae92c2b8a71e7b58a3e9f4289ceeffa89b7e9ab899b0ae2897b0b7388f8e66888a54dd58884cad288747dc68847cad2883bcfd187d5f9cb87b5aeb6875f26c0875c9fc486ee53f2864adbad861f1503861b183485a6dfa285972e5d8587a68e857be1938549ee91853c341d84f91ec584d4a58184bd147584a4658f8478f1b38459391a83cd53da83bd106a83aec6b883a5c4918398f88d833ea177832abff282e56485
  | 6, 11 => 0x9cbc28c69caa7f969c64f7779c3e1d799bbb9c5d9b6f75cd9b41a0529b3834b99ad547e79a9a17399a9475c89a8472b59a61b0119a6137be9a2c86ee9a11fa269a0a351c99f75bf799f09f9d99b5081e998f058e9941429c993d5a9198465a7d9833061297f66f0a9779ccdd9758a7fa9702e51d96ea78a596aeccc2969ade58961a90139601fc7395f2c4f69569885d9551033e94f6d35694f42ed794c8a9a7949861fc9483544a946cae6d94649efa945f04c8945ed84394371f1a9432c461940a0bbf938889679387f313935fdfe6933cded89333919092e3794a923b4d4391c45f66919859b6919171769183b6729176040691434a08913376dd90dff35d
  | 6, 12 => 0xaad92bafaacf6b57aabbbd70aa35f153aa08b27ea9f65c2ca9f38682a9ea1398a9e238aca99e78cfa9725e48a956a8c8a93f0c6fa9115877a8bef6f2a8b72938a84056b2a7e51e89a7876473a780d10ba76625afa74832bda7413c57a71db328a71550b8a6fe2c77a6da3be5a6d91a4fa6c6e40fa6c563d3a69c0578a6703293a65ba9b5a6402e78a6234fafa5f068aaa5894032a5860be7a52d92a2a4f04939a43df383a4234eb8a2f6125ca2822732a258083ca252df2ba210f606a1550e8fa1340583a107b81fa07a0ca7a05598a7a04e9b4ba04a47ba9fe0a72c9f90bdbe9efa81329ed1144e9e7a808a9e687bc49e2ee33d9dd25b2f9d41f95f9d07c8ca
  | 6, 13 => 0xb80a1764b7fbe3dcb7ed4b8fb7b29f24b78887c6b74203acb6d032a5b6cdce7cb68a4ec4b62a1246b61648eeb600477ab5ca5f92b5a724e5b587f407b52bf568b51e74c3b4b3b0bbb4aae872b4a9ac4fb4909cdfb47eb3d7b47a33c7b45b73bdb4366cf7b4124c57b3487eb5b321bfb6b2e55436b2cad819b23e9c82b1acf4cfb18b9d34b17f4a1cb17f1823b0c28d96b0b59da7b0b4d9f3b075012cb04949e8b043c4f8b01037e0b00776ebaff7af2daff18c23afde282faf9b4665ae2d2d01adeb096cadd5a20eadd15b64adc40645ad5e3b4dacf202e9acb904a5ac9c265eac37cd3bac05f031abcc40b4aba01d84ab954ab2ab857787ab6263abab2d3a89
  | 6, 14 => 0xc5de68a4c5cbebe2c5938cacc57a8edcc56ca22bc52b5a7bc5017b19c4f8b4ddc4c81de5c462f2bcc4573584c44b3c18c444b9b7c43df964c3fc7435c3f10c30c3b82b9cc36ff81ec2f26ad5c25868b0c2278493c20ef12ac183ea12c094a830c07d2ccfc0703ce0c0507792c0365962c02eaaf7c003e921bf8cf89ebf3f03b7bf176b9dbec8ed76bea02e3bbe4c855bbe4b7f02be33f1f2be251f1ebe1a6529bdd1f6bdbcf785dabca2df68bc82cd3abc75785abc73d320bc526b07bc036cb8bb77577ebb5abcbdbb2cd60fbb1e73e5bb1d02e4bab9d668baa7b85fba7213bfba3f65f1b9e46027b9e31327b9cb3344b94dd641b9071490b8d98466b84e8d88
  | 6, 15 => 0xd3bb1c89d3988779d38a77c7d33f3190d312589bd3011eefd2ce36d3d2bb76ced2a19f05d24421bfd2422f7ad1fba9c4d1d895e8d1a36cc6d15bca1bd123383dd0beb1c4d0b7b468d069b8bfd04f4769d0313763cff0f89bcfe7f674cee07796ced6efc8ce64c7f7cdfd96b0cdd158b1cdc5c0efcdb7ea88cdb29d5acda6edc8ccefe047cc5fb16fcc238b32cc05959acbf33513cbd0e412cb839d53cb6d6a53cb5c7530cb078697caf4afa6caaf2155ca95a00bca6a4f5aca640fbaca30b0e2ca0f04f8c9e5f66cc912620fc8f46d55c8e55ee7c8d6c0e0c8893e68c861adecc85f8827c81835dbc7af3e81c74b3492c719b06ec6e5a80bc606effbc5e4b17f
  | 6, 16 => 0xe24d63abe21c3aa4e1f5804ee1933521e12017c8e1091038e0d380e5e07e4a0ce07950fde03b2f70e0231ebddfb2d70adf722cd0df2a9a28df0a453fdec2fc49ddb835e9dd780f48dd2e1100dcf881addcd8bc5fdca9a128dc98bf8fdc8c2deedc68c8a8dc67e647dc0f5572dc078996db8b834bdb70220adb6c606cdb039208da80909dda5e0d86da499a3bd9c9a431d9b42b69d97c2dd1d9022a6ad8fdbd27d8af0c8ed88dc970d87318dbd801cf71d7ecf578d7b0afd5d7af302cd7a547b1d775e161d758cdcad72b0c30d6f41cafd6e9ac51d6e942bbd6c76f17d643a811d62dfe99d4fdd7eed49a26f2d48eede0d48aae64d459d9bfd3e42eddd3ca4879
  | 6, 17 => 0xf0d955fdf0afaa15f08f9b1cf06d023ef054d6b3efeea7d8efddbdf6efbc91e9ef990b2bef37de27ef370ff6ef094758eed5bc1dee4b6999ee086729edf3e471edf2d3c0edd831afedd0674eecd78c36ec793d68ec469e9cec40473cebf5631aeba47f2aeb6d7619eb60b92eeaf69719ea18acbfea0333f7e9f56816e8ee5800e8b6f010e8733081e8715a10e81bb841e7ab1cc9e788c630e76b25ffe701b92ee6dc491ce6c678e9e6bd83fde6b09b48e6a3e1f4e689cb6ce65ca490e59f57d4e598f35be597b23ee572c578e55cd9d3e546899ce5118335e4d0671ae431cb3ce4162ea8e41076fbe3451700e32f9e38e321e133e3120e08e2f7c53de28233c5
  | 6, 18 => 0xfe98a8b3fe5e11dcfe46eaa6fe1b79eefe1216f5fe0fd99afe08e54afdff2131fd37faa6fd1cb711fcf7cf8afce9afccfc7258b5fc194883fbb00253fad88e56fac1ce00fab7042cfa876b37fa407ab6fa0ed644f93afe84f8ce71c0f8c7445ff8c33da4f8bbc772f87bb36af865492af813c818f80e7297f777e805f74a96aef719df12f70d7b72f6cbef38f6ac6bfff6782336f66aa5d1f64dca9cf61a9dc8f58341b2f582fd0ff55a79e4f50128d5f4d2b85ef48d1ed8f45bbec9f427506cf3ba14f3f3521ca4f2ef1263f2b26476f26d34e9f263aa93f251f23cf1e52944f1d2a76df19d343af16f0b5cf13b4365f1258b2df123be55f118a607f0e30667
  | 6, 19 => 0xffcd5bcdffc422c2ffacf1c7ff7c7c7aff7150baff63f199ff62afe9ff1950a2fed977ed
  | 7, 0 => 0x108d6dfb107e9cd91073d4a310645627105b00a6104edd5f0f1d4f220ee46b7e0eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a8102840a4423ee0a37662809559fcd092efea2090f95ba08a9cc26089f33cb087666ab086460ee07fa652907ca88f707978f740758a4b0072cc772071954df06fc084b06edc883068b88000625450a05fd5b980580a2f7053de0eb04d5ab2904b5c5ac04971f27048961b60431d14c041f65f1040f9ee503ce0a45027df79d024753ff0238f22e020c91750143c50100fce9f100f5e29e00d2cec200bf5a2e00a9b6ee009da5a00096d21400276699
  | 7, 1 => 0x2458c7552452cdc42427675d241d4e53241544ca233e2fb2228fb07b228477082264100421bd913e216e0155216351582151742e20cce04720c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f492012dee11fe5ed231fd30aa21face0891e268b4a1dc4750a1d96888e1cf06a0a1c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a0381c219a03eb41961774718fbccf418723762184b885616be2ba416a993be1660a9ab1628284f14ba503714b33fef148099ea145da40e13b45aae139ddeb4137a88fd13659f5c1318f67212718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6
  | 7, 2 => 0x3686c9cc35ee7aef35a0434c35847f2a35428393350038443499b06f340c034a33cfe40333c9d70033c0338b33ab47e9337bd49d328c7aad3237c45431fb38f831b123d5317830773155c7bc30da0ebd30cbe07c30ad98653073fd1f305e65283058c065302f7f702ff722cb2f7ab1342e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2b832bec2b60b1d12b5a38e42b3059cf2b0874212addca162ada44522ac462452aac4f872a9081922a70021029a703d0299997342962d87d293ab39028f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a86726e9630d26c4925a269d98d625f1c52f2527789824fc49b024de8959
  | 7, 3 => 0x47b89e9c4769b0084745c13046e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed0452209ab4509764244a77b0d443626984421c37643839dd5437ad2c4434afcaa4318d0d442d7453841d1bbf6416bc30e4136a7ba4114ea4140cf7f4240cd6f44405b27603faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e325e973e275b273e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413d37f9163d1b87e03c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53b2b78583ae7d0a73aca590b39084ce838ed936338c478a83882791f3800e7bd37f376e3378b21f73728610b3726a6e3
  | 7, 4 => 0x5ac0007d5ab9b32d5a9fccc95a2630c3592c7405591f854a58f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755b5fbe65597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d530589cf52d4c1bf51f3fa1b51940cc75153fc53513ad299512d879150ce331750c8629350b4682e50a645c1507949fc505828d05040efe95004196a4fed32064f161cee4eedba2b4ec2265e4e0075444def34be4d2b8bad4cf333df4ce293504c7f67984c2c42b44c06b8254b2203364a73a3844a3abaf44a1f669f49f6935349f314bd49d7509b49a63be64926913c490ff18948f330194887870648509f2348476cbe47cd49bb
  | 7, 5 => 0x6d2c97716c6028536c1b06786bd916aa6b528ff76b51130e6b3372286a7a24be6a108697698ccbd569312ed5672bcafc6710b3c06645b3a565fdd91265ea6b2765cf800f65b1cc9d65440bea64de2bae648dba396438fd206424cfef6403955063e804d863ce05fd62ec02f962c48a1a6222d9da61e3275261e1499461ae9954617cb57a613ba461613564c160f571d2608d6d4460603be86059882c6058469f603a407f600317915fd341775fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e75f30c5e3d3ec55e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5bfcaf825bfab1675b9972ec5acdc93c
  | 7, 6 => 0x80aa0906804e352d800c08e37f22a5e47ed86a567ec4ae837e6820437e584d187d81f04f7d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf7788a0f2b78247a4177fb0f7d77c869c377aeda4d77a4d5ec7733446677161f9976b49a0b75c3fba275a50a60758f9198753e177d74cbf73073e3ebe173c9d6b47333f1ae7220167d720dae277202970771d4dc2b71c04099717442d67147ddb070caec66709395f4704d82d86f5bd5f76f2c12466f1dcb1d6e80a1196e67fb316e1475e3
  | 7, 7 => 0x96d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f6d35694f0857b94c9b8e9945f04c893d864889387f3139306df01922d4f2d9224dfdb917853b2915e8aef904ea41b901a8c909010ea5c900c538b8f8d1c798e2d73338dc45a808d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea418a3e9f4289b7e9ab899b077d898ed1d7896d46be895c5ce488a54dd5884a1a7e87f4901c87b5aeb68786864c871cce66868fea9e8654e0008600eacd85a4aeb3856bdd25855517268533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc98285997581e036f781c9af7b81317bb08115ff06
  | 7, 8 => 0xacfa5fb3abd1ce00abbc5538abadfb45aaca9169aab824efaaa2ac27aa62649ba9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea6efb4ada66b02e7a60e237da5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa3c0adf6a33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a7a04e9b4ba0451f0a9fa82ea49f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9cd679fa9cc9eb919cb62c479c172ec79afd85b69ab8b7ce9a2c86ee9a14481b99eeea2499a208f7997ef51b997cdd4f9949cbf999330d2b98c0fff4983672d697f66f0a978f8c239716e5d696f293b4
  | 7, 9 => 0xc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc0703ce0c003e921be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bcd099bebca54e74bc960069bc5d01e8bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbbc7ff23bbc7a3ecbb8024b6bb5e035ebb1d02e4baf3eb10ba963ebeb9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b511a1d5b4fc0d5cb43a8cbdb4368c92b4366cf7b3df80e7b3573cd9b32ec8b4b1679528b151fdb6b0d55eebb0b74e4ab01eb719b01037e0afa94676af9b4665aed44ea8aec04cbbae9f33ceae7dab5fae5d2921adbee75dacfc9db3
  | 7, 10 => 0xd5bfeeb8d541c232d5067746d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed3460116d29d4c98d1fce127d1f178f1d14559c6d0bfbff8d04f4769d04b8feecff0f89bcfcea77fcfb0d4cfcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65ccd974070cc35c40ccba5222acb54035dcafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c8893e68c85a12cdc8261d77c74e1866c74069bcc730abb0c71353fdc6d6c48fc5e4b17fc5dfd410c5c1d921c5622e4dc54ce7a6c54bd80dc5475b0fc532d206c4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3f10c30c3c4d2fec32c5e84c3210f03c2605d6dc25502c8
  | 7, 11 => 0xe5c8a6d5e5bf0f32e5a9966ae535fe94e4bbaa12e4716d0fe3b8f07de3b4f0e8e3451700e334c597e27d7739e26bf825e1933521e16a1d4de15485dbe1470e65e1077c27e08f6067e07950fddf1e7feedeee27ecde5fb41fde5f78ecde28007ade00f521ddfaecbadde2ecacddba8595ddb835e9dd64d1eddd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821dc3ae71ddc2d1153dc07c560dbacb6aadbab524fdb8b834bdb399693db213e0cdab80af6da86b7b4da7de24fda1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed6814e29d62ae13dd6046ff9d5ca0780d5c7ae39
  | 7, 12 => 0xfb643083fb579f69fa9f5b04fa42ca62fa0265aef9ce9059f9bc3353f978b0ddf91bc0fbf918b0a2f8e49492f8d00aecf7d55f41f799c4cdf78bea83f76d0a1af738a0e1f6a2d07af6782336f672b767f62e76c6f59d2901f5355a2bf529912bf50128d5f48b452bf365d986f2efe03bf2bf0bd8f2b3260af2b26476f2aa8548f283dbbcf226975ef2184e9af1ca359af1c331a0f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21ec8750edebfb57f7eae4bbcbeaddbe6fea18acbfe909a3aee8f85e2ae8e3d4aae8937318e78db220e6a3e1f4e64adac5e5e68811
  | 7, 13 => 0xfff6037cffc22430ffbd0a64ff7b92f2ff63f199fea9ff6bfdf88911fd53b015fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb70b073
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410ec3f10c30b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xf0f00000f0f000000ffffffffff000000ff000000ff00000000ffffffff00000000ffffff0000000000ffff000000000000fff0fff000000000ff00ff00
  | 0, 2 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555000055550000555500003333333333330000333300003333
  | 0, 3 => 0xffff0000ffff0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff000000000000fff00000fff00000ff000000ff000000f0f00000f0f0
  | 0, 4 => 0xf00ff000f00ff000f000fffffffff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff3333ffff0000ffff0f0fffff
  | 0, 5 => 0xcc00cc00cc00cc00aa00aa00aa00aa0055005500ff00ff00550055005500550033003300ff00ff0033003300330033000fffff000fffff000f00ffffffffff
  | 0, 6 => 0xff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000000000ff000000ff000000f000f000f000f000f0000000f00000
  | 0, 7 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff
  | 0, 8 => 0xf00ff000f00ff000f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a05550555055505550505050505050505030303030303030300ffffff00ffffff
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f00000f0f0000
  | 0, 10 => 0xf0f5f5f5f5f5f5f0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff
  | 0, 11 => 0x22222222aaaaaaaa2222222222222222111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 12 => 0x33333333222222223333333300000000333333003333330033330000333300003330333033303330332233223322332233003300330033003030303030303030
  | 0, 13 => 0x33333333ffffffff33333333cccccccc3333333377777777333333333f3f3f3f333333333333ffff333333333333333333333333333300003333333330303030
  | 0, 14 => 0x3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3377337733773377333f333f333f333f3333ffff3333ffff3333cccc3333cccc333333ff333333ff
  | 0, 15 => 0x55550000555500005550555055505550554455445544554455005500550055005454545454545454505050505050505044444444444444443f3f3f3f3f3f3f3f
  | 1, 0 => 0x555555555555ffff5555555555555555555555555555000055555555505050505555555544444444555555550000000055555500555555005555505055555050
  | 1, 1 => 0x5555ffff5555ffff5555aaaa5555aaaa55555f5f55555f5f555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f
  | 1, 2 => 0x66666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f
  | 1, 3 => 0x8888cccc8888cccc8888aaaa8888aaaa888888888888888888888888000000008888000088880000880088008800880080808080808080807777777777777777
  | 1, 4 => 0xa0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000a0a0a000a0a00000a0a00000a0a00000a080a080a080a080a000a000a000a0009999999999999999
  | 1, 5 => 0xa2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000
  | 1, 6 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a888a888a888a888a5a5a5a5a5a5a5a5
  | 1, 7 => 0xaa88aa88aa88aa88aa88aa8888888888aa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000
  | 1, 8 => 0xaaaa2222aaaa2222aaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0
  | 1, 9 => 0xaaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa000aaaaa000aaaaa000aaaa0000aaaa8888aaaa8888aaaa5555aaaa5555
  | 1, 10 => 0xaaaaaaaa88880000aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000
  | 1, 11 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa88888888
  | 1, 12 => 0xaaaaaaaaffffffffaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 13 => 0xaaffaaffaaffaaffaaffaaffaaaaaaaaaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaafafaaaaafafaaaaaaffaaaaaaff
  | 1, 14 => 0xbbbbbbbbbbbbbbbbbbbbaaaabbbbaaaaafafafafafafafafafafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeabababababababab
  | 1, 15 => 0xcc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000
  | 2, 0 => 0xcc88cc88cc88cc88cc88cc8888888888cc88cc00cc88cc00cc80cc80cc80cc80cc33cc33cc33cc33cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000
  | 2, 1 => 0xcccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc0cc00ccc0cc00
  | 2, 2 => 0xcccccccc80808080cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00cccccc00cccc0000ccccc0c0ccccc0c0
  | 2, 3 => 0xccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000cccccccc88888888cccccccc88880000
  | 2, 4 => 0xccccccccddddddddcccccccccfcfcfcfccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000
  | 2, 5 => 0xcfcfcccccfcfccccccffccffccffccffccffccffccccccccccddccddccddccddcccfcccfcccfcccfccccffffccccffffccccccffccccccffccccccccffffffff
  | 2, 6 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0dddddddddddddddddddddddd55555555ddddccccddddcccccfcfcfcfcfcfcfcf
  | 2, 7 => 0xeeee0000eeee0000eecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ececececececececececececccccccccececececa0a0a0a0
  | 2, 8 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaa
  | 2, 9 => 0xf0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000
  | 2, 10 => 0xf0f0e0e0a0a0a0a0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f0a0a0a0a0a0a0f0f0a000f0f0a000f0f03030f0f03030f0f00f0ff0f00f0f
  | 2, 11 => 0xf0f0f0f080808080f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f00000f0f0e0e0f0f0e0e0
  | 2, 12 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f0a0a00000
  | 2, 13 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000
  | 2, 14 => 0xf3f30000f3f30000f0fff0fff0fff0fff0ff00fff0ff00fff0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0f5f5f0f0f5f5f0f0f0fff0f0f0fff0f0f0f0ffffffff
  | 2, 15 => 0xfafa0000fafa0000faf0faf0faf0faf0faaafaaafaaafaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5f5f0f5f0f5f0f5f0f3f3f3f3f3f3f3f3
  | 3, 0 => 0xfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaaaaafafaaaaafafaaaaaaaaaaaaa
  | 3, 1 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfccc
  | 3, 2 => 0xff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 3, 3 => 0xff00ff0000ff00ffff00ff000000ff00ff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00cc0000000000
  | 3, 4 => 0xff00ff00c000c000ff00ff00aa00aa00ff00ff00aa000000ff00ff00a000a000ff00ff0088008800ff00ff0055005500ff00ff0033003300ff00ff000f000f00
  | 3, 5 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc000000
  | 3, 6 => 0xff00ff00ff55ff55ff00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00
  | 3, 7 => 0xff33ff33ff33ff33ff0fff0fff0fff0fff00ffffff00ffffff00ff00ffffffffff00ff00ffffff00ff00ff00fff0fff0ff00ff00ffccffccff00ff00ffaaffaa
  | 3, 8 => 0xffaaff00ffaaff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ff88ff88ff88ff88ff55ff55ff55ff55
  | 3, 9 => 0xffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000
  | 3, 10 => 0xfff00000f0f00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffccccccccccffccffcc00000000ffccff00ffccff00ffccccccffcccccc
  | 3, 11 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0ff0000000000fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000
  | 3, 12 => 0xfffcfffc00000000fffc0000fffc0000fffafffafffafffafffafffa00000000fffa0000fffa0000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0
  | 3, 13 => 0xffff0000cccc0000ffff0000c0c00000ffff0000aaaa0000ffff0000a0a00000ffff000088880000ffff00000000ffffffff000000000000fffcfffcfffcfffc
  | 3, 14 => 0xffff0000fff00000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000f0f00000ffff0000eeee0000
  | 3, 15 => 0xffff0c0cffff0c0cffff00ffffff00ffffff000fffff000fffff0000ffffffffffff0000ffff5555ffff0000ffff3333ffff0000ffff0f0fffff0000ffff0000
  | 4, 0 => 0xffffa0a0a0a0a0a0ffffa0a000000000ffff8888ffff8888ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0f
  | 4, 1 => 0xffffcc00ffff0000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffa0a0ffffa0a0
  | 4, 2 => 0xffffeeeeffffeeeeffffeeeeaaaaaaaaffffeeee00000000ffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00
  | 4, 3 => 0xfffffcfc00000000fffffafafffffafafffff0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 4 => 0xffffffcc00000000ffffffaaffffffaaffffffaa00000000ffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfc
  | 4, 5 => 0xffffffff00ff00ffffffffff000f000fffffffff0000ffffffffffff000000ffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffcc
  | 4, 6 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f0f0f0f
  | 4, 7 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 4, 8 => 0xffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafa
  | 4, 9 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1f876ca91a900076dd8490a94001e9771242a5000849f867553400221761242a50007e1242a4284001f876d2429500076d242a41f48ae126754f2a54007e1db420a94001f876d242a50007e1db490964
  | 5, 0, 0 => 0x1ef6a56c454e35001f87859d490a950022b7e1b3555195001e96756c480e35002157e1b35b09d50022b7e1b3490b05001f86b15d46ce350022b849b353ca95001ed6cd6c464d450022b7e1b3490955001e967568490e35001f86755d2a46a5001f867d6c490e350021f6cd4f490e35001ed6cd6c5112458ae086754f490e36
  | 5, 0, 1 => 0x1e96cd68480e35000007e1db490a948adf867559490a960022b6cd6c490c850022b7e1b35b09750022b7e14b490e350022b7e1b35b0a050022b7e19a5b09d50022b7e1b354c6a50021d76d4f490e35001d76755d490e35001f877d9d490a950022b7e1b3490575001e96756c490df50022b6714f490e35001f87a59d54d245
  | 5, 0, 2 => 0x21a6754f490e35001f87715d490e35001e96cd6c480df50022b779d8490a95001db5b12438c1f50022b7e1b355d245001f86755d490a95001f86755d4909650022b7b5b354d245845b35754f490e360022b7e1db490a95001eb6756c490e35001f8779db490a950022b7e16c38c755002477a5b354d245001f86754e490a95
  | 5, 0, 3 => 0x1e96756c444e350022b761242a4385001f85b12438c2850022b77995490a950022b7b5b35552450022b6cd6c4908e5001f869961490d45001ef6cd6c454d85002216556c490d150022b6555a448e350022b7e1de2a46a5001f86cd534900c50022b7e1242b4385001f86755d490da50022b81db353d245001f867563454e35
  | 5, 0, 4 => 0x20a7e1b35b1195001df6cd242a41f5001f86cd6c38c6e5001b35b12438c2350022b7e1dd490a958ae126cd5d53ce360022b7e1242a4275001f8779242a40c50020a6756c490c650022b5b12438c3f50022b6596c490e35002217616c490e350022b6cd6c38c715002217e1e2490a950022b7e1b354d2450022b7e12438c5a5
  | 5, 0, 5 => 0x1f86a563454e350022b7e1de420a95819f86756c490a96001f86b15d490a95001f876d6c490a950022b7e1de490a950022b7e1de4909658adf875d9d490a96001e967559490e35002216555a490e35002116756c434e35001f877d242a4385001f876d6c490865002117e1b358ce350022b6cd50490e35001f8575242a43e5
  | 5, 0, 6 => 0x1db7616c490e358adf8779242a43868adf86754f490a968ade96754f490a968adf86754f490ce68adf876d4f490a96001f8791b3490a950022b7e19d54d245001e96754f490a95001f86b15d490da5001e96756c490d05001f86cd6c4908a5001f16755d490e35001f876d4f490a95001e97716c490e350022b761b3428a95
  | 5, 0, 7 => 0x1f877d4a490c358adf86754f490b660022b849f86cd535845f86756c490a960022b75db3490a950022b761b32a46a5001f877db3428a95001e96bd6c490df5001f8675242a45458ae146754f490a96001e96bd6c480e35001f16cd5d46ce35001f876d6c38c6a5001f867583490a95001e96bd68490e35001ed6756c490d45
  | 5, 0, 8 => 0x8ae066cd4f490a96001f85b12438c3d5001ef6cd63454e35001f86cd6c458e35001df761b3490a958adf87719d490a96001ea6cd6c490e350019d575242a41f50022b7e16c40ce350022b7e1b33f4e35001f86cd242a42658adf867559490a468adf86cd242a4306001f86755d424e35001f86755d490c25001f86755f490e35
  | 5, 0, 9 => 0x22b6cd534901f5001f876d6c490c15002216556c448e35001f876d6c420e35001f876d5a490e35819f86756c490e360022b7e1b3490ad50022b7614a428e35001f876db3490a95001f876d6c490e35001f877db32a46a50021282df86756c5001d86cd242a40c5001f86758f3ece358ae086754f490a96001f16b15d490e35
  | 5, 0, 10 => 0x8adf86756c490ca6001ef6756c454e35001f867561490d457a59d5754f490e36001f86915d490a95001f876d2438ca958ae126756c53ce368ae127e19d5b0a960022b75d9d490a950022b7e153490385001f86755d46ce350022b761b3490a950022b7e1b338c775001f867565490a95001f86cd6c490d550022b761b3490965
  | 5, 0, 11 => 0x22b6cd6c438e350022b7e1de490a55001f877db3490a95001f877db34909650022b7e1dc490a95001f877d4a490a950022b779242a41f50022b7e16c490bb58adf86cd4f4e8996001f877d4a428e350022b891d8490a958ae116cd4f490a968add86cd242a43860022b7e1242b43350022b6cd2438c585001f876d2438c4f5
  | 5, 0, 12 => 0x8ae077e19d5b1246002247e1df490a958ae066cd4f490e36001f86cd5e490e358adf86756c490a460022b78db3490a95001df7614a490e350022b7619d490a95001f86cd2438c5350022b7e16c490925002117e1b35b0d85001ed6996c490d450022b6cd242a4295001f877d5a490e35
  | 6, 0, 0 => 0x8adf86cd6c490e30adc008adf8779b3490a960022b7e1b35b12435d80082df87a59d5b12460022b7e1ac5b12438d8008ddf86cd6c3506a60022b7556c404e307d8008adf86996c38c6a60022b835b35b0c61a98008adf86a56c490e360022b6f16c490e307d8007e16c490e30e00c60022b7e19d5b1242fd8008adf87796c490e360022b7e19d5b10738d8008adf86cd6c490d96
  | 6, 0, 1 => 0x1f86b16c5752438d8008adf86cd2437c4f60022b761b35b1242198008adf86cd5d4909660022b7e1b35552438da2b7e1b353d242a49970022b7e1a25b12438d8007e1e96756c4908660022b7e1b35b12430d8008adee6cd6c490e360023b7e1b35b1454558008adf86cd6c38c7460022b7e19d6252438d8007e19d5b12438c0a60022b7e1e26cd0a2a58008ae127e1b338c4f6
  | 6, 0, 2 => 0x22b7e19d5a12438d8008adf87796c490c160022b821b35b12428d8008add86cd6c428e360022b7e19d648fb38d8007e1ba5b12438c0c6001f86cd6c2a46a0318008adf87796c420e360022b7e1b3575242a58008adf86cd6c38c6760022b7e1b3490f213d8008adf86cd6c418e360022b7c56c490e30e18008adf87795a490e36002437e19d5b12438d8008adf86cd6c490f16
  | 6, 0, 3 => 0x1f87a59d5b1242a58008adf8765b3490e360022b8916c490e31018008ad9d5b0e31a81f60022b7e1b35912438d8008adf86cd2438c5660022b7e16c490ef0b98008adf86a563490e360022b6cd86490a907d8008adf86cd6c5012460022b6cd6c490e307d8008adf86cd63454e360022b7e19d5b11b38d8008ae0b7e1b35b06a60022b869b353d2438d8007e1db5b14f490e36
  | 6, 0, 4 => 0x22b6cd6c490e30698008adf85b12438c3860022b7e1a15b0e31a98007e1cb5b1242e40c60022b7e1e25292430d8008add86cd6c490a96001f86758f5b12438d8008adf86cd6c490ed60022b7e12438c4f0f98008adef6cd6c38c6a600224885955b12438d8008adf86cd5d490da60022b7e1b35b0861a98007e1bb5b12438c0c6001e96756c53d2438d8008adf86696c490e36
  | 6, 0, 5 => 0x2377b5b35b1243518008adf86756c480e360022b7b5a65b12438d8008ae106cd6c434e360022b6cd5a490e307d8008adb35b0fc38c1f60022b7e1ab5b12438d8008adf86cd1238c4f68adf876d6c53d2438dc008ae046cd6c4907f60022b7e1b35b1242bd8007e1e46cd6c490e360022b7e186490a90e18008adb35b1241e81f60022b6cd775b0e31a98008adf86cd6c515196
  | 6, 0, 6 => 0x8adf87796c490e30e1e2b7e19d5b14f490e370022b7e1b35b0961a9a2b7a59d5b14f490e370024782de96cd6c4918008adf86bd6c38c6a68adf87a59d5b1242a5c008adf86cd6c4bce360022b7e1b05b12438d8008adf85b1241e83860022b7e1e56cd242a58008ae006cd2438c4860022b7e1de490e32a58008adf86cd6c3d46a60022b7e1c75b1242e58008adf86916c490a96
  | 6, 0, 7 => 0x22b7e1b35b1452758008adf86cd6c490a26002347e1b35b1243518008adf86cd6c444e36002477a5b35b1242198008c9f86cd6c4908260022b7e1ba5b12438d8008adf86cd6c2a46a68adf86cd9d53d242a5c008adf86cd6c490ab60022b7894a490e307d8008adf85b1242b03860022b7e15a490e30e18008adf86cd6c4909e60022b849f86756c38d8008adf86cd6c3386a6
  | 6, 0, 8 => 0x22b7e1b35b0e31b58008adf86cd6c490e960022b7e1a9490e313d8007e12438c4f0e00c6002378adf86cd554918008adf858d2438c3860022b7e1b35a1242a18008adf87792438c4f60022b7e19d5b12437d8008f9e96cd6c490e360022b7e1e05252438d8008adf870d6c490b96001f86cd6c490e30258006cd2438c4f07c0c60022b6cd63490e307d8008adf86cd6c490cf6
  | 6, 0, 9 => 0x20d6cd6c490c60318008adf86cd82490a960022b7e1b35612438d8008adf872d6c490b960022b7e1b25b12438d8008adf86cd4f2a46a6001f8675835b12438d8008adf86cd6c490836002477a5af5b12438d8008adf86cd6c3686a60022b7e1bb5b12438d8008adf86b12438c4f60022b789d86cd242a58007e1b35b1243600c60022b82ded6cd6c4918008adf86cd6c490a76
  | 6, 0, 10 => 0x22b7e1b35b1242f980090df86752438c4f60022b7e1b3490f113d8008adf86cd6c490d660022b7e1b35b13d2758008adf86cd6c4d1246001f86f16c4908603180091de96cd6c490a960022b7edb35b12438d8008adf86cd2430c4f60022b7e1b35a92438d8008aded6cd6c4908660022b831b35b1243198008adf26cd6c490e36002217e1b35b12438d8007e1a65b12438c0c6
  | 6, 0, 11 => 0x22b7e1e26cca91a98008adf86cd6c4908460022b7e16c490e30f18008adf86cd6c4907e6001f86cd6c490e70158008adf86cd6c490de68ae146756c53d2438dc008adb36554f490a960022b83d9d5b12438da2b7e19d6616c490e370022b7e1b35b124201a2b851f86756c490a970022b8759d53d2438d8008adf86cd6c490ee60022b7e1b35b1243958008adf86cd6c490f66
  | 6, 0, 12 => 0x8adf86754f490e32a5c008adf86d56c490e36001f86cd70490e301d8008adf86cd242a43160022b7e1b35b12431d8008adf86cd68480e360022b6cd2438c4f07d8008ad6c490e30cc1f68adf86cd6c490e30b5c008adf86cd6c3dc5e60022e7e1b35b12438d8008aded6cd6c464e36001f877db35b124219800885f86cd5a490e360022b7e1b35b1193518008adf86756c448e36
  | 6, 0, 13 => 0x22b761b35b0e31a98008ae246556c4908660022b7e1b35b1241758008cdf86cd6c454e360022b7e1b35992438d8008adf87316c490e36001f87a59d5b0e31a98007e1bc5b1242a40c60022b7e1b32186a13d80082df86cd6c4900c6001f877db35b10a38d8008adf86cd6c490f360022b7e1b358d2429d8007e19d5b12438c5460022b7b5b35b1242a5a2b7e1d86756c490e37
  | 6, 0, 14 => 0x2377e1b35b1243518008adf86996c490e360022b7e1b35b1451a98008adf86cd68490df60022b835b35b1243198008ae0a6cd6c490c660022b75db35b12438d8008fdf86755d490e360022b825b35b1243198008adf86d96c490e36001ef6cd6c490e30318008adf85b12438c396001f86cd6c490860318008adf86cd6c490d860019d5b12438c1f0318008adf8490e313c386
  | 6, 0, 15 => 0x2397e19d5b12438d8007e1af5b12438c0c60022b7e1b32a46a13d8008adf16cd6c4908660022b7e1b35b10538d8008ad6c490860e01f6001f86cd6c490f50318008adf87556c4048660022b7e1b35b0e31ad8008adf86f16c4908660022b7e1bf5b0e31858008adf86cd2f38c4f6000007e19d575242a54007e1b35b10a38c0c6001f877db35b1242a58008adf86ccf51a84f6
  | 6, 1, 0 => 0x1f879db35b12438d8008adf86756c418e36001f86cd6c490a90318008adf86cd6c410e36001fc6cd6c490e30298008adf86cd6c508e360022b7e19d5552438da217e1b35b12438c387001f86cd6c490ce0318008adf86816c490e36002437e16c490e30f98008ae086cd6c490c660022b7e19d5b12430d8008ae246556c490a96001f86cd6c490960318007e1b35b11938c0c6
  | 6, 1, 1 => 0x22b845b35b10d38d8008adf86f16c490a960022b7e1b3611242a58008d5f86756c490e360022b7e1c56cd6c4918008ae0b7e1b35b12460022b7e1cd5b10138da2b7e1b35b12438c3070022b7e1b358d243618008adf86cd6c4e89d60022b7e1b35b12037d8007a59d5b124434e360022b7e19d575242a58008edf86cd6c454e360022b7e176490e30c58008adf86cd6c2d86a6
  | 6, 1, 2 => 0x22b7bdb35b12438d8008adf86cd6c38c1160022b7e1b35b1242198008adf86cd6c490bd60022b7c5b35b1242a58008ad6c490a90e01f6002217e1b3490e313d8008ad9d5b12438c1f68ae237e19d5b1242a5c008ae145b10d38c3860022b7e1b35652438d8008adf872d242e44f60022b7e1b35b1472618007e1b35b12438c266001f86cd6c490e30398008adf87556c404a96
  | 6, 1, 3 => 0x22b7e1b35b10a38da2b7e19d6656c490e370022b7e1c95b1242e58008ae136cd6c434e360022b6cd775b12438d8008adec6cd6c490a96001f8789df6cd242a58008adf86756c2186a6002477a5b35b0e31a98008adf86856c490e36001e96cd6c490e30018007e1b353d242a40c60022b6cd61490e307d8008adf87659d490e360022c7e1b35b12438d8007e1b35b1243680c6
  | 6, 1, 4 => 0x22b7e1b35b11938d8008adf86cd5a4908660022b7e1af5b12438d8008adf16cd6c490da60022b7e1b35b13b2758008adf85b12438c3460022b6cd73490e307da2b7e1dc6756c490e370022b7e1b35b1243d58008adf85852438c3860022b7e1b35b0d11a98006756c5752438c1f6002257e1b35b12438d8008adf85b1243b83360022b7e1b358d0138d8007e1b35b11538c036
  | 6, 1, 5 => 0x22b7e19d5b0a91a98008adf86cd6f490e360022b7b5b35b0e31a98008adf86cd243cc4f6001f86756c490e301d8008fdf86cd5d46ce360022b7e1b35b1242a5a2b819f86cd6c490a970022b7e1b35b1242358008adf76cd6c490e360022b7e1b35b0e31a18007e1e26cd242a40c6001df761b35b12438d8008adf86cd6c490ce60023b7e1b358d1538d8008adf86cd6c490966
  | 6, 1, 6 => 0x22b7bdb358d2438d8007e1b34908613c0c60022b7e1b358d242198007e1b35c1242a40c68ae087e19d5b1242a5c008adf86cd243604f60022b7e1ac5b11b38d8007e1bc6756c490e36000008adf86cd534914008adb35b1242fc1f60022b7e19d5b11138d8008adf86cd6c4909060022b6cd6c41ce307d8008adf87894a490866001f86f16c38c6a0318008adb35b12a38c166
  | 6, 1, 7 => 0x22b7e1b353d243398008adf85b1242fc386002377e1b3490d413d8008adf86cd6c2745c60022b7e1b35b1243418008adf86992438c4f60022b7e16c41ce30e18008ae0d6cd243184f60022b7e1b353d2425980089df86cd6c490e360022b7e1b35b12538d8008d1f86cd6c490a66001d86cd6c490e30318008adf87894a428e360022b7c5b35752438d8008adf87794a490e36
  | 6, 1, 8 => 0x22b7d9b35b12438d8008adf86cd6c498e36001f86cd243d44f0318008adf86cd52490e360022b7e1b35b1243b18007e1b35b1454900c60022b7e1b35b1243758008adf86cd4f490a960022b7a5b353d242a58008adf86cd72490e360022b7e1b3585242e58008adf86cd6c490bc6001f877db35b0e31a98008adf86cd62490e360022b7e1b35b1243698008adf86cd5a490a96
  | 6, 1, 9 => 0x22b7e19d5b1242f98008adb35b10d38c1060022b7e16c490e30d98008adf8789b34909667e1e96756c5252438dc008adf86cd5c490e360022b6cd68490e307d8008ae246556c38c6a60022d7e19d5b12438d8008adf86812438c4f60022b7e1e2529242a58008adb3648fb38c1f6002237a5b35b12438d8007e1db6cd6c490e360022b7e1b35b1242d5800885f86756c490e36
  | 6, 1, 10 => 0x22b7e1b3490f52a58007e1b35b1242d80c60022b865b353d2438d8008adf85a12438c3860022b7e1b35b0e31b18008adf8789b3490a960022b7e1923ece30e18008edf86cd1538c4f6001f86cd6c38c6a0318008adb35b11b38c1f60022b7c1b35b12438d8008d9f86cd6c490d46001f86cd6c51c9d0318008edf86cd6c38c6f6001f86cd242a44f0318008adf86cd63490a96
  | 6, 1, 11 => 0x22b7e1e25692438d8008adf86cd6c44ce360022b7e1b35c1242a58008adf85b1242183360022b7e1b35d1242a58008ad9d490e313c1f60022b7e1b35b1241f58008aded6cd6c490d460022b7e1ae5b12438d8008adf86f16c38c6a60022b7e1b35b1072e58008adf874d6c404e360022b7e16c46ce30e18008adf86dd6c490e360022b6cd6c490e30818008ae0b7e1b34904f6
  | 6, 1, 12 => 0x22b851b353d242a58007e19d5b1242180c60022b7e19d5b1243618008adf86cd0a38c4f68ae187e19d5b12438dc008adf86cd6c490cb60022b7e1cb5b1072e58008adb35b12038c1f60022b761b35b12438d8008adf86cd6c51d1960022b7c5b35b0e31a98008ad6c38c6a0e01f6001f87a59d5b12438d8008adef6cd2438c4f60022b7e1b34908613d8007e19d5b165490e36
  | 6, 1, 13 => 0x1f86cd6c490d1031a2b7e19d53d4a490e370022b8359d5b1243198008adb35b12438c1d60022b75d9d5b12438d8008adf86916c490e360022b7e16c480e30e18008adf86cd9238c7860022b7e1b3490f513d8008adf86cd83490a960022b849b35b0e307d8008adf87556c38c7660022b7e1b35b1454918008adf869d6c490e360022b891955b1243458007e1b35b1242a80c6
  | 6, 1, 14 => 0x22b849f85b0e30e18008adf85b1242a43360022b6cd6c490df07d8008adf8761b3490a96002377e1b3585243518008adf86cd3038c4560022b7e1a65852438d8008adf86cd243384f60022b7e1b35f9242a58008ae1d7794f490e360022b7e1b34909613d8008adf86cd1938c4f60023f7e1b3490e31518008ddf86756c490d460022b835b35b12423d8008adf86bd2438c4f6
  | 6, 1, 15 => 0x22b7e16c490df0e18008adf86cd6c490b66001ed6cd6c490e30318008ade27614a490e367e1e96756c5752438dc008adf86cd6c4908960022b7e19e5b12438d8008adf870d6c490a160022b6cd4f490e303d8008adf86cd862a46a6001f86cd6c490d4011a2b7e1b353d242a43870022b7e1b35b0e31a98008adf86cd6c490cd60022b7e1b35b1472758008adf86cd242a44f6
  | 6, 2, 0 => 0x22b7e1b3568e31a98008e9e96cd6c490e360022b851b35b10d2198008adf86cd243684f60022b7e1b3490a91518008adf86cd67490e36000008adf8779242a54008adf86cd6c4908568adf86cd4f490a9275c008adf86cd6c1e86a60023b7e19d5b11538d8008adff6cd6c490e360022b7e1b35b11c38d8007e19d5b1242a40c60022b7e1b35b12238d8008ae0d7e1b35b1196
  | 6, 2, 1 => 0x22b7bd9d5b12438d8008adf86756c490866002477a5b35b12438d8008fdf86b15d490e360022b7e1e06cd242a58008adf867559490e360022b891f8789242a58008ae037e1b35b12460022b7e16c490e30dda2b7e19d6494f490e370022b5b12438c3e07d8008adf86cd6c4909460022b7e1b3490e3129a2b7e1e26cd242a43870022b7e1c56756c4918008ae0b7e19d5b1246
  | 6, 2, 2 => 0x1f86cce31a84f0318008adf86cd6338c6a60022b7e1b35b1012fd8008adb36555a490e36001f86756c490e30918008adf86cd242a44b60022b7e1b35b1243118008adf86cd6c490d1600237829f86cd6c4918008adf86cd614908660022b7e1b35b1312198008add86cd2438ca960022b6cd6c448e307d8008adf87894a38c6a60022b7e1b353d242d98008adf86cd6c490aa6
  | 6, 2, 3 => 0x22b7e19d5b1243d58008adf86cd6c4b4e360022b7e1b3555243198008adf85b11238c3860022b859f86cd6c4918008ae247616c490e36001f86756c57524219800891955b12438c0c60022b8754f490e30e18008d9e96cd6c490e368ae116cd6c53d2438dc008adf86cd794908668add86cd6c490e30e1c007e19d5b12438c3368ae117e1b35b1242a5c008adf86756c428e36
  | 6, 2, 4 => 0x1f87a59d490e313d8007e1b35752438c0260022b7d5b35b12438d8008aded6cd6c490e360022b7e1b35b0e327d8008adf86756c490ce60022b7e1b3559242a58008adf86c56c490e360022b7e19d5b1242598008adf8490e32b83860022b7e1b3555242758008adb35b12438c1e60022b7e19d5b11938d8008adf86cd242a44860022b7e1b35b1243d18008ae146cd6c434a96
  | 6, 2, 5 => 0x22b6cd6c490c60498008ada95b12438c1f6001f877d6c5292438d8005b12438c3807c0c60022b7796c490e307d8007e19d5b12438c0160022b7e1b3585242a58007e1d55b10138c0c60023f6cd5d490e307d8008add86cd2438c4f60022b85df86cd6c2758008adf86cd5f490e36001f86f16c490e30318008adf86756c490a960022b7e1b3569243458008adf86cd61464e36
  | 6, 2, 6 => 0x22b6cd6c490c307d8008adf86756c490da60022b7e19d5b1243418007e1df6cd6c490e360022b851b35b0e31c98008adf86956c490e360022b7e1b35b1392a58008fdf85752438c386001f86756c575242a58008adf86cd454904f60022b7e1b3490a90958008ae147e1b35b0d860022b6b16c490e307d8008adf87716c490e36001f16cd6c490e30318008adf86cd6c41c866
  | 6, 2, 7 => 0x22b6cd6c490e30a58008adf85b12430c386002237a59d5b12438d8008adf86cd6c4908860022b891955b12438d8008adb3575242a41f60022b7e1b35812438d8008adf86cce31a84f60022b6cd6c490eb0518008adf85b0e31a83360022b7e1b351c9d13d80090d9d5b12438c1f6845f86cd9d5b12438dc008adf86754f490a960022b6cd55490e307d8008adb35b12438c216
  | 6, 2, 8 => 0x22b7fdb3490e313d8007e19d5b0e31a80c60022b7e1b35b0e31958008adf86cd6c490ea6002476cd6c490e30918007e1b3619242a40c60022b7e1aa5b12438d8008adf86cd68490866001f86cd6c490e3031800885f86cd6c448e360022b7e1b35b1072a58008ae086cd4f490a960022b7e1b3490b613d8008adf86cd923ec8660022b7e155490e30e18008c1f86cd2438c4b6
  | 6, 2, 9 => 0x22b891955692438d8007e1e277d4a490e360022b6cd6c2186a07d8007e1b35b1241e80c60022b7e1b3544e31a98008adf86f16c490e360022b7e1b3490e31398008adf86ccfb38c4160022f7e16c490e30cd8008adf86cd6c4f89d60022b7e1e2675242a58008adf86cd6c46c8660022b7e1b36016c4918008adf86cd6c4f12460022b7e1b36316c38d8008adf8575242a4386
  | 6, 2, 10 => 0x22b7619d5b12438d8008adf85b0861a83860022b7b1b35b12438d8008ae147bdb35b0e360022b7e1b363cfb38d8008adf8675242184f6002477a5b3490e313d8008adf86bd68490e36001f86cd5a490e30318008adf16cd6c490e360020a7e19d5b12438d8008ad6c490e30e01f6002307e19d5b12438d8007e1e95b12438c3e60022b7e1b35b12c38d8008adf87556c404e36
  | 6, 2, 11 => 0x1f86cd63490e30318008adb35b1242781f60022b7e19d490f513d8008adf86756c5152460022b7e16c4b4e30cd8008adf86cd6c46ca96001f87894a490e30318008ae1282df86cd6c60022b7e1b35b1202198008adda6cd4f490e360022b7e1b35a1242a58008adf8769b3490a960022b7e1b3490d113d8008aded6cd6c51d2468adf86cd6c490a90c9c008adf86cd923eca96
  | 6, 2, 12 => 0x22b7e1b35b1534918008adf87892438c5b60022b7e1b35b12438da2b819f86cd6c490e370022b7b5b3490e313d9f877db35b12438c3870022b7e1be490e31198008adf86cd864909660022b7e1d15b10138d8008ade36cd6c490e36001f877db3490e32a58008adf86cd243d04f60022b6cd6c2a46a07d8008ae127bdb35b0e360022b849f86cd6c2198008adb35b1242ac1f6
  | 6, 2, 13 => 0x22b7e5b35b12438d8008adf86cd6c4a4e360022b7e1b35b11b3698008adf872d6c4909360022b7e16c2a46a0e18008adf86756c38c6a60022b7f5b35b12438d800891f877d6c490e360022b7e1cf6cd6c38d8007e1bc490e313c0c60022b7e19d5b1472758008adf86bd6c480e360022b7e1b3619242a58008ae1d6cd2438c5960022b7e19d490a913d8008ae1b6cd4f490e36
  | 6, 2, 14 => 0x1f877db3490e313d800885b35b12438c1f60022b7e1c95b1242e18008adf86cd6c454d86001f86756c574e31a98008ae0d7b5b35b12460022b72d6c490b907d80087df86cd6c490e360022b851b35b0f938d8008adf86cd6c4907a60022b7e19d5b1242d98008ae236556c490e360022b7e1b35b1202a58008adf86cd6138c6a68ae087e19d5b12438dc008ee117e1b35b0e36
  | 6, 2, 15 => 0x22b7e1b35751b38d8008adf86f9b3490a960022b7e1b35b1243818008ae026cd6c38c6460022b82df86cd534918008adf86cd6c420e360022b7e1a95b1243618008adf86bd6c490df60022b849b35b14f38d8008adf87096c490a960022b7e1b35b0e31c18008adf86cd65490a960022b849f86cd6c2a58008adf86cd6c490ac60022b7e1b35692438d8008adf86cd6c3f0e36
  | 6, 3, 0 => 0x22b7e19d5b1243458008adf86cd6c4488660022b7e1b35b1242cd8007e1b3490e313c0c60022b7e1b358d2438d8007e16c490e30f8336001f85b12438c330318008ae1d6cd4f4908660022b6cd6c490e307180091de96756c490e360022b7e1e25292438d8008ae246552438c4f60022b7e1e0675242a5800885f85b12438c3860022b7e16c490860f98008adf86cd6c490c16
  | 6, 3, 1 => 0x1f86e16c490e30318008ad2438c4f0e01f6002307e19d490e313d8008edf86a56c454e36002387e1b35b11538d8008adf86b56c490e360022b7e1d5404e313d8007e1bc5b1242e80c60022b7e1bc490e313d8007e1e16756c490e360022b835b3555243198008cdf86cd6c490d460022b7e1b35a52438d8008adf85b1243b83860022b7e1b45b12438d8008adf86cd6c2fc6a6
  | 6, 3, 2 => 0x22b7e1b3585243518008adf86cd6c45ca96001b35b1242181f0318008adf85b12438c3b60022b875b353d243398008adf36cd6c490e368adf86cd6c490e310dc008aded6756c490e360022b7e19c5b12438d8008adb35b1243601f68ade96cd5d53d2438dc008adf86cd6c4d92460022b7c5b3490e313d8008adf8490a90e03160022b761b35292438d8008adf85b1242a43e6
  | 6, 3, 3 => 0x22b7e16c490d80e18008adf86cd6838c6a60022b7e16c404e30a98008adf86cd6c448a960022b7bdb35b11538d8008ddb35b1243501f60023f7e1b357524219a2b869f86cd4f490e370022b7e1b3490961e98008ada65b12438c1f60022b88d945b12438da2b7e19d5b12438c4270022b7e1b35b12421d8008aded6cd61490e360022b875b353d242a58008adf86cd2438c506
  | 6, 3, 4 => 0x1f877d9d5b12438d800849f87a59d5b0e36002377e16c490d40e18008adb366d4f490e360022b8356c490c60e18008adf87016c4907c60022b7e1b35b1242058008adf86b16c4908660022b7e1b3648fb2d98008adf86cd242a47a6002347e1b3575242a58007e1b95b12438c0c60022b7bda95b12438d8008adf86a56c490866001f85b124218380318008adf87796c490866
  | 6, 3, 5 => 0x2437e19d5b1242198008adf86cd81490a960022b7e19d38c6a13d8007e1b35b1242e80c6001b35b1242a41f0318008adf86cd554908660022b7e1b356d2438d800851b35b10d38c0c60022b7e1b35b11f38d8008adf86cd2438c4f60022b7e16c490e311d8008adf86896c4908660022b7e1b35b1243c1a2b7e1b35692438c3870022b7e16c490e30cd8008adb35b12438c226
  | 6, 3, 6 => 0x22b7e1b35512438d8008adf86a56c490a960022b7e1bc5b1242e980091de96cd68490e36001f85b1242a4380318008adf86cd241e84f60022b7e1b35c52438d8008adf87796c490a96001f86756c490e30318008ae0b6cd6c4901f60022b871b353d2438d8008fdf86cd5d490a960022d6cd6c490e306d8008adf86cd6c428c360022b7e1b35ed242a58008edb35b11538c1f6
  | 6, 3, 7 => 0x22b7e1b35b10938da2b7e19d5b159490e370022b82df85b1240e18008adf86cd6c490c260022b7e1b3490e31458008adb35b1242181f60022b7e1b35452438da2b851b35754f490e370022b7e1e05292438d8007e1b35852438c0c60022b7e1b85b12438d8008adf86756c4f12460022b7e1ac5b1242a58008a5f86cd6c490e360023b7e16c454e30e18008ae0b6cd6c490c66
  | 6, 3, 8 => 0x1f86cd6c490e302d8008adf86e56c490e360022b7bd6c490e30e18008adf86cd6c37c6a60022b7e16c490860e180090df86756c490a960022b7c59d5b12438d8008adf86cd6c4907b60022b6cd6c428e307d8008adf86cd2438c4c60022b7e1b3555242a58008fdf86cd5d490da6001f86756c5392438d800001f876d6c490e350022b7e1b35b0e305d8008adf868d6c490e36
  | 6, 3, 9 => 0x22b6cd6c490ce07d8007e1de76d6c490e36001f8781b35752438d8008adb35b1242581f6001f86f16c490e30218008adb35b11938c1f6002477a5b35b12038d8008adf85b10a38c3860022b6bd6c490e307d8008adf86cd6c490b460022b7e1b35b12434d8008adf86cd6c490c060022b6cd6c490f507d8008adf86b16c490da60022b7e1b35b0e31898008adf87794f490a96
  | 6, 3, 10 => 0x22b7e16c38c6a0f9a2b875f86754f490e370022b7e16c490ce0e1a117e1b35b15d490e370022b7e16c490960e18008adf85b11938c38600247849e96cd6c38d8007e1b35b1242fc0c60022b7e1b35b1242e98008adb35b1242a41f60022b7e16c490f50e18007e1b35b10738c0c60022b7e1db5b12438d8008ae146cd6c434e360022b7e9b35b12438d8007e1f46756c490e36
  | 6, 3, 11 => 0x22b7e1b3490e31558008adf86cd6c4c4e360022b7e1b35b1240558008ae126cd6c434e360022b7e1d55b1012fd8000022b761b3490a950022b7e1cf6756c38d80091de96cd6c490df60022b7e19d619242a58008adf86cd6c490a560022b7e1b35b1243898008adf85b1242a43860022b7e14a490e3095a2b7e19d53d49490e370022b7e1b3629242a58008adf86756c490e36
  | 6, 3, 12 => 0x1f86cd68490e3031a2b7e19d5b14f490a970022b779d85b12438d8007e1b3648fb38c0c60022b7e1b35b1462758008adf86cd6c4e4e36001f86756c5752438d8008adf85b12e38c2f60022b7e19d5b1241e98008adb353d242a41f60022b7e1b35b1243858008adf86cd79490e360022b6cd6c490da07d8008adf85b12438c3a60022b875b353ce31a98008adf86cd61490e36
  | 6, 3, 13 => 0x22b7e1b35b1242c58008adf86cd243d44460022b7e12438c4f0cd8008b59d5b12438c1f60022b7e14f490a90e18007e1b35b11b38c0c60021a7e19d5b12438d8008adb35d12438c186002217e1b35b1242198008adf86cd5a490a560022b7e16c490da0e18008adf86cd73490e360022b7e19d5692438d8008adf86cd7f490a96001f86cd9d575242a58008adf86cd6c38c636
  | 6, 3, 14 => 0x1f86752438c4f0318008adf867563490e360023f7e1b3574e31a98008adf86cd6c490bf6001f86755d53d2438d8008adf86cd6c41ce360022b821b353d2438d8008ade26cd242a41f60022b7e1b35b1013618008ae077e1b35b1246001b35b0e31a81f0318008adf86cd6c464b960022b7e1b35b12738d8008ddf86996c490d460022b761b35b12430d8007e19d575243ece36
  | 6, 3, 15 => 0x22b7e1b35b1123458008adf86cd89490e36001f86cd6c480e30318008adb35d1242a41f60022b7e1ac5b0e31a98008adf86cd6b490e360023b7e1b35b1153618008adf8789242a43860022b7e1b35b12436d8008adf86cd6c4908c60022b7c5b35b11b38d8008adf86a56c38c6a6001f85b0e31a8380318008adf87796c38c6a60022b7e1b35b1243498008adf85b1242e42c6
  | 6, 4, 0 => 0x22b7e1b35e9241e9a2b7e19d5754f490e370022b7e1b3554e31a98008adf86cd6c4e89960022b7e1b35b1242a1800849f86cd6c38c0c60023a7e1b35b11538d8008adf86cd6c30c6a60022b7e1b35b12417d8007a59d5b12438cc660022b7e1b35b1242c98008adf86cd6c484e36002217e1b35b1242a58008adf86cd903ece36001e96756c490e307d8008adb34908613c1f6
  | 6, 4, 1 => 0x22b7e1b35b12b38d8007e1b35b12437c0c60022b7e1b35b1243318008adf86cd68490e360022b7a5b35a12438d8008adf86cd5d2a46a60022b7616c490e30e18008adb3490f513c1f60022b7e1b3648fb38d8008adb35b1454901f60022b7bdb35b12436180090df86756c38c6a60022b6f56c490e30658008adf86cd6c490e660022b779955b12438d8008adf84908613c386
  | 6, 4, 2 => 0x22b6cd6c38c6a07d8008f5f86756c490e360022b6cd6c51c9d07d8008adb3490a913c1f60022b7e1243d44f0e18008adf86cd6c38c736001f86755d490e32a58008ae146cd0d38c4f60022b7e16c515240e18008adf86cd6151d2460022b7e1b3490e31258008adf86cd913ece360022b7e1b35b11b38d8007e1e96bd6c490e360023e7e1b35752438d8008adf86996c490866
  | 6, 4, 3 => 0x2377e1b35b1193518008adf86cd242a44260022b7e1a65b11938d8008adf85b0e31a8386002217e1e25b12438d8008adf85b1472743860022b7e1242a44f0e18008adf86cd6c38c6960022b7e19d490e313d8008adb35b1242d81f6001f86f16c408e30318008ddf86cd6c5112460022b6796c490e307d8008adef6cd6c404e360022b7e1b35e0e31818008adf86cd6c5109d6
  | 6, 4, 4 => 0x1f86cd6c4a0e30198008adf86cd6e490e360022b7e1b35b124245800909f86756c490e360021d6cd4f490e30318007e19d5752438c4f60022b891955b11238d8008adf86996c490a960022b7e16c490b60e18008adf8785b3490a960022b7e1b35b12038d8008ade96cd6c480e360023b7bdb35b11538d8008edf86cd6c454866001f85b12438c3e0318008adf86cd6c2bc6a6
  | 6, 4, 5 => 0x22b7bdb35b1242198008adf86756c424e360022b835f86cd614918008adf86756c490c260022b6756c4908607d8008adf87056c490b960022b7e1e96cd53491800845f86756c490e360022b7e1c25b12438da2b7e1b353d3a490a97001f86cd6c448e3031800001f877db3490a950022b849f86cd6c38d8008adf86cd6c4901360022b7e1b35b11838d8008adf86cd85490a96
  | 6, 4, 6 => 0x8adf86cd8f53d2438dc008adf877db3490a960022b7e16c490d10e18008adf86cd242fc4f60022b7e1b341ce313d8008adf85b12438c3560023b7e1b35b1152a58007e1b35b10238c0c60022b7e1b35b10a21980091de95b12438c3860022b7e1b35b1243c98008adf86cd6c410a960022b7e1b35b12437d8008ade96cd6c490df60022b6cd6c490d107d8008adf86cd6c478e36
  | 6, 4, 7 => 0x22b6756c490a907d8008adf85b12d38c386002337e19d5b12438d8008ae146756c434e36002227e19d5b12438d8008adf86cd6c4cc7960022b7e1bc5b10238d8008adb35b0e327c1f60022b7e1b35b1192198007e1df6cd6c490c360022b7e1af5b1242198007e1e06755d490e360022b881b353d2438d8008adf86cd242a4596002377e1b35b12422d8008ae147e1b358ce36
  | 6, 4, 8 => 0x22b7b56c490e30e18008adf86cd6c450e360022b7e1dd5b12438d8008adf85b12438c3e60022b7e1b35b11a38da2b849f86cd6c574e37001f86b16c490e30318008adef6cd6c490a96002217e1b35b0e31a98008adf86cd6c490e860022b7e1b35b1324918007e1a95b12438c0c6001bc5b12438c1f0318008adf85b12438c2760022b7e1cb5b0b91a98007e1de5b12438c0c6
  | 6, 4, 9 => 0x22b805f86cd6c38d8008adf86cd2438c4d60022b7e1b35b52438d80077db35b12438c1f60022b7e1b35b11238d8007e1b35552438c0c60022b7e19d5852438d8008fdf16cd5d490e36001f86cd6c490c30318008adf86cd6c3d86a60022b83db35b12438d8008ae1d6cd4f490e360022b7e1b35b10a2a58008adfe5b12438c3260022b7e1b354d2438d8008adf86cd6c45ce36
  | 6, 4, 10 => 0x22b7e1b35b1243918008adf86cd6c31c6a6001f877d6c490e30e18008adb338c6a13c1f60022b7e1b35b1384918008adf86cd4e490a96002317e1b35b0e31998008adf86cd6c464a960022b7c5ac5b12438d8007e1b3575242a40c60022b7e1b3490e32b98008adf86bd6c490a960022b7e1b346ce313d8008d1f86cd5d490e36002157e1b35b12438d8007e16c5752438c3e6
  | 6, 4, 11 => 0x22b7e1d35b10038da2b7e1d76756c490e370022b7e1a85b12438d8008adf838c6a13c3860022b7e1b3490e3149800885f86cd6c490d160022b7e1b35b12338d8008adb35b1243a81f6002217e1955b12438d8008adf86cd5a448e36001b35b12438c1f0318008adf85d56c490e360022b7e1b35b10b38d8008ad955b12438c0d60022b7e1b35b10238d8008e1f86cd5d490e36
  | 6, 4, 12 => 0x8adf86cd2038c4f60022b7e1c15b10138d8008adf86cd8a3ece360022b7b5b35b1242e58008ade66cd6c490e360023f7e1b35752438d8007e1b35b0861a80c60022b7adb35b12438d8008adf86cd6c3606a6
  | 7, 0, 0 => 0x22b6cd6c490e307c0c7002328adf86cd6c490e370022b891f87896c490e370022b7e1e96cd6c38c6a70022b7e1b353d2438c4f78adf8789b35b12438c388000008adf86b16c490e360022b7e1b35b12438c5470022b7e1cb6cd6c38c6a7000008adf86a56c490e36000007e16c490e30e00c60022b7e1b35b14c490e37001f86cd6c4910d38c0c7000008adf87796c490e360022b7e1e26cd2438ca97002378adf86cd6c490867
  | 7, 0, 1 => 0x22b7e1b35b1242a4a670022b7e1b36496c490b670022b7e1b36756c490867002378adf86cd6c464e370000090df86756c490e360022b7e1b35b1334908670023f8adf86cd5d490e37000008adf86cd55490e360022b7e1b35b12438c5e70022b7e1b3490e32184f7000008adf86cd6c490c360022b7e1b36496c38c6a70022b7e1b35b1242188270022b7e1e06cd6c490e370022b875b35b12438c1f70023b8adf86756c490e37
  | 7, 0, 2 => 0x22b7e1b35b12438c487002398adf86cd6c490e370022b835f86cd6c4908670022b7e1b3490f538c4f78ae147e1b36756c490e380022b7e1b35b145490e370022b7e1b35b124454867002378adf86cd6c490a970022b7e16c490e30e02e70022b7e1e26cd2438c4f70022b7e1b35b147490a970022b7e1b36556c490e37000008adf86cd5d490a960022b875f85b12438c3870022b7e16c490e30e00c70022b7e1b35b12438c4b7
  | 7, 0, 3 => 0x8adf85b12438c3860022b7e1b36656c490e370022b7e1b35b161490e370022b7e1b35b124434e370022b7e1b36756c490a970022b7a5b35b124434e37000008adf86cd6c2186a60022b7e1b35b14738c9d70022b7e1b3490e32a44f7001f86cd6c490e3030077002438adf86756c490e370022b6cd6c4910138c1f70022b7e1b35b156490e37000008adb35b12438c1f6002477e1e96cd6c490e370022b809f86cd6c38c6a7
  | 7, 0, 4 => 0x22b7e1b3490e313c4570022b7e1b35b13d490e370022b7e19d5b1243ece370022b7e1b35b1243ace370022b7e1b35b124454a970022b7e1b35b12438ca170022b851f86cd6c38c6a70022b7e1b35b12438c2570022b7e1b35b12438cb670022b7e16c4910138c387002358adf86cd6c490e370022b815f86cd6c490e370022b7e1c66cd6c490e37001f86cd6c490e33500c70022b6cd6c490e307c167001f86f1b35b12438c0c7
  | 7, 0, 5 => 0x22b7e1b35b137490e370022b7e1b36516c490e370022b891b36556c490e370022b821f86cd6c490a970022b7e1b35b11538c9d70022b7e19d5b12438c867001f86cd6c5292438c0c70022b6cd6c5752438c1f7000008adf86cd6c2a46a60022b7e1b35b141490e370022b7e1b35b124430e370023f8adf86cd6c38c6a70022b7e19d5b14f490e370022b7e1ed6cd6c490e370022b835f86cd6c490a970022b891f86cd6c38c6a7
  | 7, 0, 6 => 0x22b7e1bc6cd6c490e370022b851b35b124434e370022b7e1b35b12438cb87001f872db35b12438c0c7002478adf86cd6c490867000008adf872d6c490b960022b891f86556c490e37002488adf86cd6c490e370022b7e1b35b12438c7f70022b7e1b35b12438c0770022b7e1b35b12438c5b70022b7e1b35e96c490e370022b7e1e26756c490e370022b7e16c5752438c3870022b7e1b35b12438cd17001f86cd865b12438c0c7
  | 7, 0, 7 => 0x22b7e1b35b168490e370022b7e1b3490e313c4b70022b7e1da6cd6c490e370022b7e1c76cd6c490e37001f86cd925b12438c0c70022b7e1b36496c3ece370022b7e19d5b12438ca970022b7e1b35b135490e370022b6cd6c490e30e01f7001f87a5b35b12438c0c70023b8ae147e1b35b0e370023e8adf86cd6c490e370022b7e1d56cd6c404e3700000885f86cd6c490e360022b7e1b35b12438cd470022b891f86cd6c490d17
  | 7, 0, 8 => 0x8adb3490e313c1f60022b7e1b362d6c490e370022b7e16c490e33183870022b7e1b35b14a490e370022b7e1b3490e313c4870022b7e1f16cd6c490e370022b885f86cd6c490e370022b7e16c490e30e01f70022b8a9f86cd6c490e370022b6cd6c490e32741f7002478adf86bd6c490e37002378adf86cd6c38c6a70022b7e1b35b14738c6a70022b7e1b36552438c4f70022b6cd6c490e33181f70022b7e1bd6cd6c490e37
  | 7, 0, 9 => 0x22b7e1b34910d38c4f70022b7e1b364d6c490e370022b7e1b35b1454911570022b7e1b35b13a490e370022b7e1b35b12438c9b70022b7e1b36196c490e370022b7e19d5b12438c4f70022b7e1d56cd6c4908670022b7e1b35b1243f8e370022b7e16c490e32743870022b7e1bf6cd6c490e370022b86df86cd6c490e370022b7e1b35e16c490e370022b7e1c36cd6c490e370022d8adf86cd6c490e37002478adf86cd6c490a97
  | 7, 0, 10 => 0x2147e1b35b12438c0c70022b7e1e96cd6c490e370022b7e1b35b165490e370022b851f86cd6c3ece37000008ddf86cd6c490d460022b7e1b35b11538c6a7000008adf86996c490e360022b7e1b353d4a490e37000008ae0d6cd6c490c660022b7e1b35b12441ce370022b7e1cb6cd6c490e370022b7e1b36416c490e37000007e1b35b1242180c6000008adf86cd6c490d860022b7e1b36756c38c6a7000008adf8490e313c386
  | 7, 0, 11 => 0x22b7e1b35b1242e49d70022b875f86cd6c4908670023f7e1b35b12438c0c70022b7e1b35b1242180c70022b7e1b35b13b490e370022b7e1e06756c490e370022b7e1b35b124318b970022b7e1d56cd6c490a970022b7e1b36496c490e370022b7e1b35b1242a4a37002247e1b35b12438c0c70022b7e1b35b12443ce370022b7e1be6cd6c490e370022b7e1cd6cd6c490e370022b7e1b35b12438c7970022b835f86cd6c38c6a7
  | 7, 0, 12 => 0x22b7e1b35b12446ce370024a8adf86cd6c490e370022b7e1b36494f490e370022b809f86cd6c490e370022b6cd6c490e307c1b7000008ae0b7e1b35b12460022b7e1b35b124400e370022b7e19d6556c490e370022b7e1b3649243ece37002378aded6cd6c490e37000008edf86cd6c454e360022b7e1d26cd6c490e37002378adf86cd6c490d47000007e1b35b1242a40c60022b7e1b36456c490e370022b7e1e26cd4a490e37
  | 7, 0, 13 => 0x22b875f86cd6c490a970022b7e1b365d6c490e370022b7e1b35b1242a40c70022b7e1b35b12438c5c7002318adf86cd6c38c6a7000008adef6cd6c490e36000008adf86cd6c490866002348adf86cd6c490e370022b6cd6c490e31a81f70022b875f86cd6c490ce70022b7e16c490e30e03170022b7e1b3490e33504f78adf87a5b35b15d490e38000008ad9d5b12438c1f60022b7e1b35b12438c9370023f8adf16cd6c490e37
  | 7, 0, 14 => 0x22b7e1b35b124480e370022b891f86cd6c490e37000008adf86cd6c490f560022b7e1b35b12a490e370022b7e1b35b12438c7a70022b7e16c490e31a83870022b851f86cd6c490e370023b8adf86a56c490e37000008adf86cd6c428e36002388adf86cd6c490e370022b7e19d5b124434e370022b6cd6c490e32e41f70023b8adf86cd6c454e370022b875b35b14f490e370022b7e1b35b1244048670022b7e1b36192438ca97
  | 7, 0, 15 => 0x22b7e1b36192438c4f7002448adf86cd6c490e37000008adf86cd6c490a960022b849f86cd6c490e37002478adf86cd6c38c6a70022b7e1b35b12438c007000008adf86cd6c490ce6002377e1b35b12438c0c70023f8adf86cd6c490e370022b7e1b35292438c4f7001f86cd6c51d2438c0c7000008adf86cd6c490966000008adf86cd6c464e36000008adf86bd6c490e360022b7e16c490e32e43870022b7e1b366d6c490e37
  | 7, 1, 0 => 0x2418adf86cd6c490e370022b7e19d6516c490e378adf86cd6c4910d38c7280022b7e1b35b12438c9970022b891f86cd5a490e370022b7e1b35b12438c1470023f7e1b35b15d490e370022b7e1b35b15d4908670022b871f86cd6c490e370022b7e1c86cd6c490e370022b7e1b35ed6c490e370022b7e1d66cd6c490e370022b7e1b35b124404a970022b7e1b36056c490e370022b7e1b35b12438c3370022b7e1b35b12438c247
  | 7, 1, 1 => 0x22b7e19d5b12438cb870022b7e1b35b12438c0170022b7e1b36492438c4f70022b7e1d36cd6c490e370022b7e1be6cd2438c4f7001f86cd6c4911538c0c70022b7e1b35b1153ece37000008adf86cd4f490a960022b7e1b35b10138c9d70022b7e1e96cd2438c4f7000008adf86cd6c490da68ae147e1b35b15d490e380023b8adb35b12438c1f7001f86cd9d5b12438c0c70022b7e1cb6cd2438c4f70022b7e1d06cd6c490e37
  | 7, 1, 2 => 0x2378adf86cd6c490e370022b7e1b35b1242181f70022b7e1b35b147490e37000007e1b35b0e31a80c60022b7e1b35b12438ca670022b7e1b35b1242183870022b7e1b35b15d490a970022b7e1de5b14f490e37001f86cd6c490e30300670022b831f86cd6c490e370022b7e1d56cd6c38c6a70020d7e1b35b12438c0c70022b7e19d5b12438cd470023b8adf85b12438c3870022b7e1c96cd6c490e370022b7e1b35b155490e37
  | 7, 1, 3 => 0x2438adf85b12438c387000007e1e96756c490e36000008adf86cd242184f60022b7e1b35b12438c8278ae247e1b35b12438c3880022b7e19d5b14a490e370022b88df86cd6c490e370022b7e1b35b1243bce370022b7e1b35b1242748670022b7e1b35b0e31a8667002438adb35b12438c1f70022b7e1b35b124448e370022b7e1b35b12438c1870022b7e1b35b1243188670022b7e16c490e30e0327000008adf8789b3490a96
  | 7, 1, 4 => 0x22b7e1b35b1242a41f70022b7e1e26cd6c490c370022b851f86cd6c434e370022b851f86cd2438c4f70022b7e1b35b124474e370024b8adf86cd6c490e370022b7e1b35b1242a43870022b7e1b36756c490e370022b875f86cd6c38c6a70022b6cd6c490fb38c1f70022b7e1b35b133490e370022b839f86cd6c490e37000008add86cd6c490e360022b7e1b35b0e31a80c70022b7e19d6196c490e370022b7e1b36296c490e37
  | 7, 1, 5 => 0x22b7e1b35b1242a49d70022b7e1b35fd6c490e37001f86cd9d5b15d490e370022b835f86cd6c490e370022b829f86cd6c490e370022b7e1cb6756c490e37002308adf86cd6c490e370022b825f86cd6c490e370022b7e16c490fb38c3870022b891f86cd2438c4f7000008adf86cd243d44f60022b7e1b35b124454e370022b7e1b35b124318a97000008adf86cd6c5152460022b6cd6c53d2438c1f70022b7e1b35b12438c2f7
  | 7, 1, 6 => 0x22b7e1b35b10138c6a70022b789b35b12438c1f70022b899f86cd6c490e370022b7e1b35b0e31a8617000008adf86cd6c38c6a60022b7e19d6496c490e370022b7e1b35b14d490e37000008adf86cd6c51c9d60022b7e1c06cd6c490867000008adf86cd242a44f60022b7f9f85b12438c3870022b7e16c53d2438c3870022b6cd6c490e32181f70023f8adf86cd2438c4f70022b7e1e96756c490e370022b7e1b35b12438c067
  | 7, 1, 7 => 0x2318adf86cd6c490e370022b7e1cb6cd6c41ce37002378adf86cd6c51d2470022b7e1b35b12438c7670022b7e1765b12438c3870022b6cd6c490e32a41f70022b7e19d5b124400e370022b7e1b35b12438c7870022b6cd745b12438c1f70022b7e1e25b12438c3870022b85df86cd6c490e370022b7e1b35b12438c447000008adf86cd6c490b660022b821f86cd6c490e370022b7e16c490e3218387002477e1b35b12438c0c7
  | 7, 1, 8 => 0x2378adf86cd2438c4f70023a8adf86cd6c490e370022f8adf86cd6c490e370022b851f86756c490e370022b7e1b35b1242e48670022b7e1b351d2438c4f70022b7e1b35b12438c9c7000008adf86cd6c490d16001f8755b35b12438c0c70022b7e1b35b15d38c6a70022b7e1b35b1242186a70022b7e16c490e32a4387001f86cd6c4a12438c0c7000008adf86756c4908660000091de96cd6c490e360023b8adf86cd6c490d87
  | 7, 1, 9 => 0x2378ae0d7e1b35b1247000007e1bc5b12438c0c60022b7e1b35b1243fce37000008adf86756c490a960022b7e16c490e313c3870022b7e1b35b13e490e370022b7e1b35b1243e0e37000008aded6cd6c490e360023f8adf86756c490e37002478adf86cd6c490e37002478ade96cd6c490e370022b7e1b35b1242187c70023b8adf86cd6c404e370022b891f86756c490e370022b6cd6c490e313c1f70022b7e16c4b92438c387
  | 7, 1, 10 => 0x22b7e1b34911538c4f70022b7e1b35b12438cc570022b7e1b35b0e31a81f70021d7e1b35b12438c0c70022b7e1b35b12438c6f70022b7e1b35b12438cbf70022b7e1b35b1242e4a970022b7e1e16cd6c490e370022b7e1b35b0e31a83870022b7e1b36216c490e370022b811f86cd6c490867002368adf86cd6c490e370022b7e1b36752438c4f70022b7e1b35b12438c4270023c8adf86cd6c490e370022b7e1b35b1242a46a7
  | 7, 1, 11 => 0x22b7e1d36756c490e370022b7e1d56cd6c490e370022b7e1b35b12438ca370022b7e1bc5b12438c0c70022b7e1b35b128490e370022b7e1b35b0e32746a70023b8adef6cd6c490e370023b8adf86cd6c490867000007e1df6cd6c490e360022b835f86cd2438c4f70022b7e1b35b12438c197002308adf86cd2438c4f70022b7e1b35b0e33186a70022b7e1b36156c490e370022b7e1b35b12438c9a70022b7e1b35b115434e37
  | 7, 1, 12 => 0x1fc7e1b35b12438c0c70022b7e19d5b147490e370022b881f86cd6c490e370022b7e1b35b12438c597001f86cd6c4910138c0c70022b801f86cd6c490e370022b7e1df6cd6c490e370022b849f87a5b35b0e370022b7e1b35b1013ece37000007e1b35b12438c0c60022b7e1b3490e313c4470022b7e1b35b143490e37000008ae246556c490e360022b6cd955b12438c1f70022b7e1c96756c490e37000008adf86cce31a84f6
  | 7, 1, 13 => 0x8adf16cd6c490e36000008ad6c490e30e01f60022b7e1b35b12438c0470022b6cd6c4910d38c1f70022b7e1d16cd6c490e370022b88df86756c490e37000008adf87556c404e36002438adf86cd6c490867002378adf86cd61490e37000008adf86f16c490e360023b8adf86cd6c490a97001f86cd6c490e30300570022b7e1b35b12438c6670022b7e1b35b12438c987002378adf86756c490e370022b7e1955b12438c387
  | 7, 1, 14 => 0x22b835f86756c490e370022b7e1b35b14f4908670022b7e1b35b1243509d70022b7e19d5b124454e370022b7e1b35b14e490e37001f86cd6c5752438c0c70022b7e1b35b124350c670022b7e1b35b1243ec8670022b7e16c4910d38c3870023f8adf86cd6c46ce370022b6cd6c490eb38c1f70022b7e1b35b149490e370022b7e1b35b12438c2e70022b875f86cd6c490e370022b7e1b35b12438c3e70022b7e1b35b12438c0c7
  | 7, 1, 15 => 0x22b7e1b35b12438c0570022b7e1e86cd6c490e370022b7e1f46cd6c490e370022b7f1f86cd6c490e370022b7e1b35b12438cdf70022b7e1b35b12438c407000008adf86756c38c6a60022b841f86cd6c490e370022b7e1b35b124404e37000008adf86cd86490a960022b7e1b35b12438c617000008adf86cd6c490e360022b875f86cd4f490e37002478adf86cd2438c4f70022b7e1b35b0f738c6a7002438adf86cd6c490a97
  | 7, 2, 0 => 0x1f86cd6c490e307c0c70022b7e1b36b16c490e37000008adf86cd5a490e360022b7e1e26cd6c428e370022b6cd6c490e33501f70022b7e1b36a56c490e37001f86cd6c490e30e00c70022b7e1b35b14f490a970022b7e1de6cd6c490e370022b7e1b35b1243e8e370023b7e1b35b124454e370022b7e1b35b0e32e46a7000008adf86cd6c4907a60022b7e1b35b12438c1670022b7e1e26cd6c4908670022b7e1b35b1243eca97
  | 7, 2, 1 => 0x22b801f86cd2438c4f7000007e1b3490e313c0c6000008adf86cd63490e360022b7e1e26cd6c490a97002437e1b36756c490e370022b7e1d46cd6c490e370022b7e1b35b15d490e37000008adf87894a490e360022b6f5b35b12438c1f7001f86cd6c490e32740c70022b8a1f86cd6c490e370022b7e16c490e33503870022b7e1d56cd2438c4f70022b879f86cd6c490e370022b7e1b35b1242a4867001f86cd6c490e33180c7
  | 7, 2, 2 => 0x2478adf86756c490e370022b7e16c5292438c3870022b7e1b35b124464e370022b7e1b35b1242184f70023b8adf86cd6c38c6a70022b7e1b35f56c490e370022b7e1b3575243ece370022b6cd865b12438c1f70022b7e1b35b1242a49670022b7e1b361d6c490e370022d8adb35b12438c1f70022b7e1b35b12438c2a70022b869f86cd6c490e370022b7e1ce6cd6c490e370022b6cd6c5292438c1f70022b7e1b35b124428e37
  | 7, 2, 3 => 0x22b6cd925b12438c1f70022b7e1b35b12438cc670022b7a5b35b12438cc670022b7e1e56cd6c490e370022b7e1b35b12438c1270022b7e1b35b12438c1f70022b7a5b35b12438c1f70022b7e1b35b1243d44f70022b7e1b35b130490e370022b7e1b35b12438c3870022b72db35b12438c1f70022b7e1865b12438c3870022b875f86cd2438c4f70022b7e1b3490e313c0c70022b7e1b35754f490e370022b891f86cd6c448e37
  | 7, 2, 4 => 0x22b7e1b36556c4908670022b7e1b35b10d404e370022b7e1b34910138c4f70022b7e1925b12438c3870022b7e1d56756c490e370022b7e1b35b12438cc37000008adf86cd2438c4f60022b7e1c46cd6c490e37000008adf85b12438c3368adf86cd9d5b14f490e38002438adf86cd6c38c6a7002328adf86cd6c4908670022b7e1e95b12438c3870022b7e1b35b1242a44f70022b7e1b35b12438c9d70022b7e1cb5b12438c387
  | 7, 2, 5 => 0x22b7e1b35b0e32186a70022b7e1b35b146490e370022b7e1c06cd6c490e370022b7e1cb6cd6c490b970022b7e1b35b148490e37001f86cd6c490e32e40c70022b7e1b36096c490e37000008adb35b1242181f60022b7e1b35b14f38c6a7001f86cd6c490e31a80c70022b789d86cd6c490e370022b7e1b35b0fb38c6a70023d8adf86cd6c490e37000007e19d5b12438c0c60023f8adf86b16c490e370022b7e1b35752438ca97
  | 7, 2, 6 => 0x22b6cd955b14f490e370022b891b35b12438c1f70022b7e19d5b149490e370022b7e1b36556c490a970022b6cd6c4a92438c1f70022b7e1b35b12438cb77002428adf86cd6c490e37002478adf86cd68490e370022b7e1b35752438c4f70022b875f86756c490e370022b7e19d5b12438c3e70022b7e1b36356c490e370022b7e19d5b12438c0c7000008adf85b1242183860022b7e1b35b1244348670022b851b35b12438c1f7
  | 7, 2, 7 => 0x22b84df86cd6c490e370022b7e1b35b12438c1b7001f86cd6c490e30300870022b7e1b35b1243dce370022b7e1b35b12438c3170022b891f85b12438c387000008adb35b1242a41f6000008ae146cd6c434e360023f8adb35b12438c1f70022b851f85b12438c3870022b845f86cd6c490e370022b7e1b35b12438c0d70022b7e1e26cd6c38c6a70022b7e1b35b12438c0270022b7e1b35b12438cc970022b7e1d56cd6c490bf7
  | 7, 2, 8 => 0x22b7e16c490e30e0337001f86cd6c490e738c0c7002458adf86cd6c490e370022b7e19d5b124404e370022b7e1b35b12438c6a7000008adf85b1242a43860022b7e1b35b1474909d70022b7e1b35b124434a970023b7e1b35b12438c0c70022b7e1b35b0e31a8607000008adf86756c490e360022b7e1b35b0e31a86470022b7e1b35b0e32a46a70022b6cd6c490e307c1470023f8adf85b12438c3870022b7e1b35b147490c67
  | 7, 2, 9 => 0x22b7e1b3490e32744f70022b7e1b35b1242187f70022b7e1b35f16c490e370022b7e1b36996c490e37000007e19d5b15d490e360022b7e1b3490e33184f70022b7e1b35e96c490867002338adf86cd6c490e370022b7e1b3490e313c1f70022b7e1b35b12438cb970022b889f86cd6c490e370022b7e1b35b1242a4a17000008adf86cd61490e360022b7e1b34c12438c4f70022b7e1b3490e313c387002478adf86cd6c480e37
  | 7, 2, 10 => 0x8adf86cd6c41ce360022b6cd6c490e307c1870022b7e19d5b15d490e370022b7e1b35b144490e370022b811f86cd6c490e37002378adb35b12438c1f70022b835f86cd6c490c670022b6cd6c51d2438c1f7002437e1b35b12438c0c70022b7e1b35b12438c727002478adf86cd6c490df70022b7e1b35b0e31a84f70022b7e1b35b124350867001f86cd6c490e30300a70022b7e1cb5b12438cb970022b7e1b35b12438c7c7
  | 7, 2, 11 => 0x22b7e1b36196c4908670022b7e1b35b12438c1070022b7e1b35b12439ce37002408adf86cd6c490e370022b7e1b35b124350a970023b8adf86cd6c490e370022b835f86cd55490e37001f86cd6c490fb38c0c70022b7e1b35b14a490867002378adf85b12438c3870022b7e1b36116c490e370022b7e16c51d2438c3870022b7e1b35b12438c08700224885f86cd6c490e37000008adf86cd6c490bf60022b835f86cd6c4909d7
  | 7, 2, 12 => 0x22b835b35b12438c1f7000008adf86cd68490e360022b7e1b36556c38c6a70022b7e19d5b12438c387001f86cd6c490e32180c70022b7e1b35b12438c3270022b82df87a5b35b12470022b6cd6c4911538c1f70022b7e1b35b12438cd87000008adf86cd923ece360022b7e1b35b0e31a85e7001f8789df6cd6c490e370022b7e1b35b12438c467001f86cd6c53d2438c0c70022b7e16c490ef38c3870022b6cd9d5b12438c1f7
  | 7, 2, 13 => 0x22b7e1b35b1242187970022b7e16c4911538c3870022b7e1b35b12438c8f70022b7e1b35b14a490a970022b7e1b35b12438c0370022b7e19d5b12438cc670022b7e1ef6cd6c490e370022b7e1e96cd6c490867002377e1b35b12438cd470022b7e16c490e30e02f7000008adf86cd6c46ce360022b835b35b12438cc670022b7e19d5b12438c1f70022b7e1b35b12438c0a70022b7e1cb6cd6c4908678adf86cd6c490e31a8388
  | 7, 2, 14 => 0x22b7e1b35b12438c2c70023b8adf86cd63490e37000008adf86752438c4f60022b7e1b35b13a490a970022b7e1b36196c490a97002378adf86cd6c490b970022b7e1b36496c4908670022b7e19d5b12438c9d70022b7e1b35b12438c8b70022b835f85b12438c3870022b7e1b35b13f490e37002438adf86cd6c490e37000008adb35b0e31a81f60022b7e1c36cd6c490a970022b7e1b36bd6c490e37001f8789b35b12438c0c7
  | 7, 2, 15 => 0x22b82df86cd6c490e370022b7e1b35b14f490e370022b7a5b35b14f490e370022b7e1e96cd6c490a970022b7e1b35b15a490e370022b7e1b36396c490e370022b7e1b3490e32e44f70022b7e1cb6cd6c490a97000008adf86cd6c480e360022b7e1b35b1243ece370022b7e1b35b12438c417001f86cd6c490e32a40c7000008adf85b0e31a83860022b7e1b35b10d38c6a70022b7e1b3490e31a84f7001f86cd705b12438c0c7
  | 7, 3, 0 => 0x22b891f86cd6c4908670022b865f86cd6c490e370022b7e1b35b1242187a70022b7e1e26cd6c490e370022b851f86cd6c490867001f86cd6c490e313c0c70022b7e1b35b163490e37000008adf86cd6c490df60022b7e1e25b14a490e370022b7e1b35b12438c8670022b7e1d55b124404e370022b7e1b35b1243e4e370022b7e1b36496c490a97000008ae127e1b35b0e360022b7e1b363d6c490e370022b7f9f86cd6c490e37
  | 7, 3, 1 => 0x2378adf86996c490e370022b7e1b35b12438ca97002468adf86cd6c490e370022b7e1b35b0e33506a7002348adf86cd6c490a970022b7e1b35c16c490e370022b7e1b35d16c490e370022b7e1b35b12438cce70023b8adf86cd2438c4f70022b7e1b35b12438c9670023f8adf86cd6c4908670022b7e1b35b124440e370022f8adf85b12438c387002478adb35b12438c1f70022b7e1b35d96c490e370022b7e1b35b1243d4e37
  | 7, 3, 2 => 0x22b891f86cd6c490a970022b7e1b360d6c490e37000008adf86cd6c448e360022b6cd6c490e307c1970022b7e1b35b12e490e370022b851b35b14f490e370022b7e19d5b12438c6a70022b851f86cd6c490a97000008ae1d6cd4f490e360022b7e1b35b12438cdc7001f87a5b36756c490e370022b7e1b35b12438c6070022b7e1b35b12438c6470022b7e1b3490e313c467000008adf85b12438c3e6002478adf85b12438c387
  | 7, 3, 3 => 0x22b851f86cd6c38c9d70022b7e1ca6cd6c490e370022b7e1b35b12438c4f7002438adf86cd2438c4f70022b7e1d86cd6c490e370022b7e1b353d2438ca970022b7e1b35b14a38c6a70022b755b35b12438c1f70022b7e1b35f96c490e370023f8adf86cd6c490a97001f86cd955b12438c0c70022b7e1b35b12438cda70022b7e1b35b12438c4570022b7e19d5b12438cb97002498adf86cd6c490e370022b7e1c16cd6c490e37
  | 7, 3, 4 => 0x8adf86cd6c53d2438c9d80023f8adf86cd6c490da70022b7e1b3490fb38c4f70022b7e1b35b147490867000008fdf86cd5d490e368adf86cd6c490e32183880022b7e1b35b1242a49970022b7e1d55b12438c387000006cd6c490e307c0c60022b7e1b36196c38c6a70022b7e1b35b12438c0f70022b7e1bf6cd6c38c6a70022b7e1b35e16c38c6a78adf86cd6c53d2438c388
  | 8, 0, 0 => 0x8adf86cd6c51d2438dc008adf86cd6c490a968fe2b7e1b35b12438de2b891f86cd6c490e378ae147e1b35b12438dc008adf86cd6c4908668adf86cd925b12438de2b7e1e96cd6c490e378adf872db35b12438de2b7e1b36196c490e378adf86cd6c5292438de2b7e1b35b12438cd470022b7e16c490e30e1a2b7e1b35b124434e370022b6cd6c490e307da2b7e1b36556c490e37
  | 8, 0, 1 => 0x8adf86cd6c490e3319e2b7e1b35b12438c1f78adf86cd6c490e30e1e2b7e1b35b15d490e378adf86cd6c4910138dc008adf86cd6c490e368ae1d7e1b35b12438de2b7e1b35b12438c0c7001f86cd6c490e3031a2b7e1d56cd6c490e3791e2b7e1b35b12438dc008adf86cd6c38c6a68ae0d7e1b35b12438de2b7e1b35b124454e378adf86cd9d5b12438de378adf86cd6c490e37
  | 8, 0, 2 => 0x22b7e1b35b12438c4f78adf86cd6c490e32a5e2b7e1e26cd6c490e378adf86cd6c490e3219e2b7e1b35b14f490e378adf86cd6c490fb38de438adf86cd6c490e378ee2b7e1b35b12438de2b7e1b35b12438cb978adf86cd6c490e31a9c008adf86756c490e360022b7e1b3490e313da2b7e1b35b12438c9d7
  | 9, 0, 0 => 0x8adf86cd6c490e36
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
  | 0, 0 => 0x7c1f790000006398f70000001b46ed00000064b9120000001c670800000003e086000000001f8100000000007f
  | 0, 1 => 0x1f018000060000ffffffff0000ff8000010000007fffff0000007ffffe0000007fff800000007fff7f0000007fe07e
  | 0, 2 => 0xf1e398f70000f1800077001ccd1b46ed001ccd00006d00e332e4b91200e33280001200ff0e1c670800ff0e000008
  | 0, 3 => 0xffff80007f00ffff80007900ffff80007700ffff80006d00ffff80000000fffe00007f00ff0000007e00e0fe000079
  | 0, 4 => 0xff00ff800081ff0001ffffffff000180008000ffffffffff00ffffffff8000ffffe4b97f00ffff9c677f00ffff83e0ff
  | 0, 5 => 0xf000f1801881cc00cd000681330032801f813300328019000f000e001f810f000e000700ffffff8000ffff00ffffffff
  | 0, 6 => 0xff00ff801f80ff00ff801f01ff00ff801881ff00ff800681ff00ff800000ff0000001f800000fe001f01000000001f00
  | 0, 7 => 0xffff00001ffeff00ffffffffff00ffffe07eff00ffe4bf93ff00ff9c7f89ff00ff83ff87ff00ff801fffff00ff801f81
  | 0, 8 => 0xff0003e07e001f0003e006f00001838086cc1c0103408433033280b90233030080a0020f1f00006000ffffff801fff
  | 0, 9 => 0xff1f0183e086ff1f0183e080ff1f01838086ff1f01834084ff1f01800000ff1f0003e086ff1c0103e084ff000003e080
  | 0, 10 => 0xffff33e7f996ffff3383e096ff1fff83e087ff1f01ffffffff1f01fc1f79ff1f01e7f996ff1f019fe78eff1f0183e0ff
  | 0, 11 => 0xc1c0c1b46ed0c1c0c18460803e30264b91203e302042100ff1fff83ff87001ffe03ff07ffffff83e0ffffe0fe03e0f9
  | 0, 12 => 0xfff0e1846080fff0e0000000fff001c67080f00001c670000ff0e1c67080cff0c1c660800ff001c600800e00e1c0708
  | 0, 13 => 0xfff0e7fffff0fff0e6398f70fff0e7cff1a0fff0e1fe78e0fff0e1c677f0fff0e1c67080fff0e1c67000fff0e1c0708
  | 0, 14 => 0xf0e00f9f878effffff9c7f89f0fff19c78893fff3e9c7f08ffff0f9c67880fffff9c677f0f00f19c67770fffff9c6709
  | 0, 15 => 0x33000064b90000e33264b91230e330e4b81200e30064a01230e032e4991200e032641910300030e09812ffff0f9fe78e
  | 1, 0 => 0x33e332e4b97f33e332e4b91233e332e4b90033e332e4191033e332e0981233e33280000033e30064b91233e03264b910
  | 1, 1 => 0x33ffffe4b97f331ccd64b96d33ff33e4b91633e3ffe4b91333e332ffffff33e3329b46ed33e332fcff1a33e332e7f996
  | 1, 2 => 0x3c1c3cf8de1affff33e7f996ccfc336759943fff32e4f912ffe3ffe4bf93cce3cd64a6933fe33ee4bf12ffe333e4b992
  | 1, 3 => 0xc000f18300f7c01ccd0300edc000c10300e5c000c1000000c000000300800000000300640000c00000613fff3efcff1a
  | 1, 4 => 0xcc0000610000cc0000000000001806680000001806000000001806000000c0180069000000180068c3e3c30721e5
  | 1, 5 => 0xc1ccc1846690000fe181f690000fe180669cc00cd1806e9001ccd18066d0000cc1b46ed0000cc1806690000cc180600
  | 1, 6 => 0x1b4000c000cd1b06edc000cd180669c000cd0300e5c000cc1b06e90000cc1b066dc000c11b00ed3303cc98a66b
  | 1, 7 => 0xc01cc11b40edc01cc10300e5c01c001b40ec001cc01b406d331c329b596c001c001b46ed001c001b406c001c00000000
  | 1, 8 => 0xcc1c0c1b4688cc00001b4680cc0000000000c01ccd1b46ed001ccc1b466d001ccc180669001c001b466c0000cc1b4669
  | 1, 9 => 0xcc00cd1b46edcc00cc1b46e9cc00cc1b4680cc00cc180669cc00001b46e8cc00001b4680cc00c11b46e5cce3329b4692
  | 1, 10 => 0xcc1ccd030080cc1ccd000061cc1ccd64b912cc1ccd000000cc1ccc1b46edcc1cc11b46edcc1c001b46eccc1c001b4680
  | 1, 11 => 0xcc1ccd1b4680cc1ccd1b466dcc1ccd1b40edcc1ccd1b406ccc1ccd1b06edcc1ccd180669cc1ccd180600cc1ccd0300e5
  | 1, 12 => 0xcc1ccd7fffffcc1ccd1f67edcc1ccd1be6efcc1ccd1b46ffcc1ccd1b46edcc1ccd1b46eccc1ccd1b46e9cc1ccd1b46e5
  | 1, 13 => 0xff1cff9b5fedff1cff9b46edcf1ccf1b47edff1ccd9b46edccffff9b46ffcc1cfd9b46ffcc1fcd9b46efcc1cff9b46ed
  | 1, 14 => 0xcfffcf1f67edcf1ccd1f67edff1fcd9be6efff1fcd9b46edff1ccd1be6edcc1fcd1be6effc1ccd9bc6efcf1fcd1b66ed
  | 1, 15 => 0x638000c000f16318f50f1ff06078710000f1e018770000f06018710000f0000000000000601800000000600070
  | 2, 0 => 0xc000c16380f7c000c10300e5c000006380f60000c06380770f000e6387760000006398f7000000638076000000000000
  | 2, 1 => 0xf000c16398e5f0ff0e639888f00000639880f00000000000c000f16398f70000f06398770000f0601871000000639876
  | 2, 2 => 0xf000f1800061f000f19c6708f000f1800000f000f06398f7f000c16398f7f000006398f6f00000639880f000f06398f1
  | 2, 3 => 0xf000f1e39877f000f1e380f7f000f1e38076f000f1e318f5f000f1e01871f000f1e01800f000f18300e5f000f1830080
  | 2, 4 => 0xf000f1e7b9f7f000f1e3f8f7f000f1e398fff000f1e398f7f000f1e398f6f000f1e398f1f000f1e398e5f000f1e39880
  | 2, 5 => 0xff00f1e3f8f7ff00ffe39ff7ff00ffe398f7f300f3e399f7ff00f1e398f7f0ffffe398fff000ffe398f7f000f1ffffff
  | 2, 6 => 0xcc1cfd7b5efdcc1cfd1b46ed0000fc781e790000fc180669f3e3f3e7b9f7f3e3f3e4b912f300f1e7b9f7ff1ff1e3f8f7
  | 2, 7 => 0xfc00007bde80f01cf1fbd8ffcc1ccd7bc6ffcc1ccd1b46ed001c007bc07ef000fdfb9efff000fde398f7f000fd980669
  | 2, 8 => 0xfc1cfdfbdefffc1cfde398f7fc1cfd9b46edfc1cfd800000fc00f1fbdef7fc00f1e398f7fc1ccd7bdeedfc1ccd1b46ed
  | 2, 9 => 0x7c1f0000000000000000e0f07c187900e0cc7c0679ffe001fc00f800e0007c007800e0000000000000007c0000
  | 2, 10 => 0xfc1806690000f07c1f710000cc7c1f690000cc7c1f000000cc1806690000007c1f6800e00e7c1f08001f01fc1f06
  | 2, 11 => 0xe0fe00006100e0fe03e08600e0fe00000000e0f07c1f7900e0cc7c1f7900e0007c1f7800e0007c1f000000fc7c1f79
  | 2, 12 => 0xe0fe7c187900e0fe7c067900e0fe7c007800e0fe781e7900e0fe60187100e0fe60180000e0fe18066900e0fe180600
  | 2, 13 => 0xe0fe7cbf7b00e0fe7c7f7900e0fe7c1f7f00e0fe7c1f7900e0fe7c1f7800e0fe7c1f7100e0fe7c1f6900e0fe7c1f00
  | 2, 14 => 0xf00007c7f00ffe0fffc1ff9ff00fffc1f8100fffffc1f7f00e0fffc1f7f00e3fefc1f7b00e0fffc1f7900e0fe7fffff
  | 2, 15 => 0xcc00007f5f8000fcfe7f5f7dccfccd7f46fd00fc007f407cc0e0ff7f1ffd33e3fefcbf7b00e3fe7cbf7b0ffffe7c7f79
  | 3, 0 => 0xe0007f807eccfcff7f5ffdccfcff7c1f79ccfcff1b46edccfcff000000cce0fe7f5ff9cc1ccd7f5fedcc1ccd1b46ed
  | 3, 1 => 0xf0e0ff800000f0e0fe7f9ff9f000f1ff9ff7f000f1e398f7f000007f9f8000e0fe7f9f7f00e0fe7c1f79f0e0f1ff98ff
  | 3, 2 => 0x1c007fe06c0000ffffe0010000007fe000000000000000fcfcffffdffff0e0ffff9ffff0e0fffc1f79f0e0ffe398f7
  | 3, 3 => 0xff00001f8100ff0000007e00ff0000000000e0007fe07e00e0007fe078001c007fe07e0000007fe076000000000000
  | 3, 4 => 0xff0060007000ff001b406c00ff001b400000ff0018006800ff0003006400ff0064a01200ff001c600800ff0003e006
  | 3, 5 => 0xff007fe00000ff007f807e00ff007f407c00ff007c007800ff007c000000ff007bc07e00ff0063807600ff00638000
  | 3, 6 => 0xff007ff97e00ff007fe77e00ff007fe0fe00ff007fe07f00ff007fe07e00ff007fe07800ff007fe07600ff007fe06c
  | 3, 7 => 0xfff0e7fe77effff01ffe0fe00ffffffe07f00ff007fffff00ff007ffffe00ff007fff7f00ff007ff8ff00ff007fe6ff
  | 3, 8 => 0xccff007fe6fecc1ccd7fe6edcc1ccd1b46edcc00007fe68000ffcc7fe67f00ff007fe67ec0ffc17fe0ff33ff32fff97e
  | 3, 9 => 0xf000f1e398f7f000007ff88000fff07ff87f00ff007ff87eccffcd7fe6ffccffcd7fe07eccffcd1b46edccffcd000000
  | 3, 10 => 0x7c1f00fcfffdfffefff0fff1fff8fff0fff1ffe07ef0fff1e398f7f0fff1800000f0ff007ff8fef000f1fff8f7
  | 3, 11 => 0xfffe00000000ff007fff7e00ff007fe07e00ff007c1f0000ff0000000000e0fe7fff7900e0fe7c1f790000007fff00
  | 3, 12 => 0xf0ffff800000f000007fff80ccffff7fffffccffff000000cc00007fff8000fffe7fff7f00fffe7fe07e00fffe7c1f79
  | 3, 13 => 0xff0000639880ff0000601800ff00001b4680ff0000180600ff0000030080ff000000007fff0000000000f0ffffffffff
  | 3, 14 => 0xff00007fff00ff00007ff880ff00007fe680ff00007fe000ff00007f9f80ff00007f5f80ff00007c1f00ff00007bde80
  | 3, 15 => 0xff0001ffff86ff00ffffff81ff0001ffff80ff00007fffffff00007fff92ff00007fff88ff00007fff86ff00007fff80
  | 4, 0 => 0xff00cc180669ff00cc000000ff00c17fffe5ffe332ffff92ffe332e4b912ffff0e7fff88ffff0e1c6708ff1f01ffff86
  | 4, 1 => 0xff00007fff80ff00f07ffff1ff1ccd7fffedff1ccd7fff80ff1ccd1b46edff1ccd000000ff1c007fffecff00cc7fffe9
  | 4, 2 => 0xff1cfdffffffff1cfd9b46edff1cfd800000ff00f1fffff7ff00f1ffff80ff00f1e398f7ff00f1800000ff00007ffff6
  | 4, 3 => 0xffe0ff800000fffcff7ffffdffe0fe7ffff9ffe0fe7fff80ffe0fe7c1f79ffe0fe000000ffe0007ffff8ffe0007fff80
  | 4, 4 => 0xfffff1800000ffffcd7fffffffffcd000000ffff007ffffeffff007fff80ffff007fe07effff00000000ffe0ffffffff
  | 4, 5 => 0xffffff801f81ffffff800080ffffff80007fffffff800001ffffff800000fffffe7ffffffffffe000000fffff1ffffff
  | 4, 6 => 0xffffff9b46edffffff9b4680ffffff9b406cffffff980669ffffff8300e5ffffffe4b912ffffff9c6708ffffff83e086
  | 4, 7 => 0xfffffffc1f79fffffffc1f00fffffffc0078fffffffbdeffffffffe398f7ffffffe39880ffffffe38076ffffffe01871
  | 4, 8 => 0xffffffffff80ffffffffff7ffffffffff8ffffffffffe6ffffffffffe07effffffffe000ffffffff9fffffffffff5ffd
  | 4, 9 => 0xfffffffffffefffffffffff9fffffffffff7ffffffffffed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x290aa1000000290aa1000000290aa1000000000000000000000000000000000000000000000a81000000000000
  | 0, 1 => 0x501800006000000290aa1000000000000000000290aa1000000290aa1000000290aa1000000290aa1000000290020
  | 0, 2 => 0x4551a90af7004551800056002c45290aed002c4500004c004110800012004110800012002804000008002804000008
  | 0, 3 => 0x6d5580005e006d5580005e006d5580005e006d5580005e006d5580005e006d5580005e006d5580005e006854000058
  | 0, 4 => 0x290aa1000000000000006d55a90aff006d55a90aff006d5580005e006d5580005e006d5580005e
  | 0, 5 => 0x5000a0001a81440088000e81110022001b8111002200110005000a000f8105000a000500006d5580005e000000290aa1
  | 0, 6 => 0x5500aa001f815500aa001f815500aa001f815500aa001f815500aa0015005500aa001f815500aa001f815500aa001f81
  | 0, 7 => 0x556dff801fdf5500aa291fa15500aa2915205500aa001f815500aa001f815500aa001f815500aa001f815500aa001f81
  | 0, 8 => 0xaa7f5582e05eaa170182e006a0050182800688140102400433032280b10222030080a0020a1200006000556dff801fdf
  | 0, 9 => 0xaa170182e006aa170182e006aa170182e006aa170182e006aa170182e006aa170182e006aa160102e004aa120002e000
  | 0, 10 => 0xaa571182e016aa571182e016aa170182e006aa1701abeaa7aa1701abeaa7aa170182e006aa170182e006aa170182e006
  | 0, 11 => 0xc380c394ea90c380c104408038202042100038202042100ff17ab82ff87ff17ab82ff87aa7f5582e05eaa7a5402e058
  | 0, 12 => 0xfba0e1465080fba0e1465080fba0e1465080f920a1465000fba0e1465080eba0c1464080aba0414600805a80e140508
  | 0, 13 => 0xfba0e3d6fa90fba0e3d6fa90fba0e1465080fba0e1465080fba0e1465080fba0e1465080fba0e1465080fba0e146508
  | 0, 14 => 0xa5ad0f96850e5fbaae147f895abaa4147a891fba2e1475080fba0e1465080fff5f94655e0fd75b9465560fba0e146508
  | 0, 15 => 0x33822244b10033c332c4b11232c330c4b01222c310c4a01231c132c4911211c032441110304130c09012afbf0f96e50e
  | 1, 0 => 0x33c332c4b11233c332c4b11233c332c4b11233c332c4b11233c332c4b11233c332c4b11233c332c4b11233c23244b110
  | 1, 1 => 0x33ef77c4b15e33ae6744b14c33c733c4b11633c332c4b11233c332edbbb333c332edbbb333c332c4b11233c332c4b112
  | 1, 2 => 0x3c793cd0d41abbd733c6f11699d4334651143bd332c4f11277c3bac4bf9366c398c4ae9337c33ac4b51233c332c4b112
  | 1, 3 => 0xc045d1ab0af7c02cc52b0aedc004c12b0ae5c004c1020044c000802b0aa18004412b00644000c0290ae13ffb3ed4f51a
  | 1, 4 => 0x4428cc390ee94428cc1004484428cc390ee94428cc390ee9440088390ea14028c4390ae9002844390068c386c32f2be5
  | 1, 5 => 0x4c38cc394ee95528ee391fe95528ee391fe94428cc390ee9442ccd390eed4428cc390ee94428cc390ee94428cc390ee9
  | 1, 6 => 0x8810003b4020c42ccd3b0eedc42ccd3b0eedc42ccd3b0eedc428cc3b0ee9c42ccd3b0eedc02cc53b0aed662bccb9aeeb
  | 1, 7 => 0xc83cc53b4aedc83cc53b4aedc83cc53b4aedc83cc53b4aed993c673b516c883c453b4aed883c453b406c883c4512404c
  | 1, 8 => 0xcc388c3b4ea9cc10883b4ea1cc1088124400cc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc38cc3b4ee9
  | 1, 9 => 0xcc3ccd3b4eedcc38cc3b4ee9cc38cc3b4ee9cc38cc3b4ee9cc38cc3b4ee9cc38cc3b4ee9cc14c93b4ee5cc5198bb4eb3
  | 1, 10 => 0xcc3ccd3b4eedcc3ccd3b4eedcc3ccd12444ccc3ccd12444ccc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eed
  | 1, 11 => 0xcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b446ccc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eed
  | 1, 12 => 0xcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eedcc3ccd3b4eed
  | 1, 13 => 0xdd3cef3b5feddd3cef3b5fedcd3ccf3b4fedcc3ccd3b4eedcc7dddbb4effcc7dddbb4effcc3dcdbb4eefcc3ccd3b4eed
  | 1, 14 => 0xcfbecf3f6fedcfbecf3f6fedee3fcdbbeeefee3fcdbbeeefee3ecd3beeedee3fcdbbeeefec3dcdbbceefce3ecd3b6eed
  | 1, 15 => 0xa000006b8020d044f16b1af55a52f0697af15045f1e91af75040f0691af15040f04010505000a0691aa1004050690070
  | 2, 0 => 0xe045d1eb8af7e045d1eb8af7e045d1eb8af7e045d1eb8af7a5455beb8576a04551eb8af7a04551eb8076a04551c28056
  | 2, 1 => 0xf004e16b9ae5f028a46b9aa9f000a06b9aa1f000a0429000f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7
  | 2, 2 => 0xf045f1eb9af7f045f1c29056f045f1c29056f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f040f06b9af1
  | 2, 3 => 0xf045f1eb9af7f045f1eb9af7f045f1eb9076f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7
  | 2, 4 => 0xf045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7f045f1eb9af7
  | 2, 5 => 0xfa57f1ebfaf7f545fbeb9ff7f545fbeb9ff7f145f3eb9bf7f045f1eb9af7f06df5eb9afff045f1eb9af7f045f1eb9af7
  | 2, 6 => 0xdc7cfd7b5efddc7cfd7b5efd5468fc791ef95468fc791ef9f3c7f3efbbf7f3c7f3c6b156f3c7f3efbbf7fa57f1ebfaf7
  | 2, 7 => 0xfc10a87bdea1f87df5fbdaffec7dddfbceffec7dddfbceffa87d55fbc07ef46dfdfb9efff46dfdfb9efff46dfdfb9eff
  | 2, 8 => 0xfc7dfdfbdefffc7dfdfbdefffc7dfdfbdefffc7dfdd2d45efc55f9fbdef7fc55f9fbdef7fc3ced7bdeedfc3ced7bdeed
  | 2, 9 => 0x5580aa7d1fa15580aa54150050e8f47d1af944e8dc7d0ef900e8547d007800e8547d007800e8545400580080007d0020
  | 2, 10 => 0x55e8fe7d1ff955c0fa7d1ff155a8ee7d1fe955a8ee7d1fe955a8ee7d1fe955a8ee7d1fe955a8ae7d1fa95585abfd1fa7
  | 2, 11 => 0x55e8fe7d1ff955e8fe54155855e8fe54155855e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff9
  | 2, 12 => 0x55e8fe7d1ff955e8fe7d1ff955e8fe7d157855e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff9
  | 2, 13 => 0x55e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff955e8fe7d1ff9
  | 2, 14 => 0x5f92aa7d7fa155e8fe7d1ff95580aa7d1fa155edfffd1fff55edfffd1fff55e9fefd1ffb55e8fe7d1ff955e8fe7d1ff9
  | 2, 15 => 0xdd90aa7f5fa1ddfcff7f5ffdccfcdd7f4efd88fc557f407cd5ecff7f1ffd77ebfefdbffb77ebfefdbffb5ffafe7d7ff9
  | 3, 0 => 0xa0ed55ff807eddfcff7f5ffdddfcff7f5ffdddfcff7f5ffdddfcff56555cddf8fe7f5ff9ddbcef7f5fedddbcef7f5fed
  | 3, 1 => 0xf5edffd6955ef5e8fe7f9ff9f5c5fbff9ff7f5c5fbff9ff7f580aa7f9fa1f5edffff9ffff5edffff9ffff0edf5ff9aff
  | 3, 2 => 0xaabe457fe06caa92007fe020aa92007fe020aa920056e000fdfdffffdffff5edffff9ffff5edffff9ffff5edffff9fff
  | 3, 3 => 0xaaff55d6eadfaaff55d6e05eaaff55d6e05eaaff55ffe07eaafa547fe078aaff55ffe07eaad751ffe076aad751d6e056
  | 3, 4 => 0xaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55d6e05eaaff55d6e05eaaff55d6e05e
  | 3, 5 => 0xaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07e
  | 3, 6 => 0xaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07eaaff55ffe07e
  | 3, 7 => 0xafff5fffe57eaaff55ffe07eaaff55ffe07eaaff55ffeaffaaff55ffeaffaaff55ffeaffaaff55ffeaffaaff55ffeaff
  | 3, 8 => 0xeeffddffeeffeebecd7feeedeebecd7feeedee92887feea1eeffddffeeffeeffddffeeffeaffd5ffeaffbbff77fff17e
  | 3, 9 => 0xfad7f1fffaf7fa92a07ffaa1fafff5fffafffafff5fffaffeeffddffeeffeeffddffe47eeeffddffeeffeeffddd6e45e
  | 3, 10 => 0xff92aa7fffa1fefffdfffefffafff5fffafffafff5fff07efafff5fffafffafff5d6f05efafff5fffafffad7f1fffaf7
  | 3, 11 => 0xffffffd6f55efffffffffffffffffffff57effffffffffffffffffd6f55efffafe7ffff9fffafe7ffff9ff92aa7fffa1
  | 3, 12 => 0xffffffd6f55eff92aa7fffa1ffffffffffffffffffd6f55eff92aa7fffa1fffffffffffffffffffff57effffffffffff
  | 3, 13 => 0xff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa56f500ff92aa56f500ffffffffffff
  | 3, 14 => 0xff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7ff520ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1
  | 3, 15 => 0xff97abffffa7ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1ff92aa7fffa1
  | 4, 0 => 0xffbaee7fffe9ffbaee56f548ff96eb7fffe5ffd3baffffb3ffd3bad6f512ffbaae7fffa9ffbaae56f508ff97abffffa7
  | 4, 1 => 0xffd7fbfffff7ffd2fa7ffff1ffbeef7fffedffbeef7fffedffbeef7fffedffbeef56f54cffbeef7fffedffbaee7fffe9
  | 4, 2 => 0xffffffffffffffffffffffffffffffd6f55effd7fbfffff7ffd7fbfffff7ffd7fbfffff7ffd7fbd6f556ffd7fbfffff7
  | 4, 3 => 0xffffffd6f55efffeff7ffffdfffafe7ffff9fffafe7ffff9fffafe7ffff9fffafe56f558fffafe7ffff9fffafe7ffff9
  | 4, 4 => 0xffffffd6f55effffffffffffffffffd6f55efffffffffffffffffffffffffffffffff57effffffd6f55effffffffffff
  | 4, 5 => 0xffffffd6ffdfffffffd6f55effffffd6f55effffffd6f55effffffd6f55effffffffffffffffffd6f55effffffffffff
  | 4, 6 => 0xfffffffffffffffffffffffffffffffff57effffffffffffffffffffffffffffffd6f55effffffd6f55effffffd6f55e
  | 4, 7 => 0xfffffffffffffffffffffffffffffffff57efffffffffffffffffffffffffffffffffffffffffffff57effffffffffff
  | 4, 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff57efffffffff57effffffffffffffffffffffff
  | 4, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 588 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 588 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 12 576 = true)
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
private theorem wjoin_384_588 : ∀ i, 384 ≤ i → i < 588 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_588 : ∀ i, 0 ≤ i → i < 588 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_588
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 588 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_588 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 588 then wireAt i else 0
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
private theorem z5_c6 : span (Z 5) 14 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 206 → Z 5 i = true := span_ok z5_c6
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 206 → Z 5 i = true := range_split z5_m0_2 z5_b6
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 206 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5 : ∀ i, 0 ≤ i → i < 206 → Z 5 i = true := z5_m2_0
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
private theorem z6_c38 : span (Z 6) 9 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1225 → Z 6 i = true := span_ok z6_c38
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
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m0_18 z6_b38
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1225 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1225 → Z 6 i = true := z6_m5_0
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
private theorem z7_c26 : span (Z 7) 14 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 846 → Z 7 i = true := span_ok z7_c26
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
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 846 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 846 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 846 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 846 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18442499960982208512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442499960982208512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18442499960982208512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112435__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (23 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (23 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112435__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18442499960982208512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18442499960982208512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112435__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112435__k11

theorem PEqualNP.Outside.V_meta_112435__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204076859637191777581012372938555392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112435__k11.Seven.upper, PEqualNP.Outside.V_meta_112435__k11.Seven.lower⟩
